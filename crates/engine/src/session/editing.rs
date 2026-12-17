#[cfg(test)]
use super::check_refresh_panic;
use super::{
    Arc, DocId, Document, Edit, EditCtx, EditError, Label, MAX_UNDO, ObjectKind, OnceLock, RenderPool, SaveOptions, Scope, Session,
    XFA_REMOVED_PREFIX, XFA_SCRIPTS_OFF, carry_verdict_marks, check_permission, comment_list, display_bytes, display_config, editor_signatures,
    guard, info_fields, inspect, js, keys_after, note_warnings, render_threads, run_edit, scan_colours, scope_of, shown_under_redactions,
    sync_xfa_state, undrawn_notices, uses_scripts, write_incremental, xfa, xfa_sync_datasets,
};
use crate::{EditNotice, MarkKind, print_preview_layers};

/// Add scan cover and ink to edits of invisible OCR text, returning no edit for an unchanged draft.
fn prepare_ocr_text_edit(editor: &mut crate::history::Editor, info: &pdfcraft_render::DocInfo, edit: Edit) -> Option<Edit> {
    // Rewriting an OCR word (invisible text over a scan) also hides the scanned word: cover it
    // in the paper's colour and draw the new text in the ink's.
    Some(match edit {
        Edit::EditTextBlock { page, block, text, mut style } => {
            let plain = style == pdfcraft_edit::BlockStyle::default();
            // Only invisible text is sampled; the blocks are usually cached from opening it.
            if style.cover.is_none()
                && let Some(info) = info.pages.get(page)
                && let Some(b) = editor.text_blocks(page).ok().and_then(|b| b.get(block).filter(|b| b.invisible).cloned())
                && let Some(look) = guard(|| scan_colours::sample(&editor.cos, info, page, &b)).ok().flatten()
            {
                style.cover = Some(look.paper);
                style.color = style.color.or(Some(look.ink));
                // Nothing to redraw: leave undo history and the dirty flag alone.
                if plain && b.same_words(&text) {
                    return None;
                }
                // A text edit alone leaves the words it doesn't change as the scan shows them, and
                // draws the new ones in their place. On a bold scan those would show in the wrong
                // weight, where OCR misjudged the size at the wrong size, and a line that no longer
                // fits would run over what follows it: then the whole line is drawn again to look
                // like the scan and fit its place.
                let mut whole = style.clone();
                // Taking words out draws nothing new: the scan keeps the rest as it was.
                let old_words: Vec<&str> = b.text.split_whitespace().collect();
                let mut left = old_words.iter();
                let only_deletes = text.split_whitespace().all(|w| left.any(|o| *o == w));
                let redraw =
                    plain && !only_deletes && b.rotation.abs() < 1.0 && match_scanned_text(editor, page, block, &text, &b, &look, &mut whole);
                if plain && !only_deletes && b.rotation.abs() < 1.0 && (look.bold || redraw) {
                    style = whole;
                } else {
                    style.changed_words_only = plain;
                }
            }
            Edit::EditTextBlock { page, block, text, style }
        }
        // A recognized line over a scan is only invisible text: moving it alone would leave the
        // scanned words where they are and shift what search and selection find. Lift it from the
        // scan first, as a plain rewrite of the same words drawn like the scan, then move it, as
        // one undo step.
        Edit::MoveObjects { page, objects, offset } => {
            let mut edits = Vec::new();
            if let Some(info) = info.pages.get(page)
                && let Ok(blocks) = editor.text_blocks(page).map(|b| b.to_vec())
            {
                for target in objects.iter().filter(|o| o.kind == pdfcraft_edit::ObjectKind::Text) {
                    let Some(b) = blocks.get(target.index).filter(|b| b.invisible && b.rotation.abs() < 1.0) else { continue };
                    let Some(look) = guard(|| scan_colours::sample(&editor.cos, info, page, b)).ok().flatten() else { continue };
                    let mut style = pdfcraft_edit::BlockStyle { cover: Some(look.paper), color: Some(look.ink), ..Default::default() };
                    match_scanned_text(editor, page, target.index, &b.editor_text, b, &look, &mut style);
                    edits.push(Edit::EditTextBlock { page, block: target.index, text: b.editor_text.clone(), style });
                }
            }
            if edits.is_empty() {
                Edit::MoveObjects { page, objects, offset }
            } else {
                let label = if objects.len() == 1 { "Move object" } else { "Move objects" };
                edits.push(Edit::MoveObjects { page, objects, offset });
                Edit::Batch { label: label.to_owned(), edits }
            }
        }
        // Erase: each area covered by an added picture of one pixel in the paper's colour around
        // it (an item that can then be moved, resized or deleted like any added image), and the
        // recognised (invisible) text lying wholly inside it deleted, so search and later edits
        // don't find what no longer shows. A redaction would remove the scan's pixels too, but it
        // can't rewrite a JPEG scan and drops the whole picture instead.
        Edit::EraseArea { page, quads } => {
            let Some(page_info) = info.pages.get(page).filter(|_| !quads.is_empty()) else {
                return Some(Edit::EraseArea { page, quads });
            };
            let blocks = editor.text_blocks(page).map(|b| b.to_vec()).unwrap_or_default();
            // The lines of recognised (invisible) text, by index: only those are taken out.
            let hidden: Vec<usize> = blocks.iter().filter(|b| b.invisible).flat_map(|b| b.rows.iter().flatten().copied()).collect();
            let lines = if hidden.is_empty() {
                Vec::new()
            } else {
                guard(|| pdfcraft_edit::text::text_lines(&editor.cos, page)).ok().and_then(Result::ok).unwrap_or_default()
            };
            let mut areas: Vec<[f64; 4]> = Vec::new();
            let mut covers: Vec<Edit> = Vec::new();
            for q in &quads {
                let (xs, ys) = ([q[0], q[2], q[4], q[6]], [q[1], q[3], q[5], q[7]]);
                let lo = |v: [f64; 4]| v.iter().copied().fold(f64::INFINITY, f64::min);
                let hi = |v: [f64; 4]| v.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                let rect = [lo(xs), lo(ys), hi(xs), hi(ys)];
                if !rect.iter().all(|v| v.is_finite()) || rect[2] <= rect[0] || rect[3] <= rect[1] {
                    continue;
                }
                let paper = guard(|| scan_colours::paper_around(&editor.cos, page_info, page, rect)).ok().flatten().unwrap_or([1.0; 3]);
                let pixel = paper.map(|c| (c.clamp(0.0, 1.0) * 255.0).round() as u8);
                let Ok(png) = crate::export::encode_png(1, 1, &[pixel[0], pixel[1], pixel[2], 255]) else { continue };
                let view = [[rect[0], rect[1]], [rect[2], rect[1]], [rect[0], rect[3]], [rect[2], rect[3]]]
                    .map(|[x, y]| page_info.user_to_view(x as f32, y as f32));
                // Added items are placed in display space: the page as shown, y up.
                let vx = view.map(|v| f64::from(v[0]));
                let vy = view.map(|v| f64::from(page_info.height) - f64::from(v[1]));
                covers.push(Edit::AddImage {
                    page,
                    rect: Some([lo(vx), lo(vy), hi(vx), hi(vy)]),
                    name: "erased.png".to_owned(),
                    bytes: Arc::new(png),
                });
                areas.push(rect);
            }
            if covers.is_empty() {
                return Some(Edit::EraseArea { page, quads });
            }
            // A recognised word goes with the area its box's centre falls in; a line keeps its
            // other words. Last line first, so taking one out doesn't renumber the next.
            let covered = |w: &[f64; 4]| {
                let (x, y) = ((w[0] + w[2]) / 2.0, (w[1] + w[3]) / 2.0);
                areas.iter().any(|r| x >= r[0] && x <= r[2] && y >= r[1] && y <= r[3])
            };
            let mut taken: Vec<(usize, String)> = Vec::new();
            for &i in &hidden {
                let Some(line) = lines.get(i) else { continue };
                let words: Vec<&str> = line.text.split_whitespace().collect();
                let kept: Vec<&str> = if words.len() == line.ink.len() {
                    words.iter().zip(&line.ink).filter(|(_, w)| !covered(w)).map(|(t, _)| *t).collect()
                } else if covered(&line.rect) {
                    Vec::new()
                } else {
                    continue;
                };
                if kept.len() < words.len() && !taken.iter().any(|(j, _)| *j == i) {
                    taken.push((i, kept.join(" ")));
                }
            }
            taken.sort_unstable_by_key(|t| std::cmp::Reverse(t.0));
            let mut edits: Vec<Edit> = taken.into_iter().map(|(line, text)| Edit::EditTextLine { page, line, text }).collect();
            edits.extend(covers);
            Edit::Batch { label: "Erase".to_owned(), edits }
        }
        other => other,
    })
}

/// A plain rewrite of scanned text, set to look like the scan around it: the whole paragraph is
/// drawn again in one font, bold when the scan is, at the size that gives the old words the width
/// they have on the scan (an OCR word box is a loose guess at the size, and words drawn at
/// different sizes or over unchanged scanned words show the edit), and a one-line rewrite that
/// comes out wider than the old line is narrowed (down to 60 %) so it doesn't run over what
/// follows it. The answer is whether the line has to be drawn again whole rather than word by
/// word: it had to be narrowed to fit, or OCR's guess at its size is not the size the scan shows.
fn match_scanned_text(
    editor: &crate::history::Editor,
    page: usize,
    block: usize,
    text: &str,
    b: &pdfcraft_edit::text::TextBlock,
    look: &scan_colours::ScanLook,
    style: &mut pdfcraft_edit::BlockStyle,
) -> bool {
    let (bold, fill) = (look.bold, look.fill);
    style.changed_words_only = false;
    style.bold = Some(bold);
    // The OCR words are stretched to their boxes: drop that stretch, measured or drawn.
    style.scale = Some(100.0);
    let width_of = |text: &str, style: &pdfcraft_edit::BlockStyle| {
        let mut trial = style.clone();
        trial.width = Some(10_000.0);
        guard(|| pdfcraft_edit::text::text_edit_layout(&editor.cos, page, block, text, &trial).ok())
            .ok()
            .flatten()
            .and_then(|l| l.draft_rect)
            .map(|r| (r[2] - r[0]).abs())
            .filter(|w| w.is_finite() && *w > 0.0)
    };
    // The first row's words and how wide the scan shows them.
    let (row_text, row_width) = if b.rows.len() <= 1 {
        (b.text.clone(), (b.rect[2] - b.rect[0]).abs())
    } else {
        let Ok(lines) = guard(|| pdfcraft_edit::text::text_lines(&editor.cos, page)).map(|l| l.unwrap_or_default()) else {
            return false;
        };
        let row: Vec<_> = b.rows[0].iter().filter_map(|i| lines.get(*i)).collect();
        let text = row.iter().map(|l| l.text.trim()).collect::<Vec<_>>().join(" ");
        let left = row.iter().map(|l| l.rect[0].min(l.rect[2])).fold(f64::INFINITY, f64::min);
        let right = row.iter().map(|l| l.rect[0].max(l.rect[2])).fold(f64::NEG_INFINITY, f64::max);
        (text, right - left)
    };
    if row_width.is_nan() || row_width <= 0.0 || row_text.trim().is_empty() {
        return false;
    }
    // The size Helvetica would need to be as wide as the scanned words.
    let face = if bold { pdfcraft_fonts::Std14::HelveticaBold } else { pdfcraft_fonts::Std14::Helvetica };
    let em = face.text_width(row_text.trim(), 1.0);
    if em.is_nan() || em <= 0.0 {
        return false;
    }
    let mut size = (row_width / em).clamp(b.size * 0.5, b.size * 1.5);
    // Words drawn one by one take the size OCR guessed from their boxes: when the ink fills only
    // part of those boxes, the guess is too large and they would come out larger than the words
    // around them.
    let guessed_wrong = fill.is_some_and(|f| f < 0.85);
    style.size = Some(size);
    // OCR words keep a text matrix stretched to their boxes, which the rewrite inherits: measure
    // how much it stretches the old words, and scale that back so the letters keep their shape.
    let Some(stretched) = width_of(&row_text, style) else {
        return false;
    };
    let stretch = (stretched / row_width).clamp(0.2, 5.0);
    let mut horizontal = 1.0;
    let mut narrowed = false;
    let mut wide = None;
    if b.rows.len() <= 1 && !text.contains('\n') {
        let old_width = (b.rect[2] - b.rect[0]).abs();
        if let Some(measured) = width_of(text, style) {
            let natural = measured / stretch;
            // Narrow a longer line to the old width: down to 60 %, then a smaller size (down to
            // 80 %) for what is left, so it doesn't run over what follows it.
            let fit = (old_width / natural).clamp(0.48, 1.0);
            // Upstream's word-by-word edit squeezes a word a little longer than the one it
            // replaces into its place; only a line clearly longer than the scan's (spacing typed
            // twice aside) needs the whole line drawn again to fit.
            let words = text.split_whitespace().collect::<Vec<_>>().join(" ");
            narrowed = width_of(&words, style).is_some_and(|w| old_width / (w / stretch) < 0.9);
            let smaller = if fit < 0.6 { (fit / 0.6).max(0.8) } else { 1.0 };
            size *= smaller;
            horizontal = fit / smaller;
            wide = Some((old_width.max(natural * smaller * horizontal) * 1.05, old_width.max(measured * smaller) * 1.05));
        }
    }
    style.size = Some(size);
    let scale = (100.0 * horizontal / stretch).clamp(10.0, 1000.0);
    style.scale = Some(scale);
    // Line breaking measures the width before the horizontal scale: keep a line on one line.
    if let Some((drawn, unscaled)) = wide {
        style.width = Some((drawn * scale / 100.0).max(unscaled));
    }
    narrowed || guessed_wrong
}

/// Whether the edit, or any edit inside a batch, deletes pages.
fn deletes_pages(edit: &Edit) -> bool {
    match edit {
        Edit::DeletePages { .. } => true,
        Edit::Batch { edits, .. } => edits.iter().any(deletes_pages),
        _ => false,
    }
}

/// Keep edits to the working copy until both the operation and its script callbacks succeed.
pub(crate) fn run_checked_edit(next: &mut pdfcraft_cos::Document, edit: &Edit, cx: &mut EditCtx) -> Result<(), EditError> {
    let result = guard(|| run_edit(next, edit, cx))
        .unwrap_or_else(|m| Err(EditError::Invalid(format!("{} failed unexpectedly ({m}); the document was not changed", edit.label()))));
    let refusal = cx.js.as_mut().and_then(|runner| runner.refused.take());
    if refusal.is_some() || result.is_err() {
        discard_edit_callbacks(cx);
    }
    refusal.map_or(result, |reason| Err(EditError::Invalid(reason)))
}

/// Discard callback effects if PDF commit fails after any code entered the retained realm.
fn discard_edit_callbacks(cx: &EditCtx) {
    if let Some(runner) = cx.js.as_ref()
        && runner.callbacks_touched_realm
        && let Ok(mut runtime) = runner.runtime.lock()
    {
        runtime.reset_after_refusal();
    }
}

/// Compare the icon and all of its indirect resources. Conservatively retire on budget exhaustion.
fn icon_changed(previous: &pdfcraft_cos::Document, restored: &pdfcraft_cos::Document, root: pdfcraft_cos::ObjRef, budget: &mut usize) -> bool {
    use pdfcraft_cos::Object;

    fn visit(object: &Object, refs: &mut Vec<pdfcraft_cos::ObjRef>, budget: &mut usize, depth: usize) -> Option<()> {
        *budget = budget.checked_sub(1)?;
        if depth == 128 {
            return None;
        }
        match object {
            Object::Ref(reference) => refs.push(*reference),
            Object::Array(values) => {
                for value in values {
                    visit(value, refs, budget, depth + 1)?;
                }
            }
            _ => {
                if let Some(dict) = object.as_dict() {
                    for (_, value) in dict.iter() {
                        visit(value, refs, budget, depth + 1)?;
                    }
                }
            }
        }
        Some(())
    }

    let mut pending = vec![root];
    let mut seen = std::collections::HashSet::new();
    while let Some(reference) = pending.pop() {
        if !seen.insert(reference) {
            continue;
        }
        if *budget == 0 {
            return true;
        }
        let before = previous.get(reference);
        let after = restored.get(reference);
        if (!Arc::ptr_eq(&before, &after) && before != after) || visit(&before, &mut pending, budget, 0).is_none() {
            return true;
        }
    }
    false
}

fn sync_script_history(doc: &Document, previous: &pdfcraft_cos::Document, restored: &pdfcraft_cos::Document) {
    if let Ok(mut runtime) = doc.js_runtime.lock() {
        let mut budget = 250_000;
        runtime.retire_changed_icons(|id| {
            let object = pdfcraft_cos::ObjRef::new((id >> 16) as u32, id as u16);
            icon_changed(previous, restored, object, &mut budget)
        });
        runtime.sync_field_ids(doc.form.iter().map(|f| crate::js::field_object_id(f.obj)));
    }
}

/// An edit between [`Session::begin_edit`] and [`Session::finish_edit`]: the copy of the
/// document it runs on (`next`) and its context. Send, so an XFA button click can run on a
/// worker while the app goes on drawing and asks the click's questions.
pub(crate) struct BegunEdit {
    pub(crate) edit: Edit,
    pub(crate) next: pdfcraft_cos::Document,
    pub(crate) cx: EditCtx,
    scope: Scope,
    is_xfa: bool,
    signed: bool,
    /// The document's generation it was made from: a changed document doesn't take it.
    generation: u64,
}

impl Session {
    /// Apply an edit. On success the previous state is undoable and the view data is refreshed.
    pub fn apply(&mut self, id: DocId, edit: Edit) -> Result<(), EditError> {
        self.apply_reporting(id, edit).map(|_| ())
    }

    /// Edit a PDF ▸ Edit text: make the grouped text on `page` (0-based) editable, as one undoable
    /// [`Edit::PrepareText`], and say what it prepared, which fonts' maps it repaired and which
    /// groups it left as they were (and why). The counts are this edit's own, not a preview's.
    pub fn prepare_text(&mut self, id: DocId, page: usize) -> Result<pdfcraft_edit::text::forms::Preparation, EditError> {
        self.apply_reporting(id, Edit::PrepareText { page })?
            .ok_or_else(|| EditError::Invalid("preparing grouped text gave no result; the document was not changed".into()))
    }

    /// [`Session::apply`], giving back what an [`Edit::PrepareText`] did (`None` for other edits).
    fn apply_reporting(&mut self, id: DocId, edit: Edit) -> Result<Option<pdfcraft_edit::text::forms::Preparation>, EditError> {
        let Some(mut begun) = self.begin_edit(id, edit)? else { return Ok(None) };
        // `next` is a copy: if the edit fails or crashes, the document is unchanged.
        let checked = run_checked_edit(&mut begun.next, &begun.edit, &mut begun.cx);
        self.finish_edit(id, begun, checked)
    }

    /// The first part of [`Session::apply`]: check that `edit` may be made, and make the copy of
    /// the document it runs on, with its context. `None`: there is nothing to do.
    pub(crate) fn begin_edit(&mut self, id: DocId, edit: Edit) -> Result<Option<BegunEdit>, EditError> {
        let now = self.now();
        let today = self.today();
        let js_off = self.js_off;
        let highlight = self.field_highlight;
        let xfa_time_scale = self.xfa_time_scale.unwrap_or(1);
        let xfa_answers = self.xfa_answers.take().unwrap_or_default();
        let doc = self.doc_mut(id)?;
        // A script of an XFA click run on a worker ran away: the form's scripts go off, whether
        // or not the click was kept.
        if doc.xfa_ran_away.swap(false, std::sync::atomic::Ordering::Relaxed) {
            take_xfa_output(doc, js::JsOutput::default(), true);
        }
        // An edit must never read globals from a completed-but-unapplied button invocation.
        // Fork its realm before any edit-triggered calculation, even if the edit later fails.
        #[cfg(not(target_arch = "wasm32"))]
        if doc.js_runtime.lock().map_err(|_| EditError::Invalid("script runtime unavailable".into()))?.is_pending() {
            js::replace_runtime(&mut doc.js_runtime);
        }
        doc.edit_notices.clear();
        let name = doc.name.clone();
        let is_xfa = doc.info.xfa.is_some();
        let scope = scope_of(&edit);
        let mut cx = EditCtx::new(now, doc.generation ^ (id.0 << 48));
        if !js_off {
            cx.xfa = doc.xfa_template.clone();
        }
        cx.xfa_time_scale = xfa_time_scale;
        cx.xfa_answers = xfa_answers;
        cx.pages = doc.info.pages.len();
        cx.highlight = highlight;
        cx.today = today;
        let reason = doc.read_only_reason.clone().unwrap_or_default();
        let signed = doc.is_signed();
        let editor = doc.editor.as_mut().ok_or(EditError::ReadOnly(reason))?;
        if let Some(p) = editor.cos.permissions() {
            check_permission(&edit, &p)?;
        }
        let Some(edit) = prepare_ocr_text_edit(editor, &doc.info, edit) else {
            return Ok(None);
        };
        // Nothing to bake: leave undo history and the dirty flag alone.
        if matches!(&edit, Edit::FlattenFillSign) && !pdfcraft_annot::has_visible_fill_sign(&editor.cos) {
            return Ok(None);
        }
        let next = editor.cos.clone();
        if !js_off && uses_scripts(&edit) {
            let mut runner = js::JsRunner::new(&next, &name, highlight);
            runner.runtime = doc.js_runtime.clone();
            runner.doc.zoom = doc.js_zoom;
            runner.doc.page = doc.js_page;
            runner.doc.layers = crate::live_scripts::js_layers(&doc.info);
            cx.js = Some(runner);
        }
        cx.renamed_fields.clear();
        cx.redaction_overlays.clear();
        cx.redaction_marks.clear();
        Ok(Some(BegunEdit { edit, next, cx, scope, is_xfa, signed, generation: doc.generation }))
    }

    /// The last part of [`Session::apply`]: keep the edit [`Session::begin_edit`] prepared once
    /// it ran (`checked`), as one undo step, unless it failed or the document changed meanwhile
    /// (an XFA button click runs on a worker: [`Session::start_javascript_target`]).
    pub(crate) fn finish_edit(
        &mut self,
        id: DocId,
        begun: BegunEdit,
        checked: Result<(), EditError>,
    ) -> Result<Option<pdfcraft_edit::text::forms::Preparation>, EditError> {
        let BegunEdit { edit, mut next, mut cx, mut scope, is_xfa, signed, generation } = begun;
        let doc = self.doc_mut(id)?;
        if doc.generation != generation {
            discard_edit_callbacks(&cx);
            return Err(EditError::Invalid("the document changed while the form's script ran; what it did was not kept".into()));
        }
        let reason = doc.read_only_reason.clone().unwrap_or_default();
        let editor = doc.editor.as_mut().ok_or(EditError::ReadOnly(reason))?;
        checked?;
        // A field's enter or exit scripts that changed nothing leave no edit behind (no undo step,
        // nothing unsaved); what they showed or asked for still goes out. Only an event on its own:
        // a batch keeps the other edits it holds.
        if cx.xfa_unchanged && matches!(edit, Edit::XfaEvent { .. }) {
            take_xfa_output(doc, cx.xfa_out, cx.xfa_ran_away);
            return Ok(None);
        }
        // Redaction removed what its own interpreter places under the marks. The marks were drawn
        // over the page as the renderer shows it, so the renderer has the last word: on every
        // apply the edit ran, a batch's included.
        if !cx.redaction_marks.is_empty() {
            // A batch that deletes a marked page and adds pages cannot be tied back to the marks:
            // a copy of a page may carry the text the redaction removed from the original only.
            // Fail closed.
            let before: std::collections::HashSet<_> = pdfcraft_model::pages(&editor.cos).iter().map(|p| p.obj).collect();
            let after: std::collections::HashSet<_> = pdfcraft_model::pages(&next).iter().map(|p| p.obj).collect();
            // Either refusal also discards what the batch's field scripts left in the realm.
            if cx.redaction_marks.iter().any(|(o, _)| !after.contains(o)) && after.iter().any(|o| !before.contains(o)) {
                discard_edit_callbacks(&cx);
                return Err(EditError::Invalid(
                    "a batch that deletes a page with a redaction mark and adds pages can't be verified; the document was not changed".into(),
                ));
            }
            guard(|| shown_under_redactions(&next, &cx.redaction_marks, &cx.redaction_overlays, doc.password.as_deref()))
                .unwrap_or_else(|m| Err(EditError::Invalid(format!("{} failed unexpectedly ({m}); the document was not changed", edit.label()))))
                .inspect_err(|_| discard_edit_callbacks(&cx))?;
        }
        // Renamed fields are said, not slipped in: a repair-log note (with the caveat that
        // scripts were left alone) and a count in the undo step's label.
        let renamed_note = |renamed: &[(String, String)]| {
            (!renamed.is_empty()).then(|| {
                let shown: Vec<String> = renamed.iter().take(5).map(|(old, new)| format!("{old} → {new}")).collect();
                let more = renamed.len().saturating_sub(shown.len());
                let more = if more > 0 { format!(", and {more} more") } else { String::new() };
                format!(
                    "inserted pages renamed {} form field{} to keep their names separate ({}{more}); scripts that refer to the old names were not rewritten",
                    renamed.len(),
                    if renamed.len() == 1 { "" } else { "s" },
                    shown.join(", ")
                )
            })
        };
        if let Some(note) = renamed_note(&cx.renamed_fields) {
            next.note_repair(note);
        }
        // Only Insert from File renames fields; its label says so in a wording the interface
        // translates (the count lives in the repair note).
        let label = match (&edit, cx.renamed_fields.len()) {
            (_, 0) => edit.label(),
            (Edit::InsertPagesFrom { name, .. }, n) => Label::with(
                if n == 1 { "Insert pages from {name} — 1 field renamed" } else { "Insert pages from {name} — fields renamed" },
                name.as_str(),
            ),
            _ => edit.label(),
        };
        // An XFA form's scripts answer the change: exit and validate scripts of the field, then
        // every calculation (and a reset recalculates). They read the data, so it is brought up
        // to date first. The fields whose exit scripts ran are noted once the edit is kept.
        let mut exited: Vec<String> = Vec::new();
        if let Some(tpl) = cx.xfa.clone() {
            if is_xfa && matches!(scope_of(&edit), Scope::Form | Scope::Full | Scope::Content) {
                let datasets = &mut cx.xfa_datasets;
                let notes = guard(|| xfa_sync_datasets(&mut next, Some(&tpl), datasets))
                    .unwrap_or_else(|m| Err(format!("writing the XFA data failed unexpectedly ({m})")))
                    .map_err(EditError::Write)?;
                cx.xfa_out.errors.extend(notes);
            }
            /// The fields edit `e` (and the edits it batches) gives new values, and whether it
            /// resets the form.
            fn collect(e: &Edit, changed: &mut Vec<String>, reset: &mut bool) {
                match e {
                    Edit::SetFieldValue { name, .. } => changed.push(name.clone()),
                    Edit::ResetForm { .. } => *reset = true,
                    Edit::Batch { edits, .. } => edits.iter().for_each(|e| collect(e, changed, reset)),
                    _ => {}
                }
            }
            let mut changed: Vec<String> = Vec::new();
            let mut reset = false;
            collect(&edit, &mut changed, &mut reset);
            if !changed.is_empty() || reset {
                let highlight = cx.highlight();
                let mut run = xfa::XfaRun {
                    page_count: cx.pages,
                    out: &mut cx.xfa_out,
                    datasets: cx.xfa_datasets,
                    ran_away: false,
                    highlight,
                    time_scale: cx.xfa_time_scale,
                    answers: Default::default(),
                    relaid: false,
                };
                // Every changed field's scripts, then the calculations once (after a reset,
                // only those). The values before the edit tell a click from a value set again.
                let before: std::collections::HashMap<String, Vec<String>> =
                    doc.form.iter().filter(|f| changed.contains(&f.name)).map(|f| (f.name.clone(), f.value.clone())).collect();
                let ran = guard(|| xfa::on_changes(&mut next, &tpl, &changed, &before, &mut run, &mut exited))
                    .unwrap_or_else(|m| Err(format!("the form's scripts failed unexpectedly ({m})")));
                cx.xfa_datasets = run.datasets;
                cx.xfa_ran_away |= run.ran_away;
                cx.xfa_relaid |= run.relaid;
                // The next edit of a batch reads the highlight this one's scripts set.
                // The next XFA run of a batch starts from the page count this one left.
                cx.pages = run.page_count;
                let on = run.highlight;
                cx.set_highlight(on);
                if let Err(e) = ran {
                    cx.xfa_out.errors.push(e);
                }
            }
        }
        // The form's scripts (a check box showing a section) or its new data (a picture) laid
        // it out again, even if a later script then failed: as with text growth below, its
        // pages, widgets and fields were replaced, whether or not the page count changed. The
        // view and undo/redo rebuild them instead of refreshing only field values.
        if cx.xfa_relaid {
            scope = Scope::Full;
        }
        // XFA forms keep their values in the datasets packet too, for Adobe's viewers.
        let mut xfa_notes = Vec::new();
        if is_xfa && matches!(scope_of(&edit), Scope::Form | Scope::Full | Scope::Content) {
            let (tpl, datasets) = (cx.xfa.as_deref(), &mut cx.xfa_datasets);
            xfa_notes = guard(|| xfa_sync_datasets(&mut next, tpl, datasets))
                .unwrap_or_else(|m| Err(format!("writing the XFA data failed unexpectedly ({m})")))
                .map_err(EditError::Write)
                .inspect_err(|_| discard_edit_callbacks(&cx))?;
            // Rebuilding from stale data would discard accepted widget values.
            if xfa_notes.is_empty() {
                let reflow = guard(|| xfa::relayout_changed_text(&mut next, tpl, &doc.form))
                    .unwrap_or_else(|m| Err(format!("laying out the XFA text failed unexpectedly ({m})")))
                    .map_err(EditError::Write)
                    .inspect_err(|_| discard_edit_callbacks(&cx))?;
                if let Some(warnings) = reflow {
                    xfa_notes.extend(warnings);
                    // Layout replaces pages and widgets, even if the page count is unchanged.
                    // Undo/redo must rebuild these too instead of refreshing only field values.
                    scope = Scope::Full;
                    rerun_layout_ready(&mut next, &mut cx);
                }
            }
        }
        // Signed documents are only ever saved incrementally: an edit that needs a full rewrite
        // (applying redactions, changing security, sanitizing) would invalidate the signatures.
        // So does any edit to a file rebuilt from object headers: it has no chain to append to.
        // Deleted pages remain in earlier incremental revisions (#3407), so rewrite
        // unsigned files in full. Signed files must retain their signed bytes.
        if !signed && deletes_pages(&edit) {
            next.require_full_save();
        }
        let rewrites = |c: &pdfcraft_cos::Document| c.full_save_required() || c.encryption_changed();
        if signed && ((rewrites(&next) && !rewrites(&editor.cos)) || (next.is_modified() && next.revisions().is_empty())) {
            discard_edit_callbacks(&cx);
            return Err(EditError::SignedRewrite(edit.label().to_string()));
        }
        let mut notices = edit_notices(&edit, &editor.cos, &next);
        // Places applied redactions left that still hold the removed text, and what became of
        // the PDF/A or PDF/UA identification in the XMP they removed: said, not silent.
        notices.extend(cx.redaction_elsewhere.filter(|e| e.total() > 0 || e.unsearched).map(EditNotice::RedactionElsewhere));
        if cx.redaction_identification != pdfcraft_redact::Identification::default() {
            notices.push(EditNotice::RedactionIdentification(cx.redaction_identification));
        }
        let previous = std::mem::replace(&mut editor.cos, next);
        let keys = keys_after(&edit).unwrap_or_else(|| editor.keys.clone());
        let previous_keys = std::mem::replace(&mut editor.keys, keys);
        editor.undo.push((label, previous, previous_keys, scope));
        if editor.undo.len() > MAX_UNDO {
            editor.undo.remove(0);
        }
        editor.redo.clear();
        Self::adopt_keys(doc);
        let refreshed = guard(|| if scope == Scope::Content { Self::refresh_content(doc, Some(&edit)) } else { Self::refresh_scoped(doc, scope) })
            .unwrap_or_else(|m| Err(EditError::Reopen(m)));
        if let Err(e) = refreshed {
            discard_edit_callbacks(&cx);
            // Roll back: the edit produced something we cannot display.
            if let Some(ed) = doc.editor.as_mut()
                && let Some((_, prev, keys, _)) = ed.undo.pop()
            {
                ed.cos = prev;
                ed.keys = keys;
            }
            Self::adopt_keys(doc);
            if !matches!(guard(|| Self::refresh(doc)), Ok(Ok(()))) {
                Self::show_released(doc);
            }
            return Err(e);
        }
        doc.dirty = true;
        if let Ok(mut runtime) = doc.js_runtime.lock() {
            runtime.sync_field_ids(doc.form.iter().map(|f| crate::js::field_object_id(f.obj)));
        }
        doc.generation += 1;
        doc.edit_notices = notices;
        // Only this edit's exits are skipped on the next focus loss: one an earlier change ran is
        // no reason to skip a later one.
        doc.xfa_exited.clear();
        doc.xfa_exited.extend(exited);
        if !cx.xfa_removed.is_empty() {
            let removed: Vec<String> = cx.xfa_removed.iter().map(|n| format!("{XFA_REMOVED_PREFIX}{n}")).collect();
            doc.xfa_warnings.retain(|w| w.starts_with(XFA_REMOVED_PREFIX));
            note_warnings(&mut doc.xfa_warnings, &removed);
            note_warnings(&mut doc.info.warnings, &removed);
        }
        note_warnings(&mut doc.xfa_warnings, &xfa_notes);
        let notes = doc.xfa_warnings.clone();
        note_warnings(&mut doc.info.warnings, &notes);
        if let Some(js) = cx.js {
            doc.js_output.append(js.output);
        }
        take_xfa_output(doc, cx.xfa_out, cx.xfa_ran_away);
        Ok(cx.prepared)
    }

    /// Undo the last edit of document `id`, keeping it for [`Session::redo`]. Returns its label.
    pub fn undo(&mut self, id: DocId) -> Result<Label, EditError> {
        let doc = self.doc_mut(id)?;
        let editor = doc.editor.as_mut().ok_or(EditError::NothingToUndo)?;
        let (label, prev, keys, scope) = editor.undo.pop().ok_or(EditError::NothingToUndo)?;
        let current = std::mem::replace(&mut editor.cos, prev);
        let current_keys = std::mem::replace(&mut editor.keys, keys);
        editor.redo.push((label.clone(), current, current_keys, scope));
        Self::adopt_keys(doc);
        let refreshed = guard(|| Self::refresh_restored(doc, scope)).unwrap_or_else(|m| Err(EditError::Reopen(m)));
        if let Err(e) = refreshed {
            if let Some(ed) = doc.editor.as_mut()
                && let Some((label, current, current_keys, scope)) = ed.redo.pop()
            {
                let prev = std::mem::replace(&mut ed.cos, current);
                let keys = std::mem::replace(&mut ed.keys, current_keys);
                ed.undo.push((label, prev, keys, scope));
            }
            Self::adopt_keys(doc);
            if !matches!(guard(|| Self::refresh(doc)), Ok(Ok(()))) {
                Self::show_released(doc);
            }
            return Err(e);
        }
        doc.edit_notices.clear();
        Self::sync_dirty(doc);
        if let Some(editor) = doc.editor.as_ref()
            && let Some((_, previous, _, _)) = editor.redo.last()
        {
            sync_script_history(doc, previous, &editor.cos);
        }
        // The change whose exit ran is undone (or redone without its scripts): skip no exit.
        doc.xfa_exited.clear();
        doc.generation += 1;
        Ok(label)
    }

    /// Redo the last edit of document `id` that [`Session::undo`] took back. Returns its label.
    pub fn redo(&mut self, id: DocId) -> Result<Label, EditError> {
        let doc = self.doc_mut(id)?;
        let editor = doc.editor.as_mut().ok_or(EditError::NothingToRedo)?;
        let (label, next, keys, scope) = editor.redo.pop().ok_or(EditError::NothingToRedo)?;
        let current = std::mem::replace(&mut editor.cos, next);
        let current_keys = std::mem::replace(&mut editor.keys, keys);
        editor.undo.push((label.clone(), current, current_keys, scope));
        Self::adopt_keys(doc);
        let refreshed = guard(|| Self::refresh_restored(doc, scope)).unwrap_or_else(|m| Err(EditError::Reopen(m)));
        if let Err(e) = refreshed {
            if let Some(ed) = doc.editor.as_mut()
                && let Some((label, current, current_keys, scope)) = ed.undo.pop()
            {
                let next = std::mem::replace(&mut ed.cos, current);
                let keys = std::mem::replace(&mut ed.keys, current_keys);
                ed.redo.push((label, next, keys, scope));
            }
            Self::adopt_keys(doc);
            if !matches!(guard(|| Self::refresh(doc)), Ok(Ok(()))) {
                Self::show_released(doc);
            }
            return Err(e);
        }
        doc.edit_notices.clear();
        Self::sync_dirty(doc);
        if let Some(editor) = doc.editor.as_ref()
            && let Some((_, previous, _, _)) = editor.undo.last()
        {
            sync_script_history(doc, previous, &editor.cos);
        }
        // The change whose exit ran is undone (or redone without its scripts): skip no exit.
        doc.xfa_exited.clear();
        doc.generation += 1;
        Ok(label)
    }

    /// Unsaved when the working graph is not the last opened or saved file. Undo back to that
    /// file is clean; undo past a later save is not, because the restored snapshot's own base
    /// is an earlier revision.
    pub(super) fn sync_dirty(doc: &mut Document) {
        doc.dirty = doc.editor.as_ref().is_some_and(|e| e.unsaved_file || e.cos.is_modified() || !Arc::ptr_eq(e.cos.bytes(), &e.saved));
    }

    /// Use the current state's password for viewing (protection edits change it).
    pub(super) fn adopt_keys(doc: &mut Document) {
        if let Some(e) = doc.editor.as_ref() {
            doc.password = e.keys.render.clone();
            doc.config.password = e.keys.render.as_deref().map(Arc::from);
        }
    }

    /// [`Self::refresh_scoped`] for a graph undo or redo just brought back. The history survives a
    /// full save, which renumbers the objects, so the graph may name the layers by other numbers
    /// than the open document's: the user's layer choices then follow their layers by name, as
    /// after the save itself, and the layer list is read again whatever `scope` was.
    fn refresh_restored(doc: &mut Document, scope: Scope) -> Result<(), EditError> {
        let renumbered =
            !doc.info.layers.is_empty() && doc.editor.as_ref().is_some_and(|e| layer_ids(&e.cos).iter().ne(doc.info.layers.iter().map(|l| &l.id)));
        if renumbered { Self::refresh_renumbered(doc) } else { Self::refresh_scoped(doc, scope) }
    }

    /// Rebuild the working bytes and the view data that `scope` may have changed. Metadata edits
    /// keep the renderer; other scopes also replace it.
    /// Comment and form edits skip the full re-inspection (seconds on very large files): the
    /// comment list and field values are re-read from the object graph instead.
    fn refresh_scoped(doc: &mut Document, scope: Scope) -> Result<(), EditError> {
        if scope == Scope::Full || doc.info.encrypted != doc.editor.as_ref().is_some_and(|e| e.cos.output_handler().is_some()) {
            return Self::refresh(doc);
        }
        if scope == Scope::Content {
            return Self::refresh_content(doc, None);
        }
        if scope == Scope::Links {
            return Self::refresh_links(doc);
        }
        // Metadata edits keep the renderer, which holds the working file anyway.
        if scope != Scope::Metadata {
            Self::release_working(doc);
        }
        let Some(editor) = doc.editor.as_mut() else { return Ok(()) };
        // Comment edits, and form edits (a script may change annotation properties), may change
        // annotation dictionaries, invalidating cached appearances.
        if matches!(scope, Scope::Comments | Scope::Form) {
            editor.appearances.clear();
        }
        let bytes = if editor.cos.is_modified() {
            Arc::new(write_incremental(&editor.cos, &SaveOptions::default()).map_err(|e| EditError::Write(e.to_string()))?)
        } else {
            editor.cos.bytes().clone()
        };
        if scope == Scope::Metadata {
            for (field, value) in info_fields(&mut doc.info, &editor.cos) {
                *field = value;
            }
            doc.info.custom = pdfcraft_organize::custom_info(&editor.cos);
            doc.info.file_size = bytes.len();
            #[cfg(test)]
            check_refresh_panic();
            if !doc.signatures.is_empty() {
                let mut signatures = editor_signatures(editor, &bytes, &doc.trust, &doc.sig_cache);
                // The display copy is kept for a metadata edit, and so are its marks, unless the
                // edit changed a verdict (a certification can forbid it): the page then draws the
                // new one.
                if !carry_verdict_marks(&doc.signatures, &mut signatures) {
                    doc.display = display_bytes(Some(editor), &bytes, &mut signatures, &doc.captions);
                    doc.renderer = RenderPool::new(doc.display.clone(), render_threads(), display_config(&doc.config));
                }
                doc.signatures = Arc::new(signatures);
            }
            doc.bytes = bytes;
            return Ok(());
        }
        let mut form = pdfcraft_forms::fields(&editor.cos);
        xfa::mark_script_buttons(&editor.cos, &mut form);
        let form = Arc::new(form);
        match scope {
            Scope::Metadata => return Ok(()),
            Scope::Comments => {
                doc.info.annotations = comment_list(&editor.cos);
                // Link indexes are positions in /Annots, so comment insertion/deletion can move them.
                doc.links = OnceLock::new();
            }
            Scope::Form => {
                // PERF: keystroke path, index once. A linear find per field is O(F^2);
                // forms reach 10k fields.
                let mut by_name = std::collections::HashMap::with_capacity(form.len());
                for x in form.iter() {
                    // First match wins (do not simplify to collect: it keeps the last).
                    by_name.entry(x.name.as_str()).or_insert(x);
                }
                for f in &mut doc.info.fields {
                    if let Some(ff) = by_name.get(f.name.as_str()) {
                        f.value = match ff.kind {
                            pdfcraft_forms::FieldKind::CheckBox | pdfcraft_forms::FieldKind::Radio => {
                                Some(ff.value.first().cloned().unwrap_or_else(|| "Off".into()))
                            }
                            _ if ff.value.is_empty() => None,
                            _ => Some(ff.value.join(", ")),
                        };
                    }
                }
            }
            Scope::Links => return Self::refresh_links(doc),
            // Handled above; kept as a full refresh so the match stays total.
            Scope::Full => return Self::refresh(doc),
            // Handled above (content-only refresh); the arm keeps the match total.
            Scope::Content => return Self::refresh_content(doc, None),
        }
        doc.info.file_size = bytes.len();
        doc.form = form;
        let mut signatures = if doc.signatures.is_empty() { Vec::new() } else { editor_signatures(editor, &bytes, &doc.trust, &doc.sig_cache) };
        doc.display = display_bytes(Some(editor), &bytes, &mut signatures, &doc.captions);
        doc.signatures = Arc::new(signatures);
        doc.renderer = RenderPool::new(doc.display.clone(), render_threads(), display_config(&doc.config));
        doc.bytes = bytes;
        Ok(())
    }

    /// Which derived lists a content-only edit can change: added content (`None`, from
    /// undo/redo, re-reads both: always correct, rarely paid).
    pub(crate) fn content_refresh_lists(edit: Option<&Edit>) -> (bool, bool) {
        if let Some(Edit::Batch { edits, .. }) = edit {
            // A batch of content edits (from a script, say) changes what its parts change.
            return edits.iter().fold((false, false), |(added, marks), part| {
                let (a, m) = Self::content_refresh_lists(Some(part));
                (added || a, marks || m)
            });
        }
        let touches_added = edit.is_none_or(|e| {
            matches!(
                e,
                Edit::AddText { .. }
                    | Edit::AddImage { .. }
                    | Edit::UpdateContent { .. }
                    | Edit::DeleteContent { .. }
                    | Edit::ReplaceImage { .. }
                    | Edit::PasteContent { .. }
                    | Edit::EditPageImage { .. }
            ) || matches!(e, Edit::MoveObjects { objects, .. } | Edit::DeleteObjects { objects, .. } if objects.iter().any(|o| o.kind == ObjectKind::Added))
        });
        let touches_marks = edit.is_none_or(|e| {
            matches!(
                e,
                Edit::AddHeaderFooter { .. }
                    | Edit::UpdateHeaderFooter { .. }
                    | Edit::AddWatermark { .. }
                    | Edit::AddBackground { .. }
                    | Edit::AddPrinterMarks { .. }
                    | Edit::RemoveMarks { .. }
            )
        });
        (touches_added, touches_marks)
    }

    /// Rebuild working bytes, display bytes and renderer after a content-only edit: page
    /// content streams, resources and added content/marks. The page tree, annotations, form
    /// fields, links, outline and fonts are unchanged, so the full re-inspection (seconds on
    /// very large files) is skipped. `edit` selects which derived lists are re-read (`None`,
    /// from undo/redo, re-reads both: always correct, rarely paid). The cached display
    /// appearances are kept: content edits leave every annotation dictionary alone.
    fn refresh_content(doc: &mut Document, edit: Option<&Edit>) -> Result<(), EditError> {
        Self::release_working(doc);
        sync_xfa_state(doc);
        let Some(editor) = doc.editor.as_mut() else { return Ok(()) };
        let bytes = if editor.cos.is_modified() {
            Arc::new(write_incremental(&editor.cos, &SaveOptions::default()).map_err(|e| EditError::Write(e.to_string()))?)
        } else {
            editor.cos.bytes().clone()
        };
        // The edit must still leave a file the viewer can open; anything else rolls back above.
        pdfcraft_render::check_pages(bytes.clone(), doc.password.as_deref(), doc.info.pages.len()).map_err(|e| EditError::Reopen(e.to_string()))?;
        let (touches_added, touches_marks) = Self::content_refresh_lists(edit);
        if touches_added || touches_marks {
            doc.marker_scan = OnceLock::new();
        }
        doc.info.file_size = bytes.len();
        let mut signatures = if doc.signatures.is_empty() { Vec::new() } else { editor_signatures(editor, &bytes, &doc.trust, &doc.sig_cache) };
        doc.display = display_bytes(Some(editor), &bytes, &mut signatures, &doc.captions);
        doc.signatures = Arc::new(signatures);
        doc.renderer = RenderPool::new(doc.display.clone(), render_threads(), display_config(&doc.config));
        doc.bytes = bytes;
        doc.fonts_stale = true;
        Ok(())
    }

    /// Let go of the working file before the next one is written (gap 13). The working file is
    /// the original plus one appended revision, so on a 1 GiB file keeping the old one (in the
    /// working bytes, the display bytes and the renderer) while writing the new one held three
    /// copies at once; this keeps two. Until the refresh finishes, the working and display bytes
    /// are the original's (already held by the editor, so free) and the renderer draws nothing.
    /// A failed edit rolls back and refreshes again, which replaces all three; where a refresh
    /// still fails, [`Self::show_released`] draws the original rather than nothing. Save writes
    /// from the editor, never from these.
    pub(crate) fn release_working(doc: &mut Document) {
        let Some(original) = doc.editor.as_ref().map(|e| e.cos.bytes().clone()) else { return };
        // Dropping the pool stops its workers; each lets go of the file when it exits.
        doc.renderer = RenderPool::new_inline(Arc::new(Vec::new()), doc.config.clone());
        doc.display = original.clone();
        doc.bytes = original;
        // The page shows the original's own artwork again, so nothing counts as drawn, even if
        // the refresh that follows fails.
        if doc.signatures.iter().any(|s| s.verdict_shown) {
            for sig in Arc::make_mut(&mut doc.signatures) {
                sig.verdict_shown = false;
            }
        }
        #[cfg(test)]
        check_refresh_panic();
    }

    /// After a refresh failed: draw the display bytes it left (the original, once released),
    /// so the page still shows a document.
    pub(super) fn show_released(doc: &mut Document) {
        doc.renderer = RenderPool::new(doc.display.clone(), render_threads(), display_config(&doc.config));
    }

    /// Rebuild working bytes, inspection and renderer from the current edit state.
    pub(crate) fn refresh(doc: &mut Document) -> Result<(), EditError> {
        Self::refresh_with_indexes(doc, true, true, false)
    }

    /// [`Self::refresh`] after a full rewrite renumbered the objects: the user's layer choices
    /// follow their layers to the new numbers instead of being looked up by the old ones.
    pub(super) fn refresh_renumbered(doc: &mut Document) -> Result<(), EditError> {
        Self::refresh_with_indexes(doc, true, true, true)
    }

    /// Reinspect a link edit while preserving the page-content marker scan cache.
    fn refresh_links(doc: &mut Document) -> Result<(), EditError> {
        Self::refresh_with_indexes(doc, false, true, false)
    }

    fn refresh_with_indexes(doc: &mut Document, invalidate_markers: bool, invalidate_links: bool, renumbered: bool) -> Result<(), EditError> {
        #[cfg(test)]
        crate::record_full_refresh();
        // A full refresh may follow structural or annotation changes: cached appearances
        // may be stale, so they are rebuilt below.
        if let Some(editor) = doc.editor.as_mut() {
            editor.appearances.clear();
        }
        Self::release_working(doc);
        sync_xfa_state(doc);
        let Some(editor) = doc.editor.as_mut() else { return Ok(()) };
        let bytes = if editor.cos.is_modified() {
            Arc::new(write_incremental(&editor.cos, &SaveOptions::default()).map_err(|e| EditError::Write(e.to_string()))?)
        } else {
            editor.cos.bytes().clone()
        };
        let info = inspect(bytes.clone(), doc.password.as_deref()).map_err(|e| EditError::Reopen(e.to_string()))?;
        // Keep the user's layer choices where the layers still exist.
        let mut info = info;
        if renumbered {
            carry_renumbered_layer_choices(&doc.info.layers, &mut info.layers);
            // The renderer's overrides name the layers by their numbers too.
            if !doc.config.layers.is_empty() || info.layers.iter().any(|l| l.visible != l.initial) {
                doc.config.layers = Arc::new(info.layers.iter().map(|l| (l.id.0 as i32, l.id.1 as i32, l.visible)).collect());
            }
        } else {
            for l in &mut info.layers {
                if let Some(old) = doc.info.layers.iter().find(|o| o.id == l.id) {
                    l.visible = old.visible;
                }
            }
        }
        note_warnings(&mut info.warnings, &doc.xfa_warnings);
        // As in `build_document`: the inspection reads only `/Info`, so fields stated only in XMP
        // are filled in again after every full refresh.
        for (field, value) in info_fields(&mut info, &editor.cos) {
            if field.is_none() {
                *field = value;
            }
        }
        doc.info = info;
        doc.config.print_layers = print_preview_layers(Some(&editor.cos), &doc.info.layers);
        doc.fonts_stale = false;
        let mut form = pdfcraft_forms::fields(&editor.cos);
        xfa::mark_script_buttons(&editor.cos, &mut form);
        doc.form = Arc::new(form);
        if invalidate_markers {
            doc.marker_scan = OnceLock::new();
        }
        if invalidate_links {
            doc.links = OnceLock::new();
        }
        let mut signatures = editor_signatures(editor, &bytes, &doc.trust, &doc.sig_cache);
        doc.display = display_bytes(Some(editor), &bytes, &mut signatures, &doc.captions);
        doc.signatures = Arc::new(signatures);
        doc.renderer = RenderPool::new(doc.display.clone(), render_threads(), display_config(&doc.config));
        doc.bytes = bytes;
        Ok(())
    }
}

/// After a new layout: the form's `layout:ready` scripts run again, reading its page count, as
/// after a layout its scripts asked for. Not after a script of this edit ran away: the form's
/// scripts turn off once it is done.
fn rerun_layout_ready(next: &mut pdfcraft_cos::Document, cx: &mut EditCtx) {
    if cx.xfa_ran_away {
        return;
    }
    let Some(tpl) = cx.xfa.clone() else { return };
    let highlight = cx.highlight();
    let page_count = pdfcraft_organize::page_count(next).unwrap_or(cx.pages);
    let mut run = xfa::XfaRun {
        page_count,
        out: &mut cx.xfa_out,
        datasets: cx.xfa_datasets,
        ran_away: false,
        highlight,
        time_scale: cx.xfa_time_scale,
        answers: Default::default(),
        relaid: false,
    };
    let ran = guard(|| xfa::on_layout(next, &tpl, &mut run)).unwrap_or_else(|m| Err(format!("the form's scripts failed unexpectedly ({m})")));
    cx.xfa_datasets = run.datasets;
    cx.xfa_ran_away |= run.ran_away;
    cx.xfa_relaid |= run.relaid;
    cx.pages = run.page_count;
    let on = run.highlight;
    cx.set_highlight(on);
    if let Err(e) = ran {
        cx.xfa_out.errors.push(e);
    }
}

/// The optional content groups `cos` lists as layers, in order (what the inspection reads: a group
/// listed twice is one layer, and one that is not a dictionary is none).
fn layer_ids(cos: &pdfcraft_cos::Document) -> Vec<(u32, u16)> {
    let props =
        cos.trailer().get(b"Root").map(|r| cos.resolve(r)).and_then(|r| r.as_dict().and_then(|r| r.get(b"OCProperties").map(|p| cos.resolve(p))));
    let groups = props.as_deref().and_then(|p| p.as_dict()).and_then(|p| p.get(b"OCGs").map(|g| cos.resolve(g)));
    let mut ids: Vec<(u32, u16)> = Vec::new();
    for group in groups.as_deref().and_then(|g| g.as_array()).into_iter().flatten() {
        let Some(id) = group.as_ref().map(|id| (id.num, id.generation)) else { continue };
        if cos.resolve(group).as_dict().is_some() && !ids.contains(&id) {
            ids.push(id);
        }
    }
    ids
}

/// Give `new`, the layers of a file whose objects were renumbered, the visibility the user chose on
/// `old`. The numbers say nothing across a rewrite (one may now belong to another layer), so each
/// layer is matched by name: the nth layer called so in `new` is the nth one called so in `old`
/// (the writer keeps the `/OCGs` order). A layer with no counterpart keeps the file's own default.
fn carry_renumbered_layer_choices(old: &[pdfcraft_render::Layer], new: &mut [pdfcraft_render::Layer]) {
    let mut seen: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
    for layer in new {
        let nth = seen.entry(layer.name.as_str()).or_insert(0);
        let counterpart = old.iter().filter(|o| o.name == layer.name).nth(*nth);
        *nth += 1;
        layer.visible = counterpart.map_or(layer.initial, |o| o.visible);
    }
}

/// Hand on what an edit's XFA scripts showed or asked for (`out`), and when one of them ran away,
/// turn the form's scripts off and say so.
fn take_xfa_output(doc: &mut Document, out: js::JsOutput, ran_away: bool) {
    doc.js_output.append(out);
    if ran_away {
        doc.xfa_template = None;
        doc.xfa_scripts_off = true;
        doc.js_output.errors.push(XFA_SCRIPTS_OFF.into());
    }
}

/// What `edit`, taking `prev` to `next`, wants said: never silent (app-agents.md rule 13).
fn edit_notices(edit: &Edit, prev: &pdfcraft_cos::Document, next: &pdfcraft_cos::Document) -> Vec<EditNotice> {
    // What it drew with `?` (a value or comment text its font can't draw, stored as typed).
    let mut notices: Vec<EditNotice> = if matches!(scope_of(edit), Scope::Form | Scope::Comments | Scope::Full) {
        guard(|| undrawn_notices(prev, next)).unwrap_or_default().into_iter().map(EditNotice::Undrawn).collect()
    } else {
        Vec::new()
    };
    // Pages whose own white backdrop Remove background couldn't turn back on.
    if matches!(edit, Edit::RemoveMarks { kind: MarkKind::Background }) {
        let pages = guard(|| pdfcraft_edit::backdrops_left_off(next)).unwrap_or_default();
        if !pages.is_empty() {
            notices.push(EditNotice::BackdropsLeftOff { pages });
        }
    }
    notices
}

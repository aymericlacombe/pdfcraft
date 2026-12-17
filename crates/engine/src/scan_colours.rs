//! Edit text on a scanned page: an OCR word is invisible text over the scan, so rewriting it must
//! also hide the scanned word. The paper colour around the word becomes the cover drawn over it
//! ([`pdfcraft_edit::BlockStyle::cover`]), the colour of its ink becomes the new text's, and the
//! width of its strokes says whether it was printed bold.

use std::sync::Arc;

use pdfcraft_edit::TextBlock;
use pdfcraft_render::{PageInfo, PageRenderer, RenderConfig, RenderRequest, Tile};

/// Device pixels per point the word's surroundings are read at.
const SCALE: f32 = 3.0;
/// The most pixels read for one paragraph; a larger area is read at a lower resolution.
const MAX_PIXELS: f32 = 4_000_000.0;
/// How far around the word (points) the paper is read.
const RING: f32 = 4.0;
/// Stroke width, as a share of the font size, above which a scanned word reads as bold: a
/// regular sans serif's stems are about 0.085 of its size, a bold one's about 0.14.
const BOLD_STEM: f64 = 0.115;
/// Stroke width, as a share of the font size, beyond any type's stems: ink that solid is a block
/// (a stamp, a highlight, a filled box), not letters, and says nothing about the weight.
const SOLID_STEM: f64 = 0.4;
/// Ink runs a word must have before its stroke width is trusted.
const MIN_RUNS: usize = 8;

/// What a scanned word looks like: its paper, its ink (RGB 0–1) and whether it is bold.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct ScanLook {
    pub paper: [f64; 3],
    pub ink: [f64; 3],
    pub bold: bool,
    /// The share of the box's height the ink spans, from its first inked row to its last: about
    /// 1 when OCR boxed the words tightly, less when its boxes are loose and the size it guessed
    /// from them too large. `None` without ink to measure.
    pub fill: Option<f64>,
}

/// The paper and ink colours and the weight of invisible paragraph `b` on `page`, or `None` when
/// the paragraph is visible text or the page can't be read.
pub(crate) fn sample(cos: &pdfcraft_cos::Document, info: &PageInfo, page: usize, b: &TextBlock) -> Option<ScanLook> {
    if !b.invisible {
        return None;
    }
    look_at(cos, info, page, b.rect, b.size)
}

/// The paper colour around `rect` (user space) on `page`: what an area erased there is covered
/// in. `None` when the page can't be read.
pub(crate) fn paper_around(cos: &pdfcraft_cos::Document, info: &PageInfo, page: usize, rect: [f64; 4]) -> Option<[f64; 3]> {
    look_at(cos, info, page, rect, 0.0).map(|l| l.paper)
}

/// The look of what `rect` (user space) holds on `page`, its text `size` points (0: unknown,
/// never bold).
fn look_at(cos: &pdfcraft_cos::Document, info: &PageInfo, page: usize, rect: [f64; 4], size: f64) -> Option<ScanLook> {
    // The word's box in view space (points, y down).
    let corners =
        [[rect[0], rect[1]], [rect[2], rect[1]], [rect[0], rect[3]], [rect[2], rect[3]]].map(|[x, y]| info.user_to_view(x as f32, y as f32));
    let (x0, x1) = corners.iter().fold((f32::INFINITY, f32::NEG_INFINITY), |(a, z), c| (a.min(c[0]), z.max(c[0])));
    let (y0, y1) = corners.iter().fold((f32::INFINITY, f32::NEG_INFINITY), |(a, z), c| (a.min(c[1]), z.max(c[1])));
    let word = [x0, y0, x1, y1];
    let area = [x0 - RING, y0 - RING, x1 + RING, y1 + RING];
    if word.iter().any(|v| !v.is_finite()) || x1 <= x0 || y1 <= y0 {
        return None;
    }
    let pixels = (area[2] - area[0]) * (area[3] - area[1]) * SCALE * SCALE;
    let scale = if pixels > MAX_PIXELS { SCALE * (MAX_PIXELS / pixels).sqrt() } else { SCALE };
    let (page_w, page_h) = (info.width * scale, info.height * scale);
    let clamp = |v: f32, max: f32| v.clamp(0.0, max.max(0.0)).floor() as u32;
    let (tx0, ty0) = (clamp(area[0] * scale, page_w), clamp(area[1] * scale, page_h));
    let (tx1, ty1) = (clamp(area[2] * scale, page_w), clamp(area[3] * scale, page_h));
    if tx1 <= tx0 || ty1 <= ty0 {
        return None;
    }
    let tile = Tile { x: tx0, y: ty0, w: tx1 - tx0, h: ty1 - ty0 };
    // The working file as it is: written out only if the document holds unsaved changes, which
    // it doesn't between edits (each one reopens the file it wrote).
    let bytes = if cos.is_modified() {
        Arc::new(pdfcraft_cos::write_incremental(cos, &pdfcraft_cos::SaveOptions::default()).ok()?)
    } else {
        cos.bytes().clone()
    };
    // The document's true colours, whatever the reading colours are set to.
    let shot = PageRenderer::new(bytes, RenderConfig::default()).render(RenderRequest { page, scale, tile: Some(tile), ..Default::default() });
    if shot.error.is_some() {
        return None;
    }
    let pad = ((y1 - y0) * 0.1).clamp(0.5, 2.0);
    let (mut paper, mut ink) = (Vec::new(), Vec::new());
    // The word's pixels row by row (luma), for its stroke width once paper and ink are known.
    let mut word_rows: Vec<Vec<f64>> = Vec::new();
    let mut last_row = usize::MAX;
    let luma = |c: &[f64; 3]| 0.299 * c[0] + 0.587 * c[1] + 0.114 * c[2];
    for (i, px) in shot.rgba.as_chunks::<4>().0.iter().enumerate() {
        let (col, row) = (i % shot.width.max(1) as usize, i / shot.width.max(1) as usize);
        let x = (tx0 as f32 + col as f32 + 0.5) / scale;
        let y = (ty0 as f32 + row as f32 + 0.5) / scale;
        let rgb = [px[0], px[1], px[2]].map(|c| f64::from(c) / 255.0);
        if x >= x0 && x <= x1 && y >= y0 && y <= y1 {
            ink.push(rgb);
            if row != last_row {
                word_rows.push(Vec::new());
                last_row = row;
            }
            if let Some(r) = word_rows.last_mut() {
                r.push(luma(&rgb));
            }
        } else if x < x0 - pad || x > x1 + pad || y < y0 - pad || y > y1 + pad {
            paper.push(rgb);
        }
    }
    let by_luma = |a: &[f64; 3], b: &[f64; 3]| luma(a).total_cmp(&luma(b));
    paper.sort_by(by_luma);
    ink.sort_by(by_luma);
    // The paper is the ring's median, so a table rule or a neighbouring letter in it doesn't count.
    let paper = paper.get(paper.len() / 2).copied().unwrap_or([1.0; 3]);
    // The ink is the average of the word's darkest pixels; a box without any is printed in black.
    let darkest = ink.get(..ink.len().div_ceil(8)).unwrap_or_default();
    let ink = if darkest.is_empty() {
        [0.0; 3]
    } else {
        let sum = darkest.iter().fold([0.0; 3], |s, c| [s[0] + c[0], s[1] + c[1], s[2] + c[2]]);
        sum.map(|v| v / darkest.len() as f64)
    };
    let contrast = luma(&paper) - luma(&ink);
    let ink = if contrast < 0.25 { [0.0; 3] } else { ink };
    let bold = contrast >= 0.25
        && stem_width(&word_rows, (luma(&paper) + luma(&ink)) / 2.0).is_some_and(|px| {
            let points = px / f64::from(scale);
            size > 0.0 && points / size > BOLD_STEM && points / size < SOLID_STEM
        });
    let fill = (contrast >= 0.25).then(|| ink_fill(&word_rows, (luma(&paper) + luma(&ink)) / 2.0)).flatten();
    Some(ScanLook { paper, ink, bold, fill })
}

/// The share of `rows` from the first with ink to the last (a row counts when at least 2 % of its
/// pixels, and at least one, are darker than `threshold`), or `None` when no row has ink.
fn ink_fill(rows: &[Vec<f64>], threshold: f64) -> Option<f64> {
    let inked = |row: &Vec<f64>| {
        let dark = row.iter().filter(|l| **l < threshold).count();
        dark >= 1 && dark * 50 >= row.len()
    };
    let first = rows.iter().position(inked)?;
    let last = rows.iter().rposition(inked)?;
    Some((last + 1 - first) as f64 / rows.len() as f64)
}

/// The typical width, in pixels, of a word's strokes: the median length of the runs of dark
/// pixels across its rows (most cross a letter's upright stems), or `None` with too few runs.
fn stem_width(rows: &[Vec<f64>], threshold: f64) -> Option<f64> {
    let mut runs: Vec<usize> = Vec::new();
    for row in rows {
        let mut run = 0usize;
        for &l in row.iter().chain(std::iter::once(&f64::INFINITY)) {
            if l < threshold {
                run += 1;
            } else if run > 0 {
                runs.push(run);
                run = 0;
            }
        }
    }
    if runs.len() < MIN_RUNS {
        return None;
    }
    runs.sort_unstable();
    runs.get(runs.len() / 2).map(|r| *r as f64)
}

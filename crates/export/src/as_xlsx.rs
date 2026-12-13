//! PDF layout ▸ Excel workbook (.xlsx): a row per line of text and a column wherever the
//! document's lines leave the same gap, so a table's columns stay columns however its cells are
//! aligned (numbers set flush right, say). Text that reads as a number becomes one and keeps how
//! it was shown (thousands, two decimals, a percent, euros); text that could be read two ways
//! (`1,250` with no document language) stays text.

use std::collections::HashMap;

use craft_xlsx::{
    Cell, CellRef, CellValue, Column, Document, MAX_ROWS, Row, SheetEntry, SheetKind, SheetPart, StringItem, Styles, Visibility, Workbook, Worksheet,
};

use super::layout::Page;

/// Cell formats: indexes into the `cellXfs` of [`STYLES`].
const PLAIN: u32 = 0;
const BOLD: u32 = 1;
const PERCENT: u32 = 2;
const DECIMALS: u32 = 3;
const THOUSANDS: u32 = 4;
const EUROS: u32 = 5;

/// The styles part: Calibri 11 regular and bold, and the number formats above (built-in 10
/// `0.00%`, 4 `#,##0.00`, 3 `#,##0`, and a custom euro amount).
const STYLES: &str = r##"<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main"><numFmts count="1"><numFmt numFmtId="164" formatCode="#,##0.00\ &quot;€&quot;"/></numFmts><fonts count="2"><font><sz val="11"/><name val="Calibri"/></font><font><b/><sz val="11"/><name val="Calibri"/></font></fonts><fills count="2"><fill><patternFill patternType="none"/></fill><fill><patternFill patternType="gray125"/></fill></fills><borders count="1"><border><left/><right/><top/><bottom/><diagonal/></border></borders><cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs><cellXfs count="6"><xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/><xf numFmtId="0" fontId="1" fillId="0" borderId="0" xfId="0" applyFont="1"/><xf numFmtId="10" fontId="0" fillId="0" borderId="0" xfId="0" applyNumberFormat="1"/><xf numFmtId="4" fontId="0" fillId="0" borderId="0" xfId="0" applyNumberFormat="1"/><xf numFmtId="3" fontId="0" fillId="0" borderId="0" xfId="0" applyNumberFormat="1"/><xf numFmtId="164" fontId="0" fillId="0" borderId="0" xfId="0" applyNumberFormat="1"/></cellXfs><cellStyles count="1"><cellStyle name="Normal" xfId="0" builtinId="0"/></cellStyles></styleSheet>"##;

/// Widest column written, in characters.
const MAX_WIDTH: usize = 60;
/// Narrowest column written, in characters.
const MIN_WIDTH: usize = 8;
/// Digits a number may have and still be stored exactly (an `f64` holds 15 significant digits).
const MAX_DIGITS: usize = 15;

/// What a comma between digits means.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Comma {
    /// `12,5`: languages that write a decimal comma.
    Decimal,
    /// `1,250`: English and the languages that group digits with a comma.
    Thousands,
    /// No document language: a comma followed by exactly three digits is not read.
    Unknown,
}

fn comma_rule(language: Option<&str>) -> Comma {
    let Some(lang) = language.map(|l| l.trim().to_ascii_lowercase()).filter(|l| !l.is_empty()) else { return Comma::Unknown };
    let primary = lang.split(['-', '_']).next().unwrap_or_default();
    if ["en", "ja", "zh", "ko", "he", "th", "hi", "ms", "tl", "sw"].contains(&primary) { Comma::Thousands } else { Comma::Decimal }
}

/// A cell's content and format.
#[derive(Clone, Debug, PartialEq)]
enum Value {
    /// Text, and whether it is bold.
    Text(String, bool),
    /// A number and its format.
    Number(f64, u32),
}

/// `text` as a number and the format that shows it as written, or `None` when it is not one (or
/// could be read two ways, or would lose digits). A leading zero keeps codes and phone numbers
/// as text.
fn number(text: &str, comma: Comma) -> Option<(f64, u32)> {
    let mut t: String = text.trim().chars().map(|c| if matches!(c, '\u{a0}' | '\u{202f}' | '\u{2009}') { ' ' } else { c }).collect();
    if t.is_empty() || t.chars().count() > 30 {
        return None;
    }
    let mut style = None;
    let mut percent = false;
    if let Some(s) = t.strip_suffix('%') {
        t = s.trim_end().to_string();
        style = Some(PERCENT);
        percent = true;
    } else if let Some(s) = t.strip_suffix('€').or_else(|| t.strip_prefix('€')) {
        t = s.trim().to_string();
        style = Some(EUROS);
    }
    let (negative, body) = match t.strip_prefix('-').or_else(|| t.strip_prefix('\u{2212}')) {
        Some(rest) => (true, rest.trim_start()),
        None => (false, t.as_str()),
    };
    let digit_at_ends = body.starts_with(|c: char| c.is_ascii_digit()) && body.ends_with(|c: char| c.is_ascii_digit());
    if !digit_at_ends || !body.chars().all(|c| c.is_ascii_digit() || matches!(c, ' ' | ',' | '.')) {
        return None;
    }
    if body.len() > 1 && body.starts_with('0') && body.as_bytes().get(1).is_some_and(u8::is_ascii_digit) {
        return None;
    }
    let seps: Vec<(usize, char)> = body.char_indices().filter(|(_, c)| !c.is_ascii_digit()).collect();
    // The decimal separator, if any, and the separator grouping thousands, if any.
    let (decimal, grouping) = match seps.last() {
        None => (None, None),
        Some(&(at, last)) => {
            let kinds = |c: char| seps.iter().filter(|(_, s)| *s == c).count();
            let after = body.len() - at - 1;
            if last == ' ' || kinds(last) > 1 {
                (None, Some(last))
            } else if seps.len() > 1 {
                // `1 234,50`, `1,234.50`, `1.234,50`: the last separator differs from the others.
                (Some(at), Some(seps[0].1))
            } else if after != 3 {
                (Some(at), None)
            } else {
                // `1,250` or `1.250`: decided by the document's language, or not read.
                match (last, comma) {
                    (',', Comma::Decimal) | ('.', Comma::Thousands) => (Some(at), None),
                    (',', Comma::Thousands) | ('.', Comma::Decimal) => (None, Some(last)),
                    _ => return None,
                }
            }
        }
    };
    let int = &body[..decimal.unwrap_or(body.len())];
    if let Some(g) = grouping {
        let mut groups = int.split(g);
        let first_ok = groups.next().is_some_and(|f| (1..=3).contains(&f.len()) && f.bytes().all(|b| b.is_ascii_digit()));
        if !first_ok || !groups.all(|grp| grp.len() == 3 && grp.bytes().all(|b| b.is_ascii_digit())) {
            return None;
        }
    } else if !int.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let int_digits: String = int.chars().filter(char::is_ascii_digit).collect();
    let frac = decimal.map(|at| &body[at + 1..]).unwrap_or_default();
    if int_digits.len() + frac.len() > MAX_DIGITS {
        return None;
    }
    let mut value: f64 = if frac.is_empty() { int_digits.parse().ok()? } else { format!("{int_digits}.{frac}").parse().ok()? };
    if negative {
        value = -value;
    }
    if percent {
        // 41,2 % is 0.412, not 0.41200000000000003.
        value = format!("{:.*}", frac.len() + 2, value / 100.0).parse().ok()?;
    }
    let style = style.unwrap_or(if frac.len() == 2 {
        DECIMALS
    } else if grouping.is_some() && frac.is_empty() {
        THOUSANDS
    } else {
        PLAIN
    });
    Some((value, style))
}

fn value(text: String, comma: Comma, bold: bool) -> Value {
    match number(&text, comma) {
        Some((n, style)) => Value::Number(n, style),
        None => Value::Text(text, bold),
    }
}

/// One cell to write: its column and value.
struct Out {
    col: usize,
    value: Value,
}

/// Whitespace runs as single spaces, trimmed.
fn collapse(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The sheet's name: the document's title without the characters a sheet name can't hold, at
/// most 31 characters.
fn sheet_name(title: &str) -> String {
    let clean: String = title.chars().filter(|c| !matches!(c, '[' | ']' | ':' | '*' | '?' | '/' | '\\') && !c.is_control()).collect();
    let name: String = clean.trim().trim_matches('\'').chars().take(31).collect();
    let name = name.trim().to_string();
    if name.is_empty() { "Sheet1".to_string() } else { name }
}

/// A piece of text on a line and where it starts and ends (points, x to the right).
#[derive(Clone, Debug)]
struct Part {
    text: String,
    x0: f64,
    x1: f64,
}

/// Text that stands together on a line: blocks closer than a column gap.
#[derive(Clone, Debug)]
struct Run {
    parts: Vec<Part>,
    x0: f64,
    x1: f64,
    /// Font size, for the gaps that count as a column break.
    size: f64,
    bold: bool,
}

/// One line of a page, top to bottom.
#[derive(Clone, Debug)]
struct Line {
    page: usize,
    runs: Vec<Run>,
}

/// Lines a page set: the blocks whose first lines share a height, left to right, each split into
/// runs where the gap between two blocks is wider than a word space. Rotated text is left out.
fn page_lines(page_index: usize, page: &Page) -> Vec<Line> {
    struct B<'a> {
        text: &'a str,
        x0: f64,
        x1: f64,
        y: f64,
        size: f64,
        bold: bool,
    }
    let mut blocks: Vec<B> = page
        .blocks
        .iter()
        .filter(|b| b.rotation.abs() < 1.0 && !b.text.trim().is_empty())
        .map(|b| {
            let size = if b.size > 0.0 { b.size } else { (b.rect[3] - b.rect[1]).abs().max(1.0) };
            // The middle of the block's first line: a paragraph's later lines don't move it.
            B {
                text: &b.text,
                x0: b.rect[0].min(b.rect[2]),
                x1: b.rect[0].max(b.rect[2]),
                y: b.rect[1].max(b.rect[3]) - size / 2.0,
                size,
                bold: b.bold,
            }
        })
        .collect();
    blocks.sort_by(|a, b| b.y.total_cmp(&a.y).then(a.x0.total_cmp(&b.x0)));
    // (middle height, size, blocks) per line.
    let mut rows: Vec<(f64, f64, Vec<B>)> = Vec::new();
    for b in blocks {
        let at = rows.iter().rev().take(3).position(|(y, size, _)| (y - b.y).abs() <= size.min(b.size) * 0.5);
        match at {
            Some(i) => {
                let n = rows.len() - 1 - i;
                rows[n].2.push(b);
            }
            None => rows.push((b.y, b.size, vec![b])),
        }
    }
    rows.into_iter()
        .map(|(_, _, mut bs)| {
            bs.sort_by(|a, b| a.x0.total_cmp(&b.x0));
            let mut runs: Vec<Run> = Vec::new();
            for b in bs {
                let part = Part { text: collapse(b.text), x0: b.x0, x1: b.x1 };
                let char_w = |p: &Part| (p.x1 - p.x0) / p.text.chars().count().max(1) as f64;
                if let Some(run) = runs.last_mut() {
                    let gap = b.x0 - run.x1;
                    let last_w = run.parts.last().map(char_w).unwrap_or(0.0);
                    if gap <= (last_w.max(char_w(&part)) * 1.8).max(b.size.min(run.size) * 0.9) {
                        run.x1 = run.x1.max(b.x1);
                        run.bold &= b.bold;
                        run.parts.push(part);
                        continue;
                    }
                }
                runs.push(Run { x0: b.x0, x1: b.x1, size: b.size, bold: b.bold, parts: vec![part] });
            }
            Line { page: page_index, runs }
        })
        .filter(|l| !l.runs.is_empty())
        .collect()
}

/// Where the columns divide: the gaps that the lines of two or more runs leave free of text at
/// the same place, give or take a few lines that cross them (a wide title cell, say).
fn column_bounds(lines: &[Line]) -> Vec<f64> {
    let multi: Vec<&Line> = lines.iter().filter(|l| l.runs.len() >= 2).collect();
    if multi.is_empty() {
        return Vec::new();
    }
    let (mut min_x, mut max_x) = (f64::INFINITY, f64::NEG_INFINITY);
    for r in multi.iter().flat_map(|l| &l.runs) {
        min_x = min_x.min(r.x0);
        max_x = max_x.max(r.x1);
    }
    // A point per bucket, capped so a hostile page width can't make the scan large.
    let width = ((max_x - min_x).ceil() as usize).saturating_add(2).min(20_000);
    let mut cover = vec![0usize; width];
    let mut mark = |a: f64, b: f64| {
        let from = ((a - min_x).floor().max(0.0) as usize).min(width);
        let to = ((b - min_x).ceil().max(0.0) as usize).min(width);
        for c in &mut cover[from..to.max(from)] {
            *c += 1;
        }
    };
    for r in multi.iter().flat_map(|l| &l.runs) {
        // A run covers its parts and the word spaces between them; a wide gap inside it (two
        // header words close together) stays free.
        let mut end = f64::NEG_INFINITY;
        for p in &r.parts {
            let from = if p.x0 - end < r.size * 0.6 { end } else { p.x0 };
            mark(from, p.x1);
            end = end.max(p.x1);
        }
    }
    let n = multi.len();
    let allowed = if n >= 8 {
        n * 8 / 100
    } else if n >= 4 {
        1
    } else {
        0
    };
    let mut bounds = Vec::new();
    let mut i = 0;
    while i < width {
        if cover[i] <= allowed {
            let mut j = i;
            while j < width && cover[j] <= allowed {
                j += 1;
            }
            if i > 0 && j < width && j - i >= 2 {
                bounds.push(min_x + (i + j) as f64 / 2.0);
            }
            i = j;
        } else {
            i += 1;
        }
    }
    bounds
}

/// `part` cut at the word spaces nearest the column bounds that fall inside it, estimating each
/// character's place from the part's width.
fn cut_at_bounds(part: &Part, bounds: &[f64]) -> Vec<Part> {
    let chars: Vec<char> = part.text.chars().collect();
    let n = chars.len();
    let inside: Vec<f64> = bounds.iter().copied().filter(|b| *b > part.x0 + 0.5 && *b < part.x1 - 0.5).collect();
    if inside.is_empty() || n < 3 {
        return vec![part.clone()];
    }
    let w = (part.x1 - part.x0) / n as f64;
    let mut cuts: Vec<usize> = inside
        .iter()
        .filter_map(|b| {
            let at = (b - part.x0) / w;
            chars
                .iter()
                .enumerate()
                .filter(|(_, c)| **c == ' ')
                .map(|(i, _)| i)
                .min_by(|x, y| (*x as f64 - at).abs().total_cmp(&(*y as f64 - at).abs()))
        })
        .collect();
    cuts.sort_unstable();
    cuts.dedup();
    let mut out = Vec::new();
    let mut from = 0usize;
    for cut in cuts.into_iter().chain(std::iter::once(n)) {
        let text: String = chars[from..cut].iter().collect::<String>().trim().to_string();
        if !text.is_empty() {
            out.push(Part { text, x0: part.x0 + from as f64 * w, x1: part.x0 + cut as f64 * w });
        }
        from = (cut + 1).min(n);
    }
    out
}

/// The cells of `line` in the columns `bounds` divide: a run that crosses a bound is cut at its
/// parts, and a part that crosses one at the word space nearest it. Outside a table (`whole`: a
/// title above it, a note below it) a line of one run stays in one cell.
fn line_cells(line: &Line, bounds: &[f64], whole: bool) -> Vec<(usize, String, bool)> {
    let mut cells: Vec<(usize, String, bool)> = Vec::new();
    let whole = whole && line.runs.len() == 1;
    for run in &line.runs {
        let crosses = !whole && bounds.iter().any(|b| *b > run.x0 + 0.5 && *b < run.x1 - 0.5);
        let pieces: Vec<Part> = if crosses {
            run.parts.iter().flat_map(|p| cut_at_bounds(p, bounds)).collect()
        } else {
            vec![Part { text: run.parts.iter().map(|p| p.text.as_str()).collect::<Vec<_>>().join(" "), x0: run.x0, x1: run.x1 }]
        };
        for p in pieces {
            let col = bounds.iter().filter(|b| p.x0 + 0.5 > **b).count();
            match cells.iter_mut().find(|(c, _, _)| *c == col) {
                Some((_, text, bold)) => {
                    text.push(' ');
                    text.push_str(&p.text);
                    *bold &= run.bold;
                }
                None => cells.push((col, p.text, run.bold)),
            }
        }
    }
    cells.sort_by_key(|(c, _, _)| *c);
    cells
}

/// A page number line: `3`, `Page 3`, `3/5`, `Page 3 / 5`, `3 sur 5`, `3 of 5`.
fn is_page_number(text: &str) -> bool {
    let lower = text.trim().to_lowercase();
    let (labelled, rest) = match lower.strip_prefix("page") {
        Some(r) => (true, r.trim()),
        None => (false, lower.as_str()),
    };
    let words: Vec<&str> = rest.split(|c: char| c.is_whitespace() || c == '/').filter(|w| !w.is_empty()).collect();
    let number = |w: &str| !w.is_empty() && w.len() <= 4 && w.bytes().all(|b| b.is_ascii_digit());
    match words.as_slice() {
        [n] => labelled && number(n),
        [a, b] => number(a) && number(b) && rest.contains('/'),
        [a, sep, b] => number(a) && number(b) && matches!(*sep, "sur" | "of" | "de" | "von"),
        _ => false,
    }
}

/// Excel workbook of `pages` ([`xlsx_with_language`] with no document language).
pub fn xlsx(pages: &[Page], title: &str) -> Vec<u8> {
    xlsx_with_language(pages, title, None)
}

/// Excel workbook of `pages`: one worksheet named after `title`, a row per line of text, the
/// columns where the document's lines leave the same gaps (a table's columns). `language` (the
/// document's `/Lang`) says whether a comma between digits is a decimal point. Images are left
/// out, and so are page number lines and a table header repeated at the top of later pages.
pub fn xlsx_with_language(pages: &[Page], title: &str, language: Option<&str>) -> Vec<u8> {
    let comma = comma_rule(language);
    let lines: Vec<Line> = pages.iter().enumerate().flat_map(|(i, p)| page_lines(i, p)).collect();
    let bounds = column_bounds(&lines);
    let key = |cells: &[(usize, String, bool)]| cells.iter().map(|(_, t, _)| t.as_str()).collect::<Vec<_>>().join("\u{1}");
    let mut header: Option<String> = None;
    let mut rows: Vec<Vec<Out>> = Vec::new();
    // Per page: whether its repeated header was already left out, and whether a heading (bold
    // text) came first, which makes the next table a list of its own.
    let (mut page, mut header_done, mut heading) = (usize::MAX, false, false);
    // Per page, the first and last line of several runs: the table's extent.
    let table = |page: usize| {
        let rows = || lines.iter().enumerate().filter(move |(_, l)| l.page == page && l.runs.len() > 1).map(|(i, _)| i);
        (rows().min(), rows().max())
    };
    let mut extent = (None, None);
    for (i, line) in lines.iter().enumerate() {
        if line.page != page {
            (page, header_done, heading) = (line.page, false, false);
            extent = table(page);
        }
        let outside = match extent {
            (Some(first), Some(last)) => i < first || i > last,
            _ => true,
        };
        let cells = line_cells(line, &bounds, outside);
        if cells.len() == 1 && is_page_number(&cells[0].1) {
            continue;
        }
        if cells.len() >= 2 {
            let k = key(&cells);
            match &header {
                None => header = Some(k),
                Some(h) if line.page > 0 && !header_done && !heading && *h == k => {
                    header_done = true;
                    continue;
                }
                Some(_) => {}
            }
            header_done = true;
        } else if cells.iter().all(|(_, _, bold)| *bold) {
            heading = true;
        }
        rows.push(cells.into_iter().map(|(col, text, bold)| Out { col, value: value(text, comma, bold) }).collect());
    }
    // Columns no line uses (the left margin of a page whose text is indented) are dropped.
    let mut used: Vec<usize> = rows.iter().flatten().map(|o| o.col).collect();
    used.sort_unstable();
    used.dedup();
    for o in rows.iter_mut().flatten() {
        o.col = used.binary_search(&o.col).unwrap_or(o.col);
    }
    workbook(rows, title)
}

fn workbook(rows: Vec<Vec<Out>>, title: &str) -> Vec<u8> {
    let mut strings: Vec<StringItem> = Vec::new();
    let mut index: HashMap<String, u32> = HashMap::new();
    let mut shared = |s: &str| -> u32 {
        if let Some(i) = index.get(s) {
            return *i;
        }
        let i = u32::try_from(strings.len()).unwrap_or(u32::MAX);
        strings.push(StringItem::plain(s));
        index.insert(s.to_string(), i);
        i
    };
    let mut widths: Vec<usize> = Vec::new();
    let mut sheet_rows = Vec::new();
    for (r, cells) in rows.into_iter().enumerate().take(MAX_ROWS as usize) {
        if cells.is_empty() {
            continue;
        }
        let r = u32::try_from(r).unwrap_or(u32::MAX);
        let mut out = Vec::with_capacity(cells.len());
        for Out { col, value } in cells {
            let c = u32::try_from(col).unwrap_or(u32::MAX);
            let (value, style, shown) = match value {
                Value::Number(n, style) => (CellValue::Number(n), style, craft_xlsx::num(n).len()),
                Value::Text(t, bold) => (CellValue::Shared(shared(&t)), if bold { BOLD } else { PLAIN }, t.chars().count()),
            };
            if widths.len() <= col {
                widths.resize(col + 1, MIN_WIDTH);
            }
            widths[col] = widths[col].max((shown + 2).min(MAX_WIDTH));
            out.push(Cell { at: CellRef::new(r, c), style, value, ..Cell::default() });
        }
        sheet_rows.push(Row { index: r, cells: out, ..Row::default() });
    }
    let columns = widths
        .iter()
        .enumerate()
        .map(|(i, w)| {
            let i = u32::try_from(i).unwrap_or(u32::MAX);
            Column { first: i, last: i, width: Some(*w as f64), custom_width: true, ..Column::default() }
        })
        .collect();
    let doc = Document {
        workbook: Workbook {
            sheets: vec![SheetEntry {
                name: sheet_name(title),
                sheet_id: 1,
                visibility: Visibility::Visible,
                rel_id: String::new(),
                kind: SheetKind::Worksheet,
                part: None,
            }],
            ..Workbook::default()
        },
        shared_strings: strings,
        styles: craft_xml::Options::local().parse(STYLES.as_bytes()).ok().map(Styles::read),
        worksheets: vec![Some(Worksheet { rows: sheet_rows, part: SheetPart { columns, ..SheetPart::default() }, ..Worksheet::default() })],
        ..Document::default()
    };
    doc.write().unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_keep_how_they_were_written() {
        let fr = Comma::Decimal;
        assert_eq!(number("12,5", fr), Some((12.5, PLAIN)));
        assert_eq!(number("1 234,50", fr), Some((1234.5, DECIMALS)));
        assert_eq!(number("12\u{a0}450", fr), Some((12450.0, THOUSANDS)));
        assert_eq!(number("41,2 %", fr).map(|(v, s)| ((v * 1000.0).round(), s)), Some((412.0, PERCENT)));
        assert_eq!(number("30,00 €", fr), Some((30.0, EUROS)));
        assert_eq!(number("-3", fr), Some((-3.0, PLAIN)));
        assert_eq!(number("1,234.50", Comma::Unknown), Some((1234.5, DECIMALS)));
        assert_eq!(number("1.234,50", Comma::Unknown), Some((1234.5, DECIMALS)));
    }

    #[test]
    fn ambiguous_or_coded_text_stays_text() {
        // A comma before exactly three digits needs the document's language.
        assert_eq!(number("1,250", Comma::Unknown), None);
        assert_eq!(number("1,250", Comma::Decimal), Some((1.25, PLAIN)));
        assert_eq!(number("1,250", Comma::Thousands), Some((1250.0, THOUSANDS)));
        // Codes, phone numbers, times and dates are not numbers to add up.
        for t in ["045", "06 12 34 56 78", "0450012A", "14'53\"95", "09/12/2026", "12:30", "1 23", "12,", "1234567890123456"] {
            assert_eq!(number(t, Comma::Decimal), None, "{t}");
        }
    }

    #[test]
    fn language_decides_the_comma() {
        assert_eq!(comma_rule(Some("fr-FR")), Comma::Decimal);
        assert_eq!(comma_rule(Some("en-GB")), Comma::Thousands);
        assert_eq!(comma_rule(None), Comma::Unknown);
    }
}

//! The interactive Sword: processes on the left, the output of the last
//! command on the right, a command line at the bottom.  The commands are
//! the same as on the command line (`help`).
//!
//! Keys: type a command and Enter; with an empty command line, Up/Down
//! pick a process and Enter shows its stack with variables; PgUp/PgDn
//! (or Shift+Up/Down) scroll the output; F5 refreshes; Esc clears the
//! line; Ctrl+C or `exit` quits.

use super::cmds::Session;
use super::world::oct;
use anyhow::Result;
use ratatui::crossterm::event::{self, Event, KeyCode, KeyEventKind, KeyModifiers};
use ratatui::prelude::*;
use ratatui::widgets::{Block, Borders, List, ListItem, ListState, Paragraph, Wrap};
use std::time::Duration;

struct App {
    input: String,
    output: String,
    scroll: u16,
    procs: Vec<(u16, String)>,
    sel: ListState,
    status: String,
    history: Vec<String>,
    hpos: usize,
}

fn refresh(s: &mut Session, app: &mut App) {
    app.status = match s.exec_line("status") {
        Ok(r) => r.text.lines().take(3).collect::<Vec<_>>().join("  |  "),
        Err(e) => format!("{e:#}"),
    };
    app.procs = if s.resumed { vec![] } else { match s.w.processes(false) {
        Ok(ps) => ps.iter().map(|p| (p.psb, format!("{:>5} {} {:<10} {}", oct(p.psb as u32), p.priority, p.status, oct(p.frame as u32)))).collect(),
        Err(_) => vec![],
    } };
    if app.sel.selected().is_none_or(|i| i >= app.procs.len()) { app.sel.select(if app.procs.is_empty() { None } else { Some(0) }); }
}

fn run_cmd(s: &mut Session, app: &mut App, line: &str) {
    app.output = match s.exec_line(line) {
        Ok(r) => format!("> {line}\n{}", r.text),
        Err(e) => format!("> {line}\nerror: {e:#}"),
    };
    app.scroll = 0;
    let first = line.split_whitespace().next().unwrap_or("");
    if matches!(first, "proceed" | "go" | "kill" | "quit" | "boot" | "wait" | "interrupt" | "write" | "break" | "clear") { refresh(s, app); }
}

pub fn run(s: &mut Session) -> Result<()> {
    let mut app = App { input: String::new(), output: String::new(), scroll: 0, procs: vec![], sel: ListState::default(), status: String::new(), history: vec![], hpos: 0 };
    refresh(s, &mut app);
    run_cmd(s, &mut app, "status");
    let mut term = ratatui::init();
    let r = (|| -> Result<()> {
        loop {
            term.draw(|f| draw(f, &mut app))?;
            if !event::poll(Duration::from_millis(250))? { continue; }
            let Event::Key(k) = event::read()? else { continue };
            if k.kind != KeyEventKind::Press { continue; }
            let shift = k.modifiers.contains(KeyModifiers::SHIFT);
            match k.code {
                KeyCode::Char('c') if k.modifiers.contains(KeyModifiers::CONTROL) => return Ok(()),
                KeyCode::Char(c) => app.input.push(c),
                KeyCode::Backspace => { app.input.pop(); }
                KeyCode::Esc => app.input.clear(),
                KeyCode::F(5) => refresh(s, &mut app),
                KeyCode::PageUp => app.scroll = app.scroll.saturating_sub(10),
                KeyCode::PageDown => app.scroll = app.scroll.saturating_add(10),
                KeyCode::Up if shift => app.scroll = app.scroll.saturating_sub(1),
                KeyCode::Down if shift => app.scroll = app.scroll.saturating_add(1),
                KeyCode::Up => app.sel.select(Some(app.sel.selected().unwrap_or(0).saturating_sub(1))),
                KeyCode::Down => {
                    let i = app.sel.selected().map_or(0, |i| (i + 1).min(app.procs.len().saturating_sub(1)));
                    if !app.procs.is_empty() { app.sel.select(Some(i)); }
                }
                KeyCode::Tab => {
                    // recall the previous command
                    if !app.history.is_empty() {
                        app.hpos = if app.hpos == 0 { app.history.len() - 1 } else { app.hpos - 1 };
                        app.input = app.history[app.hpos].clone();
                    }
                }
                KeyCode::Enter => {
                    let line = std::mem::take(&mut app.input);
                    let line = line.trim().to_string();
                    if line.is_empty() {
                        if let Some(&(psb, _)) = app.sel.selected().and_then(|i| app.procs.get(i)) {
                            run_cmd(s, &mut app, &format!("stack {} vars", oct(psb as u32)));
                        }
                        continue;
                    }
                    if line == "exit" || line == "q" { return Ok(()); }
                    app.history.push(line.clone());
                    app.hpos = app.history.len();
                    run_cmd(s, &mut app, &line);
                }
                _ => {}
            }
        }
    })();
    ratatui::restore();
    r
}

fn draw(f: &mut Frame, app: &mut App) {
    let rows = Layout::vertical([Constraint::Length(3), Constraint::Min(5), Constraint::Length(3)]).split(f.area());
    f.render_widget(Paragraph::new(app.status.clone()).wrap(Wrap { trim: true }).block(Block::default().borders(Borders::ALL).title(" Sword ")), rows[0]);
    let cols = Layout::horizontal([Constraint::Length(38), Constraint::Min(20)]).split(rows[1]);
    let items: Vec<ListItem> = app.procs.iter().map(|(_, s)| ListItem::new(s.clone())).collect();
    let list = List::new(items)
        .block(Block::default().borders(Borders::ALL).title(" Processes (Enter: stack) "))
        .highlight_style(Style::default().add_modifier(Modifier::REVERSED));
    f.render_stateful_widget(list, cols[0], &mut app.sel);
    f.render_widget(Paragraph::new(app.output.clone()).scroll((app.scroll, 0)).block(Block::default().borders(Borders::ALL).title(" Output (PgUp/PgDn) ")), cols[1]);
    f.render_widget(Paragraph::new(format!("> {}", app.input)).block(Block::default().borders(Borders::ALL).title(" Command (help, Tab: history, F5: refresh, Ctrl+C: quit) ")), rows[2]);
    f.set_cursor_position((rows[2].x + 3 + app.input.len() as u16, rows[2].y + 1));
}

//! Modules compiled, decompiled, and compiled again.

use super::{check::source_bytes, emit, input, like};
use crate::bcd::Bcd;
use crate::mesac;
use crate::words::to_words;

const SOURCE: &str = "Test: PROGRAM = BEGIN
  Color: TYPE = {red, green, blue};
  Node: TYPE = RECORD [next: LONG POINTER TO Node, color: Color, count: CARDINAL];
  Bad: SIGNAL [why: CARDINAL] = CODE;
  Failed: ERROR = CODE;
  total: CARDINAL ← 0;
  weights: ARRAY [0..5) OF CARDINAL = [3, 1, 4, 1, 5];
  first: LONG POINTER TO Node ← NIL;

  Sum: PROCEDURE [n: CARDINAL] RETURNS [s: CARDINAL ← 0] = {
    FOR i: CARDINAL IN [0..n) DO
      IF i = 7 THEN LOOP;
      s ← s + i;
      ENDLOOP;
    };

  Find: PROCEDURE [color: Color] RETURNS [LONG POINTER TO Node] = {
    FOR p: LONG POINTER TO Node ← first, p.next UNTIL p = NIL DO
      IF p.color = color THEN RETURN[p];
      ENDLOOP;
    RETURN[NIL];
    };

  Weigh: PROCEDURE [i: CARDINAL, color: Color] RETURNS [CARDINAL] = {
    SELECT color FROM
      red => RETURN[weights[i]];
      green => total ← total + 1;
      ENDCASE => IF i > 3 THEN SIGNAL Bad[i] ELSE ERROR Failed;
    RETURN[total];
    };

  Length: PROCEDURE [s: LONG STRING] RETURNS [n: CARDINAL] = {
    n ← s.length;
    WHILE n > 0 AND s[n - 1] = '  DO n ← n - 1; ENDLOOP;
    };

  Try: PROCEDURE = {
    total ← Weigh[4, blue ! Bad => IF why = 4 THEN RESUME ELSE CONTINUE; Failed => GO TO no];
    total ← total + Length[\"four  \"L];
    EXITS no => total ← 0;
    };

  Try[];
  END.
";

/// The object file and the log.
fn compile(text: &str) -> Vec<u8> {
    let opts = mesac::Options { source_name: "Test.mesa".into(), object_name: "Test.bcd".into(), ..Default::default() };
    let o = mesac::compile(&source_bytes(text), &opts).unwrap();
    o.object.unwrap_or_else(|| panic!("{}\n{text}", o.log))
}
fn decompile(bcd: &[u8]) -> emit::Output {
    let b = Bcd::parse(&to_words(bcd)).unwrap();
    let (_, u) = input::from_bcd(&b, "Test.bcd", &[], None).remove(0);
    emit::module(&u.unwrap())
}

#[test]
fn decompiled_module_compiles_to_the_same_statements() {
    let first = compile(SOURCE);
    let o = decompile(&first);
    assert!(o.failed.is_empty(), "{}", o.text);
    for t in ["FOR i: CARDINAL IN [0..n) DO", "RETURN[weights[i]]", "SIGNAL Bad[i]", "RESUME", "\"four  \"L"] {
        assert!(o.text.contains(t), "no {t}:\n{}", o.text);
    }
    // the code may order things its own way, but means the same statements
    let again = decompile(&compile(&o.text));
    assert_eq!(o.texts, again.texts, "{}", o.text);
}

#[test]
fn listings_decompile_with_and_without_symbols() {
    let b = Bcd::parse(&to_words(&compile(SOURCE))).unwrap();
    let listing = crate::disasm::disassemble(&b, &[], &crate::disasm::Options { octal: false, module: None }).unwrap();
    let (_, u) = input::from_listing(&listing, "Test.dis", &[], None, false).unwrap().remove(0);
    let o = emit::module(&u.unwrap());
    assert!(o.failed.is_empty(), "{}", o.text);
    assert!(o.text.contains("Sum: PROCEDURE [arg0: UNSPECIFIED] RETURNS [UNSPECIFIED]"), "{}", o.text);
    assert!(o.text.contains("Weigh[4, 2 !"), "{}", o.text);
}

#[test]
fn likeness_ignores_spelling_and_comments() {
    let t = |s: &str| like::tokens(s);
    let (a, b) = (t("P: PROC = BEGIN -- a comment\n x ← 10B; END;"), t("P: PROCEDURE = { x ← 8; };"));
    assert_eq!(a, b);
    assert_eq!(like::alike(&a, &b), 1000);
    assert!(like::alike(&a, &t("Q: TYPE = {red}")) < 800);
}

#[test]
fn long_jump_tables() {
    // arms far enough apart for some bytes of the table to be over 127
    let arms: String = (0..8).map(|i| format!("      {i} => {{{}}};\n", (0..3).map(|k| format!("total ← total * {} + n", 1000 + i * 10 + k)).collect::<Vec<_>>().join("; "))).collect();
    let text = format!("Test: PROGRAM = BEGIN\n  total: CARDINAL ← 0;\n  Pick: PROCEDURE [n: CARDINAL] = {{\n    SELECT n FROM\n{arms}      ENDCASE => total ← 1;\n    }};\n  Pick[3];\n  END.\n");
    let o = decompile(&compile(&text));
    assert!(o.failed.is_empty(), "{}", o.text);
    for i in 0..8 { assert!(o.text.contains(&format!(" {i} => {{")), "no arm {i}:\n{}", o.text); }
    assert_eq!(o.text.matches("total ← total * ").count(), 24, "{}", o.text);
    assert_eq!(o.texts, decompile(&compile(&o.text)).texts, "{}", o.text);
}

#[test]
fn calls_of_inline_procedures() {
    const PAGES: &str = "Pages: DEFINITIONS = BEGIN
  Page: TYPE = LONG CARDINAL;
  FromPointer: PROCEDURE [p: LONG POINTER] RETURNS [Page] = INLINE {RETURN[LOOPHOLE[p, LONG CARDINAL] / 256]};
  Empty: PROCEDURE [s: LONG STRING] RETURNS [BOOLEAN] = INLINE {RETURN[s = NIL OR s.length = 0]};
  END.
";
    const USER: &str = "DIRECTORY
  Pages USING [Empty, FromPointer, Page];
Test: PROGRAM IMPORTS Pages = BEGIN
  last: Pages.Page;
  Note: PROCEDURE [p: LONG POINTER, s: LONG STRING] = {
    IF Pages.Empty[s] THEN last ← Pages.FromPointer[p];
    };
  Note[NIL, NIL];
  END.
";
    let dir = std::env::temp_dir().join(format!("mesatools-inlines-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let build = |text: &str, name: &str| {
        let opts = mesac::Options { source_name: format!("{name}.mesa"), object_name: format!("{name}.bcd"), search: vec![dir.clone()], ..Default::default() };
        let o = mesac::compile(&source_bytes(text), &opts).unwrap();
        o.object.unwrap_or_else(|| panic!("{}\n{text}", o.log))
    };
    std::fs::write(dir.join("Pages.bcd"), build(PAGES, "Pages")).unwrap();
    let first = build(USER, "Test");
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let o = emit::module(&input::Unit { search: vec![dir.clone()], ..u });
    let again = std::panic::catch_unwind(|| build(&o.text, "Test"));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(o.text.contains("IF Pages.Empty[s] THEN last ← Pages.FromPointer[p]"), "{}", o.text);
    assert!(again.is_ok(), "{}", o.text);
}

/// What the code alone leaves open is found by compiling: a limit that is no
/// number, a value set inside a test, a chain of IFs.
#[test]
fn other_ways() {
    const TEXT: &str = "Test: PROGRAM = BEGIN
  Color: TYPE = {red, green, blue};
  total: CARDINAL ← 0;
  All: PROCEDURE = {
    FOR i: CARDINAL IN [1..Color.LAST.ORD] DO total ← total + i; ENDLOOP;
    };
  Next: PROCEDURE [n: CARDINAL] RETURNS [m: CARDINAL] = {
    IF (m ← n + total) = 4 THEN total ← 1;
    };
  Same: PROCEDURE [n: CARDINAL] RETURNS [BOOLEAN] = {
    RETURN[IF n < total THEN n = 3 ELSE total = 5];
    };
  All[];
  END.
";
    let first = compile(TEXT);
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let (o, same, of) = super::ways::checked(&u, &first).unwrap();
    assert_eq!((same, of), (4, 4), "{}", o.text);
}

/// NARROW, constant variables, a range test that works out its left side
/// first, a comparison with TRUE, and one value stored twice.
#[test]
fn values_and_tests() {
    const TEXT: &str = "Test: PROGRAM = BEGIN
  Shape: TYPE = RECORD [next: LONG POINTER TO Shape, size: CARDINAL, kind: SELECT tag: * FROM
    dot => [at: CARDINAL], line => [from, to: LONG CARDINAL] ENDCASE];
  Dot: TYPE = LONG POINTER TO dot Shape;
  first: LONG POINTER TO Shape ← NIL;
  on: BOOLEAN ← FALSE;
  total: LONG CARDINAL ← 0;
  AsDot: PROCEDURE [s: LONG POINTER TO Shape] RETURNS [Dot] = {
    RETURN[NARROW[s, Dot]];
    };
  Add: PROCEDURE [s: LONG POINTER TO Shape] = {
    n: CARDINAL = s.size;
    FOR i: CARDINAL IN [0..n) DO total ← total + i; ENDLOOP;
    };
  Inside: PROCEDURE [i: CARDINAL, s: LONG POINTER TO Shape] RETURNS [BOOLEAN] = {
    RETURN[i IN [0..s.next.size) AND on = TRUE];
    };
  Clear: PROCEDURE [s: LONG POINTER TO line Shape] = {
    s.from ← s.to ← 0;
    };
  Big: PROCEDURE RETURNS [n: CARDINAL] = {
    SELECT total FROM < 100000 => n ← 1; ENDCASE => n ← 2;
    };
  Add[AsDot[first]];
  END.
";
    let first = compile(TEXT);
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let (o, same, of) = super::ways::checked(&u, &first).unwrap();
    assert_eq!((same, of), (6, 6), "{}", o.text);
    for t in ["NARROW[s, ", "n: CARDINAL = s.size", " IN [0..", "on = TRUE", "s.from ← (s.to ← "] { assert!(o.text.contains(t), "no {t}:\n{}", o.text); }
}

/// Elements of packed arrays, records of less than a word, a string that no
/// code uses, and a SELECT with one arm that goes on.
#[test]
fn small_parts() {
    const TEXT: &str = "Test: PROGRAM = BEGIN
  Color: TYPE = {red, green, blue};
  Pair: TYPE = RECORD [state: [0..255], link: [0..127]];
  Bits: TYPE = PACKED ARRAY [0..64) OF BOOLEAN;
  bits: LONG POINTER TO Bits ← NIL;
  color: Color ← red;
  pair: Pair ← [0, 0];
  Mark: PROCEDURE [i: CARDINAL] RETURNS [BOOLEAN] = {
    IF bits[i] THEN RETURN[TRUE];
    bits[i] ← TRUE;
    RETURN[FALSE];
    };
  Put: PROCEDURE [p: Pair, s: STRING] = {pair ← p};
  Num: PROCEDURE RETURNS [[0..127]] = {RETURN[pair.link]};
  Push: PROCEDURE [n: [0..255]] = {Put[[state: n, link: Num[]], NIL]};
  Quiet: PROCEDURE = {
    IF FALSE THEN Put[pair, \"not said\"L];
    pair.state ← 1;
    };
  Go: PROCEDURE = {
    SELECT color FROM red => ERROR; green => NULL; ENDCASE => ERROR;
    Quiet[];
    pair.link ← 5;
    };
  IF Mark[3] THEN Push[4];
  Go[];
  END.
";
    let first = compile(TEXT);
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let (o, same, of) = super::ways::checked(&u, &first).unwrap();
    assert_eq!((same, of), (7, 7), "{}", o.text);
    for t in ["bits[i] ← TRUE", "\"not said\"L", "green => NULL"] { assert!(o.text.contains(t), "no {t}:\n{}", o.text); }
}

/// SELECTs with `<` and `>` arms, a half open range, a loop that is left in
/// two ways, and a record of several words stored through a pointer.
#[test]
fn tests_and_loops() {
    const TEXT: &str = "Test: PROGRAM = BEGIN
  Item: TYPE = RECORD [next: LONG POINTER TO Item, size: CARDINAL, key: INTEGER];
  first: LONG POINTER TO Item ← NIL;
  total: INTEGER ← 0;
  Class: PROCEDURE [n: INTEGER] RETURNS [CARDINAL] = {
    SELECT n FROM < 3 => RETURN[1]; > 9 => RETURN[2]; 5 => total ← 0; ENDCASE => RETURN[4];
    RETURN[3];
    };
  Within: PROCEDURE [n, low, high: INTEGER] RETURNS [BOOLEAN] = {
    RETURN[n IN (low..high]];
    };
  Find: PROCEDURE [key: INTEGER] RETURNS [LONG POINTER TO Item] = {
    FOR i: LONG POINTER TO Item ← first, i.next UNTIL i = NIL DO
      IF i.key = key THEN RETURN[i];
      IF i.size = 0 THEN EXIT;
      ENDLOOP;
    total ← total + 1;
    RETURN[NIL];
    };
  Make: PROCEDURE [key: INTEGER] RETURNS [Item] = {
    RETURN[[first, 1, key]];
    };
  Set: PROCEDURE [i: LONG POINTER TO Item] = {i^ ← Make[7]};
  IF Within[total, 1, 4] THEN Set[Find[Class[2]]];
  END.
";
    let first = compile(TEXT);
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let (o, same, of) = super::ways::checked(&u, &first).unwrap();
    assert_eq!((same, of), (6, 6), "{}", o.text);
    for t in ["< 3 =>", "> 9 =>", "n IN (low..high]", "i^ ← Make[7]"] { assert!(o.text.contains(t), "no {t}:\n{}", o.text); }
}

/// Loops with an open range or no first value of their own, one whose arms each
/// end its turn, and a SELECT used as a condition.
#[test]
fn more_loops() {
    const TEXT: &str = "Test: PROGRAM = BEGIN
  total: CARDINAL ← 0;
  Put: PROCEDURE [c: CHARACTER] = {total ← total + ORD[c]};
  Next: PROCEDURE RETURNS [CARDINAL] = {RETURN[total ← total + 1]};
  Fill: PROCEDURE [i, n: CARDINAL] = {
    THROUGH (i..n] DO Put['x]; ENDLOOP;
    };
  Down: PROCEDURE [a, b: CARDINAL] = {
    FOR i: CARDINAL DECREASING IN (a..b] DO Put[VAL[i]]; ENDLOOP;
    };
  Turn: PROCEDURE [n: CARDINAL] = {
    FOR i: CARDINAL IN [0..n) DO
      IF i > 5 THEN Put['a] ELSE {Put['b]; Put[VAL[i]]};
      ENDLOOP;
    };
  Test: PROCEDURE RETURNS [BOOLEAN] = {
    RETURN[SELECT Next[] FROM 3, 5 => TRUE, ENDCASE => FALSE];
    };
  Fill[0, 4]; Down[1, 9]; Turn[7];
  IF Test[] THEN total ← 0;
  END.
";
    let first = compile(TEXT);
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let (o, same, of) = super::ways::checked(&u, &first).unwrap();
    assert_eq!((same, of), (7, 7), "{}", o.text);
    for t in ["THROUGH (i..n]", "DECREASING IN (a..b]", "IN [0..n)"] { assert!(o.text.contains(t), "no {t}:\n{}", o.text); }
}

/// ENABLEs, monitor entries and what a catch phrase does.
#[test]
fn catch_phrases() {
    const TEXT: &str = "Test: MONITOR = BEGIN
  Trouble: SIGNAL [n: CARDINAL] = CODE;
  Stop: ERROR = CODE;
  total: CARDINAL ← 0;
  Try: PROCEDURE [n: CARDINAL] RETURNS [CARDINAL] = {
    IF n = 0 THEN ERROR Stop;
    IF n > 9 THEN SIGNAL Trouble[n];
    RETURN[n + total];
    };
  Enter: ENTRY PROCEDURE [n: CARDINAL] = {
    ENABLE UNWIND => NULL;
    total ← Try[n];
    };
  Each: PROCEDURE = {
    DO
      ENABLE Trouble => {total ← n; RESUME};
      IF Try[total] > 7 THEN EXIT;
      total ← total + 1;
      ENDLOOP;
    };
  Once: PROCEDURE [n: CARDINAL] RETURNS [BOOLEAN] = {
    total ← Try[n ! Stop => GO TO none; Trouble => CONTINUE];
    RETURN[TRUE];
    EXITS none => RETURN[FALSE];
    };
  Enter[1]; Each[];
  IF Once[2] THEN total ← 0;
  END.
";
    let first = compile(TEXT);
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let (o, same, of) = super::ways::checked(&u, &first).unwrap();
    assert_eq!((same, of), (5, 5), "{}", o.text);
    for t in ["UNWIND => NULL", "ENABLE Trouble", "Stop =>"] { assert!(o.text.contains(t), "no {t}:\n{}", o.text); }
}

/// ENABLEs in loops, blocks with exits, and results too large for the stack.
#[test]
fn enables_and_exits() {
    const TEXT: &str = "Test: MONITOR = BEGIN
  E: SIGNAL [r: CARDINAL] = CODE;
  F: ERROR [r: Kind] = CODE;
  Kind: TYPE = RECORD [SELECT tag: * FROM one => [n: [0..9]], two => [a, b: CARDINAL], ENDCASE];
  Big: TYPE = ARRAY [0..19] OF CARDINAL;
  c: CONDITION;
  done: BOOLEAN ← FALSE;
  big: Big;
  G: PROCEDURE [a: CARDINAL] RETURNS [CARDINAL] = {
    IF a > 90 THEN ERROR F[[one[3]]];
    IF a > 9 THEN SIGNAL E[a];
    RETURN[a + 1];
    };
  Large: PROCEDURE [a: CARDINAL] RETURNS [b: Big] = {b ← ALL[a]};
  Wait: ENTRY PROCEDURE [a: CARDINAL] = {
    s: CARDINAL ← G[a];
    WHILE s = 3 DO
      ENABLE ABORTED => LOOP;
      IF G[1] > a THEN {s ← G[2]; EXIT};
      WAIT c;
      s ← G[s];
      ENDLOOP;
    NOTIFY c;
    };
  Until: PROCEDURE [a: CARDINAL] = {
    s: CARDINAL ← G[a];
    UNTIL done DO
      ENABLE UNWIND => {done ← TRUE; IF s = 1 THEN s ← G[1]};
      b: CARDINAL ← G[s];
      s ← s + b;
      IF s > 100 THEN EXIT;
      s ← G[s];
      ENDLOOP;
    s ← G[1];
    };
  Twice: PROCEDURE [a: CARDINAL] = {
    DO
      ENABLE E => {a ← 3; EXIT};
      IF G[a] # 7 THEN EXIT;
      a ← G[1];
      ENDLOOP;
    WHILE a = 3 DO
      ENABLE E => LOOP;
      a ← G[2];
      ENDLOOP;
    };
  Ways: PROCEDURE [a: CARDINAL] = {
    BEGIN
    ENABLE {
      E => GO TO bad;
      F => IF r = [one[3]] THEN GO TO worse};
    IF G[a] = 1 THEN GO TO worse;
    a ← G[2];
    IF a = 5 THEN GO TO bad;
    a ← G[a];
    EXITS
      bad => {done ← TRUE; a ← 1};
      worse => a ← 2;
    END;
    [] ← G[a];
    };
  Again: PROCEDURE [a: CARDINAL] RETURNS [CARDINAL] = {
    [] ← G[a ! E => GO TO bad];
    IF a = 3 THEN RETURN[1];
    RETURN[2];
    EXITS bad => {[] ← G[a ! E => CONTINUE]; RETURN[1]};
    };
  Copy: PROCEDURE [a: CARDINAL] = {big ← Large[a]; done ← Large[a][3] = 7};
  Wait[1]; Until[1]; Twice[1]; Ways[Again[1]]; Copy[1];
  END.
";
    let first = compile(TEXT);
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let (o, same, of) = super::ways::checked(&u, &first).unwrap();
    assert_eq!((same, of), (9, 9), "{}", o.text);
    for t in ["WHILE s = 3 DO", "WHILE NOT done DO", "r # [one[n: 3]]", "big ← Large[a]"] { assert!(o.text.contains(t), "no {t}:\n{}", o.text); }
    assert!(!o.text.contains("zFF"), "{}", o.text);
}

/// INLINE procedures that store several results or test what an address is of,
/// from an interface imported by a short name; a record that only holds a
/// handle; and what a loop does before its EXIT.
#[test]
fn streams() {
    const STREAMS: &str = "Streams: DEFINITIONS = BEGIN
  Why: TYPE = {normal, end};
  Handle: TYPE = LONG POINTER TO Object;
  Object: TYPE = RECORD [options: CARDINAL, get: PROCEDURE [s: Handle, n, options: CARDINAL] RETURNS [count: CARDINAL, why: Why, sst: CARDINAL]];
  Source: TYPE = RECORD [Handle];
  Body: TYPE = RECORD [bytes: LONG POINTER, offset, limit: CARDINAL];
  Reader: TYPE = LONG POINTER TO Body;
  Get: PROCEDURE [s: Handle, n: CARDINAL] RETURNS [count: CARDINAL, why: Why, sst: CARDINAL] = INLINE {[count, why, sst] ← s.get[s, n, s.options]};
  Empty: PROCEDURE [r: Reader] RETURNS [BOOLEAN] = INLINE {RETURN[IF r = NIL THEN TRUE ELSE r.limit = r.offset]};
  Next: PROCEDURE [r: Reader] RETURNS [CARDINAL];
  END.
";
    const USER: &str = "DIRECTORY
  Streams USING [Body, Empty, Get, Next, Object, Handle, Reader, Source, Why];
Test: PROGRAM IMPORTS S: Streams = BEGIN
  total: CARDINAL ← 0;
  Copy: PROCEDURE [s: Streams.Source] = {
    why: Streams.Why ← normal;
    n: CARDINAL ← 0;
    WHILE why = normal DO
      [n, why, ] ← S.Get[s, 512];
      total ← total + n;
      ENDLOOP;
    };
  Count: PROCEDURE [r: Streams.Reader] = {
    b: Streams.Body ← r^;
    IF S.Empty[r] THEN total ← 0;
    WHILE NOT S.Empty[@b] DO total ← total + S.Next[@b]; ENDLOOP;
    };
  Find: PROCEDURE [s: Streams.Handle, k: CARDINAL] = {
    t: Streams.Handle;
    DO
      IF s.options = 3 THEN {t ← LOOPHOLE[s.get]; EXIT};
      k ← S.Next[NIL] + k;
      s ← LOOPHOLE[s.get];
      ENDLOOP;
    total ← t.options + k;
    };
  Copy[[NIL]]; Count[NIL]; Find[NIL, 1];
  END.
";
    let dir = std::env::temp_dir().join(format!("mesatools-streams-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let build = |text: &str, name: &str| {
        let opts = mesac::Options { source_name: format!("{name}.mesa"), object_name: format!("{name}.bcd"), search: vec![dir.clone()], ..Default::default() };
        let o = mesac::compile(&source_bytes(text), &opts).unwrap();
        o.object.unwrap_or_else(|| panic!("{}\n{text}", o.log))
    };
    std::fs::write(dir.join("Streams.bcd"), build(STREAMS, "Streams")).unwrap();
    let first = build(USER, "Test");
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let r = super::ways::checked(&input::Unit { search: vec![dir.clone()], ..u }, &first);
    let _ = std::fs::remove_dir_all(&dir);
    let (o, same, of) = r.unwrap();
    for t in ["[n, why] ← S.Get[s, ", "IF S.Empty[r] THEN", "WHILE NOT S.Empty[@b] DO"] { assert!(o.text.contains(t), "no {t}:\n{}", o.text); }
    assert_eq!((same, of), (4, 4), "{}", o.text);
}

/// Constructors stored through a pointer: of a table, of a variant without a
/// tag, of just a variant part, of something else than the pointer is to, and
/// of a new object.
#[test]
fn constructors() {
    const TEXT: &str = "Test: PROGRAM = BEGIN
  Key: TYPE = {none, first, second, third, last};
  Entry: TYPE = RECORD [key: Key, text: LONG STRING, note: LONG STRING, kind: {user, menu}, id: CARDINAL];
  Entries: TYPE = ARRAY Key OF Entry;
  Handle: TYPE = LONG POINTER TO Request;
  Request: TYPE = RECORD [id: LONG CARDINAL, what: SELECT type: * FROM
    waiting => [other: Handle, count: CARDINAL], done => [ok: BOOLEAN], ENDCASE];
  Stack: TYPE = LONG POINTER TO full Item;
  Item: TYPE = RECORD [SELECT OVERLAID * FROM full => [left, right: LONG POINTER], free => [size: LONG CARDINAL], ENDCASE];
  Owner: TYPE = LONG POINTER TO OwnerRecord;
  OwnerRecord: TYPE = RECORD [name: LONG STRING, data: ARRAY [0..6) OF WORD];
  Private: TYPE = RECORD [request: Handle, old: BOOLEAN, size: CARDINAL];
  Extra: TYPE = LONG POINTER TO Private;
  zone: UNCOUNTED ZONE ← NIL;
  stack: Stack ← NIL;
  table: LONG POINTER TO Entries ← NIL;
  total: CARDINAL ← 0;
  Fill: PROCEDURE = {
    table^ ← [[none, NIL, NIL, user, 0], [first, \"one\"L, NIL, menu, 1], [second, \"two\"L, \"a note\"L, menu, 2], [third, NIL, NIL, user, 3], [last, \"end\"L, NIL, user, 4]];
    };
  Push: PROCEDURE [site: LONG POINTER, size: CARDINAL] = {stack^ ← [full[site, site + size]]};
  Wait: PROCEDURE [r, other: Handle] = {r.what ← waiting[other, total]};
  Finish: PROCEDURE [r: Handle] RETURNS [n: CARDINAL ← 0] = {
    WITH r SELECT FROM waiting => {n ← count; total ← total + n}; done => total ← 0; ENDCASE;
    };
  Attach: PROCEDURE [o: Owner, r: Handle, size: CARDINAL] = {
    LOOPHOLE[@o.data[0], Extra]^ ← [request: r, old: FALSE, size: size]};
  Make: PROCEDURE [r: Handle] RETURNS [LONG POINTER] = {
    RETURN[zone.NEW[Private ← [request: r, old: TRUE, size: total]]]};
  Fill[]; Push[NIL, 1]; Wait[NIL, NIL]; total ← Finish[NIL]; Attach[NIL, NIL, 2]; [] ← Make[NIL];
  END.
";
    let first = compile(TEXT);
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let (o, same, of) = super::ways::checked(&u, &first).unwrap();
    assert_eq!((same, of), (7, 7), "{}", o.text);
    for t in ["[second, \"two\"L, \"a note\"L, menu, 2]", "stack^ ← [full[", "r.what ← waiting[", "WITH v: r SELECT FROM", "LONG POINTER TO Private]^ ← [request: r", "NEW[Private ← ["] { assert!(o.text.contains(t), "no {t}:\n{}", o.text); }
    assert!(!o.text.contains("HighHalf"), "{}", o.text);
}

/// Places and values that several texts could mean: fields that overlay an
/// array of bytes, an array whose first index isn't 0, assignments inside the
/// arguments of a call, a result that is given by default, a new string, and
/// the result of a signal, set by the catch phrase.
#[test]
fn places_and_results() {
    const TEXT: &str = "Test: PROGRAM = BEGIN
  Byte: TYPE = [0..377B];
  Number: TYPE = MACHINE DEPENDENT RECORD [SELECT OVERLAID * FROM
    seq => [bytes: PACKED ARRAY [0..4) OF Byte], parts => [lh, ll, hh, hl: Byte],
    words => [low, high: CARDINAL], lc => [lc: LONG CARDINAL], ENDCASE];
  Table: TYPE = LONG POINTER TO RECORD [name: LONG STRING, value: ARRAY CHARACTER['a..'z] OF CARDINAL];
  Node: TYPE = LONG POINTER TO RECORD [next: LONG POINTER, count: CARDINAL];
  Failed: SIGNAL [s: LONG STRING] RETURNS [ns: LONG STRING] = CODE;
  zone: UNCOUNTED ZONE ← NIL;
  table: Table ← NIL;
  left, right: LONG INTEGER ← 0;
  kept: LONG STRING ← NIL;
  Next: PROCEDURE RETURNS [Byte] = {RETURN[kept.length MOD 256]};
  Read: PROCEDURE RETURNS [LONG CARDINAL] = {
    n: Number;
    n.low ← 0; n.hh ← Next[]; n.hl ← Next[];
    RETURN[n.lc]};
  Look: PROCEDURE [c: CHARACTER] RETURNS [CARDINAL] = {RETURN[table.value[c]]};
  Pair: PROCEDURE [code: CARDINAL, x, y: LONG INTEGER] = {IF x = y THEN left ← code};
  Both: PROCEDURE [x, y: LONG INTEGER] = {Pair[3, (left ← x), (right ← y)]};
  Found: PROCEDURE [c: CHARACTER] RETURNS [BOOLEAN ← TRUE] = {
    IF Look[c] = 0 THEN RETURN[FALSE]; left ← left + 1};
  Copy: PROCEDURE [n: CARDINAL] RETURNS [s: LONG STRING] = {
    s ← zone.NEW[StringBody[n] ← [length: 0, maxlength: n, text:]]};
  Drop: PROCEDURE [p: Node] = {IF (p.count ← p.count - 1) = 0 THEN zone.FREE[@p]};
  Try: PROCEDURE = {
    kept ← SIGNAL Failed[kept ! Failed => {ns ← Copy[s.length + 4]; left ← 0; right ← 1; kept ← ns; RESUME}]};
  left ← Read[]; Both[1, 2]; IF Found['b] THEN Try[]; Drop[NIL];
  END.
";
    let first = compile(TEXT);
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let (o, same, of) = super::ways::checked(&u, &first).unwrap();
    for t in ["n.hh ← Next[]", "table.value[c]", "(left ← x), (right ← y)", "NEW[StringBody[n] ← [", "RESUME"] { assert!(o.text.contains(t), "{t}\n{}", o.text); }
    assert_eq!(same, of, "{}", o.text);
}

/// A result set before an EXIT, first values before an ENABLE, a catch phrase
/// of one call, large values from both ways of an IF, and blocks one after the
/// other that share the frame.
#[test]
fn ends_and_blocks() {
    const TEXT: &str = "Test: PROGRAM = BEGIN
  Body: TYPE = RECORD [a, b, c, d, e: CARDINAL];
  Failed: SIGNAL = CODE;
  Get: PROCEDURE [n: CARDINAL] RETURNS [Body] = {RETURN[[n, n, n, n, n]]};
  Use: PROCEDURE [b: LONG POINTER TO Body, n: CARDINAL] = {IF b.a > n THEN SIGNAL Failed};
  Find: PROCEDURE [n: CARDINAL] RETURNS [ok: BOOLEAN ← FALSE] = {
    FOR i: CARDINAL IN [0..n) DO
      b: Body ← Get[i];
      Use[@b, i];
      IF b.c = 4 THEN {ok ← TRUE; EXIT};
      ENDLOOP};
  Either: PROCEDURE [n: CARDINAL] = {
    p, q: Body;
    IF n > 3 THEN {p ← Get[1]; q ← Get[2]} ELSE {p ← Get[3]; q ← Get[4]};
    Use[@p, 1]; Use[@q, 2]};
  Guarded: PROCEDURE [n: CARDINAL] = {
    k: CARDINAL ← 7;
    {ENABLE Failed => {k ← 0; CONTINUE}; Use[NIL, n]; Use[NIL, k]};
    Use[NIL, k]};
  Value: PROCEDURE [u: UNSPECIFIED] RETURNS [CARDINAL] = {
    RETURN[IF LOOPHOLE[u, CARDINAL] < 1000 THEN 1 ELSE 2]};
  Either[Value[3]]; IF Find[9] THEN Guarded[1];
  END.
";
    let first = compile(TEXT);
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let (o, same, of) = super::ways::checked(&u, &first).unwrap();
    for t in ["ok ← TRUE;", "k: CARDINAL ← 7", "CARDINAL] < 1000"] { assert!(o.text.contains(t), "{t}\n{}", o.text); }
    assert_eq!(same, of, "{}", o.text);
}

/// The module's own INLINE procedures, from where the compiler expanded them:
/// one with a loop, an ENTRY one that is given the other's result, and one that
/// calls an INTERNAL procedure.  And locks that no ENTRY procedure takes.
#[test]
fn own_inline_procedures() {
    const TEXT: &str = "Test: MONITOR = BEGIN
  Item: TYPE = LONG POINTER TO ItemRecord;
  ItemRecord: TYPE = RECORD [next: Item, key, count: CARDINAL, lock: MONITORLOCK];
  first: Item ← NIL;
  total: CARDINAL ← 0;
  Enter: PROCEDURE [LONG POINTER TO MONITORLOCK] RETURNS [BOOLEAN] = MACHINE CODE {361B};
  Exit: PROCEDURE [LONG POINTER TO MONITORLOCK] = MACHINE CODE {362B};
  Find: PROCEDURE [key: CARDINAL] RETURNS [item: Item] = INLINE {
    FOR item ← first, item.next UNTIL item = NIL DO
      IF item.key = key THEN EXIT;
      ENDLOOP};
  Remove: ENTRY PROCEDURE [item: Item] = INLINE {
    IF item # NIL THEN {total ← total - item.count; item.count ← 0}};
  Note: INTERNAL PROCEDURE [n: CARDINAL] = {total ← total + n};
  Drop: PROCEDURE [key: CARDINAL] = {Remove[Find[key]]};
  Forget: PROCEDURE [key, other: CARDINAL] = {
    IF key # other THEN {Remove[Find[key]]; Remove[Find[other]]}};
  Add: ENTRY PROCEDURE [n: CARDINAL] = {Note[n]; Note[n + 1]};
  Touch: PROCEDURE [item: Item] = {
    UNTIL Enter[@item.lock] DO NULL ENDLOOP;
    item.count ← item.count + 1;
    IF item.count = 9 THEN {Exit[@item.lock]; RETURN};
    Drop[2];
    Exit[@item.lock]};
  Touch[first]; Forget[1, 2]; Add[3];
  END.
";
    let first = compile(TEXT);
    let b = Bcd::parse(&to_words(&first)).unwrap();
    let u = input::from_bcd(&b, "Test.bcd", &[], None).remove(0).1.unwrap();
    let (o, same, of) = super::ways::checked(&u, &first).unwrap();
    for t in ["Remove[Find[key]]", "Remove[Find[other]]", "Remove: ENTRY PROCEDURE", "INLINE {", "UNTIL Enter[@item.lock] DO"] { assert!(o.text.contains(t), "{t}\n{}", o.text); }
    assert_eq!(same, of, "{}", o.text);
}

/// The listing of a module, as it is without symbols.
fn listing(text: &str) -> String {
    let b = Bcd::parse(&to_words(&compile(text))).unwrap();
    crate::disasm::disassemble(&b, &[], &crate::disasm::Options { octal: false, module: None }).unwrap()
}
fn from_listing(listing: &str) -> String {
    let (_, u) = input::from_listing(listing, "Test.dis", &[], None, false).unwrap().remove(0);
    let o = emit::module(&u.unwrap());
    assert!(o.failed.is_empty(), "{}", o.text);
    o.text
}
const INNER: &str = "Test: PROGRAM = BEGIN
  Failed: SIGNAL [n: CARDINAL] = CODE;
  Consts: TYPE = ARRAY [0..5) OF CARDINAL;
  g, h: CARDINAL;
  f: RECORD [a, b: CARDINAL];
  Each: PROCEDURE [p: PROCEDURE [CARDINAL] RETURNS [BOOLEAN]] = {
    FOR i: CARDINAL IN [0..5) DO IF p[i] THEN EXIT ENDLOOP};
  Say: PROCEDURE [s: LONG STRING] = {g ← s.length};
  Fill: PROCEDURE [p: LONG POINTER TO Consts] = {p[1] ← 3};
  Outer: PROCEDURE [k: CARDINAL] RETURNS [CARDINAL] = {
    found: BOOLEAN ← FALSE;
    where: CARDINAL ← 0;
    Look: PROCEDURE [i: CARDINAL] RETURNS [BOOLEAN] = {
      IF i = k THEN {found ← TRUE; where ← i}; RETURN[found]};
    Each[Look];
    IF ~found THEN Say[\"Desktop not found\"L];
    RETURN[where]};
  Caught: PROCEDURE = {
    bad: BOOLEAN ← FALSE;
    Each[NIL ! Failed => {bad ← TRUE; CONTINUE}];
    IF bad THEN Say[\"bad\"L]};
  Local: PROCEDURE [k: CARDINAL] RETURNS [CARDINAL] = {
    c: Consts ← [11, 12, 13, 14, 15];
    z: Consts ← ALL[0];
    Fill[@z];
    IF z[1] = 0 THEN Say[\"nothing\"L];
    RETURN[c[k]]};
  g ← Outer[1] + Local[3]; Caught[];
  f ← [0, 7];
  END.
";

#[test]
fn variables_that_others_change_are_no_constants() {
    let t = from_listing(&listing(INNER));
    for s in [
        "Each[Look];", "IF v0[0] # 0 THEN RETURN[v0[1]];", "Say[\"Desktop not found\"L]", // a nested procedure
        "-- (outer0 and so on are the variables v0 and so on of Outer)", "outer1 ← arg0;",
        "IF v0 # 0 THEN Say[\"bad\"L];", // a catch phrase
        "= 0 THEN Say[\"nothing\"L];", "allWords50: Words5 = ALL[0];", // a record whose address is given away, of zeros
        "Words5[11, 12, 13, 14, 15]", "g1 ← 1600000B;", // two constants stored at once
    ] { assert!(t.contains(s), "no {s}:\n{t}"); }
}

#[test]
fn what_a_listing_leaves_out_is_marked() {
    let l = listing(INNER);
    let line = l.lines().find(|l| l.contains(" 00 0b 00 0c")).unwrap_or_else(|| panic!("{l}"));
    let t = from_listing(&l.replace(line, ""));
    assert!(t.contains("-- not in the listing --"), "{t}");
}

#[test]
fn procedures_that_only_descriptors_name() {
    let b = Bcd::parse(&to_words(&compile(INNER))).unwrap();
    let m = b.modules().remove(0);
    let code = crate::disasm::module_code(&b, &m).unwrap();
    let bytes = crate::words::bytes_from(code.seg, code.base * 2, code.length);
    let l = listing(INNER);
    let look = l.lines().find(|l| l.contains(": Look ")).unwrap();
    let pc = usize::from_str_radix(look.rsplit_once("(pc 0x").unwrap().1.trim_end_matches(')'), 16).unwrap();
    let all: Vec<usize> = b.entries(m.entries).iter().map(|&e| e as usize).collect();
    assert_eq!(crate::disasm::undeclared(&bytes, &all, false), Vec::<usize>::new());
    let without: Vec<usize> = all.iter().copied().filter(|&e| e != pc).collect();
    assert_eq!(crate::disasm::undeclared(&bytes, &without, false), vec![pc]);
    // main and what it calls lead to all that is called
    let found = crate::disasm::undeclared(&bytes, &all[..1], true);
    assert!(all[1..].iter().all(|e| found.contains(e)), "{found:?} of {all:?}");
    // and such a procedure is decompiled
    let t = from_listing(&l.replace(look, &format!("procedure {pc:#x}   (fsi 1)   (pc {pc:#x})")));
    assert!(t.contains(&format!("ProcAt{pc:x}: PROCEDURE")) && t.contains(&format!("Each[ProcAt{pc:x}]")), "{t}");
}

#[test]
fn catch_phrases_that_go_on_with_a_loop() {
    let t = from_listing(&listing("Test: PROGRAM = BEGIN
  Failed, Done: SIGNAL = CODE;
  g: CARDINAL;
  Get: PROCEDURE [k: CARDINAL] RETURNS [CARDINAL] = {IF k = 3 THEN SIGNAL Failed; RETURN[k]};
  Skip: PROCEDURE = {
    DO
      ENABLE Failed => LOOP;
      [] ← Get[1];
      IF Get[2] = 7 THEN EXIT;
      g ← Get[g ! Done => EXIT];
      ENDLOOP;
    g ← 0};
  Both: PROCEDURE [a: CARDINAL] = {
    ENABLE Done => GO TO out;
    [] ← Get[IF a = 0 THEN Get[4] ELSE Get[5] ! Failed => GO TO out];
    IF g = 0 THEN [] ← Get[6];
    EXITS out => g ← 9};
  Skip[]; Both[1];
  END.
"));
    for s in ["LOOP", "EXIT", "Get[1]", "Get[2]", "Get[4]", "Get[5]", "Get[6]", "g0 ← 9"] { assert!(t.contains(s), "no {s}:\n{t}"); }
    for l in t.lines().filter_map(|l| l.split_once("GO TO ")) {
        let l = l.1.trim_end_matches([';', ']', ' ']);
        assert!(t.contains(&format!("{l} =>")), "no {l}:\n{t}");
    }
}

#[test]
fn values_that_calls_and_nested_procedures_pass_on() {
    let t = from_listing(&listing("Test: PROGRAM = BEGIN
  Five: TYPE = ARRAY [0..5) OF CARDINAL;
  Both: TYPE = RECORD [at: LONG CARDINAL, all: Five];
  Two: TYPE = RECORD [a, b: CARDINAL];
  Failed: SIGNAL = CODE;
  g: CARDINAL ← 0;
  Do: PROCEDURE [p: PROCEDURE] = {p[]};
  Put: PROCEDURE [n: CARDINAL] = {g ← g + n};
  Sums: PROCEDURE [k: CARDINAL] = {
    n: CARDINAL ← k;
    Add: PROCEDURE [a: CARDINAL] RETURNS [CARDINAL] = {n ← n + a; RETURN[n]};
    Put[Add[Add[k]]]};
  Copy: PROCEDURE [five: Five] RETURNS [r: Both] = {
    Set: PROCEDURE = {r ← [g, five]};
    Do[Set]};
  Pair: PROCEDURE RETURNS [t: Two] = {
    t.a ← 1; t.b ← 7;
    Do[NIL ! Failed => {t.b ← 2; CONTINUE}]};
  Pick: PROCEDURE [c: BOOLEAN] RETURNS [f: Five] = {
    f ← IF c THEN [1, 2, 3, 4, 5] ELSE [6, 7, 8, 9, 10]};
  Sums[1]; [] ← Copy[Pick[TRUE]]; [] ← Pair[];
  END.
"));
    for s in [
        "Put[Add[Add[arg0]]];", // each result is the next one's argument
        "RETURN[v8, v10, v12, v14];", // what Set changes, partly through a pointer
        "outer10 ← outer0;",
        "Pair: PROCEDURE RETURNS [LONG UNSPECIFIED]", "← 1600001B;", // both words, though only one is changed after
        "IF arg0 # 0 THEN Words5[1, 2, 3, 4, 5] ELSE Words5[6, 7, 8, 9, 10];",
    ] { assert!(t.contains(s), "no {s}:\n{t}"); }
}

#[test]
fn a_procedure_after_an_error() {
    let b = Bcd::parse(&to_words(&compile("Test: PROGRAM = BEGIN
  Failed: ERROR = CODE;
  g: CARDINAL ← 0;
  Do: PROCEDURE [p: PROCEDURE] = {p[]};
  Outer: PROCEDURE = {
    n: CARDINAL;
    Stop: PROCEDURE = {ERROR Failed};
    Next: PROCEDURE = {n ← 3; ERROR Failed};
    Do[Stop]; Do[Next]; g ← n};
  Outer[];
  END.
"))).unwrap();
    let m = b.modules().remove(0);
    let code = crate::disasm::module_code(&b, &m).unwrap();
    let bytes = crate::words::bytes_from(code.seg, code.base * 2, code.length);
    let all: Vec<usize> = b.entries(m.entries).iter().map(|&e| e as usize).collect();
    let last = *all.iter().max().unwrap();
    let rest: Vec<usize> = all.iter().copied().filter(|&e| e != last).collect();
    // the ERROR before it doesn't go on with it
    assert_eq!(crate::disasm::undeclared(&bytes, &rest, false), vec![last]);
}

#[test]
fn records_with_descriptors_and_empty_variants() {
    let o = decompile(&compile("Test: PROGRAM = BEGIN
  Names: TYPE = LONG DESCRIPTOR FOR ARRAY OF LONG STRING;
  Data: TYPE = RECORD [name: LONG STRING, first, last: Names, order: CARDINAL,
    more: SELECT kind: * FROM none => [], some => [k: CARDINAL], ENDCASE];
  Name: PROCEDURE RETURNS [LONG STRING] = {RETURN[NIL]};
  Tell: PROCEDURE [d: LONG POINTER TO Data] = {};
  Say: PROCEDURE = {
    files: ARRAY [0..2) OF LONG STRING ← [\"a\"L, \"b\"L];
    d: Data ← [Name[], DESCRIPTOR[files], DESCRIPTOR[files], 177777B, none[]];
    d.last ← DESCRIPTOR[files];
    Tell[@d]};
  Say[];
  END.
"));
    assert!(o.failed.is_empty(), "{}", o.text);
    for s in ["← [name: Name[], first: DESCRIPTOR[files], last: DESCRIPTOR[files], order: 177777B, more: none[]];", "d.last ← DESCRIPTOR[files];"] { assert!(o.text.contains(s), "no {s}:\n{}", o.text); }
}

/// What one module's calls say about an interface's procedures is used for
/// another's, where no symbols do.
#[test]
fn results_passed_on_that_another_module_shows() {
    let dir = std::env::temp_dir().join(format!("mesatools-learn-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let build = |text: &str, name: &str| {
        let opts = mesac::Options { source_name: format!("{name}.mesa"), object_name: format!("{name}.bcd"), search: vec![dir.clone()], ..Default::default() };
        let o = mesac::compile(&source_bytes(text), &opts).unwrap();
        o.object.unwrap_or_else(|| panic!("{}\n{text}", o.log))
    };
    let unit = |text: &str, name: &str| {
        let b = Bcd::parse(&to_words(&build(text, name))).unwrap();
        input::Unit { syms: None, ..input::from_bcd(&b, &format!("{name}.bcd"), &[], None).remove(0).1.unwrap() }
    };
    std::fs::write(dir.join("Io.bcd"), build("Io: DEFINITIONS = BEGIN
  Get: PROCEDURE RETURNS [CARDINAL];
  Put: PROCEDURE [n: CARDINAL];
  END.
", "Io")).unwrap();
    let mut units = vec![
        unit("DIRECTORY Io USING [Put];\nOne: PROGRAM IMPORTS Io = BEGIN\n  Io.Put[3];\n  END.\n", "One"),
        unit("DIRECTORY Io USING [Get, Put];\nTwo: PROGRAM IMPORTS Io = BEGIN\n  Io.Put[Io.Get[]];\n  END.\n", "Two"),
    ];
    let _ = std::fs::remove_dir_all(&dir);
    emit::learn(&mut units);
    let o = emit::module(&units[1]);
    assert!(o.text.contains("Io.item1[Io.item0[]];"), "{}", o.text);
}

/// Loops that go through each other: writing single blocks twice has no end.
#[test]
fn loops_through_each_other() {
    use super::{ir::*, tree};
    let c = |n: u16| x(E::Glo { wd: n as u32, n: 1 });
    // (where each block goes, one or two ways)
    let to: [&[usize]; 16] = [&[2, 1], &[2], &[15, 12], &[14, 4], &[9, 8], &[10, 6], &[], &[], &[], &[11, 13], &[5, 3], &[5], &[3], &[3], &[5], &[5]];
    let b: Vec<Block> = to.iter().enumerate().map(|(i, to)| {
        let t = match to { [] => T::Ret(vec![]), [a] => T::Jump(*a), [a, d, ..] => T::If(c(i as u16), *a, *d) };
        Block { pc: 8 * i + 8, end: 8 * i + 8, jumps: true, back: 0, s: vec![(8 * i + 8, S::Do(x(E::K(8 * i as u16 + 8))))], t, x: vec![], way: Way::Unknown }
    }).collect();
    let v = tree::build(&b, &tree::Extra { bare: true, ..Default::default() });
    let text = format!("{v:?}");
    for b in b.iter().filter(|b| b.pc != 64) { assert!(text.contains(&format!("K({})", b.pc)), "no {}: {text}", b.pc); }
}

#[test]
fn procedures_that_are_first_values() {
    let text = "Test: PROGRAM = BEGIN
  Op: TYPE = PROCEDURE [n: CARDINAL] RETURNS [CARDINAL];
  op: Op ← {RETURN[n + 1]};
  total: CARDINAL ← 0;
  Use: PROCEDURE [k: CARDINAL] = {
    mine: Op ← {RETURN[n * 3]};
    total ← mine[k] + op[k]};
  Use[2];
  END.
";
    let o = decompile(&compile(text));
    assert!(o.failed.is_empty(), "{}", o.text);
    for t in ["op: Op ← Proc", "mine: Op ← Proc", "RETURN[n * 3]", "RETURN[n + 1]"] { assert!(o.text.contains(t), "{t}\n{}", o.text); }
}

#[test]
fn what_only_other_compilers_make() {
    // the C compiler's pointers to bytes, the depth it notes after a call, and
    // reals of four words
    let text = "Test: PROGRAM = BEGIN
  Bytes: PROCEDURE [LONG POINTER] RETURNS [LONG POINTER] = MACHINE CODE {175B};
  Get: PROCEDURE [LONG POINTER] RETURNS [CARDINAL] = MACHINE CODE {176B, 3};
  Put: PROCEDURE [CARDINAL, LONG POINTER] = MACHINE CODE {177B, 5};
  Wide: PROCEDURE [REAL] RETURNS [ARRAY [0..4) OF CARDINAL] = MACHINE CODE {370B, 136B};
  g: CARDINAL;
  d: ARRAY [0..4) OF CARDINAL;
  Copy: PROCEDURE [from, to: LONG POINTER] = {Put[Get[Bytes[from]], Bytes[to]]};
  Read: PROCEDURE [from: LONG POINTER] = {g ← Get[from]};
  Widen: PROCEDURE [r: REAL] = {d ← Wide[r]};
  END.
";
    let t = from_listing(&listing(text));
    for part in ["zWBPx5[zRBPx3[zMBP[arg0]], t1]", "g0 ← zRBPx3[arg0]", "zESC136B[arg0]"] { assert!(t.contains(part), "{part}\n{t}"); }
}

#[test]
fn the_dicentras_instructions() {
    // INPUT and OUTPUT take a long address there, which leaves the stack
    // wrong when they are read as the 8010's
    let text = "Test: PROGRAM = BEGIN
  In: PROCEDURE [LONG POINTER] RETURNS [CARDINAL] = MACHINE CODE {370B, 200B};
  Out: PROCEDURE [CARDINAL, LONG POINTER] = MACHINE CODE {370B, 201B};
  Key: PROCEDURE [LONG CARDINAL] = MACHINE CODE {370B, 305B};
  g: CARDINAL;
  Read: PROCEDURE [chip: LONG POINTER] = {g ← In[chip]};
  Write: PROCEDURE [n: CARDINAL, chip: LONG POINTER, k: LONG CARDINAL] = {Out[n, chip]; Key[k]};
  END.
";
    let o = decompile(&compile(text));
    assert!(o.failed.is_empty(), "{}", o.text);
    for t in ["g ← zINPUT[LOOPHOLE[chip", "zOUTPUT[n, LOOPHOLE[chip", "zESC305B[LOOPHOLE[k"] { assert!(o.text.contains(t), "{t}\n{}", o.text); }
}

#[test]
fn strings_with_room_and_what_catch_phrases_hold() {
    let text = "Test: PROGRAM = BEGIN
  Trouble: ERROR [s: LONG STRING] = CODE;
  Bad: SIGNAL = CODE;
  held: LONG STRING;
  Use: PROCEDURE [p: PROCEDURE [c: CHARACTER]] = {p['a]};
  Next: PROCEDURE = {
    date: STRING ← [40];
    held ← date};
  Look: PROCEDURE = {
    Next[ ! Bad => {
      temp: STRING ← [20];
      Put: PROCEDURE [c: CHARACTER] = {temp[temp.length] ← c; temp.length ← temp.length + 1};
      Use[Put];
      ERROR Trouble[temp]}]};
  END.
";
    let o = decompile(&compile(text));
    assert!(o.failed.is_empty(), "{}", o.text);
    for t in ["date: STRING", "[40]", "temp: STRING", "[20]", "Use[Put]"] { assert!(o.text.contains(t), "{t}\n{}", o.text); }
    // the variable comes before the procedure that uses it
    assert!(o.text.find("temp: STRING") < o.text.find("Put: PROCEDURE"), "{}", o.text);
    assert!(!compile(&o.text).is_empty());
}

#[test]
fn procedures_that_a_shared_call_takes() {
    let text = "Test: PROGRAM = BEGIN
  Note: PROCEDURE [at: LONG POINTER, p: PROCEDURE];
  A: PROCEDURE = {NULL};
  B: PROCEDURE = {NULL};
  Both: PROCEDURE [k: CARDINAL, at: LONG POINTER] = {
    SELECT k FROM
      0 => Note[at + 1, A];
      1 => Note[at + 2, B];
      ENDCASE};
  END.
".replace("  Note: PROCEDURE [at: LONG POINTER, p: PROCEDURE];", "  Note: PROCEDURE [at: LONG POINTER, p: PROCEDURE] = {p[]};");
    let o = decompile(&compile(&text));
    assert!(o.failed.is_empty() && !o.text.contains("Pack"), "{}", o.text);
}

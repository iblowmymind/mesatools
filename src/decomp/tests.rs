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

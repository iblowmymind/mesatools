//! Keys.KeyName as TIPTableBuilder (Tajo 15) names them, by keystation.

pub const KEY_NAMES: [&str; 112] = [
    "null", "Bullet", "SuperSub", "Case", "Strikeout", "KeypadTwo", "KeypadThree", "SingleQuote",
    "KeypadAdd", "KeypadSubtract", "KeypadMultiply", "KeypadDivide", "KeypadClear", "Point", "Adjust", "Menu",
    "Five", "Four", "Six", "E", "Seven", "D", "U", "V",
    "Zero", "K", "Dash", "P", "Slash", "BackSlash", "PASTE", "BS",
    "Three", "Two", "W", "Q", "S", "A", "Nine", "I",
    "X", "O", "L", "Comma", "Quote", "RightBracket", "STUFF", "COMMAND",
    "One", "COMPLETE", "TAB", "F", "CONTROL", "C", "J", "B",
    "Z", "LeftShift", "Period", "SemiColon", "Return", "Arrow", "DELETE", "NEXT",
    "R", "T", "G", "Y", "H", "Eight", "N", "M",
    "LOCK", "Space", "LeftBracket", "Equal", "RightShift", "USERABORT", "MOVE", "UNDO",
    "DOIT", "KeypadSeven", "KeypadEight", "KeypadNine", "KeypadFour", "KeypadFive", "English", "KeypadSix",
    "Katakana", "COPY", "FIND", "AGAIN", "HELP", "EXPAND", "KeypadOne", "DiagnosticBitTwo",
    "DiagnosticBitOne", "MENU", "KeypadZero", "SCROLLBAR", "JFIRST", "JSELECT", "RESERVED", "CLIENT1",
    "CLIENT2", "KeypadPeriod", "KeypadComma", "LeftShiftAlt", "DoubleQuote", "ATTENTION", "Hiragana", "RightShiftAlt",
];

pub fn key_name(k: u8) -> Option<&'static str> { KEY_NAMES.get(k as usize).copied() }
pub fn key_code(name: &str) -> Option<u8> { KEY_NAMES.iter().position(|&n| n == name).map(|i| i as u8) }

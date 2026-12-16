# Format notes

All words are 16-bit and big-endian. A page is 256 words. Bit 0 is the most
significant bit, as in Mesa. Sources are cited by their Mesa file names.

## BCD (BcdDefs.VersionID 6103)

### Header (48 words)

| Word | Contents |
|---|---|
| 0 | version |
| 1–3 | version stamp (net, host, time) |
| 4–6 | creator stamp |
| 7 | sourceFile |
| 8 | unpackagedFile |
| 9 | nConfigs |
| 10 | nModules |
| 11 | nImports |
| 12 | nExports |
| 13 | nPages (bits 0–7) and the flags definitions, repackaged, typeExported, tableCompiled |
| 14 | firstdummy |
| 15 | nDummies |
| 16–47 | 16 (offset, limit) pairs, in the order ss ct mt imp exp en sg ft sp nt typ tm fp lf at ap |

Record indexes are word offsets inside their table.

### String table (ss)

A StringBody: length and maxlength words, then the text. Name `n` has its
length byte at text byte `n−1`. The table's limit includes the 2 header words.
The first entry is the empty string, so the first real name is 2. maxlength
is the length rounded up to even. The Binder writes a new table over the old
one's storage, so an odd final pad byte is whatever the old table held there.

### Tables

| Table | Words | Layout |
|---|---|---|
| ct | variable | name, file, parent, (namedInstance bit 0, nControls), then nControls Namees. A Namee is 2 words: tag (config, module, import, export), then index. |
| mt | 12 | name, file, config, code.sgi, code.offset (words), code.length (bytes), sseg, links, flags, framesize, entries, atoms. In flags, linkLoc is bits 0–1 (frame, code, dontcare); then namedInstance, initial, boundsChecks, nilChecks, tableCompiled, residentFrame, crossJumped, packageable, packed, linkspace. |
| imp | 4 | name, (port bit 0, where 1 = interface and 0 = module; namedInstance bit 1), file, gfi |
| exp | variable | name, (size high byte; port bit 8; namedInstance bit 9; typeExported bit 10), file, then size 2-word links |
| sg | 3 | file, base (1-origin file page), (pages bits 0–7; extraPages bits 8–13; class bits 14–15: code, symbols, acMap, other) |
| ft | 4 | name, then a 3-word version stamp. FTSelf = 0xFFFE, FTNull = 0xFFFF. |
| lf | variable | n, then n 2-word links |

A link is word 0 = tag (bits 0–1: proc, signal, var, type) and gfi (bits
2–15), then word 1 = entry point. A configuration's module gfi is its mt index
+ 1. Imports take dummy gfis from firstdummy, and each import spans up to the
next import's gfi.

In a bound, packaged BCD, `code.length` is 0. The Packager can put a module's
procedures anywhere after the module's 4-word prefix inside a shared code
segment, and the entry vector points to them.

## Code (PrincOps 4.0)

### Segment prefix (4 words)

| Word | Contents |
|---|---|
| 0 | globalFsi (high byte), nlinks |
| 1 | stops / available |
| 2 | mainBodyPC |
| 3 | catchCode |

### Entries and links

The entry vector holds byte pcs from the codebase. The byte at an entry pc is
the procedure's frame size index; its code starts at pc + 1.

`EFCn`, `EFCB`, `LLKB`, `RKIB` and `RKDIB` use link `n`, which is lf entry
`L−1−n`.

### Catch tables and jump tables

- The catch entry vector is at word `catchCode/2`: a count, then byte pcs.
- Enable tables follow: a count, then 3-word items, repeated for each
  nesting level.
- The `JIB`/`JIW` operand is the word offset of a jump table of
  displacements from the jump instruction. `JIW` entries are signed words;
  `JIB` entries are unsigned bytes.

## Symbol segments (STHeader 8140/8100)

Block descriptors start at word 13, in the order hv, ht, ss, outerPack,
innerPack, constBlock, se, ctx, md, body, …

| Record | Layout |
|---|---|
| ht entry | 2 words; word 1 is the end of the entry's text in ss |
| se id | word 4 bits 0–12 is the hash |
| body | 8 common words. Then, if word 8 bit 0 is 0, a Callable: inline bit 1, id bits 2–15, entryIndex in word 10 bits 3–10, nesting in word 11 bits 0–1 (outer, inner, catch). Outer and inner records are 12 words, catch 13, others 9. |

The symbol header's version stamp equals its module's BCD version stamp.
`.symbols` files are a stub page followed by symbol segments.

## Boot files (BootFile.currentVersion 103)

### Header

| Word | Contents |
|---|---|
| 0 | version |
| 1–2 | creationDate |
| 3–4 | pStartListHeader (LONG) |
| 5 | mds |
| 25–26 | countData |
| 27 | first map entry |

A map entry is 5 words: virtual page (LONG), real page (LONG) and flags. The
header holds 45 entries and each trailer page holds 51. Data pages follow in
entry order from file page 1, with a trailer page wherever the previous
entries run out.

### Start list (VersionID 6303)

A 92-word header, then entries:

- **space** (10 words):
  - Word 0: the tag in bits 0–1 (0), readOnly in bit 2 (`0x2000`),
    bootLoaded in bit 14 (`2`), and backingStore self in bit 15 (`1`).
  - Word 1, the type:
    - Empty: 0.
    - A single swap unit: `0x4000` with the swap unit's index.
    - A family: `0x8000` with summary flags in bits 2–8 (anyReadOnly,
      resident, anyResDesc, swappable, allReadOnly, resident, allResDesc)
      and bit 15 (not resident).
  - Then pages (LONG, word 2), vmpage (LONG, word 4) and backingPage (LONG,
    word 6). A self-backed space maps `vmpage+k` to file page
    `backingPage+k`.
  - Words 8–9 are never set by MakeBoot.
- **swapUnit** (6 words):
  - Word 0: `0x4000`, with readOnly in bit 13 (`4`) and the state in bits
    14–15 (resident 0, residentDescriptor 1, swappable 2).
  - Word 1 is the parent space, words 2–3 the base (LONG), word 4 the pages.
- **stop**: `0x8000`.

Boot-loaded spaces get backing pages in order, using
`MemorySizeToFileSize(n) = n + 1 + (max(n,45) − 45 + 50) / 51`. Then the
other self-backed spaces are numbered on from there, and their pages follow
the boot-loaded data in the file. A map entry's flags are 4 for read-only
pages and 0 otherwise.

### Load state (LoadStateFormat 6113)

`initLoadState` (word 3 of the start list) is a swap unit. The load state is
at `(parent.vmpage + base) × 256`.

| Word | Contents |
|---|---|
| 0 | version |
| 1 | nModules |
| 2 | maxModules |
| 3 | nBcds |
| 4 | maxBcds |
| 5 | nextID |
| 6 | moduleInfo offset |
| 7 | bcdInfo offset |

- ModuleInfo is 3 words: resolved (bit 0) with cgfi (bits 1–15; mt index + 1
  in its BCD), the bcd index, and a GFTHandle. In the boot files of Pilots
  before 14, such as Star OS 5.2's, the third word is the MDS-relative global
  frame instead (see below).
- BcdInfo is 4 words: exports, typeExported, and pages−1 (bits 2–15); the
  base (LONG); and the id.

### Global frame table

The GFT is at virtual word 400000B. An item is 4 words: the global frame
(LONG), then the codebase (LONG). Bit 15 of the codebase's low word is `out`,
meaning not yet started.

Pilots before 14 have no GFT. A global frame is MDS-relative and is preceded
by its overhead (PrincOps.GlobalOverhead, 4 words): extra, the GlobalWord,
then the codebase (LONG, same `out` bit), so the codebase is at frame − 2.
Procedure control links are two words, [frame, pc], with the frame's low two
bits as the tag (1 = procedure).

## .messages (reverse-engineered)

### Directory page (page 0)

| Word | Contents |
|---|---|
| 0 | seal 23FEH |
| 1–5 | stamp |
| 6 | 0101H |
| 7 | 0 |
| 8 | number of segments |
| 9… | (first page, page count) per segment |

### Segment

| Word | Contents |
|---|---|
| 0 | seal 721EH |
| 1–5 | stamp |
| 6 | 0 |
| 7 | message count n |
| 8 | offset-table position (17) |
| 9 | string-area position (17 + n) |
| 10 | string-area length in bytes |
| 11–13 | 0 |
| 14–16 | copy of words 8–10 |
| 17… | n word offsets into the string area |

The string area holds StringBody records (length, maxlength = length rounded
up to even, then the bytes). The first record is the domain name, the name an
application passes to `ApplicationFolderExtra.InitMessages`. An offset of 0
means no message. Unused words at the end of pages are not cleared.

### XString encoding

`0377 c` selects character set `c`. Every following byte `b` is the
character `(c, b)`. For character sets 041–176, `(c, b)` is the JIS X 0208
code (row `c`, cell `b`).

## TIPC

See the end of TIPTable.mesa. The header is `TIPTABLE`, then the version
`2`, then single-byte flags:

| Flag | Values |
|---|---|
| opaque | `T` / `F` |
| mouse | `A` / `M` |
| keyOption | `N` / `P` / `D` |
| ignoreUp, ignoreDown, ignoreMove | `T` / `F` each |

Then `S` and a choice series, or `F` and the fast arrays. Integers in results
are 4 bytes, in the order: high byte of the low word, low byte of the low
word, high byte of the high word, low byte of the high word. Key numbers are
keystations, named as in TIPTableBuilder's key-name table.

## NSFile serialization (versions 2 and 3)

Star/ViewPoint folder and application-folder files copied from 8010 floppies
are `NSFile.Serialize` streams (StreamOpsAImpl/StreamOpsBImpl). The stream
starts with a LONG version, then the root item in preorder. Each item is:

1. an attribute list: a word count, then each attribute as a LONG type, a
   word length in words, and the value;
2. content groups: each group is (lastGroup, lengthInWords), then that many
   words. A zero-length last group ends the data and is followed by a word
   saying whether the final byte is significant (odd unsegmented files have
   one padding byte);
3. a word child count, then that many serialized children.

The standard attribute numbers are in NSAssignedTypes: checksum 0,
childrenUniquelyNamed 1, createdBy 2, createdOn 3, fileID 4, isDirectory 5,
isTemporary 6, modifiedBy 7, modifiedOn 8, name 9, numberOfChildren 10,
ordering 11, parentID 12, position 13, readBy 14, readOn 15, sizeInBytes 16,
type 17, version 18, accessList 19, defaultAccessList 20, pathname 21,
service 22, backedUpOn 23, filedBy 24, filedOn 25, sizeInPages 26,
subtreeSize 27 and subtreeSizeLimit 28. Strings inside values are a word
length followed by XString bytes padded to a word.

A segmented file's content starts with a page-sized group holding the segment
index: a word count, then (word segment ID, LONG byte length) per segment,
zero padded. Segment contents follow in page-sized groups, each padded to a
whole page. Segment 0 is the ordinary data segment; non-default segment
lengths are page multiples.

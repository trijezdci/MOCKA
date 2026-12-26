## TO DO list for ver 2612

### Bugs and Inconsistencies ###
* fix bug, where `BYTE`/`WORD` constants cannot be cast to `BOOLEAN` nor `CHAR`

### New Features ###
* add overflow option & pragma
* full DWARF v4 debugging support
* add pervasive functions `SGN()`, `INT` and `FRAC`

### Syntax Changes ###
* change `SIZE` to `SYSTEM.SIZE` and `SYSTEM.TSIZE` to `TSIZE`

### Removals ###
* remove `LREAL.s` runtime library, change call sites to use `VAL`

+++

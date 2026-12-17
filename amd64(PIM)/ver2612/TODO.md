## TO DO list for ver 2612

### Bugs and Inconsistencies ###
* fix bug, where exit code is always 0 even after compiler error
* fix quirk, where const/type only `.def` modules require empty `.mod`
* fix bug, where `BYTE`/`WORD` constants cannot be cast to `BOOLEAN` nor `CHAR`

### New Features ###
* add Unicode support (3 stages)
* full DWARF v4 debugging support
* add pervasive functions `LENGTH`, `SGN()`, `INT` and `FRAC`

### Syntax Changes ###
* change `SIZE` to `SYSTEM.SIZE` and `SYSTEM.TSIZE` to `TSIZE`

### Removals ###
* remove `LREAL.s` runtime library, change call sites to use `VAL`

### Documentation ###
* create PDF from the updated MOCKA User Manual (wiki version)
+++

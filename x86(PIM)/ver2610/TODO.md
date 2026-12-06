## TO DO list for ver 2610

### Bugs and Inconsistencies ###
* fix bug, where exit code is always 0 even after compiler error
* fix bug, where const/type only .def modules require empty .mod
* fix bug, where BYTE/WORD constants cannot be cast to BOOLEAN nor CHAR

### New Features ###
* add pervasive functions LENGTH, INT and FRAC

### Syntax Changes ###
* change `SIZE` to `SYSTEM.SIZE` and `SYSTEM.TSIZE` to `TSIZE`

### 64-bit Compiler ###
* rewrite M2RTS.s for AMD64
* write BEG code generator specification for AMD64
* generate AMD64 backend, integrate and bootstrap
* add Mach-O option for MacOS target

### Utilities ###
* write source code formatter program [done]
* write legacy source converter program [done]

+++

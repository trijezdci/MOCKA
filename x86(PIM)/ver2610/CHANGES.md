## CHANGES in MOCKA32 Version 2610

### Feature Removal ###
* removed `~`, `&`, `<>`
* removed octal literals

### Feature Deprecation ###
* deprecated PIM cast syntax, issues warning
* deprecated `TRUNC` and `FLOAT`, issues warning
* deprecated local module use, issues warning

### Quirks ###
* changed file suffixes `.d` to `.sym` and `.r` to `.dep`
* updated version number written into symbol files
* made `NIL` categorically compatible with opaque pointer types

### Bugfixes ###
* fixed enumeration bug where values were not written to symbol file
* fixed subscript bug, where string constants could not be subscripted
* fixed bug, where `ARRAY` `OF` `CHAR` parameters were only writable to by subscript 
* fixed bug, where constants are not assignment compatible with `BYTE`/`WORD`
* fixed bug, where `BYTE`/`WORD` constants cannot be cast to `BOOLEAN` nor `CHAR`
* fixed bug, where `BOOLEAN` and `CHAR` constants cannot be cast to `BYTE`/`WORD`

### New Features ### 
* added support for `0x` prefixed radix-16 (hex) literals
* added support for re-export on module import, using `+` suffix
* added support for private modules using `PRIVATE TO`
* added support for compiler warnings and `-warn`/`-nowarn` option
* added pervasive cardinal functions `LOG2`, `LOG10`, `POW2` and `POW10`
* added built-in `CAST` function in module `SYSTEM`
* added built-in `SHL`, `SHR` and `ASHR` functions in module `SYSTEM`
* added built-in `BWAND`, `BWOR` and `BWNOT` functions in module `SYSTEM`

### Whole Number Type Restructuring ###
* changed `SHORTCARD` to `CARDINAL16` and `SHORTINT` to `INTEGER16`
* alias-linked `SHORTCARD` to `CARDINAL16`, and `SHORTINT` to `INTEGER16`
* changed `LONGCARD` to `CARDINAL32` and `LONGINT` to `INTEGER32`
* alias-linked `CARDINAL` to `CARDINAL32`, and `INTEGER` to `INTEGER32`
* alias-linked `LONGCARD` to `CARDINAL32`, and `LONGINT` to `INTEGER32`

### 64-bit Type Implementation ###
* added 64-bit libraries `CARD64` and `INT64`
* added `CARDINAL64` and `INTEGER64` using `CARD64`/`INT64` libraries
* integrated `CARDINAL64` and `INTEGER64` into expression handling and IR
* added support for pervasive function `VAL` to convert any-to-any numeric type
* implemented `::` type conversion operator (mapped to `VAL`)

### Utilities ###
* added source code formatter program
* added legacy source converter program

+++

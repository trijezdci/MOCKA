MODULE TestBitOps;

(* Tests for built-in functions BWAND, BWOR and BWNOT *)

FROM SYSTEM IMPORT BYTE, CAST, BWAND, BWOR, BWNOT;
FROM InOut IMPORT WriteString, WriteCard, WriteLn;

TYPE
  Word32Alias = CARDINAL32;
  Bytes4 = ARRAY [0..3] OF CHAR;

CONST
  CAnd8     = BWAND(CHR(0F0H), CHR(0AAH));
  COr8      = BWOR(CHR(0F0H), CHR(00AH));
  CNot8     = BWNOT(CHR(055H));

  CByteAnd8 = BWAND(CAST(BYTE, CHR(0F0H)), CAST(BYTE, CHR(0AAH)));
  CByteOr8  = BWOR(CAST(BYTE, CHR(0F0H)), CAST(BYTE, CHR(00AH)));
  CByteNot8 = BWNOT(CAST(BYTE, CHR(055H)));
  
  CAnd16  = BWAND(VAL(CARDINAL16, 0FF00H), 0F0F0H);
  COr16   = BWOR(VAL(CARDINAL16, 00F00H), 000F0H);
  CNot16  = BWNOT(VAL(CARDINAL16, 00FF0H));
  
  CAnd32  = BWAND(VAL(CARDINAL32, 0FF00FF00H), 00F0F0F0FH);
  COr32   = BWOR(VAL(CARDINAL32, 0FF000000H), 0000000FFH);
  CNot32  = BWNOT(VAL(CARDINAL32, 000FF00FFH));
  
  CAnd64  = BWAND(VAL(CARDINAL64, 0xFF00FF0000FF00FF), 0x0F0F0F0F0F0F0F0F);
  COr64   = BWOR(VAL(CARDINAL64, 0x8000000000000000), 1);
  CNot64  = BWNOT(VAL(CARDINAL64, 0x00000000FFFFFFFF));

VAR
  passed, failed : CARDINAL;

PROCEDURE Pass(name : ARRAY OF CHAR);
BEGIN
  WriteString("--- ");
  WriteString(name);
  WriteString(" ---");
  WriteLn;
  WriteString(" passed");
  WriteLn;
  INC(passed);
END Pass;

PROCEDURE Fail(name, msg : ARRAY OF CHAR);
BEGIN
  WriteString("--- ");
  WriteString(name);
  WriteString(" ---");
  WriteLn;
  WriteString(" FAILED: ");
  WriteString(msg);
  WriteLn;
  INC(failed);
END Fail;

PROCEDURE TestConstFolding;
VAR
  bAnd8, bOr8, bNot8 : BYTE;
BEGIN
  bAnd8 := CByteAnd8;
  bOr8  := CByteOr8;
  bNot8 := CByteNot8;
  IF (CAnd8 # CHR(0A0H)) OR (COr8 # CHR(0FAH)) OR (CNot8 # CHR(0AAH))
    OR (ORD(CAST(CHAR, bAnd8)) # 0A0H)
    OR (ORD(CAST(CHAR, bOr8)) # 0FAH)
    OR (ORD(CAST(CHAR, bNot8)) # 0AAH) THEN
    Fail("Compile-time CONST folding (BWAND, BWOR, BWNOT)", "8-bit mismatch");
    RETURN;
  END;
  IF (CAnd16 # 0F000H) OR (COr16 # 00FF0H) OR (CNot16 # 0F00FH) THEN
    Fail("Compile-time CONST folding (BWAND, BWOR, BWNOT)", "16-bit mismatch");
    RETURN;
  END;
  IF (CAnd32 # 00F000F00H) OR (COr32 # 0FF0000FFH) OR (CNot32 # 0FF00FF00H) THEN
    Fail("Compile-time CONST folding (BWAND, BWOR, BWNOT)", "32-bit mismatch");
    RETURN;
  END;
  IF (CAnd64 # 0x0F000F00000F000F) OR (COr64 # 0x8000000000000001)
    OR (CNot64 # 0xFFFFFFFF00000000) THEN
    Fail("Compile-time CONST folding (BWAND, BWOR, BWNOT)", "64-bit mismatch");
    RETURN;
  END;
  Pass("Compile-time CONST folding (BWAND, BWOR, BWNOT)");
END TestConstFolding;

PROCEDURE TestRuntime8And16;
VAR
  a8, b8   : BYTE;
  c8       : CHAR;
  a16, b16 : CARDINAL16;
BEGIN
  a8 := CAST(BYTE, CHR(0F0H));
  b8 := CAST(BYTE, CHR(03CH));
  IF (ORD(CAST(CHAR, BWAND(a8, b8))) # 030H)
    OR (ORD(CAST(CHAR, BWAND(a8, CAST(BYTE, CHR(055H))))) # 050H)
    OR (ORD(CAST(CHAR, BWOR(a8, b8))) # 0FCH)
    OR (ORD(CAST(CHAR, BWOR(a8, CAST(BYTE, CHR(005H))))) # 0F5H)
    OR (ORD(CAST(CHAR, BWNOT(a8))) # 00FH) THEN
    Fail("Runtime 8-bit and 16-bit bitwise ops", "BYTE result mismatch");
    RETURN;
  END;

  c8 := CHR(0AAH);
  IF (ORD(BWAND(c8, CHR(00FH))) # 00AH)
    OR (ORD(BWOR(c8, CHR(005H))) # 0AFH)
    OR (ORD(BWNOT(c8)) # 055H) THEN
    Fail("Runtime 8-bit and 16-bit bitwise ops", "CHAR result mismatch");
    RETURN;
  END;

  a16 := 0FF00H; b16 := 00FF0H;
  IF (BWAND(a16, b16) # 00F00H) OR (BWAND(a16, 0A5A5H) # 0A500H)
    OR (BWOR(a16, b16) # 0FFF0H) OR (BWOR(a16, 0005AH) # 0FF5AH)
    OR (BWNOT(a16) # 000FFH) THEN
    Fail("Runtime 8-bit and 16-bit bitwise ops", "16-bit result mismatch");
    RETURN;
  END;

  Pass("Runtime 8-bit and 16-bit bitwise ops");
END TestRuntime8And16;

PROCEDURE TestRuntime32;
VAR
  a32, b32 : CARDINAL32;
  al32     : Word32Alias;
  i32      : INTEGER32;
  arr, res : Bytes4;
BEGIN
  a32 := 012345678H; b32 := 0FFFF0000H;
  al32 := 00000FFFFH;
  IF (BWAND(a32, b32) # 012340000H)
    OR (BWAND(a32, al32) # 000005678H)
    OR (BWAND(a32, 0FFH) # 078H)
    OR (BWOR(a32, b32) # 0FFFF5678H)
    OR (BWOR(a32, 0FF000000H) # 0FF345678H)
    OR (BWNOT(a32) # 0EDCBA987H) THEN
    Fail("Runtime 32-bit bitwise ops", "CARDINAL32 result mismatch");
    RETURN;
  END;

  i32 := -1;
  IF (BWAND(i32, 07FFFFFFFH) # 2147483647)
    OR (BWNOT(i32) # 0) THEN
    Fail("Runtime 32-bit bitwise ops", "INTEGER32 result mismatch");
    RETURN;
  END;

  arr[0] := CHR(0FFH); arr[1] := CHR(000H);
  arr[2] := CHR(0AAH); arr[3] := CHR(055H);
  res := BWNOT(arr);
  IF (ORD(res[0]) # 000H) OR (ORD(res[1]) # 0FFH)
    OR (ORD(res[2]) # 055H) OR (ORD(res[3]) # 0AAH) THEN
    Fail("Runtime 32-bit bitwise ops", "ARRAY [0..3] OF CHAR mismatch");
    RETURN;
  END;

  Pass("Runtime 32-bit bitwise ops");
END TestRuntime32;

PROCEDURE TestRuntime64;
VAR
  a64, b64 : CARDINAL64;
  i64      : INTEGER64;
BEGIN
  a64 := 0xFEDCBA9876543210;
  b64 := 0x0000FFFF0000FFFF;
  IF (BWAND(a64, b64) # 0x0000BA9800003210)
    OR (BWAND(a64, 0FFH) # 0x10)
    OR (BWOR(a64, b64) # 0xFEDCFFFF7654FFFF)
    OR (BWOR(a64, 1) # 0xFEDCBA9876543211)
    OR (BWNOT(a64) # 0x0123456789ABCDEF) THEN
    Fail("Runtime 64-bit bitwise ops", "CARDINAL64 result mismatch");
    RETURN;
  END;

  i64 := -1;
  IF (BWNOT(i64) # 0) OR (BWAND(i64, 07FH) # 127) THEN
    Fail("Runtime 64-bit bitwise ops", "INTEGER64 result mismatch");
    RETURN;
  END;

  Pass("Runtime 64-bit bitwise ops");
END TestRuntime64;

BEGIN
  passed := 0;
  failed := 0;
  WriteString("*** SYSTEM.BWAND / BWOR / BWNOT Tests ***");
  WriteLn;
  TestConstFolding;
  TestRuntime8And16;
  TestRuntime32;
  TestRuntime64;
  WriteLn;
  WriteString("Summary: ");
  WriteCard(passed, 1);
  WriteString(" passed, ");
  WriteCard(failed, 1);
  WriteString(" failed, ");
  WriteCard(passed + failed, 1);
  WriteString(" total.");
  WriteLn;
END TestBitOps.

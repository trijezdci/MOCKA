MODULE TestOpenAOCAssign;

(* Tests for Open ARRAY OF CHAR Parameter Assignmemt *)

FROM InOut IMPORT WriteString, WriteLn;
FROM SysLib IMPORT exit;
FROM Strings IMPORT StrEq;

PROCEDURE SetLiteral ( VAR dst : ARRAY OF CHAR );
BEGIN
  dst := "Hello"
END SetLiteral;

PROCEDURE SetSingleChar ( VAR dst : ARRAY OF CHAR );
BEGIN
  dst := 'X'
END SetSingleChar;

PROCEDURE SetEmpty ( VAR dst : ARRAY OF CHAR );
BEGIN
  dst := ""
END SetEmpty;

PROCEDURE CopyOpenToOpen ( src : ARRAY OF CHAR; VAR dst : ARRAY OF CHAR );
BEGIN
  dst := src
END CopyOpenToOpen;

PROCEDURE CopyOpenToFixed ( src : ARRAY OF CHAR; VAR ok : BOOLEAN );
VAR
  exact : ARRAY [0..4] OF CHAR;
  small : ARRAY [0..2] OF CHAR;
  large : ARRAY [0..9] OF CHAR;
BEGIN
  exact := src;
  small := src;
  large := src;
  IF (exact[0] # 'H') OR (exact[4] # 'o') THEN
    ok := FALSE
  END; (* IF *)
  IF (small[0] # 'H') OR (small[1] # 'e') OR (small[2] # 'l') THEN
    ok := FALSE
  END; (* IF *)
  IF NOT StrEq(large, "Hello") THEN
     ok := FALSE
  END (* IF *)
END CopyOpenToFixed;

VAR
  buf : ARRAY [0..15] OF CHAR;
  fixedSrc : ARRAY [0..7] OF CHAR;
  tiny : ARRAY [0..2] OF CHAR;
  ok : BOOLEAN;

BEGIN
  WriteString("*** Open AOC Assignment Test ***"); WriteLn;
  ok := TRUE;

  SetLiteral(buf);
  IF NOT StrEq(buf, "Hello") THEN ok := FALSE END;

  SetSingleChar(buf);
  IF NOT StrEq(buf, "X") THEN ok := FALSE END;

  SetEmpty(buf);
  IF buf[0] # CHR(0) THEN ok := FALSE END;

  fixedSrc := "World";
  CopyOpenToOpen(fixedSrc, buf);
  IF NOT StrEq(buf, "World") THEN ok := FALSE END;

  (* test truncation when VAR dst is shorter than source *)
  SetLiteral(tiny);
  IF (tiny[0] # 'H') OR (tiny[1] # 'e') OR (tiny[2] # 'l') THEN
    ok := FALSE
  END; (* IF *)

  SetLiteral(buf);
  CopyOpenToFixed(buf, ok);

  IF ok THEN
    WriteString(" passed."); WriteLn;
    exit(0)
  ELSE
    WriteString(" failed."); WriteLn;
    exit(1)
  END (* IF *)
END TestOpenAOCAssign.

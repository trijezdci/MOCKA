MODULE FloatTruncTest;

(* Tests deprecation message for FLOAT and TRUNC *)

CONST
  CF = FLOAT(42);
  CT = TRUNC(3.14);
VAR
  c : CARDINAL32;
  r : REAL;
BEGIN
  c := 7;
  r := FLOAT(c);
  c := TRUNC(r);
END FloatTruncTest.

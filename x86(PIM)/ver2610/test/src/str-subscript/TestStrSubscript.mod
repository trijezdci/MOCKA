MODULE TestStrSubscript;

(* Tests for String Constant Subscripts *)

FROM InOut IMPORT WriteString, WriteLn;
FROM SysLib IMPORT exit;

CONST
  Str = "Hello";
  Single = "X";

VAR
  n : CARDINAL;
  passed : BOOLEAN;
BEGIN
  WriteString("*** String Constant Subscript Test ***"); WriteLn;
  
  passed := (Str[0] = 'H') AND (Str[4] = 'o') AND (Single[0] = 'X');

  CASE Str[1] OF
    'e' : (* expected *)
  ELSE
    passed := FALSE
  END;
  
  n := 2;
  IF Str[n] # 'l' THEN passed := FALSE END;
  n := 4;
  IF Str[n] # 'o' THEN passed := FALSE END;
  
  IF passed THEN
    WriteString(" passed."); WriteLn;
    exit(0)
  ELSE
    WriteString(" failed."); WriteLn;
    exit(1)
  END
END TestStrSubscript.

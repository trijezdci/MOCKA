IMPLEMENTATION MODULE miscc;

FROM SYSTEM IMPORT ADDRESS;
FROM SysLib IMPORT Stat, stat, timeT;

PROCEDURE getmtime(path: ADDRESS): timeT;
VAR
  buf : Stat;
BEGIN
  IF stat(path, buf) # 0 THEN
    RETURN 0;
  ELSE
    RETURN buf.stMtime;
  END; (* IF *)
END getmtime;

END miscc.

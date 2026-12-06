MODULE TestEnumExpUnqual;
FROM Foo IMPORT Status;
VAR s : Status;
BEGIN
  s := Failure;
END TestEnumExpUnqual.

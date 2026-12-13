(*!m2pim+mocka*)

(* ------------------------------------------------------------------------ *
 * MOCKA Modula-2 Compiler System, Version 1807                             *
 *                                                                          *
 * Copyright (C) 1988-2000 by                                               *
 *  GMD Gesellschaft fuer Mathematik und Datenverarbeitung,                 *
 *  Ehemalige GMD Forschungsstelle an der Uni Karlsruhe;                    *
 *  [EN] German National Research Center for Computer Science,              *
 *  Former GMD Research Lab at the University of Karlsruhe.                 *
 *                                                                          *
 * Copyright (C) 2001-2018 by                                               *
 *  Fraunhofer-Gesellschaft zur Foerderung der angewandten Forschung;       *
 *  [EN] Fraunhofer Society for the Advancement of Applied Research.        *
 * ------------------------------------------------------------------------ *)

(* BK Nov 2026 : removed synonyms and octals *)

MODULE Unlister;

FROM Arguments IMPORT
  ArgTable, GetArgs;
FROM ByteIO IMPORT
  File, GetByte, PutByte, OpenInput, OpenOutput, Close, Done, EOF;
FROM InOut IMPORT
  WriteString, WriteLn;
FROM Strings IMPORT
  Assign, Append;
CONST
  MaxFilenameLength = 1024;


PROCEDURE StripListing (VAR sourcefilename: ARRAY OF CHAR;
                        VAR listfilename: ARRAY OF CHAR);
VAR
  ListFile, SourceFile: File;
  ch: CHAR;
BEGIN
  OpenInput (ListFile, listfilename);
  IF NOT Done() THEN
    WriteString ("Unlister: Cannot read file '");
    WriteString (listfilename);
    WriteString ("'."); WriteLn;
    RETURN
  END;
  OpenOutput (SourceFile, sourcefilename);
  IF NOT Done() THEN
    WriteString ("Unlister: Cannot write file '");
    WriteString (sourcefilename);
    WriteString ("'."); WriteLn;
    RETURN
  END;
  WHILE NOT EOF (ListFile) DO
    GetByte (ListFile, ch);
    IF ch = '@' THEN (* skip line *)
      WHILE (ch # CHR(10)) AND (NOT EOF (ListFile)) DO 
        GetByte (ListFile, ch)
      END
    ELSE (* copy line *)
      PutByte (SourceFile, ch);
      WHILE (ch # CHR(10)) AND (NOT EOF (ListFile)) DO
        GetByte (ListFile, ch);
        PutByte(SourceFile, ch)
      END
    END
  END;
  Close (ListFile);
  Close (SourceFile)
END StripListing;


VAR
  argc: SHORTCARD; argv: ArgTable;
  listfilename: ARRAY [0..MaxFilenameLength] OF CHAR;
BEGIN
  GetArgs (argc, argv);
  IF (argc < 2) OR (argc > 3) THEN
    WriteString ("USAGE Unlister src [list]"); WriteLn
  ELSE
    IF argc>2 THEN
      Assign (listfilename, argv^[2]^)
    ELSE
      Assign (listfilename, "LISTING")
    END;
    StripListing (argv^[1]^,listfilename)
  END
END Unlister.

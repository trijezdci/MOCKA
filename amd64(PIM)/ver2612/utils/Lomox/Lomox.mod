(*!m2pim+mocka*)
MODULE Lomox;

(* MOCKA LOcal MOdule eXtractor *)

FROM SYSTEM IMPORT BYTE;
FROM Arguments IMPORT GetArgs;
FROM BinaryIO IMPORT File, OpenOutput, Close, PutByte, Done;
FROM InOut IMPORT WriteString, WriteLn;
FROM Strings IMPORT Assign, Append;
FROM LomoxLexer IMPORT
  MaxTokLen, NUL, LF, TokKind, Token, SrcBuf,
  LoadAndBackup, InitLexer, NextToken, StrEqual;

CONST
  MaxIdLen      = 128;
  MaxDecls      = 512;
  MaxLocalMods  = 64;
  MaxImports    = 256;
  MaxExports    = 256;
  MaxSections   = 128;

TYPE
  IdentStr = ARRAY [0 .. MaxIdLen - 1] OF CHAR;

  DeclKind = (dkConst, dkType, dkVar, dkProc);

  DeclNode = RECORD
    name         : IdentStr;
    kind         : DeclKind;
    startPos     : CARDINAL;
    endPos       : CARDINAL;
    hdrEndPos    : CARDINAL;
    hoistedToM0  : BOOLEAN;
    exported     : BOOLEAN;
    usedCount    : CARDINAL;
    usedIds      : ARRAY [0 .. 63] OF IdentStr;
  END; (* RECORD *)

  SectionSpan = RECORD
    kind    : DeclKind;
    kwStart : CARDINAL;
    kwEnd   : CARDINAL;
    firstId : CARDINAL;
    lastId  : CARDINAL;
  END; (* RECORD *)

  ImportItem = RECORD
    fromMod   : IdentStr;
    ident     : IdentStr;
    isHostObj : BOOLEAN;
    startPos  : CARDINAL;
    endPos    : CARDINAL;
  END; (* RECORD *)

  LocalModNode = RECORD
    name           : IdentStr;
    startPos       : CARDINAL;
    endPos         : CARDINAL;
    importStart    : CARDINAL;
    importEnd      : CARDINAL;
    qualified      : BOOLEAN;
    exportCount    : CARDINAL;
    exports        : ARRAY [0 .. MaxExports - 1] OF IdentStr;
    importCount    : CARDINAL;
    imports        : ARRAY [0 .. MaxImports - 1] OF ImportItem;
    declCount      : CARDINAL;
    decls          : ARRAY [0 .. MaxDecls - 1] OF DeclNode;
    bodyStart      : CARDINAL;
    bodyEnd        : CARDINAL;
    usesM0         : BOOLEAN;
    defUsesM0      : BOOLEAN;
  END; (* RECORD *)

  HostModInfo = RECORD
    name           : IdentStr;
    isImpl         : BOOLEAN;
    headerEndPos   : CARDINAL;
    importEndPos   : CARDINAL;
    importCount    : CARDINAL;
    imports        : ARRAY [0 .. MaxImports - 1] OF ImportItem;
    sectionCount   : CARDINAL;
    sections       : ARRAY [0 .. MaxSections - 1] OF SectionSpan;
    declCount      : CARDINAL;
    decls          : ARRAY [0 .. MaxDecls - 1] OF DeclNode;
    localCount     : CARDINAL;
    locals         : ARRAY [0 .. MaxLocalMods - 1] OF LocalModNode;
    hasM0          : BOOLEAN;
  END; (* RECORD *)

VAR
  srcBuf              : SrcBuf;
  srcLen              : CARDINAL;
  host                : HostModInfo;
  curTok              : Token;
  prevEndPos          : CARDINAL;
  pendingCommentStart : CARDINAL;
  hasPendingComment   : BOOLEAN;

(* --- Low-Level Output & String Helpers --- *)

PROCEDURE EmitBufSlice(
  VAR f    : File;
  startPos : CARDINAL;
  endPos   : CARDINAL);
VAR
  i : CARDINAL;
BEGIN
  i := startPos;
  WHILE (i < endPos) AND (i < srcLen) DO
    PutByte(f, BYTE(srcBuf^[i]));
    INC(i);
  END; (* WHILE *)
END EmitBufSlice;

PROCEDURE EmitStr(VAR f : File; s : ARRAY OF CHAR);
VAR
  i : CARDINAL;
BEGIN
  i := 0;
  WHILE (i <= HIGH(s)) AND (s[i] # NUL) DO
    PutByte(f, BYTE(s[i]));
    INC(i);
  END; (* WHILE *)
END EmitStr;

PROCEDURE EmitLn(VAR f : File);
BEGIN
  PutByte(f, BYTE(LF));
END EmitLn;

PROCEDURE CopyIdent(VAR dst : IdentStr; VAR src : ARRAY OF CHAR);
VAR
  i : CARDINAL;
BEGIN
  i := 0;
  WHILE (i < MaxIdLen - 1) AND (i <= HIGH(src)) AND (src[i] # NUL) DO
    dst[i] := src[i];
    INC(i);
  END; (* WHILE *)
  dst[i] := NUL;
END CopyIdent;

PROCEDURE BuildFileName(
  VAR outName : ARRAY OF CHAR;
  part1, part2, ext : ARRAY OF CHAR);
BEGIN
  Assign(outName, part1);
  IF part2[0] # NUL THEN
    Append(outName, ".");
    Append(outName, part2);
  END; (* IF *)
  Append(outName, ext);
END BuildFileName;

(* --- Parser Token & Section Helpers --- *)

PROCEDURE Advance;
BEGIN
  IF curTok.kind # tkEOF THEN
    prevEndPos := curTok.endPos;
  END; (* IF *)
  hasPendingComment := FALSE;
  LOOP
    NextToken(curTok);
    IF curTok.kind = tkComment THEN
      IF NOT hasPendingComment THEN
        pendingCommentStart := curTok.startPos;
        hasPendingComment := TRUE;
      END; (* IF *)
    ELSE
      EXIT;
    END; (* IF *)
  END; (* LOOP *)
END Advance;

PROCEDURE DeclStartPos() : CARDINAL;
BEGIN
  IF hasPendingComment THEN
    RETURN pendingCommentStart;
  ELSE
    RETURN curTok.startPos;
  END; (* IF *)
END DeclStartPos;

PROCEDURE IsKw(kw : ARRAY OF CHAR) : BOOLEAN;
BEGIN
  RETURN (curTok.kind = tkKeyword) AND StrEqual(curTok.text, kw);
END IsKw;

PROCEDURE RecordUsedIdent(VAR d : DeclNode; VAR id : ARRAY OF CHAR);
VAR
  i : CARDINAL;
BEGIN
  IF d.usedCount >= 64 THEN
    RETURN;
  END; (* IF *)
  FOR i := 0 TO d.usedCount - 1 DO
    IF StrEqual(d.usedIds[i], id) THEN
      RETURN;
    END; (* IF *)
  END; (* FOR *)
  CopyIdent(d.usedIds[d.usedCount], id);
  INC(d.usedCount);
END RecordUsedIdent;

PROCEDURE RecordSection(
  VAR secs     : ARRAY OF SectionSpan;
  VAR secCount : CARDINAL;
  kind         : DeclKind;
  kwStart      : CARDINAL;
  kwEnd        : CARDINAL;
  firstDecl    : CARDINAL;
  lastDecl     : CARDINAL);
BEGIN
  IF (secCount < MaxSections) AND (lastDecl > firstDecl) THEN
    secs[secCount].kind := kind;
    secs[secCount].kwStart := kwStart;
    secs[secCount].kwEnd := kwEnd;
    secs[secCount].firstId := firstDecl;
    secs[secCount].lastId := lastDecl;
    INC(secCount);
  END; (* IF *)
END RecordSection;

PROCEDURE SkipBalanced(
  openKind, closeKind : TokKind;
  recordIds           : BOOLEAN;
  VAR targetDecl      : DeclNode);
VAR
  depth : CARDINAL;
BEGIN
  depth := 1;
  Advance;
  WHILE (curTok.kind # tkEOF) AND (depth > 0) DO
    IF curTok.kind = openKind THEN
      INC(depth);
    ELSIF curTok.kind = closeKind THEN
      DEC(depth);
    ELSIF recordIds AND (curTok.kind = tkIdent) THEN
      RecordUsedIdent(targetDecl, curTok.text);
    END; (* IF *)
    Advance;
  END; (* WHILE *)
END SkipBalanced;

PROCEDURE ParseTypeSpec(recordIds : BOOLEAN; VAR targetDecl : DeclNode);
VAR
  recDepth : CARDINAL;
BEGIN
  recDepth := 0;
  WHILE curTok.kind # tkEOF DO
    IF IsKw("RECORD") OR IsKw("CASE") THEN
      INC(recDepth);
      Advance;
    ELSIF IsKw("END") THEN
      IF recDepth > 0 THEN
        DEC(recDepth);
        Advance;
      ELSE
        EXIT;
      END; (* IF *)
    ELSIF (curTok.kind = tkSemi) AND (recDepth = 0) THEN
      Advance;
      EXIT;
    ELSE
      IF recordIds AND (curTok.kind = tkIdent) THEN
        RecordUsedIdent(targetDecl, curTok.text);
      END; (* IF *)
      Advance;
    END; (* IF *)
  END; (* WHILE *)
END ParseTypeSpec;

PROCEDURE ParseImportClause(
  VAR items : ARRAY OF ImportItem;
  VAR count : CARDINAL);
VAR
  fromMod : IdentStr;
  stPos   : CARDINAL;
BEGIN
  stPos := DeclStartPos();
  fromMod[0] := NUL;
  IF IsKw("FROM") THEN
    Advance;
    IF curTok.kind = tkIdent THEN
      CopyIdent(fromMod, curTok.text);
      Advance;
    END; (* IF *)
  END; (* IF *)

  IF IsKw("IMPORT") THEN
    Advance;
    LOOP
      IF curTok.kind = tkIdent THEN
        IF count < MaxImports THEN
          CopyIdent(items[count].fromMod, fromMod);
          CopyIdent(items[count].ident, curTok.text);
          items[count].isHostObj := FALSE;
          items[count].startPos := stPos;
          items[count].endPos := curTok.endPos;
          INC(count);
        END; (* IF *)
        Advance;
      END; (* IF *)
      IF curTok.kind = tkComma THEN
        Advance;
      ELSE
        EXIT;
      END; (* IF *)
    END; (* LOOP *)
    IF curTok.kind = tkSemi THEN
      IF count > 0 THEN
        items[count - 1].endPos := curTok.endPos;
      END; (* IF *)
      Advance;
    END; (* IF *)
  END; (* IF *)
END ParseImportClause;

PROCEDURE ParseConstSection(
  VAR decls : ARRAY OF DeclNode;
  VAR count : CARDINAL);
VAR
  idx : CARDINAL;
BEGIN
  Advance;
  WHILE curTok.kind = tkIdent DO
    IF count < MaxDecls THEN
      idx := count;
      INC(count);
      CopyIdent(decls[idx].name, curTok.text);
      decls[idx].kind := dkConst;
      decls[idx].startPos := DeclStartPos();
      decls[idx].hoistedToM0 := FALSE;
      decls[idx].exported := FALSE;
      decls[idx].usedCount := 0;
      Advance;
      WHILE (curTok.kind # tkEOF) AND (curTok.kind # tkSemi) DO
        IF curTok.kind = tkIdent THEN
          RecordUsedIdent(decls[idx], curTok.text);
        END; (* IF *)
        Advance;
      END; (* WHILE *)
      IF curTok.kind = tkSemi THEN
        Advance;
      END; (* IF *)
      decls[idx].endPos := prevEndPos;
      decls[idx].hdrEndPos := prevEndPos;
    ELSE
      WHILE (curTok.kind # tkEOF) AND (curTok.kind # tkSemi) DO
        Advance;
      END; (* WHILE *)
      IF curTok.kind = tkSemi THEN
        Advance;
      END; (* IF *)
    END; (* IF *)
  END; (* WHILE *)
END ParseConstSection;

PROCEDURE ParseTypeSection(
  VAR decls : ARRAY OF DeclNode;
  VAR count : CARDINAL);
VAR
  idx : CARDINAL;
BEGIN
  Advance;
  WHILE curTok.kind = tkIdent DO
    IF count < MaxDecls THEN
      idx := count;
      INC(count);
      CopyIdent(decls[idx].name, curTok.text);
      decls[idx].kind := dkType;
      decls[idx].startPos := DeclStartPos();
      decls[idx].hoistedToM0 := FALSE;
      decls[idx].exported := FALSE;
      decls[idx].usedCount := 0;
      Advance;
      IF curTok.kind = tkOp THEN
        Advance;
      END; (* IF *)
      ParseTypeSpec(TRUE, decls[idx]);
      decls[idx].endPos := prevEndPos;
      decls[idx].hdrEndPos := prevEndPos;
    ELSE
      Advance;
      ParseTypeSpec(FALSE, decls[0]);
    END; (* IF *)
  END; (* WHILE *)
END ParseTypeSection;

PROCEDURE ParseVarSection(
  VAR decls : ARRAY OF DeclNode;
  VAR count : CARDINAL);
VAR
  firstIdx, lastIdx, k : CARDINAL;
  stPos                : CARDINAL;
BEGIN
  Advance;
  WHILE curTok.kind = tkIdent DO
    stPos := DeclStartPos();
    firstIdx := count;
    LOOP
      IF curTok.kind = tkIdent THEN
        IF count < MaxDecls THEN
          CopyIdent(decls[count].name, curTok.text);
          decls[count].kind := dkVar;
          decls[count].startPos := stPos;
          decls[count].hoistedToM0 := FALSE;
          decls[count].exported := FALSE;
          decls[count].usedCount := 0;
          INC(count);
        END; (* IF *)
        Advance;
      END; (* IF *)
      IF curTok.kind = tkComma THEN
        Advance;
      ELSE
        EXIT;
      END; (* IF *)
    END; (* LOOP *)
    lastIdx := count;
    IF curTok.kind = tkColon THEN
      Advance;
    END; (* IF *)
    IF firstIdx < lastIdx THEN
      ParseTypeSpec(TRUE, decls[firstIdx]);
      FOR k := firstIdx TO lastIdx - 1 DO
        decls[k].endPos := prevEndPos;
        decls[k].hdrEndPos := prevEndPos;
        decls[k].usedCount := decls[firstIdx].usedCount;
        decls[k].usedIds := decls[firstIdx].usedIds;
      END; (* FOR *)
    ELSE
      ParseTypeSpec(FALSE, decls[0]);
    END; (* IF *)
  END; (* WHILE *)
END ParseVarSection;

(* --- Procedure/Module Parsing & Dependency Resolution --- *)

PROCEDURE SkipProcedureBody(
  VAR procName : IdentStr;
  recordIds    : BOOLEAN;
  VAR decl     : DeclNode);
VAR
  blockDepth : CARDINAL;
BEGIN
  blockDepth := 0;
  WHILE curTok.kind # tkEOF DO
    IF IsKw("PROCEDURE") OR IsKw("MODULE") THEN
      Advance;
      IF curTok.kind = tkIdent THEN
        Advance;
      END; (* IF *)
      WHILE (curTok.kind # tkEOF) AND (curTok.kind # tkSemi) DO
        IF curTok.kind = tkLParen THEN
          SkipBalanced(tkLParen, tkRParen, recordIds, decl);
        ELSE
          Advance;
        END; (* IF *)
      END; (* WHILE *)
      IF curTok.kind = tkSemi THEN
        Advance;
      END; (* IF *)
      SkipProcedureBody(procName, recordIds, decl);
    ELSIF IsKw("BEGIN") OR IsKw("IF") OR IsKw("CASE")
          OR IsKw("WHILE") OR IsKw("REPEAT") OR IsKw("LOOP")
          OR IsKw("FOR") OR IsKw("WITH") THEN
      IF IsKw("REPEAT") THEN
        Advance;
      ELSE
        INC(blockDepth);
        Advance;
      END; (* IF *)
    ELSIF IsKw("END") THEN
      Advance;
      IF blockDepth > 0 THEN
        DEC(blockDepth);
      END; (* IF *)
      IF (blockDepth = 0) AND (curTok.kind = tkIdent) THEN
        Advance;
        IF curTok.kind = tkSemi THEN
          Advance;
        END; (* IF *)
        EXIT;
      END; (* IF *)
    ELSE
      IF recordIds AND (curTok.kind = tkIdent) THEN
        RecordUsedIdent(decl, curTok.text);
      END; (* IF *)
      Advance;
    END; (* IF *)
  END; (* WHILE *)
END SkipProcedureBody;

PROCEDURE ParseProcedure(
  VAR decls : ARRAY OF DeclNode;
  VAR count : CARDINAL);
VAR
  idx       : CARDINAL;
  procName  : IdentStr;
  isForward : BOOLEAN;
BEGIN
  IF count >= MaxDecls THEN
    Advance;
    RETURN;
  END; (* IF *)
  idx := count;
  INC(count);
  decls[idx].kind := dkProc;
  decls[idx].startPos := DeclStartPos();
  decls[idx].hoistedToM0 := FALSE;
  decls[idx].exported := FALSE;
  decls[idx].usedCount := 0;

  Advance;
  isForward := FALSE;
  IF curTok.kind = tkCaret THEN
    isForward := TRUE;
    Advance;
  END; (* IF *)

  IF curTok.kind = tkIdent THEN
    CopyIdent(procName, curTok.text);
    CopyIdent(decls[idx].name, curTok.text);
    Advance;
  END; (* IF *)

  IF curTok.kind = tkLParen THEN
    SkipBalanced(tkLParen, tkRParen, TRUE, decls[idx]);
  END; (* IF *)
  IF curTok.kind = tkColon THEN
    Advance;
    IF curTok.kind = tkIdent THEN
      RecordUsedIdent(decls[idx], curTok.text);
      Advance;
      IF curTok.kind = tkDot THEN
        Advance;
        IF curTok.kind = tkIdent THEN
          RecordUsedIdent(decls[idx], curTok.text);
          Advance;
        END; (* IF *)
      END; (* IF *)
    END; (* IF *)
  END; (* IF *)
  IF curTok.kind = tkSemi THEN
    Advance;
  END; (* IF *)
  decls[idx].hdrEndPos := prevEndPos;

  IF NOT isForward THEN
    SkipProcedureBody(procName, TRUE, decls[idx]);
  END; (* IF *)
  decls[idx].endPos := prevEndPos;
END ParseProcedure;

PROCEDURE ParseLocalModule(VAR loc : LocalModNode);
VAR
  dummyDecl : DeclNode;
BEGIN
  loc.startPos := DeclStartPos();
  loc.qualified := FALSE;
  loc.exportCount := 0;
  loc.importCount := 0;
  loc.declCount := 0;
  loc.usesM0 := FALSE;
  loc.defUsesM0 := FALSE;

  Advance;
  IF curTok.kind = tkIdent THEN
    CopyIdent(loc.name, curTok.text);
    Advance;
  END; (* IF *)
  IF curTok.kind = tkLBrack THEN
    SkipBalanced(tkLBrack, tkRBrack, FALSE, dummyDecl);
  END; (* IF *)
  IF curTok.kind = tkSemi THEN
    Advance;
  END; (* IF *)

  loc.importStart := curTok.startPos;

  WHILE IsKw("FROM") OR IsKw("IMPORT") OR IsKw("EXPORT") DO
    IF IsKw("FROM") OR IsKw("IMPORT") THEN
      ParseImportClause(loc.imports, loc.importCount);
    ELSIF IsKw("EXPORT") THEN
      Advance;
      IF IsKw("QUALIFIED") THEN
        loc.qualified := TRUE;
        Advance;
      END; (* IF *)
      LOOP
        IF curTok.kind = tkIdent THEN
          IF loc.exportCount < MaxExports THEN
            CopyIdent(loc.exports[loc.exportCount], curTok.text);
            INC(loc.exportCount);
          END; (* IF *)
          Advance;
        END; (* IF *)
        IF curTok.kind = tkComma THEN
          Advance;
        ELSE
          EXIT;
        END; (* IF *)
      END; (* LOOP *)
      IF curTok.kind = tkSemi THEN
        Advance;
      END; (* IF *)
    END; (* IF *)
  END; (* WHILE *)

  loc.importEnd := prevEndPos;

  WHILE (curTok.kind # tkEOF) AND NOT IsKw("BEGIN") AND NOT IsKw("END") DO
    IF IsKw("CONST") THEN
      ParseConstSection(loc.decls, loc.declCount);
    ELSIF IsKw("TYPE") THEN
      ParseTypeSection(loc.decls, loc.declCount);
    ELSIF IsKw("VAR") THEN
      ParseVarSection(loc.decls, loc.declCount);
    ELSIF IsKw("PROCEDURE") THEN
      ParseProcedure(loc.decls, loc.declCount);
    ELSIF IsKw("MODULE") THEN
      Advance;
      IF curTok.kind = tkIdent THEN
        CopyIdent(dummyDecl.name, curTok.text);
        Advance;
      END; (* IF *)
      WHILE (curTok.kind # tkEOF) AND (curTok.kind # tkSemi) DO
        Advance;
      END; (* WHILE *)
      IF curTok.kind = tkSemi THEN
        Advance;
      END; (* IF *)
      SkipProcedureBody(dummyDecl.name, FALSE, dummyDecl);
    ELSE
      Advance;
    END; (* IF *)
  END; (* WHILE *)

  loc.bodyStart := curTok.startPos;
  SkipProcedureBody(loc.name, FALSE, dummyDecl);
  loc.bodyEnd := prevEndPos;
  loc.endPos := prevEndPos;
END ParseLocalModule;

PROCEDURE ParseHostModule;
VAR
  dummyDecl              : DeclNode;
  secStart, secEnd, firstD : CARDINAL;
BEGIN
  host.declCount := 0;
  host.localCount := 0;
  host.importCount := 0;
  host.sectionCount := 0;
  host.hasM0 := FALSE;
  host.isImpl := FALSE;

  InitLexer(srcBuf, srcLen);
  curTok.kind := tkSemi;
  prevEndPos := 0;
  Advance;

  IF IsKw("IMPLEMENTATION") THEN
    host.isImpl := TRUE;
    Advance;
  END; (* IF *)

  IF IsKw("MODULE") THEN
    Advance;
    IF curTok.kind = tkIdent THEN
      CopyIdent(host.name, curTok.text);
      Advance;
    END; (* IF *)
    IF curTok.kind = tkLBrack THEN
      SkipBalanced(tkLBrack, tkRBrack, FALSE, dummyDecl);
    END; (* IF *)
    IF curTok.kind = tkSemi THEN
      Advance;
    END; (* IF *)
  END; (* IF *)

  host.headerEndPos := prevEndPos;
  host.importEndPos := prevEndPos;

  WHILE IsKw("FROM") OR IsKw("IMPORT") DO
    ParseImportClause(host.imports, host.importCount);
    host.importEndPos := prevEndPos;
  END; (* WHILE *)

  WHILE (curTok.kind # tkEOF) AND NOT IsKw("BEGIN") AND NOT IsKw("END") DO
    IF IsKw("CONST") THEN
      secStart := DeclStartPos();
      secEnd := curTok.endPos;
      firstD := host.declCount;
      ParseConstSection(host.decls, host.declCount);
      RecordSection(host.sections, host.sectionCount,
                    dkConst, secStart, secEnd, firstD, host.declCount);
    ELSIF IsKw("TYPE") THEN
      secStart := DeclStartPos();
      secEnd := curTok.endPos;
      firstD := host.declCount;
      ParseTypeSection(host.decls, host.declCount);
      RecordSection(host.sections, host.sectionCount,
                    dkType, secStart, secEnd, firstD, host.declCount);
    ELSIF IsKw("VAR") THEN
      secStart := DeclStartPos();
      secEnd := curTok.endPos;
      firstD := host.declCount;
      ParseVarSection(host.decls, host.declCount);
      RecordSection(host.sections, host.sectionCount,
                    dkVar, secStart, secEnd, firstD, host.declCount);
    ELSIF IsKw("PROCEDURE") THEN
      ParseProcedure(host.decls, host.declCount);
    ELSIF IsKw("MODULE") THEN
      IF host.localCount < MaxLocalMods THEN
        ParseLocalModule(host.locals[host.localCount]);
        INC(host.localCount);
      ELSE
        Advance;
      END; (* IF *)
    ELSE
      Advance;
    END; (* IF *)
  END; (* WHILE *)
END ParseHostModule;

PROCEDURE FindDecl(
  VAR decls : ARRAY OF DeclNode;
  count     : CARDINAL;
  VAR name  : ARRAY OF CHAR) : INTEGER;
VAR
  i : CARDINAL;
BEGIN
  IF count = 0 THEN
    RETURN -1;
  END; (* IF *)
  FOR i := 0 TO count - 1 DO
    IF StrEqual(decls[i].name, name) THEN
      RETURN INTEGER(i);
    END; (* IF *)
  END; (* FOR *)
  RETURN -1;
END FindDecl;

PROCEDURE IsExportedName(
  VAR loc  : LocalModNode;
  VAR name : ARRAY OF CHAR) : BOOLEAN;
VAR
  i : CARDINAL;
BEGIN
  IF loc.exportCount = 0 THEN
    RETURN FALSE;
  END; (* IF *)
  FOR i := 0 TO loc.exportCount - 1 DO
    IF StrEqual(loc.exports[i], name) THEN
      RETURN TRUE;
    END; (* IF *)
  END; (* FOR *)
  RETURN FALSE;
END IsExportedName;

PROCEDURE ResolveDependencies;
VAR
  li, ii, di, ui : CARDINAL;
  idx            : INTEGER;
  changed        : BOOLEAN;
BEGIN
  host.hasM0 := FALSE;

  IF host.localCount > 0 THEN
    FOR li := 0 TO host.localCount - 1 DO
      IF host.locals[li].importCount > 0 THEN
        FOR ii := 0 TO host.locals[li].importCount - 1 DO
          IF host.locals[li].imports[ii].fromMod[0] = NUL THEN
            idx := FindDecl(host.decls, host.declCount,
                            host.locals[li].imports[ii].ident);
            IF idx >= 0 THEN
              host.locals[li].imports[ii].isHostObj := TRUE;
              host.locals[li].usesM0 := TRUE;
              host.decls[idx].hoistedToM0 := TRUE;
              host.hasM0 := TRUE;
            END; (* IF *)
          END; (* IF *)
        END; (* FOR *)
      END; (* IF *)
    END; (* FOR *)
  END; (* IF *)

  IF host.hasM0 AND (host.declCount > 0) THEN
    REPEAT
      changed := FALSE;
      FOR di := 0 TO host.declCount - 1 DO
        IF host.decls[di].hoistedToM0 AND (host.decls[di].usedCount > 0) THEN
          FOR ui := 0 TO host.decls[di].usedCount - 1 DO
            idx := FindDecl(host.decls, host.declCount,
                            host.decls[di].usedIds[ui]);
            IF (idx >= 0) AND NOT host.decls[idx].hoistedToM0 THEN
              host.decls[idx].hoistedToM0 := TRUE;
              changed := TRUE;
            END; (* IF *)
          END; (* FOR *)
        END; (* IF *)
      END; (* FOR *)
    UNTIL NOT changed;
  END; (* IF *)

  IF host.localCount > 0 THEN
    FOR li := 0 TO host.localCount - 1 DO
      IF host.locals[li].declCount > 0 THEN
        FOR di := 0 TO host.locals[li].declCount - 1 DO
          IF IsExportedName(host.locals[li], host.locals[li].decls[di].name) THEN
            host.locals[li].decls[di].exported := TRUE;
            IF host.hasM0 AND (host.locals[li].decls[di].usedCount > 0) THEN
              FOR ui := 0 TO host.locals[li].decls[di].usedCount - 1 DO
                idx := FindDecl(host.decls, host.declCount,
                                host.locals[li].decls[di].usedIds[ui]);
                IF (idx >= 0) AND host.decls[idx].hoistedToM0 THEN
                  host.locals[li].defUsesM0 := TRUE;
                END; (* IF *)
              END; (* FOR *)
            END; (* IF *)
          END; (* IF *)
        END; (* FOR *)
      END; (* IF *)
    END; (* FOR *)
  END; (* IF *)
END ResolveDependencies;

(* --- Code Emitters for M0 & Local Modules --- *)

PROCEDURE IsUsedByHoisted(VAR id : ARRAY OF CHAR) : BOOLEAN;
VAR
  di, ui : CARDINAL;
BEGIN
  IF host.declCount = 0 THEN
    RETURN FALSE;
  END; (* IF *)
  FOR di := 0 TO host.declCount - 1 DO
    IF host.decls[di].hoistedToM0 AND (host.decls[di].usedCount > 0) THEN
      FOR ui := 0 TO host.decls[di].usedCount - 1 DO
        IF StrEqual(host.decls[di].usedIds[ui], id) THEN
          RETURN TRUE;
        END; (* IF *)
      END; (* FOR *)
    END; (* IF *)
  END; (* FOR *)
  RETURN FALSE;
END IsUsedByHoisted;

PROCEDURE EmitFilteredM0Imports(VAR f : File);
VAR
  i      : CARDINAL;
  needed : BOOLEAN;
BEGIN
  IF host.importCount = 0 THEN
    RETURN;
  END; (* IF *)
  FOR i := 0 TO host.importCount - 1 DO
    needed := IsUsedByHoisted(host.imports[i].ident);
    IF (NOT needed) AND (host.imports[i].fromMod[0] # NUL) THEN
      needed := IsUsedByHoisted(host.imports[i].fromMod);
    END; (* IF *)
    IF needed THEN
      IF host.imports[i].fromMod[0] # NUL THEN
        EmitStr(f, "FROM ");
        EmitStr(f, host.imports[i].fromMod);
        EmitStr(f, " IMPORT ");
        EmitStr(f, host.imports[i].ident);
        EmitStr(f, ";");
        EmitLn(f);
      ELSE
        EmitStr(f, "IMPORT ");
        EmitStr(f, host.imports[i].ident);
        EmitStr(f, ";");
        EmitLn(f);
      END; (* IF *)
    END; (* IF *)
  END; (* FOR *)
END EmitFilteredM0Imports;

PROCEDURE EmitHoistedSection(
  VAR f    : File;
  kind     : DeclKind;
  kwHeader : ARRAY OF CHAR;
  hdrOnly  : BOOLEAN);
VAR
  i          : CARDINAL;
  anyEmitted : BOOLEAN;
BEGIN
  IF host.declCount = 0 THEN
    RETURN;
  END; (* IF *)
  anyEmitted := FALSE;
  FOR i := 0 TO host.declCount - 1 DO
    IF host.decls[i].hoistedToM0 AND (host.decls[i].kind = kind) THEN
      IF (NOT anyEmitted) AND (kwHeader[0] # NUL) THEN
        EmitLn(f);
        EmitStr(f, kwHeader);
        EmitLn(f);
      END; (* IF *)
      anyEmitted := TRUE;
      IF kind = dkProc THEN
        EmitLn(f);
        IF hdrOnly THEN
          EmitBufSlice(f, host.decls[i].startPos, host.decls[i].hdrEndPos);
        ELSE
          EmitBufSlice(f, host.decls[i].startPos, host.decls[i].endPos);
        END; (* IF *)
        EmitLn(f);
      ELSE
        EmitStr(f, "  ");
        EmitBufSlice(f, host.decls[i].startPos, host.decls[i].endPos);
        EmitLn(f);
      END; (* IF *)
    END; (* IF *)
  END; (* FOR *)
END EmitHoistedSection;

PROCEDURE EmitM0Files;
VAR
  m0Name  : IdentStr;
  outName : ARRAY [0 .. 260] OF CHAR;
  f       : File;
  i       : CARDINAL;
BEGIN
  IF NOT host.hasM0 THEN
    RETURN;
  END; (* IF *)

  Assign(m0Name, host.name);
  Append(m0Name, "0");

  BuildFileName(outName, m0Name, "", ".def");
  OpenOutput(f, outName);
  IF NOT Done() THEN
    WriteString("Error: cannot create ");
    WriteString(outName);
    WriteLn;
    RETURN;
  END; (* IF *)

  EmitStr(f, "(*!m2pim+mocka*)");
  EmitLn(f);
  EmitStr(f, "DEFINITION MODULE ");
  EmitStr(f, m0Name);
  EmitStr(f, " PRIVATE TO ");
  EmitStr(f, host.name);
  IF host.localCount > 0 THEN
    FOR i := 0 TO host.localCount - 1 DO
      IF host.locals[i].usesM0 THEN
        EmitStr(f, ", ");
        EmitStr(f, host.locals[i].name);
      END; (* IF *)
    END; (* FOR *)
  END; (* IF *)
  EmitStr(f, ";");
  EmitLn(f);

  EmitFilteredM0Imports(f);
  EmitHoistedSection(f, dkConst, "CONST", TRUE);
  EmitHoistedSection(f, dkType, "TYPE", TRUE);
  EmitHoistedSection(f, dkVar, "VAR", TRUE);
  EmitHoistedSection(f, dkProc, "", TRUE);

  EmitLn(f);
  EmitStr(f, "END ");
  EmitStr(f, m0Name);
  EmitStr(f, ".");
  EmitLn(f);
  Close(f);

  BuildFileName(outName, m0Name, "", ".mod");
  OpenOutput(f, outName);
  IF NOT Done() THEN
    WriteString("Error: cannot create ");
    WriteString(outName);
    WriteLn;
    RETURN;
  END; (* IF *)

  EmitStr(f, "(*!m2pim+mocka*)");
  EmitLn(f);
  EmitStr(f, "IMPLEMENTATION MODULE ");
  EmitStr(f, m0Name);
  EmitStr(f, ";");
  EmitLn(f);

  EmitFilteredM0Imports(f);
  EmitHoistedSection(f, dkProc, "", FALSE);

  EmitLn(f);
  EmitStr(f, "BEGIN");
  EmitLn(f);
  EmitStr(f, "END ");
  EmitStr(f, m0Name);
  EmitStr(f, ".");
  EmitLn(f);
  Close(f);
END EmitM0Files;

(* --- Local Module Emitters, Host Rewriter & CLI Main --- *)

PROCEDURE EmitM0ImportClause(VAR f : File);
VAR
  i     : CARDINAL;
  first : BOOLEAN;
BEGIN
  IF NOT host.hasM0 OR (host.declCount = 0) THEN
    RETURN;
  END; (* IF *)
  first := TRUE;
  FOR i := 0 TO host.declCount - 1 DO
    IF host.decls[i].hoistedToM0 THEN
      IF first THEN
        EmitStr(f, "FROM ");
        EmitStr(f, host.name);
        EmitStr(f, "0 IMPORT ");
        first := FALSE;
      ELSE
        EmitStr(f, ", ");
      END; (* IF *)
      EmitStr(f, host.decls[i].name);
    END; (* IF *)
  END; (* FOR *)
  IF NOT first THEN
    EmitStr(f, ";");
    EmitLn(f);
  END; (* IF *)
END EmitM0ImportClause;

PROCEDURE EmitLocalImports(VAR f : File; VAR loc : LocalModNode);
VAR
  i : CARDINAL;
BEGIN
  IF loc.importCount = 0 THEN
    RETURN;
  END; (* IF *)
  FOR i := 0 TO loc.importCount - 1 DO
    IF NOT loc.imports[i].isHostObj THEN
      IF loc.imports[i].fromMod[0] # NUL THEN
        EmitStr(f, "FROM ");
        EmitStr(f, loc.imports[i].fromMod);
        EmitStr(f, " IMPORT ");
        EmitStr(f, loc.imports[i].ident);
        EmitStr(f, ";");
        EmitLn(f);
      ELSE
        EmitStr(f, "IMPORT ");
        EmitStr(f, loc.imports[i].ident);
        EmitStr(f, ";");
        EmitLn(f);
      END; (* IF *)
    END; (* IF *)
  END; (* FOR *)
END EmitLocalImports;

PROCEDURE EmitLocalDeclSection(
  VAR f        : File;
  VAR loc      : LocalModNode;
  kind         : DeclKind;
  kwHeader     : ARRAY OF CHAR;
  wantExported : BOOLEAN;
  hdrOnly      : BOOLEAN);
VAR
  i          : CARDINAL;
  anyEmitted : BOOLEAN;
BEGIN
  IF loc.declCount = 0 THEN
    RETURN;
  END; (* IF *)
  anyEmitted := FALSE;
  FOR i := 0 TO loc.declCount - 1 DO
    IF (loc.decls[i].kind = kind)
       AND (loc.decls[i].exported = wantExported) THEN
      IF (NOT anyEmitted) AND (kwHeader[0] # NUL) THEN
        EmitLn(f);
        EmitStr(f, kwHeader);
        EmitLn(f);
      END; (* IF *)
      anyEmitted := TRUE;
      IF kind = dkProc THEN
        EmitLn(f);
        IF hdrOnly THEN
          EmitBufSlice(f, loc.decls[i].startPos, loc.decls[i].hdrEndPos);
        ELSE
          EmitBufSlice(f, loc.decls[i].startPos, loc.decls[i].endPos);
        END; (* IF *)
        EmitLn(f);
      ELSE
        EmitStr(f, "  ");
        EmitBufSlice(f, loc.decls[i].startPos, loc.decls[i].endPos);
        EmitLn(f);
      END; (* IF *)
    END; (* IF *)
  END; (* FOR *)
END EmitLocalDeclSection;

PROCEDURE EmitLocalModuleFiles(VAR loc : LocalModNode);
VAR
  outName : ARRAY [0 .. 260] OF CHAR;
  f       : File;
BEGIN
  BuildFileName(outName, host.name, loc.name, ".def");
  OpenOutput(f, outName);
  IF NOT Done() THEN
    WriteString("Error: cannot create ");
    WriteString(outName);
    WriteLn;
    RETURN;
  END; (* IF *)

  EmitStr(f, "(*!m2pim+mocka*)");
  EmitLn(f);
  EmitStr(f, "DEFINITION MODULE ");
  EmitStr(f, loc.name);
  EmitStr(f, " PRIVATE TO ");
  EmitStr(f, host.name);
  EmitStr(f, ";");
  EmitLn(f);
  EmitLn(f);

  IF loc.defUsesM0 THEN
    EmitM0ImportClause(f);
  END; (* IF *)
  EmitLocalImports(f, loc);

  EmitLocalDeclSection(f, loc, dkConst, "CONST", TRUE, TRUE);
  EmitLocalDeclSection(f, loc, dkType, "TYPE", TRUE, TRUE);
  EmitLocalDeclSection(f, loc, dkVar, "VAR", TRUE, TRUE);
  EmitLocalDeclSection(f, loc, dkProc, "", TRUE, TRUE);

  EmitLn(f);
  EmitStr(f, "END ");
  EmitStr(f, loc.name);
  EmitStr(f, ".");
  EmitLn(f);
  Close(f);

  BuildFileName(outName, host.name, loc.name, ".mod");
  OpenOutput(f, outName);
  IF NOT Done() THEN
    WriteString("Error: cannot create ");
    WriteString(outName);
    WriteLn;
    RETURN;
  END; (* IF *)

  EmitStr(f, "(*!m2pim+mocka*)");
  EmitLn(f);
  EmitStr(f, "IMPLEMENTATION MODULE ");
  EmitStr(f, loc.name);
  EmitStr(f, ";");
  EmitLn(f);
  EmitLn(f);

  IF loc.usesM0 THEN
    EmitM0ImportClause(f);
  END; (* IF *)
  EmitLocalImports(f, loc);

  EmitLocalDeclSection(f, loc, dkConst, "CONST", FALSE, FALSE);
  EmitLocalDeclSection(f, loc, dkType, "TYPE", FALSE, FALSE);
  EmitLocalDeclSection(f, loc, dkVar, "VAR", FALSE, FALSE);

  EmitLocalDeclSection(f, loc, dkProc, "", TRUE, FALSE);
  EmitLocalDeclSection(f, loc, dkProc, "", FALSE, FALSE);

  EmitLn(f);
  IF loc.bodyEnd > loc.bodyStart THEN
    EmitBufSlice(f, loc.bodyStart, loc.bodyEnd - 1);
    EmitStr(f, ".");
    EmitLn(f);
  ELSE
    EmitStr(f, "BEGIN");
    EmitLn(f);
    EmitStr(f, "END ");
    EmitStr(f, loc.name);
    EmitStr(f, ".");
    EmitLn(f);
  END; (* IF *)
  Close(f);
END EmitLocalModuleFiles;

PROCEDURE EmitExtractedLocalImports(VAR f : File);
VAR
  li, ei : CARDINAL;
BEGIN
  IF host.localCount = 0 THEN
    RETURN;
  END; (* IF *)
  FOR li := 0 TO host.localCount - 1 DO
    IF host.locals[li].qualified OR (host.locals[li].exportCount = 0) THEN
      EmitStr(f, "IMPORT ");
      EmitStr(f, host.locals[li].name);
      EmitStr(f, ";");
      EmitLn(f);
    ELSE
      EmitStr(f, "FROM ");
      EmitStr(f, host.locals[li].name);
      EmitStr(f, " IMPORT ");
      FOR ei := 0 TO host.locals[li].exportCount - 1 DO
        IF ei > 0 THEN
          EmitStr(f, ", ");
        END; (* IF *)
        EmitStr(f, host.locals[li].exports[ei]);
      END; (* FOR *)
      EmitStr(f, ";");
      EmitLn(f);
    END; (* IF *)
  END; (* FOR *)
END EmitExtractedLocalImports;

PROCEDURE IsSectionFullyHoisted(VAR sec : SectionSpan) : BOOLEAN;
VAR
  k : CARDINAL;
BEGIN
  FOR k := sec.firstId TO sec.lastId - 1 DO
    IF NOT host.decls[k].hoistedToM0 THEN
      RETURN FALSE;
    END; (* IF *)
  END; (* FOR *)
  RETURN TRUE;
END IsSectionFullyHoisted;

PROCEDURE RewriteHostModule(VAR fileName : ARRAY OF CHAR);
VAR
  f         : File;
  cursor    : CARDINAL;
  nextSkipS : CARDINAL;
  nextSkipE : CARDINAL;
  i         : CARDINAL;
BEGIN
  OpenOutput(f, fileName);
  IF NOT Done() THEN
    WriteString("Error: cannot rewrite ");
    WriteString(fileName);
    WriteLn;
    RETURN;
  END; (* IF *)

  EmitBufSlice(f, 0, host.importEndPos);
  EmitLn(f);

  IF host.hasM0 THEN
    EmitM0ImportClause(f);
  END; (* IF *)
  EmitExtractedLocalImports(f);

  cursor := host.importEndPos;
  LOOP
    nextSkipS := srcLen;
    nextSkipE := srcLen;

    IF host.sectionCount > 0 THEN
      FOR i := 0 TO host.sectionCount - 1 DO
        IF IsSectionFullyHoisted(host.sections[i])
           AND (host.sections[i].kwStart >= cursor)
           AND (host.sections[i].kwStart < nextSkipS) THEN
          nextSkipS := host.sections[i].kwStart;
          nextSkipE := host.sections[i].kwEnd;
        END; (* IF *)
      END; (* FOR *)
    END; (* IF *)

    IF host.declCount > 0 THEN
      FOR i := 0 TO host.declCount - 1 DO
        IF host.decls[i].hoistedToM0
           AND (host.decls[i].startPos >= cursor)
           AND (host.decls[i].startPos < nextSkipS) THEN
          nextSkipS := host.decls[i].startPos;
          nextSkipE := host.decls[i].endPos;
        END; (* IF *)
      END; (* FOR *)
    END; (* IF *)

    IF host.localCount > 0 THEN
      FOR i := 0 TO host.localCount - 1 DO
        IF (host.locals[i].startPos >= cursor)
           AND (host.locals[i].startPos < nextSkipS) THEN
          nextSkipS := host.locals[i].startPos;
          nextSkipE := host.locals[i].endPos;
        END; (* IF *)
      END; (* FOR *)
    END; (* IF *)

    IF nextSkipS > cursor THEN
      EmitBufSlice(f, cursor, nextSkipS);
    END; (* IF *)

    IF nextSkipS >= srcLen THEN
      EXIT;
    END; (* IF *)

    cursor := nextSkipE;
  END; (* LOOP *)

  Close(f);
END RewriteHostModule;

VAR
  argc   : CARDINAL;
  argv   : ARRAY [0 .. 7] OF ARRAY [0 .. 260] OF CHAR;
  inName : ARRAY [0 .. 260] OF CHAR;
  ok     : BOOLEAN;
  idx    : CARDINAL;

BEGIN
  GetArgs(argc, argv);
  IF argc < 2 THEN
    WriteString("Usage: Lomox <filename.mod>");
    WriteLn;
    HALT;
  END; (* IF *)

  Assign(inName, argv[1]);
  LoadAndBackup(inName, srcBuf, srcLen, ok);
  IF NOT ok THEN
    WriteString("Error: cannot read or backup ");
    WriteString(inName);
    WriteLn;
    HALT;
  END; (* IF *)

  ParseHostModule;

  IF host.localCount = 0 THEN
    WriteString("Lomox: no top-level local modules found in ");
    WriteString(inName);
    WriteLn;
    HALT;
  END; (* IF *)

  ResolveDependencies;
  EmitM0Files;

  FOR idx := 0 TO host.localCount - 1 DO
    EmitLocalModuleFiles(host.locals[idx]);
  END; (* FOR *)

  RewriteHostModule(inName);

  WriteString("Lomox: extracted ");
  WriteString(host.name);
  WriteString(" (backup saved to ");
  WriteString(inName);
  WriteString(".OLD)");
  WriteLn;
END Lomox.

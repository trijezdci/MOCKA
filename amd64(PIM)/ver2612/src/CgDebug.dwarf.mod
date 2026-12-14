(*!m2pim+mocka*)
(* ------------------------------------------------------------------------ *
 * MOCKA Modula-2 Compiler System, Version 2612                             *
 *                                                                          *
 * Copyright (C) 1988-2000 by                                               *
 * GMD Gesellschaft fuer Mathematik und Datenverarbeitung,                  *
 * Ehemalige GMD Forschungsstelle an der Uni Karlsruhe;                     *
 * [EN] German National Research Center for Computer Science,               *
 * Former GMD Research Lab at the University of Karlsruhe.                  *
 *                                                                          *
 * Copyright (C) 2001-2018 by                                               *
 * Fraunhofer-Gesellschaft zur Foerderung der angewandten Forschung;        *
 * [EN] Fraunhofer Society for the Advancement of Applied Research.         *
 * ------------------------------------------------------------------------ *)

IMPLEMENTATION MODULE CgDebug;

(* Minimal DWARF v4 debug emitter (line numbers & compile_unit/subprogram) *)

FROM SYSTEM IMPORT ADR;
FROM Strings1 IMPORT EmptyString, Assign, Append, Length;
FROM SuAlloc IMPORT ALLOCATE;
FROM libc IMPORT getcwd;
FROM SuBase IMPORT NameOfSourceFile, Enabled, DefineOption, DebugOption;
FROM SuErrors IMPORT SourcePosition;
FROM SuTokens IMPORT Ident, GetIdentRepr;
FROM CgAssOut IMPORT AssString, AssLn, AssChar, AssInt, flush;
FROM DfTable IMPORT Object, ObjectClass;
FROM CgBase IMPORT ElfOption, MachOption;
FROM CgDbgFmt IMPORT DebugFormatType, DebugFormat;

TYPE
  ProcInfoPtr = POINTER TO ProcInfo;
  ProcInfo = RECORD
    id   : LONGCARD;
    name : ARRAY [0..255] OF CHAR;
    next : ProcInfoPtr;
  END;

VAR
  DebugConstOption, DebugEnumOption : CARDINAL;
  blocknumber    : LONGCARD;
  procCount      : LONGCARD;
  inProcedure    : BOOLEAN;
  lastlinenumber : SHORTCARD;
  procHead       : ProcInfoPtr;
  procTail       : ProcInfoPtr;

PROCEDURE IsMachO () : BOOLEAN;
BEGIN
  RETURN Enabled(MachOption) OR (NOT Enabled(ElfOption))
END IsMachO;

PROCEDURE EmitLocalLabel (prefix : ARRAY OF CHAR; num : LONGCARD);
BEGIN
  IF NOT IsMachO() THEN
    AssChar('.');
  END;
  AssString(prefix);
  AssInt(num);
END EmitLocalLabel;

PROCEDURE StripLeadingUnderscore (VAR src, dst : ARRAY OF CHAR);
VAR
  i, j : CARDINAL;
BEGIN
  i := 0;
  IF IsMachO() AND (src[0] = '_') THEN
    i := 1;
  END;
  j := 0;
  WHILE (i <= HIGH(src)) AND (src[i] # CHR(0)) AND (j < HIGH(dst)) DO
    dst[j] := src[i];
    INC(i);
    INC(j);
  END;
  dst[j] := CHR(0);
END StripLeadingUnderscore;

PROCEDURE EmitEscapedString (VAR s : ARRAY OF CHAR);
VAR
  i : CARDINAL;
  ch : CHAR;
BEGIN
  AssChar('"');
  i := 0;
  WHILE (i <= HIGH(s)) AND (s[i] # CHR(0)) DO
    ch := s[i];
    IF (ch = '"') OR (ch = '\') THEN
      AssChar('\');
    END;
    AssChar(ch);
    INC(i);
  END;
  AssChar('"');
END EmitEscapedString;

PROCEDURE OpenDebug;
BEGIN
  IF Enabled(DebugOption) THEN
    AssString(' .text'); AssLn;
    EmitLocalLabel('Ltext', 0); AssChar(':'); AssLn;
    AssString(' .file 1 ');
    EmitEscapedString(NameOfSourceFile);
    AssLn;

    blocknumber := 0;
    procCount := 0;
    inProcedure := FALSE;
    lastlinenumber := 0;
    procHead := NIL;
    procTail := NIL;
  END;
END OpenDebug;

PROCEDURE ProcedureDebug (proc : Object);
VAR
  node : ProcInfoPtr;
  raw  : ARRAY [0..255] OF CHAR;
BEGIN
  IF Enabled(DebugOption) THEN
    INC(procCount);
    inProcedure := TRUE;
    EmitLocalLabel('LFB', procCount); AssChar(':'); AssLn;

    NEW(node);
    node^.id := procCount;
    node^.next := NIL;
    IF proc^.name # NIL THEN
      GetIdentRepr(proc^.name, node^.name);
    ELSE
      Assign(raw, proc^.procindex^.Entry^);
      StripLeadingUnderscore(raw, node^.name);
    END;

    IF procHead = NIL THEN
      procHead := node;
    ELSE
      procTail^.next := node;
    END;
    procTail := node;
  END;
END ProcedureDebug;

PROCEDURE BeginDebugBlock;
BEGIN
  IF Enabled(DebugOption) THEN
    INC(blocknumber);
    EmitLocalLabel('LBB', blocknumber); AssChar(':'); AssLn;
  END;
END BeginDebugBlock;

PROCEDURE EndDebugBlock;
BEGIN
  IF Enabled(DebugOption) THEN
    EmitLocalLabel('LBE', blocknumber); AssChar(':'); AssLn;
  END;
END EndDebugBlock;

PROCEDURE LocalObjectsDebug (firstlocalobj : Object);
BEGIN
  IF Enabled(DebugOption) AND inProcedure THEN
    EmitLocalLabel('LFE', procCount); AssChar(':'); AssLn;
    inProcedure := FALSE;
  END;
END LocalObjectsDebug;

PROCEDURE LineNumberDebug (pos : SourcePosition);
BEGIN
  IF Enabled(DebugOption) AND inProcedure AND (pos.line > 0) THEN
    AssString(' .loc 1 ');
    AssInt(pos.line);
    AssChar(' ');
    AssInt(pos.col);
    AssLn;
    lastlinenumber := pos.line;
  END;
END LineNumberDebug;

PROCEDURE LastLineNumberDebug;
VAR
  lastpos : SourcePosition;
BEGIN
  IF Enabled(DebugOption) AND inProcedure AND (lastlinenumber > 0) THEN
    lastpos.line := lastlinenumber + 1;
    lastpos.col := 0;
    LineNumberDebug(lastpos);
  END;
END LastLineNumberDebug;

PROCEDURE EmitAbbrevSection;
BEGIN
  IF IsMachO() THEN
    AssString(' .section __DWARF,__debug_abbrev,regular,debug'); AssLn;
    AssString('Lsection_abbrev:'); AssLn;
  ELSE
    AssString(' .section .debug_abbrev,"",@progbits'); AssLn;
    AssString('.Ldebug_abbrev0:'); AssLn;
  END;

  (* Abbrev 1: DW_TAG_compile_unit (0x11), DW_CHILDREN_yes (1) *)
  AssString(' .byte 1'); AssLn;
  AssString(' .byte 0x11'); AssLn;
  AssString(' .byte 1'); AssLn;
  AssString(' .byte 0x25, 0x08'); AssLn; (* DW_AT_producer, DW_FORM_string *)
  AssString(' .byte 0x13, 0x05'); AssLn; (* DW_AT_language, DW_FORM_data2 *)
  AssString(' .byte 0x03, 0x08'); AssLn; (* DW_AT_name, DW_FORM_string *)
  AssString(' .byte 0x1b, 0x08'); AssLn; (* DW_AT_comp_dir, DW_FORM_string *)
  AssString(' .byte 0x11, 0x01'); AssLn; (* DW_AT_low_pc, DW_FORM_addr *)
  AssString(' .byte 0x12, 0x07'); AssLn; (* DW_AT_high_pc, DW_FORM_data8 *)
  AssString(' .byte 0x10, 0x17'); AssLn; (* DW_AT_stmt_list, DW_FORM_sec_offset *)
  AssString(' .byte 0, 0'); AssLn;

  (* Abbrev 2: DW_TAG_subprogram (0x2e), DW_CHILDREN_no (0) *)
  AssString(' .byte 2'); AssLn;
  AssString(' .byte 0x2e'); AssLn;
  AssString(' .byte 0'); AssLn;
  AssString(' .byte 0x03, 0x08'); AssLn; (* DW_AT_name, DW_FORM_string *)
  AssString(' .byte 0x11, 0x01'); AssLn; (* DW_AT_low_pc, DW_FORM_addr *)
  AssString(' .byte 0x12, 0x07'); AssLn; (* DW_AT_high_pc, DW_FORM_data8 *)
  AssString(' .byte 0, 0'); AssLn;

  (* End of abbrev table *)
  AssString(' .byte 0'); AssLn;
END EmitAbbrevSection;

PROCEDURE EmitInfoSection;
VAR
  cwd  : ARRAY [0..511] OF CHAR;
  prod : ARRAY [0..63] OF CHAR;
  node : ProcInfoPtr;
BEGIN
  IF getcwd(ADR(cwd[0]), HIGH(cwd)) = NIL THEN
    EmptyString(cwd);
  END;
  Assign(prod, 'MOCKA Modula-2 2612');

  IF IsMachO() THEN
    AssString(' .section __DWARF,__debug_line,regular,debug'); AssLn;
    AssString('Lline_table_start0:'); AssLn;
    AssString(' .section __DWARF,__debug_info,regular,debug'); AssLn;
    AssString('Lsection_info:'); AssLn;
    AssString(' .long Ldebug_info_end0 - Ldebug_info_start0'); AssLn;
    AssString('Ldebug_info_start0:'); AssLn;
    AssString(' .short 4'); AssLn;
    AssString(' .long 0'); AssLn;
    AssString(' .byte 8'); AssLn;
  ELSE
    AssString(' .section .debug_line,"",@progbits'); AssLn;
    AssString('.Lline_table_start0:'); AssLn;
    AssString(' .section .debug_info,"",@progbits'); AssLn;
    AssString('.Ldebug_info0:'); AssLn;
    AssString(' .long .Ldebug_info_end0 - .Ldebug_info_start0'); AssLn;
    AssString('.Ldebug_info_start0:'); AssLn;
    AssString(' .short 4'); AssLn;
    AssString(' .long .Ldebug_abbrev0'); AssLn;
    AssString(' .byte 8'); AssLn;
  END;

  (* DIE 1: DW_TAG_compile_unit *)
  AssString(' .byte 1'); AssLn;
  AssString(' .asciz '); EmitEscapedString(prod); AssLn;
  AssString(' .short 0x000a'); AssLn; (* DW_LANG_Modula2 *)
  AssString(' .asciz '); EmitEscapedString(NameOfSourceFile); AssLn;
  AssString(' .asciz '); EmitEscapedString(cwd); AssLn;
  AssString(' .quad '); EmitLocalLabel('Ltext', 0); AssLn;
  AssString(' .quad '); EmitLocalLabel('Letext', 0);
  AssString(' - '); EmitLocalLabel('Ltext', 0); AssLn;
  IF IsMachO() THEN
    AssString(' .long 0'); AssLn;
  ELSE
    AssString(' .long .Lline_table_start0'); AssLn;
  END;

  (* Child DIEs: DW_TAG_subprogram *)
  node := procHead;
  WHILE node # NIL DO
    AssString(' .byte 2'); AssLn;
    AssString(' .asciz '); EmitEscapedString(node^.name); AssLn;
    AssString(' .quad '); EmitLocalLabel('LFB', node^.id); AssLn;
    AssString(' .quad '); EmitLocalLabel('LFE', node^.id);
    AssString(' - '); EmitLocalLabel('LFB', node^.id); AssLn;
    node := node^.next;
  END;

  (* End of children *)
  AssString(' .byte 0'); AssLn;

  IF IsMachO() THEN
    AssString('Ldebug_info_end0:'); AssLn;
  ELSE
    AssString('.Ldebug_info_end0:'); AssLn;
  END;
END EmitInfoSection;

PROCEDURE CloseDebug;
BEGIN
  IF Enabled(DebugOption) THEN
    flush;
    AssString(' .text'); AssLn;
    EmitLocalLabel('Letext', 0); AssChar(':'); AssLn;
    EmitAbbrevSection;
    EmitInfoSection;
    AssString(' .text'); AssLn;
  END;
END CloseDebug;

BEGIN
  DefineOption(DebugOption,      'g',  (DebugFormat = STABS) OR (DebugFormat = DWARF), TRUE);
  DefineOption(DebugConstOption, 'gc', DebugFormat = STABS, TRUE);
  DefineOption(DebugEnumOption,  'ge', DebugFormat = STABS, TRUE);
END CgDebug.

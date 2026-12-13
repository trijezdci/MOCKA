(*!m2pim+mocka*)

(* ------------------------------------------------------------------------ *
 * MOCKA Modula-2 Compiler System, Version 2612                             *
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

IMPLEMENTATION MODULE TrStProc;
 
IMPORT SYSTEM;
IMPORT SuErrors;
IMPORT SuAlloc;
IMPORT TrBase;
IMPORT CgBase;
IMPORT CARD64;
IMPORT NumStatus;
FROM SuBase IMPORT Enabled;
FROM CgBase IMPORT MachOption;

FROM SYSTEM IMPORT TSIZE;
FROM SuErrors IMPORT SourcePosition, ERROR, Warning, CompilerError;
FROM SuAlloc IMPORT ALLOCATE;

FROM SuValues IMPORT
  CalcOperator, calc1, calc2, ConvertCard64ToValue, ConvertLongCardToValue,
  ConvertLongRealToValue, ConvertShortCardToValue, ConvertToValue,
  ConvLongRealToWhole, ConvToCard64, ConvToBool, ConvToChar, ConvToLongReal,
  ConvToShortCard, ConvWholeToLongReal, MaxCard32Value, MaxCard64Value,
  MaxCharValue, MaxInt64Value, MaxLongCardValue, MaxLongRealValue, MaxRealValue,
  MinInt64Value, MinLongRealValue, MinRealValue, OrdOfValue, Value, ZeroValue;

FROM SuTokens IMPORT Ident, CreateIdent;

FROM CgTypeMap IMPORT
  MaxChar, WordSize, AdjustedArrayElemSize, SizeADDRESS, SizePROC,
  TransferParam1Offset, TransferParam2Offset, NewProcessParam1Offset,
  NewProcessParam2Offset, NewProcessParam3Offset, NewProcessParam4Offset;

FROM DfTable IMPORT Type, TypeClass, Object, ObjectClass, ObjectList,
  FormalParam, FormalParamDescription, ObjectDescription, VariableKind,
  StandardProcedure;

FROM DfScopes IMPORT
  TypeBOOLEAN, TypeCHAR, TypeWORD, TypeBITSET,
  TypeSHORTCARD, TypeCARD32, TypeLONGCARD, TypeCARD64,
  TypeSHORTINT, TypeINT32, TypeLONGINT, TypeINT64,
  TypeSIorSCorLIorLC, TypeREAL, TypeLONGREAL, TypeADDRESS, TypeERROR,
  apply, GetOpaqueBaseType, RootObject, CompUnitObject, ErrorObject;

FROM CgMobil IMPORT
  AddOffset, AddressOperand, AddressTempo, Adr, Assign, AssignAddressTempo,
  AssignDataTempo, Call, Cap, Check, Coerce, Content, DataOperand, DataTempo,
  Dec1, Dec2, DeclareAddressTempo, DeclareDataTempo, Excl, FixedAbs, FixedMult,
  FixedPlus, Float, FloatAbs, FloatMode, FrameBase, FunctionResult, Goto, Inc1,
  Inc2, Incl, Label, LocalVariable, LongCardConstant, LongIntConstant, Mode,
  PassAddress, PassLongValue, PassValue, PostCall, PreCall, ProcedureConstant,
  ShortCardConstant, SkipAddress, StaticVariable, SysCall, SysProc, TestOdd,
  TestOddAndBranch, Trunc, UndefOperand, UseDataTempo, UsePointer;

FROM TrBase IMPORT
  AdjustMode, Attributes, AttrKind, BitsetBaseType, BL, BooleanLabels,
  CheckLowerBound, CheckUpperBound, ConstantIsInRange, ConstToOp,
  DontCheckLowerBound, DontCheckUpperBound, DontEmitErrMsg, EmitErrMsg,
  EvalConstBitOp, EvalConstBitShift, GetRange, InConditionContext, InitAttr,
  InNotContext, IsAddressable, IsExpression, IsInSetBaseRange,
  LongRealZeroValue, MaxArgForPOW, MaxCharValueAsCardinal, ModeOf,
  OddCalledInConditionContext, OneValue, OpenArrayIndexMode,
  OpenArrayIndexType, OrdMaxCharValue, RangeCheckOption, RealZeroValue,
  RuntimeRangeCheck, SignedType, tpParNum, TwoValue, TypeOfArithmeticValue,
  TypeTransfer, UseObject, ValueToOp;

FROM TrCompat IMPORT Compatible, AssignCompatible,
  VarParamCompatible, ValueParamCompatible;

FROM TrDesig IMPORT OpenArrayHighField;


(******************************************************************************)

  (* the following variables are introduced for NEW and DISPOSE only:         *)
VAR
  AllocateProcIdent, DeallocateProcIdent   : Ident; 
  AllocateProcObj, DeallocateProcObj       : Object;  
  AllocateProcType, DeallocateProcType     : Type;   
  AllocateProcParam1, DeallocateProcParam1,
  AllocateProcParam2, DeallocateProcParam2 : FormalParam;
 
(******************************************************************************)

PROCEDURE MakeRuntimeProcIndex ( name : ARRAY OF CHAR ) : CgBase.ProcIndex;
VAR
  idx : CgBase.ProcIndex;
  machName : ARRAY [0..63] OF CHAR;
  i : CARDINAL;
BEGIN
  ALLOCATE (idx, SYSTEM.TSIZE(CgBase.ProcRecord));
  idx^.Extern := TRUE;
  idx^.IsFunction := TRUE;
  IF Enabled (MachOption)
  THEN
    machName[0] := '_';
    i := 0;
    WHILE (i <= HIGH(name)) AND (name[i] # CHR(0)) AND (i < 62) DO
      machName[i + 1] := name[i];
      INC(i);
    END;
    machName[i + 1] := CHR(0);
    idx^.Name := CgBase.MakeRelSymb (machName);
  ELSE
    idx^.Name := CgBase.MakeRelSymb (name);
  END;
  idx^.Entry := idx^.Name;
  idx^.Number := 0;
  idx^.Module := NIL;
  idx^.Level := 0;
  idx^.Father := NIL;
  RETURN idx;
END MakeRuntimeProcIndex;

PROCEDURE StandardProc (     StandProc   : Attributes;               (* in    *)
			     IsPar       : BOOLEAN;                  (* in    *)
		             ActPar      : Attributes;               (* in    *)
			     ParNum      : tpParNum;                 (* in    *)
			 VAR ParamOK     : BOOLEAN;                  (* out   *)
                         VAR result      : Attributes );             (* out   *)
			 
 
(* -------------------------------------------------------------------------
   StandardProc.StandardProcABS()
   -------------------------------------------------------------------------
   Performs semantic checks and code generation for standard function ABS.
   ------------------------------------------------------------------------- *)

  PROCEDURE StandardProcABS;
  VAR 
    IsNegative, zero, overflow, 
    MinVal, MaxVal, MinPlusOneVal : Value; 
    success, success1             : BOOLEAN; 
    class                         : TypeClass;
    MinPlusOneOp, MaxOp           : DataOperand;
  BEGIN (* StandardProcABS *)
    IF IsPar THEN
     
      IF ActPar.kind = IsError THEN
      ELSIF IsExpression(ActPar) THEN
        IF ActPar.type^.class = SubrangeType THEN
          ActPar.type := ActPar.type^.BaseTypeOfSubrangeType;
        END; (* IF *)
        CASE ActPar.type^.class OF
          ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
          ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
          ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassSIorLI, ClassLIorLC,
          ClassREAL, ClassLONGREAL, ClassSRorLR :
            ParAttr[1] := ActPar;
            result     := ActPar;
            ParamOK    := TRUE;
        | ClassERROR :
        ELSE
          ERROR("arithmetic type expected", ActPar.pos);
        END; (* CASE *)
      END; (* IF *)
     
    ELSE (* NOT IsPar *)
     
      class := ParAttr[1].type^.class;
      CASE class OF
        ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
        ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC :
          UseObject(ParAttr[1]);
          result := ParAttr[1];
      | ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64, ClassSIorLI,
        ClassREAL, ClassLONGREAL, ClassSRorLR :
           
          IF ParAttr[1].kind = IsConstant THEN
            (* constant folding *)
            CASE class OF
              ClassSHORTINT, ClassSIorLI :
                zero := ZeroValue;
            | ClassINT32, ClassLONGINT, ClassINT64 :
                zero := ZeroValue;
            | ClassREAL, ClassSRorLR :
                zero := RealZeroValue;
            | ClassLONGREAL :
                zero := RealZeroValue;
            END; (* CASE *)
             
            calc2(CalcLess, ParAttr[1].val, zero, IsNegative, success);
            IF ConvToBool(IsNegative) THEN (* argument is negative *)
              IF (class = ClassINT32) OR (class = ClassLONGINT)
                OR (class = ClassINT64) THEN
                GetRange(ParAttr[1].type, MinVal, MaxVal);
                calc2(CalcEq, ParAttr[1].val, MinVal, overflow, success);
                IF ConvToBool(overflow) THEN
                  ERROR("ABS with this argument would raise overflow",
                        StandProc.pos);
                  RETURN;
                END; (* IF *)
              END; (* IF *)
              (* argument is negative, but ABS cannot raise overflow *)
              result.kind := IsConstant;
              calc1(CalcUnaryMinus, ParAttr[1].val, result.val, success);
              result.type := TypeOfArithmeticValue(result.val);
            ELSE (* argument is already non-negative *)
              result.type := ParAttr[1].type;
              result.kind := IsConstant;
              result.val  := ParAttr[1].val;
            END; (* IF *)
             
          ELSE (* NOT ActPar.IsConstant *)
           
            IF (class = ClassREAL)
              OR (class = ClassSRorLR)
              OR (class = ClassLONGREAL) THEN
              result.type := ParAttr[1].type;
              result.kind := IsDynExpression;
              UseObject(ParAttr[1]);
              FloatAbs(ModeOf(ParAttr[1].type), ParAttr[1].op, result.op);
            ELSE
              UseObject(ParAttr[1]);
              IF RangeCheckOption THEN
                GetRange(ParAttr[1].type, MinVal, MaxVal);
                calc2(CalcPlus, MinVal, OneValue, MinPlusOneVal, success);
                ValueToOp(MinPlusOneVal, ParAttr[1].type, ParAttr[1].type,
                          MinPlusOneOp, StandProc.pos);
                ValueToOp(MaxVal, ParAttr[1].type, ParAttr[1].type,
                          MaxOp, StandProc.pos);
                Check(ModeOf(ParAttr[1].type), ModeOf(ParAttr[1].type),
                  ModeOf(ParAttr[1].type), CheckLowerBound, DontCheckUpperBound,
                      ParAttr[1].op, MinPlusOneOp, MaxOp, ParAttr[1].op);
              END; (* IF *)
              result.type := ParAttr[1].type;
              result.kind := IsDynExpression;
              FixedAbs(ModeOf(ParAttr[1].type), ParAttr[1].op, result.op);
            END; (* IF *)
           
          END; (* IF *)
      ELSE
        CompilerError("assertion violation");
      END (* CASE *)
    END (* IF *)
  END StandardProcABS;

  (*--------------------------------------------------------------------------*)
   
  PROCEDURE StandardProcCAP;
  VAR
    buffer : ARRAY [0..1] OF CHAR;
    success : BOOLEAN;
  BEGIN
    IF IsPar THEN
      IF ActPar.kind = IsError THEN
      ELSIF IsExpression (ActPar) THEN
        IF ActPar.type^.class = SubrangeType THEN
          ActPar.type := ActPar.type^.BaseTypeOfSubrangeType
        END; (* IF *)
        IF ActPar.type^.class = ClassCHAR THEN
          ParAttr[1] := ActPar;
          result     := ActPar;
          ParamOK    := TRUE
        ELSE
          ERROR ("character expected",ActPar.pos)
        END (* IF *)
      END (* IF *)
    ELSE (* NOT IsPar *)
      IF ParAttr[1].kind = IsConstant THEN
        buffer [0] := CAP ( ConvToChar (ParAttr[1].val) );
        ConvertToValue (GetChar,buffer,0,0,result.val,success);
        IF success THEN 
          result.type := TypeCHAR; 
          result.kind := ParAttr[1].kind
        ELSE
          CompilerError("assertion violation")
        END (* IF *)
      ELSE
        UseObject (ParAttr[1]); (*fws,89/01/19*)
        result.type := TypeCHAR; 
        result.kind := ParAttr[1].kind;
        Cap (ParAttr[1].op,result.op)
      END (* IF *)
    END (* IF *)
  END StandardProcCAP;

(* -------------------------------------------------------------------------
   StandardProc.StandardProcCHR()
   -------------------------------------------------------------------------
   Performs semantic checks and code generation for standard function CHR.
   ------------------------------------------------------------------------- *)

  PROCEDURE StandardProcCHR;
  VAR 
    bool    : Value; 
    success : BOOLEAN;
    buffer  : ARRAY [0..1] OF CHAR;
    MinCharOp, MaxCharOp : DataOperand;
  BEGIN (* StandardProcCHR *)
    IF IsPar THEN
      IF ActPar.kind = IsError THEN
      ELSIF IsExpression(ActPar) THEN
        IF ActPar.type^.class = SubrangeType THEN
          ActPar.type := ActPar.type^.BaseTypeOfSubrangeType;
        END; (* IF *)
        CASE ActPar.type^.class OF
          ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
          ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
          ClassSIorSCorLIorLC, ClassSCorLIorLC :
            IF ActPar.kind = IsConstant THEN
              calc2(CalcLessOrEq, ActPar.val, OrdMaxCharValue, bool, success);
              IF success THEN
                IF ConvToBool(bool) THEN
                  ParAttr[1] := ActPar;
                  result := ActPar;
                  ParamOK := TRUE;
                ELSE
                  ERROR("argument out of range", ActPar.pos);
                END; (* IF *)
              ELSE
                CompilerError("assertion violation");
              END; (* IF *)
            ELSE
              ParAttr[1] := ActPar;
              result := ActPar;
              ParamOK := TRUE;
            END; (* IF *)
        | ClassERROR :
        ELSE
          ERROR("CARDINAL expected", ActPar.pos);
        END; (* CASE *)
      END; (* IF *)
     
    ELSE (* NOT IsPar *)
     
      IF ParAttr[1].kind = IsConstant THEN
        buffer[0] := CHR(ConvToShortCard(ParAttr[1].val));
        ConvertToValue(GetChar, buffer, 0, 0, result.val, success);
        IF success THEN 
          result.type := TypeCHAR;
          result.kind := IsConstant;
        ELSE
          CompilerError("assertion violation");
        END; (* IF *)
      ELSE
        UseObject(ParAttr[1]);
        IF RangeCheckOption THEN
          RuntimeRangeCheck(
            TypeCHAR, SignedType(ParAttr[1].type), CheckUpperBound, ParAttr[1]);
        END; (* IF *)
        result.type := TypeCHAR;
        result.kind := IsDynExpression;
        Coerce(
          ModeOf(ParAttr[1].type), ModeOf(result.type), ParAttr[1].op, result.op);
      END; (* IF *)
    END; (* IF *)
  END StandardProcCHR;

(* -------------------------------------------------------------------------
   StandardProc.StandardProcFLOAT()
   -------------------------------------------------------------------------
   Performs semantic checks and code generation for standard function FLOAT.
   ------------------------------------------------------------------------- *)

  PROCEDURE StandardProcFLOAT;
  BEGIN (* StandardProcFLOAT *)
    IF IsPar THEN
      Warning("FLOAT is deprecated, use VAL(REAL, ...) instead.", StandProc.pos);    
      IF ActPar.kind = IsError THEN
      ELSIF IsExpression(ActPar) THEN
        IF ActPar.type^.class = SubrangeType THEN
          ActPar.type := ActPar.type^.BaseTypeOfSubrangeType;
        END; (* IF *)
        CASE ActPar.type^.class OF
          ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
          ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC :
            ParAttr[1] := ActPar;
            result := ActPar;
            ParamOK := TRUE;
        ELSE
          ERROR("CARDINAL variable expected", ActPar.pos);
        END; (* CASE *)
      END; (* IF *)
       
    ELSE (* NOT IsPar *)
      IF ParAttr[1].kind = IsConstant THEN 
        ConstToOp(ParAttr[1], TypeLONGCARD);
      ELSE
        UseObject(ParAttr[1]);
        AdjustMode(ParAttr[1].type, TypeLONGCARD, ParAttr[1].op, ParAttr[1].op);
      END; (* IF *)
      result.type := TypeREAL;
      result.kind := IsDynExpression;
      (* Float expects a LONGCARD input operand *)
      Float(ParAttr[1].op, result.op);
       
    END; (* IF *)
  END StandardProcFLOAT;

  (*--------------------------------------------------------------------------*)
   
  PROCEDURE StandardProcHIGH;
  VAR 
    HighFieldAddressOp : AddressOperand; 
			 (* address of high field of open array descriptor *)
  BEGIN (* StandardProcHIGH *)
    IF IsPar THEN
     
      IF (ActPar.kind # IsError) 
	AND IsAddressable (ActPar)
        AND (ActPar.type^.class = ArrayType)
      THEN
        ParAttr[1] := ActPar; result := ActPar; ParamOK := TRUE;
      ELSE
        ERROR ("variable of array type expected",ActPar.pos);
      END; (* IF *)

    ELSE (* NOT IsPar *)
     
      (* HIGH returns a result of type LONGCARD if the argument is a open    *)
      (* array, in all other cases the result type is of the index type.     *)
      (* The compiler uses LONGCARD internally for index computation.        *)
       
      IF ParAttr[1].type^.IsOpenArray THEN
        result.type := TypeLONGCARD;
        result.kind := IsDynExpression;
	(* get the high field of open array descriptor *)
	OpenArrayHighField 
	  (ActPar.obj^.offset,ActPar.obj^.DefiningProcedure,HighFieldAddressOp);
	Content (OpenArrayIndexMode,HighFieldAddressOp,result.op);
      ELSE
        result.type := ParAttr[1].type^.IndexType;
        result.kind := IsConstant;
        result.val  := ParAttr[1].type^.upb;
      END; (* IF *)
      (* A operand was created (ParAttr[1].op), although this operand will  *)
      (* not be used later on. In order to set the corresponding register   *)
      (* of the operand free, skip operand.                                 *)
      SkipAddress (ParAttr[1].op);
     
    END; (* IF *)
  END StandardProcHIGH;

  (*--------------------------------------------------------------------------*)
   
(* -------------------------------------------------------------------------
   StandardProc.StandardProcMAX()
   -------------------------------------------------------------------------
   Performs semantic checks and code generation for standard function MAX.
   ------------------------------------------------------------------------- *)

  PROCEDURE StandardProcMAX;
  VAR
    lwb      : Value;
    workType : Type;
  BEGIN (* StandardProcMAX *)
    IF IsPar THEN
      IF ActPar.kind = IsTypeObj THEN
        CASE ActPar.type^.class OF
          ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
          ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
          ClassBOOLEAN, ClassCHAR, EnumerationType, SubrangeType :
            ParAttr[1] := ActPar;
            result     := ActPar;
            ParamOK    := TRUE;
        | ClassREAL :
            ParAttr[1].type := TypeREAL;
            ParAttr[1].kind := IsConstant;
            ParAttr[1].val  := MaxRealValue;
            result          := ActPar;
            ParamOK         := TRUE;
        | ClassLONGREAL :
            ParAttr[1].type := TypeLONGREAL;
            ParAttr[1].kind := IsConstant;
            ParAttr[1].val  := MaxLongRealValue;
            result          := ActPar;
            ParamOK         := TRUE;
        | ClassERROR :
        ELSE
          ERROR("scalar type expected", ActPar.pos);
        END; (* CASE *)
      ELSIF ActPar.kind # IsError THEN
        ERROR("type identifier expected", ActPar.pos);
      END; (* IF *)
     
    ELSE (* NOT IsPar *)
     
      result.kind := IsConstant;
      GetRange(ParAttr[1].type, lwb, result.val);
      workType := ParAttr[1].type;
      WHILE workType^.class = SubrangeType DO 
        workType := workType^.BaseTypeOfSubrangeType;
      END; (* WHILE *)
      CASE workType^.class OF
        ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
        ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64 :
          result.type := TypeOfArithmeticValue(result.val);
      ELSE
        result.type := workType;
      END; (* CASE *)
    END; (* IF *)
  END StandardProcMAX;

(* -------------------------------------------------------------------------
   StandardProc.StandardProcMIN()
   -------------------------------------------------------------------------
   Performs semantic checks and code generation for standard function MIN.
   ------------------------------------------------------------------------- *)

  PROCEDURE StandardProcMIN;
  VAR
    upb      : Value;
    workType : Type;
  BEGIN (* StandardProcMIN *)
    IF IsPar THEN
      IF ActPar.kind = IsTypeObj THEN
        CASE ActPar.type^.class OF
          ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
          ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
          ClassBOOLEAN, ClassCHAR, EnumerationType, SubrangeType :
            ParAttr[1] := ActPar;
            result     := ActPar;
            ParamOK    := TRUE;
        | ClassREAL :
            ParAttr[1].type := TypeREAL;
            ParAttr[1].kind := IsConstant;
            ParAttr[1].val  := MinRealValue;
            result          := ActPar;
            ParamOK         := TRUE;
        | ClassLONGREAL :
            ParAttr[1].type := TypeLONGREAL;
            ParAttr[1].kind := IsConstant;
            ParAttr[1].val  := MinLongRealValue;
            result          := ActPar;
            ParamOK         := TRUE;
        | ClassERROR :
        ELSE
          ERROR("scalar type expected", ActPar.pos);
        END; (* CASE *)
      ELSIF ActPar.kind # IsError THEN
        ERROR("type identifier expected", ActPar.pos);
      END; (* IF *)
     
    ELSE (* NOT IsPar *)
     
      result.kind := IsConstant;
      GetRange(ParAttr[1].type, result.val, upb);
      workType := ParAttr[1].type;
      WHILE workType^.class = SubrangeType DO 
        workType := workType^.BaseTypeOfSubrangeType;
      END; (* WHILE *)
      CASE workType^.class OF
        ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
        ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64 :
          result.type := TypeOfArithmeticValue(result.val);
      ELSE
        result.type := workType;
      END; (* CASE *)
    END; (* IF *)
  END StandardProcMIN;

(* -------------------------------------------------------------------------
   StandardProc.StandardProcODD()
   -------------------------------------------------------------------------
   Performs semantic checks and code generation for standard function ODD.
   ------------------------------------------------------------------------- *)
	(* ODD is called as a (sub) expression of a condition. It is even     *)
	(* possible that ODD is called as a subexpression of a NOT expression,*)
	(* which is a (sub) expression of a condition. Anyway, a jump has to  *)
	(* be generated, depending on the argument of ODD and the context.    *)
	(* The possible targets of the jump are given in 'BL' imported from   *)
	(* module TrBase.                                                     *)
	(*   +--------------------------------------------+                   *)
	(*   |       | BL.trueLabelFollows | InNotContext |                   *)
	(*   +--------------------------------------------+                   *)
	(*   | TRUE  |                     |              |                   *)
	(*   +--------------------------------------------+                   *)
	(*   | FALSE |                     |              |                   *)
	(*   +--------------------------------------------+                   *)

  PROCEDURE StandardProcODD;
  VAR 
    remainder, bool          : Value; 
    success1, success2, cond : BOOLEAN;
    TargetLabel              : Label;
  BEGIN
    IF IsPar THEN
       
      IF ActPar.kind = IsError THEN
      ELSIF IsExpression(ActPar) THEN
        IF ActPar.type^.class = SubrangeType THEN
          ActPar.type := ActPar.type^.BaseTypeOfSubrangeType;
        END; (* IF *)
        CASE ActPar.type^.class OF
          ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
          ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
          ClassSIorLI, ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC :
            ParAttr[1] := ActPar;
            result     := ActPar;
            ParamOK    := TRUE;
        | ClassERROR :
        ELSE
          ERROR("arithmetic type expected", ActPar.pos); 
        END; (* CASE *)
      END; (* IF *)
     
    ELSE (* NOT IsPar *)
     
      IF InConditionContext THEN
        cond := NOT BL.trueLabelFollows;
        IF cond THEN
          TargetLabel := BL.trueLabel;
        ELSE
          TargetLabel := BL.falseLabel;
        END; (* IF *)
        IF ParAttr[1].kind = IsConstant THEN
          calc2(CalcMod, ParAttr[1].val, TwoValue, remainder, success1);
          IF success1 THEN
            calc2(CalcNotEq, remainder, ZeroValue, bool, success2);
            IF success2 THEN
              IF BL.trueLabelFollows THEN
                IF NOT ConvToBool(bool) THEN
                  Goto(BL.falseLabel);
                END; (* IF *)
              ELSE
                IF ConvToBool(bool) THEN
                  Goto(BL.trueLabel);
                END; (* IF *)
              END; (* IF *)
            ELSE
              CompilerError("assertion violation");
            END; (* IF *)
          END; (* IF *)
        ELSE
          UseObject(ParAttr[1]);
          TestOddAndBranch(
            ModeOf(ParAttr[1].type), cond, TargetLabel, ParAttr[1].op);
        END; (* IF *)
        OddCalledInConditionContext := TRUE;
         
      ELSE
         
        IF ParAttr[1].kind = IsConstant THEN
          calc2(CalcMod, ParAttr[1].val, TwoValue, remainder, success1);
          IF success1 THEN
            calc2(CalcNotEq, remainder, ZeroValue, bool, success2);
            IF success2 THEN
              result.type := TypeBOOLEAN;
              result.kind := IsConstant;
              result.val  := bool;
            ELSE
              CompilerError("assertion violation");
            END; (* IF *)
          ELSE
            CompilerError("assertion violation");
          END; (* IF *)
        ELSE
          result.type := TypeBOOLEAN;
          result.kind := IsDynExpression;
          UseObject(ParAttr[1]);
          TestOdd(ModeOf(ParAttr[1].type), TRUE, ParAttr[1].op, result.op);
        END (* IF *)
      END (* IF *)
    END (* IF *)
  END StandardProcODD;

  (*--------------------------------------------------------------------------*)
   
(* -------------------------------------------------------------------------
   StandardProc.StandardProcORD()
   -------------------------------------------------------------------------
   Performs semantic checks and code generation for standard function ORD.
   ------------------------------------------------------------------------- *)

  PROCEDURE StandardProcORD;
  VAR
    ResultType : Type;
  BEGIN (* StandardProcORD *)
    IF IsPar THEN
       
      IF ActPar.kind = IsError THEN
      ELSIF IsExpression(ActPar) THEN
        IF ActPar.type^.class = SubrangeType THEN
          ActPar.type := ActPar.type^.BaseTypeOfSubrangeType;
        END; (* IF *)
        CASE ActPar.type^.class OF
          ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
          ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
          ClassSIorLI, ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC,
          ClassCHAR, ClassBOOLEAN, EnumerationType :
            ParAttr[1] := ActPar;
            result     := ActPar;
            ParamOK    := TRUE;
        | ClassERROR :
        ELSE
          ERROR("argument has wrong type", ActPar.pos);
        END; (* CASE *)
      END; (* IF *)
       
    ELSE (* NOT IsPar *)
     
      IF (ParAttr[1].type^.class = ClassINT64)
        OR (ParAttr[1].type^.class = ClassLONGINT)
        OR (ParAttr[1].type^.class = ClassCARD64)
        OR (ParAttr[1].type^.class = ClassLONGCARD) THEN
        ResultType := TypeCARD64
      ELSE
        ResultType := TypeCARD32
      END; (* IF *)
      
      CASE ParAttr[1].type^.class OF
        ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64, ClassSIorLI :
          IF ParAttr[1].kind = IsConstant THEN 
            ConstToOp(ParAttr[1], ParAttr[1].type);
          ELSE
            UseObject(ParAttr[1]);
          END; (* IF *)
          IF RangeCheckOption THEN
            RuntimeRangeCheck(
              ResultType, CheckLowerBound, CheckUpperBound, ParAttr[1]);
          END; (* IF *)
          result.type := ResultType;
          result.kind := IsDynExpression;
          AdjustMode(ParAttr[1].type, ResultType, ParAttr[1].op, result.op);
 
      | ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
        ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC :
          IF ParAttr[1].kind = IsConstant THEN
            result.type := TypeOfArithmeticValue(ParAttr[1].val);
            result.kind := IsConstant;
            result.val  := ParAttr[1].val;
          ELSE
            UseObject(ParAttr[1]);
            IF RangeCheckOption THEN
              RuntimeRangeCheck(
                ResultType, CheckLowerBound, CheckUpperBound, ParAttr[1]);
            END; (* IF *)
            result.type := ResultType;
            result.kind := IsDynExpression;
            AdjustMode(ParAttr[1].type, ResultType, ParAttr[1].op, result.op);
          END; (* IF *)

      | ClassCHAR :
          IF ParAttr[1].kind = IsConstant THEN
            result.type := TypeSIorSCorLIorLC;
            result.kind := IsConstant;
            ConvertShortCardToValue(ORD(ConvToChar(ParAttr[1].val)), result.val);
          ELSE
            UseObject(ParAttr[1]);
            IF RangeCheckOption THEN
              RuntimeRangeCheck(
                ResultType, CheckLowerBound, CheckUpperBound, ParAttr[1]);
            END; (* IF *)
            result.type := ResultType;
            result.kind := IsDynExpression;
            AdjustMode(ParAttr[1].type, ResultType, ParAttr[1].op, result.op);
          END; (* IF *)
 
      | EnumerationType, ClassBOOLEAN :
          IF ParAttr[1].kind = IsConstant THEN
            result.type := TypeSIorSCorLIorLC;
            result.kind := IsConstant;
            ConvertShortCardToValue(OrdOfValue(ParAttr[1].val), result.val);
          ELSE
            UseObject(ParAttr[1]);
            IF RangeCheckOption THEN
              RuntimeRangeCheck(
                ResultType, CheckLowerBound, CheckUpperBound, ParAttr[1]);
            END; (* IF *)
            result.type := ResultType;
            result.kind := IsDynExpression;
            AdjustMode(ParAttr[1].type, ResultType, ParAttr[1].op, result.op);
          END; (* IF *)
         
      | ClassERROR :
      ELSE
        CompilerError("assertion violation");
      END; (* CASE *)
    END; (* IF *)
  END StandardProcORD;

  (*--------------------------------------------------------------------------*)
   
  PROCEDURE StandardProcSIZE;
   
    VAR 
      VarType            : Type; 
      HighFieldAddressOp : AddressOperand;
      ElemSizeOp, HighOp : DataOperand;
      SizeOp, SizeOp1    : DataOperand; 
      SizeTempo          : DataTempo;

  BEGIN (* StandardProcSIZE *)
    IF IsPar THEN
     
      IF ActPar.kind = IsError THEN
      ELSIF ActPar.kind = IsTypeObj THEN
	IF ActPar.type^.class = ClassNIL THEN
	  ERROR ("variable or type expected",ActPar.pos);
	ELSE
	  ParAttr[1] := ActPar; result := ActPar; ParamOK := TRUE;
	END; (* IF *)
      ELSIF IsAddressable (ActPar) THEN
	ParAttr[1] := ActPar; result := ActPar; ParamOK := TRUE;
      ELSE
        ERROR ("variable or type expected",ActPar.pos);
      END; (* IF *)
     
    ELSE (* NOT IsPar *)

      (* SIZE returns a result of type LONGCARD if the argument is a open    *)
      (* array, in all other cases the result type depends on the range of   *)
      (* result value. The compiler uses LONGCARD internally for index       *)
      (* computation.                                                        *)
       
      IF ParAttr[1].kind = IsTypeObj THEN
        result.kind := IsConstant;
        ConvertLongCardToValue (ParAttr[1].type^.size, result.val);
        result.type := TypeOfArithmeticValue (result.val);
      ELSIF IsAddressable (ParAttr[1]) THEN
        VarType := ParAttr[1].type;
        IF (VarType^.class = ArrayType) AND (VarType^.IsOpenArray) THEN
          result.type := TypeLONGCARD;
	  result.kind := IsDynExpression;
	  (* size := high * AdjustedElemSize + AdjustedElemSize *)
	  OpenArrayHighField
	    (ParAttr[1].obj^.offset,ParAttr[1].obj^.DefiningProcedure,
	    HighFieldAddressOp);
	  Content (OpenArrayIndexMode,HighFieldAddressOp,HighOp);
	  DeclareDataTempo (OpenArrayIndexMode,SizeTempo);
	  LongCardConstant
	    (AdjustedArrayElemSize(ParAttr[1].type^.ComponentType^.size,
				   ParAttr[1].type^.ComponentType^.align), (* HE 04/90 *) 
	    ElemSizeOp);
	  FixedMult (OpenArrayIndexMode,HighOp,ElemSizeOp,SizeOp);
	  AssignDataTempo (OpenArrayIndexMode,SizeTempo,SizeOp);
	  UseDataTempo (OpenArrayIndexMode,SizeTempo,SizeOp1);
	  LongCardConstant
	    (AdjustedArrayElemSize(ParAttr[1].type^.ComponentType^.size,
		 ParAttr[1].type^.ComponentType^.align), (* HE 04/90 *) 
	    ElemSizeOp);
	  FixedPlus (OpenArrayIndexMode,SizeOp1,ElemSizeOp,result.op);
	  AdjustMode (OpenArrayIndexType,result.type,result.op,result.op);
	ELSE
	  result.kind := IsConstant;
	  ConvertLongCardToValue (VarType^.size, result.val);
          result.type := TypeOfArithmeticValue (result.val);
        END; (* IF *)
        (* A operand was created (ParAttr[1].op), although this operand will*)
        (* not be used later on. In order to set the corresponding register *)
        (* of the operand free, skip operand.                               *)
	SkipAddress (ParAttr[1].op);
      ELSE
	CompilerError ("assertion violation");
      END; (* IF *)
       
    END; (* IF *)
  END StandardProcSIZE;

  (*--------------------------------------------------------------------------*)
   
  PROCEDURE StandardProcTRUNC;
   
  VAR bool : Value; success : BOOLEAN;
   
  BEGIN (* StandardProcTRUNC *)
    IF IsPar THEN
      Warning("TRUNC is deprecated, use VAL(CARDINAL, ...) instead.",
        StandProc.pos);
      IF ActPar.kind = IsError THEN
      ELSIF IsExpression (ActPar) THEN
        IF (ActPar.type^.class = ClassREAL)
	  (*$$$$$ OR (ActPar.type^.class=ClassLONGREAL) $$$$$*)
	  OR (ActPar.type^.class=ClassSRorLR)
	THEN
	  IF ActPar.kind = IsConstant THEN
	    IF ActPar.type^.class = ClassLONGREAL THEN
	      calc2 (CalcLess,ActPar.val,LongRealZeroValue,bool,success);
	    ELSE
	      calc2 (CalcLess,ActPar.val,RealZeroValue,bool,success);
	    END; (* IF *)
	    IF success THEN
	      IF ConvToBool (bool) THEN
		ERROR ("non-negative expected as TRUNC argument",ActPar.pos);
	      ELSE
		IF ActPar.type^.class = ClassLONGREAL THEN
	          ConstToOp (ActPar,ActPar.type);
		ELSIF ActPar.type^.class = ClassREAL THEN
	          ConstToOp (ActPar,ActPar.type);
		ELSE
		  ValueToOp (ActPar.val,ActPar.type,TypeREAL,ActPar.op,ActPar.pos);
		  ActPar.type := TypeREAL;
		  ActPar.kind := IsDynExpression;
		END; (* IF *)
	        ParAttr[1] := ActPar; result := ActPar; ParamOK := TRUE;
	      END; (* IF *)
	    ELSE
	      CompilerError ("assertion violation");
	    END; (* IF *)
	  ELSE (* ActPar.kind # IsConstant *)
	    (* SC: ActPar.op >= 0.0 $$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$ *)
	    ParAttr[1] := ActPar; result := ActPar; ParamOK := TRUE;
	  END; (* IF *)
        ELSE
	  ERROR ("REAL variable or constant expected",ActPar.pos);
        END; (* IF *)
      END; (* IF *)

    ELSE (* NOT IsPar *)
      IF ParAttr[1].kind # IsConstant THEN UseObject (ParAttr[1]) END;
      result.type := TypeLONGCARD;
      result.kind := IsDynExpression;
      Trunc 
	(ModeOf(ParAttr[1].type),ModeOf(result.type),ParAttr[1].op,result.op);
       
    END; (* IF *)
  END StandardProcTRUNC;

(* -------------------------------------------------------------------------
   StandardProc.StandardProcVAL()
   -------------------------------------------------------------------------
   Performs semantic checks and code generation for standard function VAL.
   ------------------------------------------------------------------------- *)

  PROCEDURE StandardProcVAL;
  VAR 
    ok,
    success,
    success1,
    success2        : BOOLEAN;
    lr              : LONGREAL;
    minVal, maxVal,
    bool1, bool2    : Value;
    buff            : ARRAY [0..1] OF CHAR;
    tmpOp           : DataOperand;
  BEGIN (* StandardProcVAL *)
    IF IsPar THEN

      IF ParNum = 1 THEN
       
        (* check type identifier *)
        IF ActPar.kind = IsError THEN
        ELSIF ActPar.kind = IsTypeObj THEN
          IF ActPar.type^.class = SubrangeType THEN
            ActPar.type := ActPar.type^.BaseTypeOfSubrangeType;
          END; (* IF *)
          CASE ActPar.type^.class OF
            ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
            ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
            ClassREAL, ClassLONGREAL,
            ClassCHAR, EnumerationType :
              ParAttr[1] := ActPar;
              result := ActPar;
              ParamOK := TRUE;
          | ClassERROR :
          ELSE
            ERROR("numeric or ordinal type identifier expected", ActPar.pos);
          END; (* CASE *)
        ELSE
          ERROR("type identifier expected", ActPar.pos);
        END; (* IF *)
     
      ELSIF ParNum = 2 THEN
       
        IF ActPar.kind = IsError THEN
        ELSIF IsExpression(ActPar) THEN
          IF ValueParamCompatible(
               TypeSIorSCorLIorLC, ActPar, DontEmitErrMsg, ActPar.pos)
             OR (ActPar.type^.class = ClassCARD32)
             OR (ActPar.type^.class = ClassINT32)
              OR (ActPar.type^.class = ClassCARD64)
             OR (ActPar.type^.class = ClassINT64)
             OR (ActPar.type^.class = ClassREAL)
             OR (ActPar.type^.class = ClassLONGREAL)
             OR (ActPar.type^.class = ClassSRorLR) THEN
            ParAttr[2] := ActPar;
            result       := ActPar;
            ParamOK      := TRUE;
          ELSE
            ERROR("numeric or ordinal expression expected", ActPar.pos);
          END; (* IF *)
        END; (* IF *)
         
      END; (* IF *)

    ELSE (* NOT IsPar *)
       
      (* ParAttr[1] denotes the destination type T in VAL(T, x) *)
      (* ParAttr[2] denotes the source value x in VAL(T, x)     *)
     
      CASE ParAttr[1].type^.class OF
       
        ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
        ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64 :

          CASE ParAttr[2].type^.class OF
            ClassREAL, ClassLONGREAL, ClassSRorLR :
              IF ParAttr[2].kind = IsConstant THEN
                GetRange(ParAttr[1].type, minVal, maxVal);
                ConvLongRealToWhole(
                  ParAttr[2].val, SignedType(ParAttr[1].type),
                  minVal, maxVal, result.val, ok);
                IF ok THEN
                  result.type := ParAttr[1].type;
                  result.kind := IsConstant;
                ELSE
                  ERROR("real value exceeds range of destination type",
                        ParAttr[2].pos);
                END; (* IF *)
              ELSE
                UseObject(ParAttr[2]);
                result.type := ParAttr[1].type;
                result.kind := IsDynExpression;
                CASE ParAttr[1].type^.class OF
                  ClassSHORTCARD :
                    Trunc(ModeOf(ParAttr[2].type), ModeOf(TypeLONGCARD),
                          ParAttr[2].op, tmpOp);
                    IF RangeCheckOption THEN
                      result.op := tmpOp;
                      RuntimeRangeCheck(
                        ParAttr[1].type, CheckLowerBound, CheckUpperBound, result);
                    END; (* IF *)
                    AdjustMode(TypeLONGCARD, TypeSHORTCARD, tmpOp, result.op);
                | ClassCARD32 :
                    Trunc
                      (ModeOf(ParAttr[2].type),
                       ModeOf(TypeINT64), ParAttr[2].op, tmpOp);
                    IF RangeCheckOption THEN
                      result.op := tmpOp;
                      RuntimeRangeCheck(
                        ParAttr[1].type, CheckLowerBound, CheckUpperBound, result);
                    END; (* IF *)
                    AdjustMode(TypeINT64, TypeCARD32, tmpOp, result.op);
                | ClassLONGCARD,
                  ClassCARD64 :
                    Trunc(ModeOf(ParAttr[2].type), ModeOf(TypeCARD64),
                          ParAttr[2].op, result.op);
                | ClassSHORTINT :
                    Trunc(ModeOf(ParAttr[2].type), ModeOf(TypeLONGINT),
                          ParAttr[2].op, tmpOp);
                    IF RangeCheckOption THEN
                      result.op := tmpOp;
                      RuntimeRangeCheck(
                        ParAttr[1].type, CheckLowerBound, CheckUpperBound, result);
                    END; (* IF *)
                    AdjustMode(TypeLONGINT, TypeSHORTINT, tmpOp, result.op);
                | ClassINT32 :
                    Trunc(ModeOf(ParAttr[2].type), ModeOf(TypeINT32),
                          ParAttr[2].op, result.op);
                | ClassLONGINT,
                  ClassINT64 :
                    Trunc(ModeOf(ParAttr[2].type), ModeOf(TypeINT64),
                          ParAttr[2].op, result.op);
                ELSE
                  CompilerError("assertion violation");
                END; (* CASE *)
              END; (* IF *)
          ELSE
            IF ParAttr[2].kind = IsConstant THEN 
              IF ConstantIsInRange(ParAttr[1].type, ParAttr[2].type,
                                   ParAttr[2].val, ParAttr[2].pos) THEN
                ConstToOp(ParAttr[2], ParAttr[1].type);
                result.type := ParAttr[1].type;
                result.kind := IsDynExpression;
                AdjustMode(ParAttr[1].type, result.type, ParAttr[2].op, result.op);
              ELSE
                ERROR("ordinal number exceeds range of destination type",
                      ParAttr[2].pos);
              END; (* IF *)
            ELSE
              UseObject(ParAttr[2]);
              IF RangeCheckOption THEN
                RuntimeRangeCheck(
                  ParAttr[1].type, CheckLowerBound, CheckUpperBound, ParAttr[2]);
              END; (* IF *)
              result.type := ParAttr[1].type;
              result.kind := IsDynExpression;
              AdjustMode(ParAttr[2].type, result.type, ParAttr[2].op, result.op);
            END; (* IF *)
          END; (* CASE *)

      | ClassREAL, ClassLONGREAL :

          CASE ParAttr[2].type^.class OF
            ClassREAL, ClassLONGREAL, ClassSRorLR :
              IF ParAttr[2].kind = IsConstant THEN
                lr := ConvToLongReal(ParAttr[2].val);
                IF (ParAttr[1].type^.class = ClassREAL)
                   AND ((lr < MinRealValue.LongRealVal)
                        OR (lr > MaxRealValue.LongRealVal)) THEN
                  ERROR("real value exceeds range of destination type",
                        ParAttr[2].pos);
                ELSE
                  ConvertLongRealToValue(lr, result.val);
                  result.type := ParAttr[1].type;
                  result.kind := IsConstant;
                END; (* IF *)
              ELSE
                UseObject(ParAttr[2]);
                result.type := ParAttr[1].type;
                result.kind := IsDynExpression;
                IF ModeOf(ParAttr[2].type) # ModeOf(ParAttr[1].type) THEN
                  Coerce(ModeOf(ParAttr[2].type), ModeOf(ParAttr[1].type),
                         ParAttr[2].op, result.op);
                ELSE
                  result.op := ParAttr[2].op;
                END; (* IF *)
              END; (* IF *)
          ELSE
            IF ParAttr[2].kind = IsConstant THEN
              ConvWholeToLongReal(ParAttr[2].val, lr, ok);
              IF NOT ok THEN
                ERROR("value cannot be converted to real", ParAttr[2].pos);
              ELSIF (ParAttr[1].type^.class = ClassREAL)
                    AND ((lr < MinRealValue.LongRealVal)
                         OR (lr > MaxRealValue.LongRealVal)) THEN
                ERROR("value exceeds range of destination type",
                      ParAttr[2].pos);
              ELSE
                ConvertLongRealToValue(lr, result.val);
                result.type := ParAttr[1].type;
                result.kind := IsConstant;
              END; (* IF *)
            ELSE
              UseObject(ParAttr[2]);
              result.type := ParAttr[1].type;
              result.kind := IsDynExpression;
              IF ParAttr[2].type^.class = ClassCARD64 THEN
                FloatMode(ModeOf(TypeCARD64), ParAttr[2].op, result.op);
              ELSIF ParAttr[2].type^.class = ClassINT64 THEN
                FloatMode(ModeOf(TypeINT64), ParAttr[2].op, result.op);
              ELSIF SignedType(ParAttr[2].type) THEN
                AdjustMode(ParAttr[2].type, TypeLONGINT, ParAttr[2].op, tmpOp);
                FloatMode(ModeOf(TypeLONGINT), tmpOp, result.op);
              ELSE
                AdjustMode(ParAttr[2].type, TypeLONGCARD, ParAttr[2].op, tmpOp);
                Float(tmpOp, result.op);
              END; (* IF *)
            END; (* IF *)
          END; (* CASE *)

      | ClassCHAR :
          IF ParAttr[2].kind = IsConstant THEN
            calc2(CalcLessOrEq, ParAttr[2].val, MaxCharValueAsCardinal,
                  bool1, success1);
            IF ConvToBool(bool1) THEN
              calc2(CalcGreaterOrEq, ParAttr[2].val, ZeroValue,
                    bool2, success2);
              IF ConvToBool(bool2) THEN
                buff[0] := CHR(OrdOfValue(ParAttr[2].val));
                ConvertToValue(GetChar, buff, 0, 0, result.val, success);
                result.type := TypeCHAR;
                result.kind := IsConstant;
              ELSE
                ERROR("non-negative ordinal expected", ParAttr[2].pos);
              END; (* IF *)
            ELSE
              ERROR("ordinal exceeds range of destination type", ParAttr[2].pos);
            END; (* IF *)
          ELSE
            UseObject(ParAttr[2]);
            IF RangeCheckOption THEN
              RuntimeRangeCheck(
                ParAttr[1].type, CheckLowerBound, CheckUpperBound, ParAttr[2]);
            END; (* IF *)
            result.type := ParAttr[1].type;
            result.kind := IsDynExpression;
            AdjustMode(
              ParAttr[2].type, ParAttr[1].type, ParAttr[2].op, result.op);
          END; (* IF *)

      | EnumerationType :
          IF ParAttr[2].kind = IsConstant THEN
            calc2(CalcGreaterOrEq, ParAttr[2].val, ZeroValue, bool1, success);
            IF ConvToBool(bool1) THEN
              calc2(CalcLessOrEq, ParAttr[2].val, ParAttr[1].type^.MaxVal,
                    bool2, success);
              IF ConvToBool(bool2) THEN
                result.type := ParAttr[1].type;
                result.kind := IsConstant;
                result.val  := ParAttr[2].val;
              ELSE
                ERROR("ordinal exceeds range of destination type", ParAttr[2].pos);
              END; (* IF *)
            ELSE
              ERROR("non-negative ordinal expected", ParAttr[2].pos);
            END; (* IF *)
          ELSE
            UseObject(ParAttr[2]);
            IF RangeCheckOption THEN
              RuntimeRangeCheck(
                ParAttr[1].type, CheckLowerBound, CheckUpperBound, ParAttr[2]);
            END; (* IF *)
            result.type := ParAttr[1].type;
            result.kind := IsDynExpression;
            AdjustMode(
              ParAttr[2].type, ParAttr[1].type, ParAttr[2].op, result.op);
          END; (* IF *)
           
      | ClassERROR :
      ELSE
        CompilerError("assertion violation");
      END; (* CASE *)
       
    END; (* IF *)
  END StandardProcVAL;

(* -------------------------------------------------------------------------
   StandardProc.StandardProcINC(negate)
   -------------------------------------------------------------------------
   Performs semantic checks and code generation for INC and DEC.
   INC (LeftPar),           if negate = FALSE and ParNum = 1
   INC (LeftPar, RightPar), if negate = FALSE and ParNum = 2
   DEC (LeftPar),           if negate = TRUE  and ParNum = 1
   DEC (LeftPar, RightPar), if negate = TRUE  and ParNum = 2
   ------------------------------------------------------------------------- *)

  PROCEDURE StandardProcINC ( negate : BOOLEAN );
  VAR
    val, MaxVal, bool  : Value; 
    success, erroneous : BOOLEAN; 
    BaseType1          : Type;
    BaseType2          : Type;
  BEGIN (* StandardProcINC *)
    IF IsPar THEN
     
      IF ParNum = 1 THEN
       
        (* check left parameter *)
        IF ActPar.kind = IsError THEN
        ELSIF IsAddressable(ActPar) THEN
     
          IF ActPar.type^.class = SubrangeType THEN
            BaseType1 := ActPar.type^.BaseTypeOfSubrangeType;
          ELSE
            BaseType1 := ActPar.type;
          END; (* IF *)
       
          CASE BaseType1^.class OF
            ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
            ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
            ClassCHAR, EnumerationType, ClassADDRESS, ClassBOOLEAN :
              ParAttr[1] := ActPar;
              result := ActPar;
              ParamOK := TRUE;
          | ClassERROR :
          ELSE
            ERROR("other type expected", ActPar.pos);
          END; (* CASE *)
       
        ELSE
          ERROR("variable expected", ActPar.pos);
        END; (* IF *)

      ELSIF ParNum = 2 THEN
         
        (* check right parameter *)
        IF (ActPar.kind = IsError) OR (ParAttr[1].kind = IsError) THEN
        ELSIF IsExpression(ActPar) THEN
         
          IF ParAttr[1].type^.class = SubrangeType THEN
            BaseType1 := ParAttr[1].type^.BaseTypeOfSubrangeType;
          ELSE
            BaseType1 := ParAttr[1].type;
          END; (* IF *)
          IF ActPar.type^.class = SubrangeType THEN
            BaseType2 := ActPar.type^.BaseTypeOfSubrangeType;
          ELSE
            BaseType2 := ActPar.type;
          END; (* IF *)

          CASE BaseType1^.class OF
            ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
            ClassSHORTINT, ClassINT32, ClassLONGINT, ClassINT64,
            ClassADDRESS :
              IF AssignCompatible(BaseType1,
                ActPar, DontEmitErrMsg, StandProc.pos) THEN
                IF (BaseType1^.class # ClassADDRESS) AND
                   (BaseType2^.class = ClassADDRESS) THEN
                  ERROR("this combination of arguments not expected here",
                        StandProc.pos);
                ELSE
                  ParAttr[2] := ActPar;
                  result       := ActPar;
                  ParamOK      := TRUE;
                END; (* IF *)
              ELSE
                ERROR("not assign compatible with first argument", ActPar.pos);
              END; (* IF *)
          | ClassCHAR, EnumerationType :
              IF (Compatible(BaseType2, TypeSIorSCorLIorLC,
                             DontEmitErrMsg, StandProc.pos)
                  OR (BaseType2^.class = ClassCARD32)
                  OR (BaseType2^.class = ClassCARD64)
                  OR (BaseType2^.class = ClassINT32)
                  OR (BaseType2^.class = ClassINT64))
                 AND (BaseType2^.class # ClassADDRESS) THEN
                ParAttr[2] := ActPar;
                result       := ActPar;
                ParamOK      := TRUE;
              ELSE
                ERROR("CARDINAL / INTEGER expression expected", ActPar.pos);
              END; (* IF *)
          | ClassERROR :
          ELSE
            ERROR("other type expected", ActPar.pos);
          END; (* CASE *)
   
        END; (* IF *)
      END; (* IF *)

    ELSE (* NOT IsPar *)
     
      (* code generation *)
      IF ParNum = 1 THEN
        IF negate THEN
          Dec1(ModeOf(ParAttr[1].type), ParAttr[1].op);
        ELSE
          Inc1(ModeOf(ParAttr[1].type), ParAttr[1].op);
        END; (* IF *)
      ELSE (* ParNum = 2 is asserted *)
        IF ParAttr[2].kind = IsConstant THEN 
          ConstToOp(ParAttr[2], ParAttr[1].type);
        ELSE
          UseObject(ParAttr[2]);
          AdjustMode(ParAttr[2].type, ParAttr[1].type,
                     ParAttr[2].op, ParAttr[2].op);
        END; (* IF *)
        IF negate THEN
          Dec2(ModeOf(ParAttr[1].type), ParAttr[1].op, ParAttr[2].op);
        ELSE
          Inc2(ModeOf(ParAttr[1].type), ParAttr[1].op, ParAttr[2].op);
        END; (* IF *)
      END; (* IF *)
     
    END; (* IF *)
  END StandardProcINC;

  (*--------------------------------------------------------------------------*)
   
  PROCEDURE StandardProcDEC;
  BEGIN (* StandardProcDEC *)
    StandardProcINC (TRUE);
  END StandardProcDEC;

  (*--------------------------------------------------------------------------*)
   
  PROCEDURE StandardProcINCL ( include : BOOLEAN );
   
  (* Performs semantic checks and intermediate code generation for     *)
  (*         INCL (LeftPar,RightPar), if include = TRUE                *)
  (*         EXCL (LeftPar,RightPar), if include = FALSE               *)
   
  VAR SetBaseType : Type;
   
  BEGIN (* StandardProcINCL *)
    IF IsPar THEN

      IF ParNum = 1 THEN

	IF ActPar.kind = IsError THEN
        ELSIF IsAddressable (ActPar) THEN
          IF (ActPar.type^.class=ClassBITSET) OR (ActPar.type^.class=SetType) 
	  THEN
	    ParAttr[1] := ActPar; result := ActPar; ParamOK := TRUE;
          ELSE
	    ERROR ("variable of set type expected", ActPar.pos);
          END; (* IF *)
        ELSE
          ERROR ("variable of set type expected", ActPar.pos);
        END; (* IF *)
     
      ELSIF ParNum = 2 THEN
     
        IF ActPar.kind = IsError THEN
        ELSIF IsExpression (ActPar) THEN
	  IF ParAttr[1].type^.class = ClassBITSET THEN
	    SetBaseType := BitsetBaseType;
	  ELSIF ParAttr[1].type^.class = SetType THEN
	    SetBaseType := ParAttr[1].type^.BaseTypeOfSetType;
	  ELSE
	    SetBaseType := TypeERROR;
	  END; (* IF *)
	  IF AssignCompatible (SetBaseType,ActPar,DontEmitErrMsg,ActPar.pos) 
	  THEN
	    UseObject (ActPar);
	    IF IsInSetBaseRange (ActPar,ParAttr[1].type) THEN
	      ParAttr[2] := ActPar; result := ActPar; ParamOK := TRUE;
	    END; (* IF *)
	  ELSE
	    ERROR ("not compatible with set base type",ActPar.pos);
	  END; (* IF *)
        END; (* IF *)
	 
      END; (* IF *)
       
    ELSE (* NOT IsPar *)

      IF ParAttr[2].kind = IsConstant THEN 
        ConstToOp (ParAttr[2],ParAttr[2].type);
      END;
      IF include THEN
        Incl (ModeOf(ParAttr[2].type),ParAttr[1].op,ParAttr[2].op);
      ELSE
        Excl (ModeOf(ParAttr[2].type),ParAttr[1].op,ParAttr[2].op);
      END; (* IF *)
    END; (* IF *)
  END StandardProcINCL;

  (*--------------------------------------------------------------------------*)
   
  PROCEDURE StandardProcEXCL;
  BEGIN (* StandardProcEXCL *)
    StandardProcINCL (FALSE);
  END StandardProcEXCL;

(* -------------------------------------------------------------------------
   StandardProc.StandardProcsLOGandPOW()
   -------------------------------------------------------------------------
   Performs semantic checks and code generation for LOG2, POW2, LOG10, POW10.
   ------------------------------------------------------------------------- *)

  PROCEDURE StandardProcsLOGandPOW;
  VAR
    argType,
    origType  : Type;
    c64       : CARD64.CARD64T;
    stat      : NumStatus.Status;
    resVal    : Value;
    procIdx   : CgBase.ProcIndex;
    procOp    : DataOperand;
    paramSize : LONGINT;
    tmp64     : DataTempo;
  BEGIN (* StandardProcsLOGandPOW *)
    IF IsPar THEN
      IF ActPar.kind = IsError THEN
      ELSIF IsExpression(ActPar) THEN
        IF ActPar.type^.class = SubrangeType THEN
          ActPar.type := ActPar.type^.BaseTypeOfSubrangeType;
        END; (* IF *)
        CASE ActPar.type^.class OF
          ClassSHORTCARD, ClassCARD32, ClassLONGCARD, ClassCARD64,
          ClassSIorSCorLIorLC, ClassSCorLIorLC, ClassLIorLC :
            ParAttr[1] := ActPar;
            result     := ActPar;
            ParamOK    := TRUE;
        | ClassERROR :
        ELSE
          ERROR("cardinal type expected", ActPar.pos);
        END; (* CASE *)
      END; (* IF *)
    ELSE (* NOT IsPar *)
      argType := ParAttr[1].type;
      IF argType^.class = SubrangeType THEN
        argType := argType^.BaseTypeOfSubrangeType;
      END; (* IF *)
      IF ParAttr[1].kind = IsConstant THEN
        resVal := ZeroValue;
        ConvToCard64(ParAttr[1].val, c64);
        IF (StandProc.obj^.ProcName = ProcLOG2)
           OR (StandProc.obj^.ProcName = ProcLOG10) THEN
          IF StandProc.obj^.ProcName = ProcLOG2 THEN
            CARD64.Log2(c64, c64.lowBits, stat);
            c64.highBits := 0;
          ELSE
            CARD64.Log10(c64, c64.lowBits, stat);
            c64.highBits := 0;
          END; (* IF *)
          IF stat # NumStatus.Success THEN
            ERROR("constant out of range", ParAttr[1].pos);
            result.kind := IsError;
            RETURN;
          END; (* IF *)
        ELSE (* ProcPOW2 or ProcPOW10 *)
          IF (c64.highBits = 0)
            AND (c64.lowBits <=
              MaxArgForPOW(StandProc.obj^.ProcName, origType)) THEN
            IF StandProc.obj^.ProcName = ProcPOW2 THEN
              CARD64.Pow2(c64.lowBits, c64);
            ELSE
              CARD64.Pow10(c64.lowBits, c64);
            END; (* IF *)
          ELSE
            ERROR("constant out of range", ParAttr[1].pos);
            result.kind := IsError;
            RETURN;
          END; (* IF *)
        END; (* IF *)
        ConvertCard64ToValue(c64, resVal);
        result.kind := IsConstant;
        result.val  := resVal;
        IF (argType^.class = ClassSHORTCARD)
           OR (argType^.class = ClassCARD32)
           OR (argType^.class = ClassLONGCARD)
           OR (argType^.class = ClassCARD64) THEN
          result.type := argType;
        ELSE
          result.type := TypeOfArithmeticValue(resVal);
        END; (* IF *)
      ELSE (* Runtime expression *)
        IF (argType^.class # ClassSHORTCARD)
           AND (argType^.class # ClassCARD32)
           AND (argType^.class # ClassLONGCARD)
           AND (argType^.class # ClassCARD64) THEN
          argType := TypeOfArithmeticValue(ParAttr[1].val);
        END; (* IF *)
        result.type := argType;
        result.kind := IsDynExpression;
        IF argType^.class = ClassSHORTCARD THEN
          paramSize := 4;
          CASE StandProc.obj^.ProcName OF
            ProcLOG2:  procIdx := MakeRuntimeProcIndex("Log2_16_");
          | ProcPOW2:  procIdx := MakeRuntimeProcIndex("Pow2_16_");
          | ProcLOG10: procIdx := MakeRuntimeProcIndex("Log10_16_");
          | ProcPOW10: procIdx := MakeRuntimeProcIndex("Pow10_16_");
          END; (* CASE *)
        ELSIF argType^.class = ClassCARD32 THEN
          paramSize := 4;
          CASE StandProc.obj^.ProcName OF
            ProcLOG2:  procIdx := MakeRuntimeProcIndex("Log2_32_");
          | ProcPOW2:  procIdx := MakeRuntimeProcIndex("Pow2_32_");
          | ProcLOG10: procIdx := MakeRuntimeProcIndex("Log10_32_");
          | ProcPOW10: procIdx := MakeRuntimeProcIndex("Pow10_32_");
          END; (* CASE *)
        ELSE
          paramSize := 8;
          CASE StandProc.obj^.ProcName OF
            ProcLOG2:  procIdx := MakeRuntimeProcIndex("Log2_64_");
          | ProcPOW2:  procIdx := MakeRuntimeProcIndex("Pow2_64_");
          | ProcLOG10: procIdx := MakeRuntimeProcIndex("Log10_64_");
          | ProcPOW10: procIdx := MakeRuntimeProcIndex("Pow10_64_");
          END; (* CASE *)
        END; (* IF *)
        PreCall(paramSize);
        IF argType^.class = ClassSHORTCARD THEN
          UseObject(ParAttr[1]);
          AdjustMode(TypeSHORTCARD, TypeCARD32, ParAttr[1].op, ParAttr[1].op);
          PassValue(ModeOf(TypeCARD32), 0, ParAttr[1].op);
          ProcedureConstant(procIdx, procOp);
          Call(procOp);
          FunctionResult(ModeOf(TypeCARD32), result.op);
          PostCall(paramSize);
          AdjustMode(TypeCARD32, TypeSHORTCARD, result.op, result.op);
        ELSE
          IF ParAttr[1].kind = IsConstant THEN
            ConstToOp(ParAttr[1], argType);
          ELSE
            UseObject(ParAttr[1]);
          END; (* IF *)
          PassValue(ModeOf(argType), 0, ParAttr[1].op);
          ProcedureConstant(procIdx, procOp);
          Call(procOp);
          FunctionResult(ModeOf(result.type), result.op);
          PostCall(paramSize);
        END; (* IF *)
      END; (* IF *)
    END; (* IF *)
  END StandardProcsLOGandPOW;

(* -------------------------------------------------------------------------
   StandardProc.StandardProcHALT()
   -------------------------------------------------------------------------
   Aborts the running program.
   ------------------------------------------------------------------------- *)

  PROCEDURE StandardProcHALT;
  BEGIN (* StandardProcHALT *)
    SysCall (SysProcHALT);
  END StandardProcHALT;

  (*--------------------------------------------------------------------------*)

  PROCEDURE AdditionalStandardProcNEW;
   
  (* NEW ( PointerVariable );                                                 *)
  (* NEW is introduced as an additional standard procedure. This is an        *)
  (* extension of MODULA-2 (third edition).                                   *)
  (* NEW was available before in MODULA-2 (second edition).                   *)
   
  VAR
    AllocateProcOp    : DataOperand;
    NumberOfBytesOp   : DataOperand;
    OpaqueBaseType    : Type;
     
    (*------------------------------------------------------------------------*)
     
    PROCEDURE AllocateFound () : BOOLEAN;
       
    (* Returns TRUE, if an procedure ALLOCATE with the correct parameter      *)
    (* profile is found to be substituted for NEW.                            *)
    (* A correct ALLOCATE declaration that serves as a substitute for         *)
    (* NEW is of type:                                                        *)
    (*     PROCEDURE ( VAR ADDRESS; CARDINAL );   or                          *)
    (*     PROCEDURE ( VAR ADDRESS; LONGCARD );                               *)

    VAR correct : BOOLEAN;
       
    BEGIN (* AllocateFound *)
      correct := FALSE;
      apply (AllocateProcIdent,ActPar.pos,AllocateProcObj);
       
      IF AllocateProcObj^.class = ErrorObj THEN
        ERROR ("no ALLOCATE found for substitution",StandProc.pos);
      ELSIF ((AllocateProcObj^.class # ProcedureObj) OR
            (AllocateProcObj^.TypeOfProcedure^.ResultType^.class # ClassVOID))
      THEN
        ERROR ("ALLOCATE substituted for NEW is not a procedure",StandProc.pos);
      ELSE
       
	(* substituted ALLOCATE is a procedure *)
        AllocateProcType := AllocateProcObj^.TypeOfProcedure;
        IF AllocateProcType^.FirstParam = NIL THEN
	  (* ALLOCATE has no parameter *)
          ERROR 
           ("missing parameters of ALLOCATE substituted for NEW",StandProc.pos);
        ELSIF AllocateProcType^.FirstParam^.next = NIL THEN
	  (* ALLOCATE has only one parameter *)
          ERROR 
            ("missing parameter of ALLOCATE substituted for NEW",StandProc.pos);
        ELSIF AllocateProcType^.FirstParam^.next^.next # NIL THEN
	  (* ALLOCATE has more than two parameters *)
          ERROR 
            ("ALLOCATE substituted for NEW has too many parameters",
            StandProc.pos);
	ELSE
	   
	  (* substituted ALLOCATE has two parameters *)
	  AllocateProcParam1 := AllocateProcType^.FirstParam;
	  AllocateProcParam2 := AllocateProcType^.FirstParam^.next;
	   
	  (* check first parameter of ALLOCATE *)
	  IF (AllocateProcParam1^.type^.class # ClassADDRESS) AND
	     (AllocateProcParam1^.type^.class # PointerType)
	  THEN
	    ERROR
	      ("first par. of substituted ALLOCATE is not of type ADDRESS",
	      StandProc.pos);
	  ELSIF NOT AllocateProcParam1^.IsVarParam THEN
	    ERROR 
	      ("first par. of substituted ALLOCATE is not VAR par.",
	      StandProc.pos);
	  ELSE
	    correct := TRUE;
	  END; (* IF *)
	   
	  (* check second parameter of ALLOCATE *)
    IF (AllocateProcParam2^.type^.class # ClassCARD32) AND
      (AllocateProcParam2^.type^.class # ClassLONGCARD) AND
      (AllocateProcParam2^.type^.class # ClassCARD64) THEN

	    correct := FALSE;
	    ERROR
	      ("sec. param. of substituted ALLOCATE is not CARDINAL/LONGCARD",
	      StandProc.pos);
	  ELSIF AllocateProcParam2^.IsVarParam THEN
	    correct := FALSE;
	    ERROR 
	      ("sec. par. of substituted ALLOCATE is not value par.",
	      StandProc.pos);
	  END; (* IF *)
	   
        END; (* IF *)
      END; (* IF *)
      RETURN correct;
    END AllocateFound;
     
    (*------------------------------------------------------------------------*)

  BEGIN (*AdditionalStandardProcNEW *)
    IF IsPar THEN
     
      IF ActPar.kind = IsError THEN
        (* NOP *)
      ELSIF IsAddressable (ActPar)
        AND ((ActPar.type^.class=PointerType)
          OR (ActPar.type^.class=ClassOPAQUE)) THEN
        IF AllocateFound () THEN
          IF ActPar.type^.class = ClassOPAQUE THEN
            GetOpaqueBaseType(ActPar.type,OpaqueBaseType);
            IF OpaqueBaseType = NIL THEN
              ERROR("opaque type not expected",ActPar.pos);
              RETURN
            END; (* IF *)
            ActPar.type := OpaqueBaseType
          END; (* IF *)
          ParAttr[1] := ActPar;
          result := ActPar;
          ParamOK := TRUE
        END (* IF *)
      ELSE
        ERROR("variable of pointer type expected", ActPar.pos);
      END (* IF *)
    ELSE (* NOT IsPar *)
      (* Determine second ALLOCATE parameter,
         i.e. the number of bytes to be allocated *)
      IF ParAttr[1].type^.BaseTypeOfPointerType^.size <= 0 THEN
        CompilerError ("assertion violation");
      ELSE
        LongCardConstant
          (ParAttr[1].type^.BaseTypeOfPointerType^.size, NumberOfBytesOp);
      END; (* IF *)
       
      (* Push ALLOCATE parameters in reversed order onto runtime stack. *)
      PassValue
        (ModeOf(TypeCARD64), AllocateProcParam2^.offset, NumberOfBytesOp);
      PassAddress(AllocateProcParam1^.offset,ParAttr[1].op);
      ProcedureConstant(AllocateProcObj^.procindex,AllocateProcOp);
      Call(AllocateProcOp);
    END; (* IF *)
  END AdditionalStandardProcNEW;

  (*--------------------------------------------------------------------------*)
   
  PROCEDURE AdditionalStandardProcDISPOSE;
   
  (* DISPOSE ( PointerVariable );                                             *)
  (* DISPOSE is introduced as an additional standard procedure. This is an    *)
  (* extension of MODULA-2 (third edition).                                   *)
  (* DISPOSE was available before in MODULA-2 (second edition).               *)
   
    VAR DeallocateProcOp  : DataOperand;
	NumberOfBytesOp   : DataOperand;
	OpaqueBaseType    : Type;
     
    (*------------------------------------------------------------------------*)
     
    PROCEDURE DeallocateFound () : BOOLEAN;
       
    (* Returns TRUE, if an procedure DEALLOCATE with the correct parameter    *)
    (* profile is found to be substituted for DISPOSE.                        *)
    (* A correct DEALLOCATE declaration that serves as a substitute for       *)
    (* DISPOSE is of type:                                                    *)
    (*     PROCEDURE ( VAR ADDRESS; CARDINAL );  or                           *)
    (*     PROCEDURE ( VAR ADDRESS; LONGCARD );                               *)

    VAR correct : BOOLEAN;
       
    BEGIN (* DeallocateFound *)
      correct := FALSE;
      apply (DeallocateProcIdent,ActPar.pos,DeallocateProcObj);
       
      IF DeallocateProcObj^.class = ErrorObj THEN
        ERROR ("no DEALLOCATE found for substitution",StandProc.pos);
      ELSIF ((DeallocateProcObj^.class # ProcedureObj) OR
            (DeallocateProcObj^.TypeOfProcedure^.ResultType^.class # ClassVOID))
      THEN
        ERROR ("DEALLOCATE substituted for DISPOSE is not a procedure",
              StandProc.pos);
      ELSE
       
	(* substituted ALLOCATE is a procedure *)
        DeallocateProcType := DeallocateProcObj^.TypeOfProcedure;
        IF DeallocateProcType^.FirstParam = NIL THEN
	  (* DEALLOCATE has no parameter *)
          ERROR 
           ("missing parameters of DEALLOCATE substituted for DISPOSE",
	   StandProc.pos);
        ELSIF DeallocateProcType^.FirstParam^.next = NIL THEN
	  (* DEALLOCATE has only one parameter *)
          ERROR 
            ("missing parameter of DEALLOCATE substituted for DISPOSE",
	    StandProc.pos);
        ELSIF DeallocateProcType^.FirstParam^.next^.next # NIL THEN
	  (* DEALLOCATE has more than two parameters *)
          ERROR 
            ("DEALLOCATE substituted for DISPOSE has too many parameters",
            StandProc.pos);
	ELSE
	   
	  (* substituted DEALLOCATE has two parameters *)
	  DeallocateProcParam1 := DeallocateProcType^.FirstParam;
	  DeallocateProcParam2 := DeallocateProcType^.FirstParam^.next;
	   
	  (* check first parameter of DEALLOCATE *)
	  IF (DeallocateProcParam1^.type^.class # ClassADDRESS) AND
	     (DeallocateProcParam1^.type^.class # PointerType)
	  THEN
	    ERROR
	      ("first par. of substituted DEALLOCATE is not of type ADDRESS",
	      StandProc.pos);
	  ELSIF NOT DeallocateProcParam1^.IsVarParam THEN
	    ERROR 
	      ("first par. of substituted DEALLOCATE is not VAR par.",
	      StandProc.pos);
	  ELSE
	    correct := TRUE;
	  END; (* IF *)
	   
	  (* check second parameter of DEALLOCATE *)
    IF (AllocateProcParam2^.type^.class # ClassCARD32) AND
      (AllocateProcParam2^.type^.class # ClassLONGCARD) AND
      (AllocateProcParam2^.type^.class # ClassCARD64) THEN

	    correct := FALSE;
	    ERROR
	      ("sec. param. of substituted DEALLOCATE is not CARDINAL/LONGCARD",
	      StandProc.pos);
	  ELSIF DeallocateProcParam2^.IsVarParam THEN
	    correct := FALSE;
	    ERROR 
	      ("sec. par. of substituted DEALLOCATE is not value par.",
	      StandProc.pos);
	  END; (* IF *)
	   
        END; (* IF *)
      END; (* IF *)
      RETURN correct;
    END DeallocateFound;
     
    (*------------------------------------------------------------------------*)

  BEGIN (*AdditionalStandardProcDISPOSE *)
    IF IsPar THEN
     
      IF ActPar.kind = IsError THEN
        (* NOP *)
      ELSIF IsAddressable (ActPar)
        AND ((ActPar.type^.class=PointerType)
          OR (ActPar.type^.class=ClassOPAQUE)) THEN
        IF DeallocateFound () THEN
          IF ActPar.type^.class = ClassOPAQUE THEN
            GetOpaqueBaseType(ActPar.type,OpaqueBaseType);
            IF OpaqueBaseType = NIL THEN
              ERROR("opaque type not expected", ActPar.pos);
              RETURN
            END; (* IF *)
            ActPar.type := OpaqueBaseType
          END; (* IF *)
          ParAttr[1] := ActPar;
          result := ActPar;
          ParamOK := TRUE
        END; (* IF *)
      ELSE
        ERROR("variable of pointer type expected",ActPar.pos);
      END; (* IF *)
     
    ELSE (* NOT IsPar *)
     
      (* Determine second DEALLOCATE parameter,
         i.e. the number of bytes to be allocated. *)
      IF ParAttr[1].type^.BaseTypeOfPointerType^.size <= 0 THEN
        CompilerError ("assertion violation");
      ELSE
        LongCardConstant
          (ParAttr[1].type^.BaseTypeOfPointerType^.size, NumberOfBytesOp);
      END; (* IF *)
       
      (* Push DEALLOCATE parameters in reversed order onto runtime stack. *)
      PassValue
        (ModeOf(TypeCARD64), DeallocateProcParam2^.offset, NumberOfBytesOp);
      PassAddress (DeallocateProcParam1^.offset,ParAttr[1].op);
      ProcedureConstant (DeallocateProcObj^.procindex,DeallocateProcOp);
      Call(DeallocateProcOp);
    END; (* IF *)
  END AdditionalStandardProcDISPOSE;
   
  (*--------------------------------------------------------------------------*)
   
  PROCEDURE SYSTEMProcADR;
    VAR ArgArrayAddressFieldDataOp : DataOperand;
  BEGIN (* SYSTEMProcADR *)
    IF IsPar THEN
      IF ActPar.kind = IsError THEN
      ELSIF IsAddressable (ActPar) THEN
	ParAttr[1] := ActPar; result := ActPar; ParamOK := TRUE;
      ELSE
        ERROR ("variable expected",ActPar.pos);
      END; (* IF *)
    ELSE (* NOT IsPar *)
      result.type := TypeADDRESS;
      result.kind := IsDynExpression;
      Adr (ParAttr[1].op,result.op);
    END; (* IF *)
  END SYSTEMProcADR;

  (*--------------------------------------------------------------------------*)

  PROCEDURE SYSTEMProcCAST;
  BEGIN (* SYSTEMProcCAST *)
    IF IsPar THEN
      IF ParNum = 1 THEN
        IF ActPar.kind = IsError THEN
        ELSIF ActPar.kind = IsTypeObj THEN
          ParAttr[1] := ActPar;
          ParamOK := TRUE;
        ELSE
          ERROR("type identifier expected", ActPar.pos);
        END; (* IF *)
      ELSIF ParNum = 2 THEN
        IF ActPar.kind = IsError THEN
        ELSIF IsExpression(ActPar) THEN
          ParAttr[2] := ActPar;
          ParamOK := TRUE;
        ELSE
          ERROR("expression expected", ActPar.pos);
        END; (* IF *)
      END; (* IF *)
    ELSE (* NOT IsPar *)
      TypeTransfer(ParAttr[2], ParAttr[1].type, result, StandProc.pos, FALSE);
    END; (* IF *)
  END SYSTEMProcCAST;
   
  (*--------------------------------------------------------------------------*)

  PROCEDURE SYSTEMProcsBitOp;
  VAR
    t1, t2         : Type;
    minVal, maxVal : Value;
    bool1, bool2   : Value;
    isLit2         : BOOLEAN;
    ok1, ok2       : BOOLEAN;
  BEGIN
    IF IsPar THEN
      IF ActPar.kind = IsError THEN
      ELSIF ParNum = 1 THEN
        t1 := ActPar.type;
        IF ActPar.kind = IsConstant THEN
          ERROR("first operand may not be constant", ActPar.pos);
        ELSIF IsExpression(ActPar)
          AND (t1^.class # ClassSIorLI) AND (t1^.class # ClassSIorSCorLIorLC)
          AND (t1^.class # ClassSCorLIorLC) AND (t1^.class # ClassLIorLC)
          AND (t1^.class # ClassSRorLR) AND (t1^.class # ClassSTRING)
          AND ((t1^.size = 1) OR (t1^.size = 2) OR (t1^.size = 4)
            OR (t1^.size = 8)) THEN
          ParAttr[1] := ActPar; ParamOK := TRUE;
        ELSE
          ERROR("1, 2, 4, or 8-byte typed expression expected", ActPar.pos);
        END; (* IF *)
      ELSIF ParNum = 2 THEN
        t1 := ParAttr[1].type;
        t2 := ActPar.type;
        IF NOT IsExpression(ActPar) THEN
          ERROR("expression expected", ActPar.pos);
        ELSIF ActPar.kind = IsError THEN
        ELSIF t2 = t1 THEN
          ParAttr[2] := ActPar; ParamOK := TRUE;
        ELSIF ActPar.kind = IsConstant THEN
          isLit2 := (t2^.class = ClassSIorLI)
            OR (t2^.class = ClassSIorSCorLIorLC)
            OR (t2^.class = ClassSCorLIorLC)
            OR (t2^.class = ClassLIorLC);
          IF isLit2
            AND ((t1^.class = ClassSHORTCARD) OR (t1^.class = ClassLONGCARD)
              OR (t1^.class = ClassCARD32) OR (t1^.class = ClassCARD64)
              OR (t1^.class = ClassSHORTINT) OR (t1^.class = ClassLONGINT)
              OR (t1^.class = ClassINT32) OR (t1^.class = ClassINT64)
              OR (t1^.class = SubrangeType)) THEN
            GetRange(t1, minVal, maxVal);
            calc2(CalcLess, ActPar.val, minVal, bool1, ok1);
            calc2(CalcGreater, ActPar.val, maxVal, bool2, ok2);
            IF NOT ok1 OR NOT ok2 OR ConvToBool(bool1) OR ConvToBool(bool2) THEN
              ERROR("constant out of range", ActPar.pos);
            ELSE
              ActPar.type := t1;
              ParAttr[2] := ActPar;
              ParamOK := TRUE;
            END; (* IF *)
          ELSE
            ERROR("incompatible operand types", ActPar.pos);
          END; (* IF *)
        ELSE
          ERROR("incompatible operand types", ActPar.pos);
        END; (* IF *)
      END; (* IF *)
    ELSE (* NOT IsPar *)
      EmitBitOpCall(StandProc.obj^.ProcName, ParAttr[1], ParAttr[2], result);
    END; (* IF *)
  END SYSTEMProcsBitOp;

  PROCEDURE EmitBitOpCall
    ( proc     : StandardProcedure;
      valAttr1,
      valAttr2 : Attributes;
      VAR res  : Attributes );
  VAR
    interType  : Type;
    inAttr1    : Attributes;
    inAttr2    : Attributes;
    outAttr    : Attributes;
    procIdx    : CgBase.ProcIndex;
    procOp     : DataOperand;
    paramBytes : LONGINT;
  BEGIN
    CASE valAttr1.type^.size OF
      1 : interType := TypeWORD;
          IF proc = ProcBWAND THEN procIdx := MakeRuntimeProcIndex("BwAnd8_");
          ELSIF proc = ProcBWOR THEN procIdx := MakeRuntimeProcIndex("BwOr8_");
          ELSE procIdx := MakeRuntimeProcIndex("BwNot8_"); END;
    | 2 : interType := TypeSHORTCARD;
          IF proc = ProcBWAND THEN procIdx := MakeRuntimeProcIndex("BwAnd16_");
          ELSIF proc = ProcBWOR THEN procIdx := MakeRuntimeProcIndex("BwOr16_");
          ELSE procIdx := MakeRuntimeProcIndex("BwNot16_"); END;
    | 4 : interType := TypeCARD32;
          IF proc = ProcBWAND THEN procIdx := MakeRuntimeProcIndex("BwAnd32_");
          ELSIF proc = ProcBWOR THEN procIdx := MakeRuntimeProcIndex("BwOr32_");
          ELSE procIdx := MakeRuntimeProcIndex("BwNot32_"); END;
    | 8 : interType := TypeCARD64;
          IF proc = ProcBWAND THEN procIdx := MakeRuntimeProcIndex("BwAnd64_");
          ELSIF proc = ProcBWOR THEN procIdx := MakeRuntimeProcIndex("BwOr64_");
          ELSE procIdx := MakeRuntimeProcIndex("BwNot64_"); END;
    END; (* CASE *)
    TypeTransfer(valAttr1, interType, inAttr1, StandProc.pos, FALSE);
    IF inAttr1.kind = IsConstant THEN
      ConstToOp(inAttr1, interType)
    END; (* IF *)
    IF proc = ProcBWNOT THEN
      paramBytes := interType^.size;
      IF paramBytes < 4 THEN paramBytes := 4; END;
      PreCall(paramBytes);
      PassValue(ModeOf(interType), 0, inAttr1.op);
    ELSE
      TypeTransfer(valAttr2, interType, inAttr2, StandProc.pos, FALSE);
      IF inAttr2.kind = IsConstant THEN ConstToOp(inAttr2, interType); END;
      UseObject(inAttr2);
      paramBytes := interType^.size * 2;
      IF paramBytes < 8 THEN paramBytes := 8; END;
      PreCall(paramBytes);
      PassValue(ModeOf(interType), interType^.size, inAttr2.op);
      PassValue(ModeOf(interType), 0, inAttr1.op);
    END; (* IF *)
    ProcedureConstant(procIdx, procOp);
    Call(procOp);
    outAttr.type := interType; outAttr.kind := IsDynExpression;
    FunctionResult(ModeOf(interType), outAttr.op);
    PostCall(paramBytes);
    IF (valAttr1.type^.class = ArrayType)
       OR (valAttr1.type^.class = RecordType) THEN
      MakeAddress(valAttr1.type, interType, outAttr.op, res);
    ELSE
      TypeTransfer(outAttr, valAttr1.type, res, StandProc.pos, FALSE);
    END; (* IF *)
  END EmitBitOpCall;
  
  (*--------------------------------------------------------------------------*)

  PROCEDURE SYSTEMProcsBitShift;
  VAR
    t1, t2  : Type;
    shift64 : CARD64.CARD64T;
  BEGIN
    IF IsPar THEN
      IF ActPar.kind = IsError THEN
      ELSIF ParNum = 1 THEN
        t1 := ActPar.type;
        IF IsExpression(ActPar)
          AND (t1^.class # ClassSIorLI) AND (t1^.class # ClassSIorSCorLIorLC)
          AND (t1^.class # ClassSCorLIorLC) AND (t1^.class # ClassLIorLC)
          AND (t1^.class # ClassSRorLR) AND (t1^.class # ClassSTRING)
          AND ((t1^.size = 1) OR (t1^.size = 2) OR (t1^.size = 4)
            OR (t1^.size = 8)) THEN
          ParAttr[1] := ActPar; ParamOK := TRUE;
        ELSE
          ERROR("1, 2, 4, or 8-byte typed expression expected", ActPar.pos);
        END; (* IF *)
      ELSIF ParNum = 2 THEN
        t2 := ActPar.type;
        IF IsExpression(ActPar)
          AND ((t2^.class = ClassSHORTCARD) OR (t2^.class = ClassCARD32)
            OR (t2^.class = ClassSIorSCorLIorLC)
            OR (t2^.class = ClassSCorLIorLC) OR (t2^.class = ClassLIorLC)) THEN
          ParAttr[2] := ActPar; ParamOK := TRUE;
        ELSE
          ERROR("CARDINAL expected", ActPar.pos);
        END; (* IF *)
      END; (* IF *)
    ELSE (* NOT IsPar *)
      IF ParAttr[2].kind = IsConstant THEN
        ConvToCard64(ParAttr[2].val, shift64);
        IF (shift64.highBits # 0)
          OR (shift64.lowBits >= VAL(LONGCARD, ParAttr[1].type^.size * 8)) THEN
          ERROR("constant out of range", ParAttr[2].pos);
          result.kind := IsError;
          RETURN;
        END; (* IF *)
        IF ParAttr[1].kind = IsConstant THEN
          EvalConstBitShift(StandProc.obj^.ProcName,
            ParAttr[1].type, ParAttr[1].val, shift64.lowBits, result.val);
          result.type := ParAttr[1].type;
          result.kind := IsConstant;
          RETURN;
        END; (* IF *)
      END; (* IF *)
      EmitBitShiftCall(StandProc.obj^.ProcName, ParAttr[1], ParAttr[2], result);
    END; (* IF *)
  END SYSTEMProcsBitShift;

  PROCEDURE MakeAddress
    (     targetType : Type;
          interType  : Type;
          valOp      : DataOperand;
      VAR addrAttr   : Attributes );
  VAR
    tempo  : DataTempo;
    addrOp : AddressOperand;
  BEGIN (* MakeAddress *)
    DeclareDataTempo(ModeOf(interType), tempo);
    LocalVariable(tempo, addrOp);
    Assign(ModeOf(interType), addrOp, valOp);
    LocalVariable(tempo, addrAttr.op);
    addrAttr.type := targetType;
    addrAttr.kind := IsReferencedObject;
  END MakeAddress;

  PROCEDURE EmitBitShiftCall
    ( proc      : StandardProcedure;
      valAttr,
      shiftAttr : Attributes;
      VAR res   : Attributes );
  VAR
    interType  : Type;
    inAttr     : Attributes;
    outAttr    : Attributes;
    procIdx    : CgBase.ProcIndex;
    procOp     : DataOperand;
    paramBytes : LONGINT;
  BEGIN
    CASE valAttr.type^.size OF
      1 : interType := TypeWORD;
          IF proc = ProcSHL THEN procIdx := MakeRuntimeProcIndex("Shl8_");
          ELSIF proc = ProcSHR THEN procIdx := MakeRuntimeProcIndex("Shr8_");
          ELSE procIdx := MakeRuntimeProcIndex("AShr8_"); END;
    | 2 : interType := TypeSHORTCARD;
          IF proc = ProcSHL THEN procIdx := MakeRuntimeProcIndex("Shl16_");
          ELSIF proc = ProcSHR THEN procIdx := MakeRuntimeProcIndex("Shr16_");
          ELSE procIdx := MakeRuntimeProcIndex("AShr16_"); END;
    | 4 : interType := TypeCARD32;
          IF proc = ProcSHL THEN procIdx := MakeRuntimeProcIndex("Shl32_");
          ELSIF proc = ProcSHR THEN procIdx := MakeRuntimeProcIndex("Shr32_");
          ELSE procIdx := MakeRuntimeProcIndex("AShr32_"); END;
    | 8 : interType := TypeCARD64;
          IF proc = ProcSHL THEN procIdx := MakeRuntimeProcIndex("Shl64_");
          ELSIF proc = ProcSHR THEN procIdx := MakeRuntimeProcIndex("Shr64_");
          ELSE procIdx := MakeRuntimeProcIndex("AShr64_"); END;
    END; (* CASE *)
    TypeTransfer(valAttr, interType, inAttr, StandProc.pos, FALSE);
    IF inAttr.kind = IsConstant THEN ConstToOp(inAttr, interType); END;
    IF shiftAttr.kind = IsConstant THEN
      ConstToOp(shiftAttr, TypeCARD32)
    END; (* IF *)
    paramBytes := interType^.size + 4;
    IF paramBytes < 8 THEN paramBytes := 8 END;
    PreCall(paramBytes);
    UseObject(shiftAttr);
    PassValue(ModeOf(TypeLONGCARD), interType^.size, shiftAttr.op);
    PassValue(ModeOf(interType), 0, inAttr.op);
    ProcedureConstant(procIdx, procOp);
    Call(procOp);
    outAttr.type := interType; outAttr.kind := IsDynExpression;
    FunctionResult(ModeOf(interType), outAttr.op);
    PostCall(paramBytes);
    IF (valAttr.type^.class = ArrayType)
      OR (valAttr.type^.class = RecordType) THEN
      MakeAddress(valAttr.type, interType, outAttr.op, res);
    ELSE
      TypeTransfer(outAttr, valAttr.type, res, StandProc.pos, FALSE);
    END; (* IF *)
  END EmitBitShiftCall;

  (*--------------------------------------------------------------------------*)

  PROCEDURE SYSTEMProcTSIZE;
   
  BEGIN (* SYSTEMProcTSIZE *)
    IF IsPar THEN
      IF (ActPar.kind = IsTypeObj) 
	AND (ActPar.type^.class # ClassNIL) 
	AND (ActPar.type^.class # ClassSTRING)
      THEN
	ParAttr[1] := ActPar; result := ActPar; ParamOK := TRUE;
      ELSIF ActPar.kind # IsError THEN
        ERROR ("type identifier expected",ActPar.pos);
      END; (* IF *)
    ELSE (* NOT IsPar *)
      result.kind := IsConstant;
      ConvertLongCardToValue (ParAttr[1].type^.size, result.val);
      result.type := TypeOfArithmeticValue (result.val);
    END; (* IF *)
  END SYSTEMProcTSIZE;
   
  (*--------------------------------------------------------------------------*)
   
  PROCEDURE SYSTEMProcNEWPROCESS;

  (* PROCEDURE NEWPROCESS (     ProcessProcedure   : PROC;                    *)
  (*                            AddressOfWorkSpace : ADDRESS;                 *)
  (*                            SizeOfWorkSpace    : CARDINAL;                *)
  (*                        VAR ResultPar          : ADDRESS );               *)
  (* The parameters of NEWPROCESS (as those of TRANSFER) are pushed           *)
  (* onto runtime stack in reversed order and a routine of the runtime        *)
  (* system is invoked.                                                       *)
   
  VAR
    ProcessProcedure, 
    AddressOfWorkSpace,
    SizeOfWorkSpace, 
    ResultPar             : Attributes;
    underflow             : Value;
    success               : BOOLEAN;
    ZeroOp, MaxLongCardOp : DataOperand;
     
  BEGIN (* SYSTEMProcNEWPROCESS *)
  
    IF IsPar THEN
       
      IF ParNum = 1 THEN

        (* semantic check for ProcessProcedure *)
        (* =================================== *)

        ProcessProcedure := ActPar;
        IF ProcessProcedure.kind = IsError THEN
          (* NOP *)
        ELSIF ProcessProcedure.kind = IsProcedureObj THEN

          (* actual parameter is procedure constant *)
          IF ProcessProcedure.obj^.level # 0 THEN
            ERROR("procedure from level 0 expected", ProcessProcedure.pos);
          ELSIF (ProcessProcedure.type^.class = ProcedureType) THEN
            IF (ProcessProcedure.type^.FirstParam = NIL)
              AND (ProcessProcedure.type^.ResultType^.class = ClassVOID) THEN
              ProcessProcedure.kind := IsDynExpression; (* to access obj *)
              ParAttr[1] := ProcessProcedure;
              result := ProcessProcedure;
              ParamOK := TRUE
            ELSE
              ERROR("parameterless procedure expected", ProcessProcedure.pos);
            END; (* IF *)
          ELSIF ProcessProcedure.type^.class = ClassPROC THEN
            ProcessProcedure.kind := IsDynExpression; (* to access obj *)
            ParAttr[1] := ProcessProcedure;
            result := ProcessProcedure;
            ParamOK := TRUE
          ELSE
            CompilerError("assertion violation");
          END; (* IF *)

        ELSIF IsAddressable(ProcessProcedure) THEN

          (* actual parameter is procedure variable *)
          IF ProcessProcedure.type^.class = ClassPROC THEN
            ParAttr[1] := ProcessProcedure; 
            result := ProcessProcedure; 
            ParamOK := TRUE
          ELSIF ProcessProcedure.type^.class # ProcedureType THEN 
            ERROR("procedure or procedure variable of type PROC expected",
	            ProcessProcedure.pos)
          ELSIF (ProcessProcedure.type^.ResultType^.class # ClassVOID)
            OR (ProcessProcedure.type^.FirstParam # NIL) THEN
            ERROR
              ("substitute of proc.var. is not a parameterless procedure",
                ProcessProcedure.pos)
          ELSE
            ParAttr[1] := ProcessProcedure;
            result := ProcessProcedure;
            ParamOK := TRUE
          END; (* IF *)

        ELSIF ProcessProcedure.kind = IsStandardProcedureObj THEN
          ERROR
            ("standard procedure not allowed for substitution",
              ProcessProcedure.pos)
        ELSE
          ERROR("procedure expected", ProcessProcedure.pos);
        END; (* IF *)

      ELSIF ParNum = 2 THEN

        (* semantic check for AddressOfWorkSpace *)
        (* ===================================== *)

        AddressOfWorkSpace := ActPar;
        IF ActPar.kind = IsError THEN
          (* NOP *)
        ELSIF NOT IsExpression(AddressOfWorkSpace) THEN
          (* NOP *)
        ELSIF ValueParamCompatible
          (TypeADDRESS, AddressOfWorkSpace,
            DontEmitErrMsg, AddressOfWorkSpace.pos) THEN
          IF AddressOfWorkSpace.type^.class = ClassNIL THEN
            ERROR
              ("other parameter than NIL expected",
                AddressOfWorkSpace.pos)
          ELSE
            ParAttr[2] := AddressOfWorkSpace;
            result := AddressOfWorkSpace;
            ParamOK := TRUE
          END; (* IF *)
        ELSE
          ERROR("ADDRESS expected",AddressOfWorkSpace.pos);
        END; (* IF *)
     
      ELSIF ParNum = 3 THEN
	 
        (* semantic check for SizeOfWorkSpace *)
        (* ================================== *)
     
        SizeOfWorkSpace := ActPar;
        IF ActPar.kind = IsError THEN
          (* NOP *)
        ELSIF IsExpression (ActPar) THEN
          IF ValueParamCompatible
            (TypeCARD32, SizeOfWorkSpace, DontEmitErrMsg,
              SizeOfWorkSpace.pos) THEN
            ParAttr[3] := SizeOfWorkSpace;
            result := SizeOfWorkSpace;
            ParamOK := TRUE
          ELSE
            ERROR("CARDINAL expected", SizeOfWorkSpace.pos);
          END; (* IF *)
        END; (* IF *)
       ELSIF ParNum = 3 THEN
	 
        (* semantic check for SizeOfWorkSpace *)
        (* ================================== *)
     
        SizeOfWorkSpace := ActPar;
        IF ActPar.kind = IsError THEN
          (* NOP *)
        ELSIF IsExpression (ActPar) THEN
          IF ValueParamCompatible
            (TypeCARD32, SizeOfWorkSpace, DontEmitErrMsg,
              SizeOfWorkSpace.pos) THEN
            ParAttr[3] := SizeOfWorkSpace;
            result := SizeOfWorkSpace;
            ParamOK := TRUE
          ELSE
            ERROR("CARDINAL expected", SizeOfWorkSpace.pos);
          END; (* IF *)
        END; (* IF *)
       ELSIF ParNum = 3 THEN
	 
        (* semantic check for SizeOfWorkSpace *)
        (* ================================== *)
     
        SizeOfWorkSpace := ActPar;
        IF ActPar.kind = IsError THEN
          (* NOP *)
        ELSIF IsExpression (ActPar) THEN
          IF ValueParamCompatible
            (TypeCARD32, SizeOfWorkSpace, DontEmitErrMsg,
              SizeOfWorkSpace.pos) THEN
            ParAttr[3] := SizeOfWorkSpace;
            result := SizeOfWorkSpace;
            ParamOK := TRUE
          ELSE
            ERROR("CARDINAL expected", SizeOfWorkSpace.pos);
          END; (* IF *)
        END; (* IF *)
       ELSIF ParNum = 3 THEN
	 
        (* semantic check for SizeOfWorkSpace *)
        (* ================================== *)
     
        SizeOfWorkSpace := ActPar;
        IF ActPar.kind = IsError THEN
          (* NOP *)
        ELSIF IsExpression (ActPar) THEN
          IF ValueParamCompatible
            (TypeCARD32, SizeOfWorkSpace, DontEmitErrMsg,
              SizeOfWorkSpace.pos) THEN
            ParAttr[3] := SizeOfWorkSpace;
            result := SizeOfWorkSpace;
            ParamOK := TRUE
          ELSE
            ERROR("CARDINAL expected", SizeOfWorkSpace.pos);
          END; (* IF *)
        END; (* IF *)
       ELSIF ParNum = 3 THEN
	 
        (* semantic check for SizeOfWorkSpace *)
        (* ================================== *)
     
        SizeOfWorkSpace := ActPar;
        IF ActPar.kind = IsError THEN
          (* NOP *)
        ELSIF IsExpression (ActPar) THEN
          IF ValueParamCompatible
            (TypeCARD32, SizeOfWorkSpace, DontEmitErrMsg,
              SizeOfWorkSpace.pos) THEN
            ParAttr[3] := SizeOfWorkSpace;
            result := SizeOfWorkSpace;
            ParamOK := TRUE
          ELSE
            ERROR("CARDINAL expected", SizeOfWorkSpace.pos);
          END; (* IF *)
        END; (* IF *)

      ELSIF ParNum = 3 THEN
	 
        (* semantic check for SizeOfWorkSpace *)
        (* ================================== *)
     
        SizeOfWorkSpace := ActPar;
        IF ActPar.kind = IsError THEN
          (* NOP *)
        ELSIF IsExpression (ActPar) THEN
          IF ValueParamCompatible
            (TypeCARD32, SizeOfWorkSpace, DontEmitErrMsg,
              SizeOfWorkSpace.pos) THEN
            ParAttr[3] := SizeOfWorkSpace;
            result := SizeOfWorkSpace;
            ParamOK := TRUE
          ELSE
            ERROR("CARDINAL expected", SizeOfWorkSpace.pos);
          END; (* IF *)
        END; (* IF *)
     
      ELSIF ParNum = 4 THEN
	 
        (* semantic check for ResultPar *)
        (* ============================ *)

        ResultPar := ActPar;
        IF ActPar.kind = IsError THEN
          (* NOP *)
        ELSIF IsAddressable(ResultPar) THEN
          IF VarParamCompatible
            (TypeADDRESS,ResultPar, DontEmitErrMsg,
              ResultPar.pos) THEN
            ParAttr[4] := ResultPar;
            result := ResultPar;
            ParamOK := TRUE
          ELSE
            ERROR("ADDRESS variable expected",ResultPar.pos);
          END; (* IF *)
        ELSE
          ERROR("variable expected", ResultPar.pos);
        END; (* IF *)
      END; (* IF *)
       
    ELSE (* NOT IsPar *)
     
      IF ParAttr[2].kind=IsConstant THEN
        ConstToOp(ParAttr[2], TypeADDRESS) ;
      END;
      UseObject(ParAttr[1]); (* he 04/90 *)
      UseObject(ParAttr[2]); (* he 04/90 *)
      IF ParAttr[3].kind = IsConstant THEN 
        ConstToOp(ParAttr[3], TypeCARD32);
      ELSIF RangeCheckOption THEN
        ValueToOp(ZeroValue, TypeCARD32, TypeCARD32, ZeroOp, ParAttr[3].pos);
        ValueToOp
          (MaxCard32Value, TypeCARD32, TypeCARD32, MaxLongCardOp,
            ParAttr[3].pos);
        UseObject (ParAttr[3]);
        Check
          (ModeOf(TypeCARD32), ModeOf(TypeCARD32), ModeOf(TypeCARD32),
            CheckLowerBound, DontCheckUpperBound, ParAttr[3].op,
              ZeroOp,MaxLongCardOp, ParAttr[3].op);
      ELSE
        UseObject(ParAttr[3]); (* he 04/90 *)
      END;
       
      (* Push parameters onto runtime stack in reversed order. *)
      PassAddress(NewProcessParam4Offset,ParAttr[4].op);
      AdjustMode(ParAttr[3].type, TypeLONGCARD, ParAttr[3].op, ParAttr[3].op);
      PassValue(ModeOf(TypeCARD32), NewProcessParam3Offset, ParAttr[3].op);
      AdjustMode(ParAttr[2].type, TypeADDRESS,ParAttr[2]. op,ParAttr[2].op);
      PassValue(ModeOf(TypeADDRESS), NewProcessParam2Offset, ParAttr[2].op);
      PassValue(ModeOf(ParAttr[1].type), NewProcessParam1Offset, ParAttr[1].op);
       
      (* Invoke routine of runtime system. *)
      SysCall(SysProcNewprocess);
    END (* IF *);
  END SYSTEMProcNEWPROCESS;
   
  (*--------------------------------------------------------------------------*)
   
  PROCEDURE SYSTEMProcTRANSFER;

  (* PROCEDURE TRANSFER ( VAR LeftPar, RightPar : ADDRESS );                  *)
  (* The parameters of TRANSFER (as those of NEWPROCESS) are pushed           *)
  (* onto runtime stack in reversed order and a routine of the runtime        *)
  (* system is invoked.                                                       *)
   
  VAR
    LeftPar, RightPar : Attributes;
   
  BEGIN (* SYSTEMProcTRANSFER *)
  
    IF IsPar THEN
       
      IF ParNum = 1 THEN

        LeftPar := ActPar;
        IF LeftPar.kind = IsError THEN
          (* NOP *)
        ELSIF IsAddressable (LeftPar) THEN
          IF VarParamCompatible
            (TypeADDRESS,LeftPar, DontEmitErrMsg, LeftPar.pos) THEN
            ParAttr[1] := LeftPar; result := LeftPar; ParamOK := TRUE
          ELSE
            ERROR ("ADDRESS variable expected", LeftPar.pos)
          END; (* IF *)
        ELSE
          ERROR ("variable expected", LeftPar.pos)
        END (* IF *)
     
      ELSIF ParNum = 2 THEN

        RightPar := ActPar;
        IF RightPar.kind = IsError THEN
          (* NOP *)
        ELSIF IsAddressable(RightPar) THEN
          IF VarParamCompatible
            (TypeADDRESS,RightPar,DontEmitErrMsg, RightPar.pos) THEN
            ParAttr[2] := RightPar; result := RightPar; ParamOK := TRUE
          ELSE
            ERROR("ADDRESS variable expected", RightPar.pos)
          END (* IF *)
        ELSE
          ERROR("ADDRESS variable expected", RightPar.pos)
        END (* IF *)
       
      END (* IF *)
       
    ELSE (* NOT IsPar *)
       
      PassAddress(TransferParam2Offset,ParAttr[2].op);
      PassAddress(TransferParam1Offset,ParAttr[1].op);
      SysCall(SysProcTransfer)
       
    END; (* IF *)
  END SYSTEMProcTRANSFER;
   
  (*--------------------------------------------------------------------------*)
 
BEGIN (* StandardProc *)
 
  result := InitAttr;
  result.pos := StandProc.pos;
   
  IF StandProc.kind = IsStandardProcedureObj THEN
    IF IsPar THEN
      ParamOK := FALSE;
      IF ParNum = 1 THEN
        PushParStack(StandProc.pos)
      END;
    END;
     
    CASE StandProc.obj^.ProcName OF
      ProcHALT :
        IF IsPar THEN
          IF ParNum > 0 THEN
            ERROR("no parameters expected",StandProc.pos);
          END; (* IF *)
        ELSIF ParNum = 0 THEN
          StandardProcHALT;
        END; (* IF *)
	 
    | ProcABS, ProcCAP, ProcCHR, ProcFLOAT, ProcHIGH,
      ProcLOG2, ProcPOW2, ProcLOG10, ProcPOW10,
      ProcMAX, ProcMIN, ProcODD, ProcORD, ProcSIZE, ProcTRUNC,

      (* from module SYSTEM *)
      ProcADR, ProcBWNOT, ProcTSIZE,

      (* additionally *)
      ProcNEW, ProcDISPOSE :
        
        IF IsPar THEN
          IF ParNum = 2 THEN
            ERROR("too many parameters", StandProc.pos);
          ELSIF ParNum = 1 THEN
            CASE StandProc.obj^.ProcName OF
              ProcABS :      StandardProcABS;
            | ProcCAP :      StandardProcCAP;
            | ProcCHR :      StandardProcCHR;
            | ProcFLOAT :    StandardProcFLOAT;
            | ProcHIGH :     StandardProcHIGH;
            | ProcLOG2,
              ProcPOW2,
              ProcLOG10,
              ProcPOW10 :    StandardProcsLOGandPOW;
            | ProcMAX :      StandardProcMAX;
            | ProcMIN :      StandardProcMIN;
            | ProcODD :      StandardProcODD;
            | ProcORD :      StandardProcORD;
            | ProcSIZE :     StandardProcSIZE;
            | ProcTRUNC :    StandardProcTRUNC;
            | ProcADR :      SYSTEMProcADR;
            | ProcBWNOT :    SYSTEMProcsBitOp;
            | ProcTSIZE :    SYSTEMProcTSIZE;
            | ProcNEW :      AdditionalStandardProcNEW;
            | ProcDISPOSE :  AdditionalStandardProcDISPOSE;
            ELSE (* CASE *)
              CompilerError("assertion violation");
            END; (* CASE *)
          END; (* IF *)
        ELSIF ParNum < 1 THEN
          ERROR("parameter missing",StandProc.pos);
        ELSIF ( ParNum = 1)  AND ParamOK THEN
          CASE StandProc.obj^.ProcName OF
            ProcABS :     StandardProcABS;
          | ProcCAP :     StandardProcCAP;
          | ProcCHR :     StandardProcCHR;
          | ProcFLOAT :   StandardProcFLOAT;
          | ProcHIGH :    StandardProcHIGH;
          | ProcLOG2,
            ProcPOW2,
            ProcLOG10,
            ProcPOW10 :   StandardProcsLOGandPOW;
          | ProcMAX :     StandardProcMAX;
          | ProcMIN :     StandardProcMIN;
          | ProcODD :     StandardProcODD;
          | ProcORD :     StandardProcORD;
          | ProcSIZE :    StandardProcSIZE;
          | ProcTRUNC :   StandardProcTRUNC;
          | ProcADR :     SYSTEMProcADR;
          | ProcBWNOT :   SYSTEMProcsBitOp;
          | ProcTSIZE :   SYSTEMProcTSIZE;
          | ProcNEW :     AdditionalStandardProcNEW;
          | ProcDISPOSE : AdditionalStandardProcDISPOSE;
          ELSE (* CASE *)
            CompilerError ("assertion violation");
          END; (* CASE *)
        END; (* IF *)
     
    | ProcVAL, ProcINCL, ProcEXCL,
      (* from module SYSTEM *)
      ProcBWAND, ProcBWOR, ProcCAST, ProcSHL, ProcSHR, ProcASHR, ProcTRANSFER :
        IF IsPar THEN
	        IF ParNum = 3 THEN
            ERROR("too many parameters",StandProc.pos);
          ELSIF ParNum <= 2 THEN
            CASE StandProc.obj^.ProcName OF
              ProcVAL :      StandardProcVAL;
            | ProcINCL :     StandardProcINCL(TRUE);
            | ProcEXCL :     StandardProcINCL(FALSE);
            | ProcBWAND,
              ProcBWOR :     SYSTEMProcsBitOp;
            | ProcCAST :     SYSTEMProcCAST;
            | ProcSHL,
              ProcSHR,
              ProcASHR :     SYSTEMProcsBitShift;
            | ProcTRANSFER : SYSTEMProcTRANSFER;
            ELSE (* CASE *)
              CompilerError ("assertion violation");
            END; (* CASE *)
          END; (* IF *)
        ELSIF ParNum < 1 THEN
          ERROR("parameters missing",StandProc.pos);
        ELSIF ParNum < 2 THEN
          ERROR("parameter missing",StandProc.pos);
        ELSIF (ParNum = 2) AND ParamOK THEN
          CASE StandProc.obj^.ProcName OF
            ProcVAL :      StandardProcVAL;
          | ProcINCL :     StandardProcINCL(TRUE);
          | ProcEXCL :     StandardProcINCL(FALSE);
          | ProcBWAND,
            ProcBWOR :     SYSTEMProcsBitOp;
          | ProcCAST :     SYSTEMProcCAST;
          | ProcSHL,
            ProcSHR,
            ProcASHR :     SYSTEMProcsBitShift;
          | ProcTRANSFER : SYSTEMProcTRANSFER;
          ELSE (* CASE *)
            CompilerError("assertion violation");
          END; (* CASE *)
        END; (* IF *)
	 
    | ProcINC, ProcDEC :
        IF IsPar THEN
          IF ParNum = 3 THEN
            ERROR("too many parameters",StandProc.pos);
          ELSIF ParNum <= 2 THEN
            StandardProcINC (StandProc.obj^.ProcName = ProcDEC);
          END; (* IF *)
        ELSIF ParNum < 1 THEN
          ERROR("parameter(s) missing",StandProc.pos);
        ELSIF (ParNum < 3) AND (ParAttr[1].kind # IsError) THEN
          IF (ParNum = 1) OR ((ParNum = 2)
            AND (ParAttr[2].kind # IsError)) THEN
            StandardProcINC (StandProc.obj^.ProcName = ProcDEC);
          END; (* IF *)
        END (* IF *)

    | ProcNEWPROCESS: (* from module SYSTEM *)
        IF IsPar THEN
          IF ParNum = 5 THEN
            ERROR("too many parameters",StandProc.pos);
          ELSIF ParNum <= 4 THEN
            SYSTEMProcNEWPROCESS;
          END; (* IF *)
        ELSIF ParNum < 4 THEN
          ERROR("parameter(s) missing",StandProc.pos);
        ELSIF (ParNum = 4) AND ParamOK THEN
          SYSTEMProcNEWPROCESS;
        END; (* IF *)

    ELSE (* CASE *)
      CompilerError ("assertion violation");
    END; (* CASE *)
   
    IF NOT IsPar AND (ParNum > 0) THEN
      PopParStack(StandProc.pos)
    END;
     
  ELSIF StandProc.kind # IsError THEN
    ERROR("standard procedure expected",StandProc.pos);
  END; (* IF *)
END StandardProc;

(******************************************************************************)
 
MODULE ParameterStack;
 
  FROM SYSTEM    IMPORT TSIZE;
  FROM SuErrors  IMPORT SourcePosition, CompilerError;
  FROM SuAlloc   IMPORT ALLOCATE;
  FROM TrBase    IMPORT Attributes, InitAttr;
 
  EXPORT ParAttr, tpPar, PushParStack, PopParStack, InitParameterStack;
 
  CONST 
    MaxStdParamNumber = 4;
  TYPE 
    tpParStack     = POINTER TO tpParStackElem;
    tpPar          = ARRAY [1..MaxStdParamNumber] OF Attributes;
    tpParStackElem = RECORD
	               par  : tpPar;
	               next : tpParStack;
                     END;
  VAR 
    ParStack : tpParStack;
    ParAttr  : tpPar;
    depth    : SHORTCARD;
   
  (*--------------------------------------------------------------------------*)
   
  PROCEDURE PushParStack ( pos : SourcePosition );
    VAR p : tpParStack; i : SHORTCARD;
  BEGIN (* PushParStack *)
    IF depth > 0 THEN
      ALLOCATE (p,TSIZE(tpParStackElem));
      p^.next  := ParStack;
      p^.par   := ParAttr;
      ParStack := p;
    END; (* IF *)
    INC (depth);
    FOR i:=1 TO MaxStdParamNumber DO ParAttr[i] := InitAttr END;
  END PushParStack;
   
  (*--------------------------------------------------------------------------*)
   
  PROCEDURE PopParStack ( pos : SourcePosition );
    VAR p : tpParStack; i : SHORTCARD;
  BEGIN (* PopParStack *)
    IF depth = 0 THEN
      CompilerError ("assertion violation");
    ELSIF depth > 1 THEN
      p := ParStack;
      IF ParStack # NIL THEN
	ParAttr := ParStack^.par;
      ELSE
        FOR i:=1 TO MaxStdParamNumber DO ParAttr[i] := InitAttr END;
      END;
      ParStack := ParStack^.next;
      (*DEALLOCATE(p);*)
    END; (* IF *)
    DEC (depth);
  END PopParStack;
   
  (*--------------------------------------------------------------------------*)

  PROCEDURE InitParameterStack;
  VAR i : SHORTCARD;
  BEGIN (* InitParameterStack *)
    ParStack := NIL;
    depth    := 0;
    FOR i:=1 TO MaxStdParamNumber DO ParAttr[i] := InitAttr END;
  END InitParameterStack;
   
 
END ParameterStack;
 
(******************************************************************************)
 
PROCEDURE InitTrStProc;
BEGIN (* InitTrStProc *)
 
  InitParameterStack; (* local module *)
   
  (* initializations for ALLOCATE *)
  CreateIdent (AllocateProcIdent,"ALLOCATE");
  AllocateProcObj  := ErrorObject;
  AllocateProcType := TypeERROR;
  ALLOCATE (AllocateProcParam1,TSIZE(FormalParamDescription));
  WITH AllocateProcParam1^ DO
    IsVarParam  := FALSE;
    type        := TypeERROR;
    offset      := 0;
    next        := NIL;
  END; (* WITH *)
  ALLOCATE (AllocateProcParam2,TSIZE(FormalParamDescription));
  WITH AllocateProcParam2^ DO
    IsVarParam  := FALSE;
    type        := TypeERROR;
    offset      := 0;
    next        := NIL;
  END; (* WITH *)
   
  (* initializations for DEALLOCATE *)
  CreateIdent (DeallocateProcIdent,"DEALLOCATE");
  DeallocateProcObj  := ErrorObject;
  DeallocateProcType := TypeERROR;
  ALLOCATE (DeallocateProcParam1,TSIZE(FormalParamDescription));
  WITH DeallocateProcParam1^ DO
    IsVarParam  := FALSE;
    type        := TypeERROR;
    offset      := 0;
    next        := NIL;
  END; (* WITH *)
  ALLOCATE (DeallocateProcParam2,TSIZE(FormalParamDescription));
  WITH DeallocateProcParam2^ DO
    IsVarParam  := FALSE;
    type        := TypeERROR;
    offset      := 0;
    next        := NIL;
  END; (* WITH *)
 
END InitTrStProc;
 
END TrStProc.

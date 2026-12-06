	.comm Int64IO_s, 24
	.text
	.stabs "/mnt/mocka32/ver2610/lib64/",100,0,0,.LBB0
	.stabs "Int64IO.mod",100,0,0,.LBB0
.LBB0:
	.stabs "BOOLEAN:t1=eTRUE:1,FALSE:0,;",0x80,0,0,0
	.stabs "CHAR:t2=r2;0;255;",0x80,0,0,0
	.stabs "SHORTCARD:t3=r3;0;65535;",0x80,0,0,0
	.stabs "LONGCARD:t4=r4;0;-1;",0x80,0,0,0
	.stabs "CARDINAL:t5=r5;0;-1;",0x80,0,0,0
	.stabs "SHORTINT:t6=r6;-32768;32767;",0x80,0,0,0
	.stabs "LONGINT:t7=r7;-2147483648;2147483647;",0x80,0,0,0
	.stabs "INTEGER:t8=r8;-2147483648;2147483647;",0x80,0,0,0
	.stabs "REAL:t9=r8;4;0;",0x80,0,0,0
	.stabs "LONGREAL:t10=r8;8;0;",0x80,0,0,0
	.stabs "BITSET:t11=r4;0;-1",0x80,0,0,0
	.stabs "WORD:t13=r13;0;255;",0x80,0,0,0
	.stabs "BYTE:t14=r2;0;255",0x80,0,0,0
	.stabs "VOID:t16=16",0x80,0,0,0
	.stabs "ADDRESS:t15=*16",0x80,0,0,0
	.stabs "PROC:t12=*f16;",0x80,0,0,0
	.stabs "CARDINAL64:t17=r17;0;01777777777777777777777;",0x80,0,0,0
	.stabs "INTEGER64:t18=r18;01000000000000000000000;0777777777777777777777;",0x80,0,0,0
	.globl	LongCardIO_WriteF
	.globl	LongCardIO_WriteHex
	.globl	LongCardIO_Write
	.globl	LongCardIO_Read
	.globl	InOut_EOF
	.globl	InOut_Done
	.globl	InOut_WriteBf
	.globl	InOut_WriteLn
	.globl	InOut_WriteLongReal
	.globl	InOut_WriteReal
	.globl	InOut_WriteInt
	.globl	InOut_WriteHex
	.globl	InOut_WriteOct
	.globl	InOut_WriteCard
	.globl	InOut_WriteString
	.globl	InOut_Write
	.globl	InOut_ReadLongReal
	.globl	InOut_ReadReal
	.globl	InOut_ReadInt
	.globl	InOut_ReadCard
	.globl	InOut_ReadString
	.globl	InOut_Read
	.globl	NumStatus_identString
	.globl	CARD64_Shr
	.globl	CARD64_Shl
	.globl	CARD64_Log10
	.globl	CARD64_Pow10
	.globl	CARD64_Log2
	.globl	CARD64_Pow2
	.globl	CARD64_Mod
	.globl	CARD64_Div
	.globl	CARD64_Mul
	.globl	CARD64_Sub
	.globl	CARD64_Dec
	.globl	CARD64_Add
	.globl	CARD64_Inc
	.globl	CARD64_digitCount
	.globl	CARD64_lteq
	.globl	CARD64_lt
	.globl	CARD64_gteq
	.globl	CARD64_gt
	.globl	CARD64_neq
	.globl	CARD64_eq
	.globl	CARD64_odd
	.globl	CARD64_isMax
	.globl	CARD64_isOne
	.globl	CARD64_isZero
	.globl	CARD64_ToString
	.globl	CARD64_ToLongCard
	.globl	CARD64_ToCard
	.globl	CARD64_FromString
	.globl	CARD64_FromLongCard
	.globl	CARD64_FromCard
	.globl	CARD64_SetMax
	.globl	CARD64_SetOne
	.globl	CARD64_SetZero
	.globl	INT64_AShr
	.globl	INT64_Shl
	.globl	INT64_Mod
	.globl	INT64_Div
	.globl	INT64_Mul
	.globl	INT64_Sub
	.globl	INT64_Dec
	.globl	INT64_Add
	.globl	INT64_Inc
	.globl	INT64_Neg
	.globl	INT64_Abs
	.globl	INT64_lteq
	.globl	INT64_lt
	.globl	INT64_gteq
	.globl	INT64_gt
	.globl	INT64_neq
	.globl	INT64_eq
	.globl	INT64_odd
	.globl	INT64_isMax
	.globl	INT64_isMin
	.globl	INT64_isOne
	.globl	INT64_isZero
	.globl	INT64_ToString
	.globl	INT64_ToLongInt
	.globl	INT64_ToInt
	.globl	INT64_ToCard64
	.globl	INT64_ToLongCard
	.globl	INT64_ToCard
	.globl	INT64_FromLongInt
	.globl	INT64_FromInt
	.globl	INT64_FromCard64
	.globl	INT64_FromLongCard
	.globl	INT64_FromCard
	.globl	INT64_SetMax
	.globl	INT64_SetMin
	.globl	INT64_SetOne
	.globl	INT64_SetZero
	.globl	Int64IO
	.globl	Int64IO_AssignMinIntDigitSeq
	.globl	Int64IO_WriteFmtHex
	.globl	Int64IO_WriteFmtDec
	.globl	Int64IO_GetDigitSeq
	.globl	Int64IO_WriteF
	.globl	Int64IO_Write
	.globl	Int64IO_Read
	.stabs "Int64IO_AssignMinIntDigitSeq:F16",36,0,0,Int64IO_AssignMinIntDigitSeq
	.align 4
Int64IO_AssignMinIntDigitSeq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,269,.LN1-Int64IO_AssignMinIntDigitSeq		# line 269, column 1
.LBB1:
.LN2:
	.stabn  68,0,270,.LN2-Int64IO_AssignMinIntDigitSeq		# line 270, column 3
	movl	$0,-8(%ebp) 
.Lab2:
.LN3:
	.stabn  68,0,271,.LN3-Int64IO_AssignMinIntDigitSeq		# line 271, column 16
	movl	-8(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movl	-8(%ebp),%eax
	movb	Int64IO_s(%eax),%al
	movb	%al,(%ebx) 
.LN4:
	.stabn  68,0,270,.LN4-Int64IO_AssignMinIntDigitSeq		# line 270, column 3
	cmpl	$20,-8(%ebp)
	jae	.Lab3
	incl	-8(%ebp) 
	jmp	.Lab2
.Lab3:
.LN5:
	.stabn  68,0,271,.LN5-Int64IO_AssignMinIntDigitSeq		# line 271, column 0
.LBE1:
	leave
	ret
	.Lab1 = 8
	.stabs "index:4",128,0,4,-8
	.stabs "str:p19=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB1-Int64IO_AssignMinIntDigitSeq
	.stabn 224,0,0,.LBE1-Int64IO_AssignMinIntDigitSeq
	.stabs "Int64IO_WriteFmtHex:F16",36,0,0,Int64IO_WriteFmtHex
	.align 4
Int64IO_WriteFmtHex:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab4, %esp
.LN6:
	.stabn  68,0,243,.LN6-Int64IO_WriteFmtHex		# line 243, column 1
.LBB2:
.LN7:
	.stabn  68,0,244,.LN7-Int64IO_WriteFmtHex		# line 244, column 3
	pushl	$48
	call	InOut_Write
	addl	$4, %esp
.LN8:
	.stabn  68,0,245,.LN8-Int64IO_WriteFmtHex		# line 245, column 3
	pushl	$120
	call	InOut_Write
	addl	$4, %esp
.LN9:
	.stabn  68,0,246,.LN9-Int64IO_WriteFmtHex		# line 246, column 3
	pushl	8(%ebp)
	call	LongCardIO_WriteHex
	addl	$4, %esp
.LN10:
	.stabn  68,0,247,.LN10-Int64IO_WriteFmtHex		# line 247, column 3
	pushl	$58
	call	InOut_Write
	addl	$4, %esp
.LN11:
	.stabn  68,0,248,.LN11-Int64IO_WriteFmtHex		# line 248, column 3
	pushl	12(%ebp)
	call	LongCardIO_WriteHex
	addl	$4, %esp
.LN12:
	.stabn  68,0,249,.LN12-Int64IO_WriteFmtHex		# line 249, column 0
.LBE2:
	leave
	ret
	.Lab4 = 4
	.stabs "INT64T:t20=s8lowBits:4,32,32;highBits:7,0,32;;",128,0,0,0
	.stabs "i:p20",160,0,8,8
	.stabn 192,0,0,.LBB2-Int64IO_WriteFmtHex
	.stabn 224,0,0,.LBE2-Int64IO_WriteFmtHex
	.stabs "Int64IO_WriteFmtDec:F16",36,0,0,Int64IO_WriteFmtDec
	.align 4
Int64IO_WriteFmtDec:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab5, %esp
.LN13:
	.stabn  68,0,216,.LN13-Int64IO_WriteFmtDec		# line 216, column 1
.LBB3:
.LN14:
	.stabn  68,0,217,.LN14-Int64IO_WriteFmtDec		# line 217, column 3
	cmpl	$0,12(%ebp)
	jge	.Lab8
.Lab7:
.LN15:
	.stabn  68,0,218,.LN15-Int64IO_WriteFmtDec		# line 218, column 5
	pushl	$45
	call	InOut_Write
	addl	$4, %esp
	jmp	.Lab6
.Lab8:
.LN16:
	.stabn  68,0,220,.LN16-Int64IO_WriteFmtDec		# line 220, column 5
	pushl	$32
	call	InOut_Write
	addl	$4, %esp
.Lab6:
.LN17:
	.stabn  68,0,223,.LN17-Int64IO_WriteFmtDec		# line 223, column 9
	movl	$0,-8(%ebp) 
.LN18:
	.stabn  68,0,224,.LN18-Int64IO_WriteFmtDec		# line 224, column 3
	leal	-12(%ebp),%eax
	pushl	%eax
	pushl	$20
	leal	-33(%ebp),%eax
	pushl	%eax
	leal	12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	Int64IO_GetDigitSeq
	addl	$20, %esp
	jmp	.Lab9
.Lab10:
.LN19:
	.stabn  68,0,226,.LN19-Int64IO_WriteFmtDec		# line 226, column 5
	movl	-8(%ebp),%eax
	movzbl	-33(%ebp,%eax,1),%eax
	pushl	%eax
	call	InOut_Write
	addl	$4, %esp
.LN20:
	.stabn  68,0,227,.LN20-Int64IO_WriteFmtDec		# line 227, column 5
	decl	-12(%ebp) 
.LN21:
	.stabn  68,0,228,.LN21-Int64IO_WriteFmtDec		# line 228, column 5
	movl	-12(%ebp),%eax
	movl	$3,%ebx
	xorl	%edx,%edx
	divl	%ebx
	cmpl	$0,%edx
	jne	.Lab12
.Lab14:
	cmpl	$0,-12(%ebp)
	jbe	.Lab12
.Lab13:
.LN22:
	.stabn  68,0,229,.LN22-Int64IO_WriteFmtDec		# line 229, column 7
	movzbl	8(%ebp),%eax
	pushl	%eax
	call	InOut_Write
	addl	$4, %esp
.Lab12:
.LN23:
	.stabn  68,0,231,.LN23-Int64IO_WriteFmtDec		# line 231, column 5
	incl	-8(%ebp) 
.Lab9:
.LN24:
	.stabn  68,0,225,.LN24-Int64IO_WriteFmtDec		# line 225, column 23
	movl	-8(%ebp),%eax
	cmpb	$0,-33(%ebp,%eax,1)
	jne	.Lab10
.Lab11:
.LN25:
	.stabn  68,0,226,.LN25-Int64IO_WriteFmtDec		# line 226, column 0
.LBE3:
	leave
	ret
	.Lab5 = 36
	.stabs "digits:21=ar4;0;20;2",128,0,21,-33
	.stabs "weight:4",128,0,4,-12
	.stabs "index:4",128,0,4,-8
	.stabs "i:p20",160,0,8,12
	.stabs "fmt:p2",160,0,1,8
	.stabn 192,0,0,.LBB3-Int64IO_WriteFmtDec
	.stabn 224,0,0,.LBE3-Int64IO_WriteFmtDec
	.stabs "Int64IO_GetDigitSeq:F16",36,0,0,Int64IO_GetDigitSeq
	.align 4
Int64IO_GetDigitSeq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab15, %esp
.LN26:
	.stabn  68,0,166,.LN26-Int64IO_GetDigitSeq		# line 166, column 1
.LBB4:
.LN27:
	.stabn  68,0,167,.LN27-Int64IO_GetDigitSeq		# line 167, column 13
	movl	16(%ebp),%eax
	movb	$0,1(%eax) 
.LN28:
	.stabn  68,0,168,.LN28-Int64IO_GetDigitSeq		# line 168, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isZero
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab18
.Lab17:
.LN29:
	.stabn  68,0,169,.LN29-Int64IO_GetDigitSeq		# line 169, column 15
	movl	16(%ebp),%eax
	movb	$48,(%eax) 
.LN30:
	.stabn  68,0,170,.LN30-Int64IO_GetDigitSeq		# line 170, column 11
	movl	24(%ebp),%eax
	movl	$1,(%eax) 
.LN31:
	.stabn  68,0,171,.LN31-Int64IO_GetDigitSeq		# line 171, column 5
	leave
	ret
	jmp	.Lab16
.Lab18:
.LN32:
	.stabn  68,0,172,.LN32-Int64IO_GetDigitSeq		# line 172, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isOne
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab21
.Lab20:
.LN33:
	.stabn  68,0,173,.LN33-Int64IO_GetDigitSeq		# line 173, column 15
	movl	16(%ebp),%eax
	movb	$49,(%eax) 
.LN34:
	.stabn  68,0,174,.LN34-Int64IO_GetDigitSeq		# line 174, column 11
	movl	24(%ebp),%eax
	movl	$1,(%eax) 
.LN35:
	.stabn  68,0,175,.LN35-Int64IO_GetDigitSeq		# line 175, column 5
	leave
	ret
	jmp	.Lab19
.Lab21:
.LN36:
	.stabn  68,0,176,.LN36-Int64IO_GetDigitSeq		# line 176, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_isMin
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab22
.Lab23:
.LN37:
	.stabn  68,0,177,.LN37-Int64IO_GetDigitSeq		# line 177, column 5
	pushl	20(%ebp)
	pushl	16(%ebp)
	call	Int64IO_AssignMinIntDigitSeq
	addl	$8, %esp
.LN38:
	.stabn  68,0,178,.LN38-Int64IO_GetDigitSeq		# line 178, column 11
	movl	24(%ebp),%eax
	movl	$19,(%eax) 
.LN39:
	.stabn  68,0,179,.LN39-Int64IO_GetDigitSeq		# line 179, column 5
	leave
	ret
.Lab22:
.Lab19:
.Lab16:
.LN40:
	.stabn  68,0,182,.LN40-Int64IO_GetDigitSeq		# line 182, column 3
	cmpl	$0,8(%ebp)
	jge	.Lab26
.Lab25:
.LN41:
	.stabn  68,0,183,.LN41-Int64IO_GetDigitSeq		# line 183, column 5
	leal	-9(%ebp),%eax
	pushl	%eax
	leal	-20(%ebp),%eax
	pushl	%eax
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_Abs
	addl	$16, %esp
.LN42:
	.stabn  68,0,184,.LN42-Int64IO_GetDigitSeq		# line 184, column 5
	leal	-9(%ebp),%eax
	pushl	%eax
	leal	-36(%ebp),%eax
	pushl	%eax
	leal	-20(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_ToCard64
	addl	$16, %esp
	jmp	.Lab24
.Lab26:
.LN43:
	.stabn  68,0,186,.LN43-Int64IO_GetDigitSeq		# line 186, column 18
	movl	8(%ebp),%eax
	movl	%eax,-36(%ebp) 
.LN44:
	.stabn  68,0,187,.LN44-Int64IO_GetDigitSeq		# line 187, column 17
	movl	12(%ebp),%eax
	movl	%eax,-32(%ebp) 
.Lab24:
.LN45:
	.stabn  68,0,190,.LN45-Int64IO_GetDigitSeq		# line 190, column 16
	movl	$0,-28(%ebp) 
.LN46:
	.stabn  68,0,191,.LN46-Int64IO_GetDigitSeq		# line 191, column 15
	movl	$10,-24(%ebp) 
.LN47:
	.stabn  68,0,193,.LN47-Int64IO_GetDigitSeq		# line 193, column 9
	leal	-36(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_digitCount
	addl	$8, %esp
	movl	%eax,-8(%ebp) 
.LN48:
	.stabn  68,0,194,.LN48-Int64IO_GetDigitSeq		# line 194, column 17
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	$0,(%eax) 
.LN49:
	.stabn  68,0,195,.LN49-Int64IO_GetDigitSeq		# line 195, column 9
	movl	24(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	%eax,(%ebx) 
	jmp	.Lab27
.Lab28:
.LN50:
	.stabn  68,0,198,.LN50-Int64IO_GetDigitSeq		# line 198, column 5
	decl	-8(%ebp) 
.LN51:
	.stabn  68,0,199,.LN51-Int64IO_GetDigitSeq		# line 199, column 5
	leal	-9(%ebp),%eax
	pushl	%eax
	leal	-44(%ebp),%eax
	pushl	%eax
	leal	-28(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-36(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Mod
	addl	$24, %esp
.LN52:
	.stabn  68,0,200,.LN52-Int64IO_GetDigitSeq		# line 200, column 5
	leal	-9(%ebp),%eax
	pushl	%eax
	leal	-36(%ebp),%eax
	pushl	%eax
	leal	-28(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-36(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Div
	addl	$24, %esp
.LN53:
	.stabn  68,0,201,.LN53-Int64IO_GetDigitSeq		# line 201, column 19
	movl	-8(%ebp),%ebx
 	addl	16(%ebp),%ebx 
	movl	-40(%ebp),%eax
 	addl	$48,%eax 
	movb	%al,(%ebx) 
.Lab27:
.LN54:
	.stabn  68,0,197,.LN54-Int64IO_GetDigitSeq		# line 197, column 15
	cmpl	$0,-8(%ebp)
	ja	.Lab28
.Lab29:
.LN55:
	.stabn  68,0,198,.LN55-Int64IO_GetDigitSeq		# line 198, column 0
.LBE4:
	leave
	ret
	.Lab15 = 44
	.stabs "CARD64T:t22=s8lowBits:4,32,32;highBits:4,0,32;;",128,0,0,0
	.stabs "digitVal:22",128,0,8,-44
	.stabs "rem:22",128,0,8,-36
	.stabs "ten:22",128,0,8,-28
	.stabs "magnitude:20",128,0,8,-20
	.stabs "Status:t23=eInvalidInput:6,NoInput:5,StrLenTooShort:4,DivByZero:3,Overflow:2,Underflow:1,Success:0,;",128,0,0,0
	.stabs "ignore:23",128,0,1,-9
	.stabs "index:4",128,0,4,-8
	.stabs "count:v4",160,0,4,24
	.stabs "digits:p24=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "i:p20",160,0,8,8
	.stabn 192,0,0,.LBB4-Int64IO_GetDigitSeq
	.stabn 224,0,0,.LBE4-Int64IO_GetDigitSeq
	.stabs "Int64IO_WriteF:F16",36,0,0,Int64IO_WriteF
	.align 4
Int64IO_WriteF:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab30, %esp
.LN56:
	.stabn  68,0,135,.LN56-Int64IO_WriteF		# line 135, column 1
.LBB5:
.LN57:
	.stabn  68,0,136,.LN57-Int64IO_WriteF		# line 136, column 3
	cmpb	$46,8(%ebp)
	je	.Lab32
.Lab34:
	cmpb	$44,8(%ebp)
	jne	.Lab33
.Lab32:
.LN58:
	.stabn  68,0,137,.LN58-Int64IO_WriteF		# line 137, column 5
	leal	12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	movzbl	8(%ebp),%eax
	pushl	%eax
	call	Int64IO_WriteFmtDec
	addl	$12, %esp
	jmp	.Lab31
.Lab33:
.LN59:
	.stabn  68,0,138,.LN59-Int64IO_WriteF		# line 138, column 3
	cmpb	$120,8(%ebp)
	jne	.Lab37
.Lab36:
.LN60:
	.stabn  68,0,139,.LN60-Int64IO_WriteF		# line 139, column 5
	leal	12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	Int64IO_WriteFmtHex
	addl	$8, %esp
	jmp	.Lab35
.Lab37:
.LN61:
	.stabn  68,0,141,.LN61-Int64IO_WriteF		# line 141, column 5
	cmpl	$0,12(%ebp)
	jle	.Lab38
.Lab39:
.LN62:
	.stabn  68,0,142,.LN62-Int64IO_WriteF		# line 142, column 7
	pushl	$32
	call	InOut_Write
	addl	$4, %esp
.Lab38:
.LN63:
	.stabn  68,0,144,.LN63-Int64IO_WriteF		# line 144, column 5
	leal	12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	Int64IO_Write
	addl	$8, %esp
.Lab35:
.Lab31:
.LN64:
	.stabn  68,0,145,.LN64-Int64IO_WriteF		# line 145, column 0
.LBE5:
	leave
	ret
	.Lab30 = 4
	.stabs "i:p20",160,0,8,12
	.stabs "fmt:p2",160,0,1,8
	.stabn 192,0,0,.LBB5-Int64IO_WriteF
	.stabn 224,0,0,.LBE5-Int64IO_WriteF
	.stabs "Int64IO_Write:F16",36,0,0,Int64IO_Write
	.align 4
Int64IO_Write:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab40, %esp
.LN65:
	.stabn  68,0,108,.LN65-Int64IO_Write		# line 108, column 1
.LBB6:
.LN66:
	.stabn  68,0,109,.LN66-Int64IO_Write		# line 109, column 3
	cmpl	$0,8(%ebp)
	jge	.Lab41
.Lab42:
.LN67:
	.stabn  68,0,110,.LN67-Int64IO_Write		# line 110, column 5
	pushl	$45
	call	InOut_Write
	addl	$4, %esp
.Lab41:
.LN68:
	.stabn  68,0,113,.LN68-Int64IO_Write		# line 113, column 9
	movl	$0,-8(%ebp) 
.LN69:
	.stabn  68,0,114,.LN69-Int64IO_Write		# line 114, column 3
	leal	-12(%ebp),%eax
	pushl	%eax
	pushl	$20
	leal	-33(%ebp),%eax
	pushl	%eax
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	Int64IO_GetDigitSeq
	addl	$20, %esp
	jmp	.Lab43
.Lab44:
.LN70:
	.stabn  68,0,116,.LN70-Int64IO_Write		# line 116, column 5
	movl	-8(%ebp),%eax
	movzbl	-33(%ebp,%eax,1),%eax
	pushl	%eax
	call	InOut_Write
	addl	$4, %esp
.LN71:
	.stabn  68,0,117,.LN71-Int64IO_Write		# line 117, column 5
	incl	-8(%ebp) 
.Lab43:
.LN72:
	.stabn  68,0,115,.LN72-Int64IO_Write		# line 115, column 23
	movl	-8(%ebp),%eax
	cmpb	$0,-33(%ebp,%eax,1)
	jne	.Lab44
.Lab45:
.LN73:
	.stabn  68,0,116,.LN73-Int64IO_Write		# line 116, column 0
.LBE6:
	leave
	ret
	.Lab40 = 36
	.stabs "digits:25=ar4;0;20;2",128,0,21,-33
	.stabs "count:4",128,0,4,-12
	.stabs "index:4",128,0,4,-8
	.stabs "i:p20",160,0,8,8
	.stabn 192,0,0,.LBB6-Int64IO_Write
	.stabn 224,0,0,.LBE6-Int64IO_Write
	.stabs "Int64IO_Read:F16",36,0,0,Int64IO_Read
	.align 4
Int64IO_Read:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab46, %esp
.LN74:
	.stabn  68,0,32,.LN74-Int64IO_Read		# line 32, column 1
.LBB7:
.LN75:
	.stabn  68,0,33,.LN75-Int64IO_Read		# line 33, column 3
	leal	-24(%ebp),%eax
	pushl	%eax
	call	CARD64_SetZero
	addl	$4, %esp
.LN76:
	.stabn  68,0,34,.LN76-Int64IO_Read		# line 34, column 16
	movl	$0,-16(%ebp) 
.LN77:
	.stabn  68,0,35,.LN77-Int64IO_Read		# line 35, column 15
	movl	$10,-12(%ebp) 
.LN78:
	.stabn  68,0,37,.LN78-Int64IO_Read		# line 37, column 3
	leal	-5(%ebp),%eax
	pushl	%eax
	call	InOut_Read
	addl	$4, %esp
.LN79:
	.stabn  68,0,38,.LN79-Int64IO_Read		# line 38, column 3
	call	InOut_Done
	cmpb	$1,%al
	je	.Lab47
.Lab48:
.LN80:
	.stabn  68,0,39,.LN80-Int64IO_Read		# line 39, column 10
	movl	12(%ebp),%eax
	movb	$5,(%eax) 
.LN81:
	.stabn  68,0,40,.LN81-Int64IO_Read		# line 40, column 5
	leave
	ret
.Lab47:
.LN82:
	.stabn  68,0,43,.LN82-Int64IO_Read		# line 43, column 3
	cmpb	$45,-5(%ebp)
	je	.Lab50
.Lab51:
	cmpb	$43,-5(%ebp)
	jne	.Lab49
.Lab50:
.LN83:
	.stabn  68,0,44,.LN83-Int64IO_Read		# line 44, column 15
	cmpb	$45,-5(%ebp)
	sete	%al
	movb	%al,-6(%ebp) 
.LN84:
	.stabn  68,0,45,.LN84-Int64IO_Read		# line 45, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	call	InOut_Read
	addl	$4, %esp
.Lab49:
.LN85:
	.stabn  68,0,48,.LN85-Int64IO_Read		# line 48, column 3
	cmpb	$48,-5(%ebp)
	jb	.Lab53
.Lab54:
	cmpb	$57,-5(%ebp)
	jbe	.Lab52
.Lab53:
.LN86:
	.stabn  68,0,49,.LN86-Int64IO_Read		# line 49, column 10
	movl	12(%ebp),%eax
	movb	$6,(%eax) 
.LN87:
	.stabn  68,0,50,.LN87-Int64IO_Read		# line 50, column 5
	leave
	ret
.Lab52:
	jmp	.Lab55
.Lab56:
.LN88:
	.stabn  68,0,54,.LN88-Int64IO_Read		# line 54, column 5
	pushl	12(%ebp)
	leal	-24(%ebp),%eax
	pushl	%eax
	leal	-16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-24(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Mul
	addl	$24, %esp
.LN89:
	.stabn  68,0,55,.LN89-Int64IO_Read		# line 55, column 5
	movl	12(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab58
.Lab59:
.LN90:
	.stabn  68,0,56,.LN90-Int64IO_Read		# line 56, column 7
	leave
	ret
.Lab58:
.LN91:
	.stabn  68,0,59,.LN91-Int64IO_Read		# line 59, column 23
	movl	$0,-32(%ebp) 
.LN92:
	.stabn  68,0,60,.LN92-Int64IO_Read		# line 60, column 22
	movzbl	-5(%ebp),%eax
 	subl	$48,%eax 
	movl	%eax,-28(%ebp) 
.LN93:
	.stabn  68,0,62,.LN93-Int64IO_Read		# line 62, column 5
	pushl	12(%ebp)
	leal	-24(%ebp),%eax
	pushl	%eax
	leal	-32(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-24(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Add
	addl	$24, %esp
.LN94:
	.stabn  68,0,63,.LN94-Int64IO_Read		# line 63, column 5
	movl	12(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab60
.Lab61:
.LN95:
	.stabn  68,0,64,.LN95-Int64IO_Read		# line 64, column 7
	leave
	ret
.Lab60:
.LN96:
	.stabn  68,0,67,.LN96-Int64IO_Read		# line 67, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	call	InOut_Read
	addl	$4, %esp
.Lab55:
.LN97:
	.stabn  68,0,53,.LN97-Int64IO_Read		# line 53, column 38
	call	InOut_Done
	cmpb	$0,%al
	je	.Lab57
.Lab63:
	cmpb	$48,-5(%ebp)
	jb	.Lab57
.Lab62:
	cmpb	$57,-5(%ebp)
	jbe	.Lab56
.Lab57:
.LN98:
	.stabn  68,0,70,.LN98-Int64IO_Read		# line 70, column 28
	movl	$-2147483648,-40(%ebp) 
.LN99:
	.stabn  68,0,71,.LN99-Int64IO_Read		# line 71, column 27
	movl	$0,-36(%ebp) 
.LN100:
	.stabn  68,0,73,.LN100-Int64IO_Read		# line 73, column 28
	movl	$2147483647,-48(%ebp) 
.LN101:
	.stabn  68,0,74,.LN101-Int64IO_Read		# line 74, column 27
	movl	$-1,-44(%ebp) 
.LN102:
	.stabn  68,0,76,.LN102-Int64IO_Read		# line 76, column 3
	cmpb	$0,-6(%ebp)
	je	.Lab66
.Lab65:
.LN103:
	.stabn  68,0,77,.LN103-Int64IO_Read		# line 77, column 5
	leal	-40(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-24(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_gt
	addl	$16, %esp
	cmpb	$0,%al
	je	.Lab67
.Lab68:
.LN104:
	.stabn  68,0,78,.LN104-Int64IO_Read		# line 78, column 12
	movl	12(%ebp),%eax
	movb	$1,(%eax) 
.LN105:
	.stabn  68,0,79,.LN105-Int64IO_Read		# line 79, column 7
	leave
	ret
.Lab67:
.LN106:
	.stabn  68,0,81,.LN106-Int64IO_Read		# line 81, column 5
	leal	-40(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-24(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_eq
	addl	$16, %esp
	cmpb	$0,%al
	je	.Lab71
.Lab70:
.LN107:
	.stabn  68,0,82,.LN107-Int64IO_Read		# line 82, column 7
	pushl	8(%ebp)
	call	INT64_SetMin
	addl	$4, %esp
.LN108:
	.stabn  68,0,83,.LN108-Int64IO_Read		# line 83, column 12
	movl	12(%ebp),%eax
	movb	$0,(%eax) 
	jmp	.Lab69
.Lab71:
.LN109:
	.stabn  68,0,85,.LN109-Int64IO_Read		# line 85, column 7
	pushl	12(%ebp)
	pushl	8(%ebp)
	leal	-24(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_FromCard64
	addl	$16, %esp
.LN110:
	.stabn  68,0,86,.LN110-Int64IO_Read		# line 86, column 7
	pushl	12(%ebp)
	pushl	8(%ebp)
	movl	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_Neg
	addl	$16, %esp
.Lab69:
	jmp	.Lab64
.Lab66:
.LN111:
	.stabn  68,0,89,.LN111-Int64IO_Read		# line 89, column 5
	leal	-48(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-24(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_gt
	addl	$16, %esp
	cmpb	$0,%al
	je	.Lab72
.Lab73:
.LN112:
	.stabn  68,0,90,.LN112-Int64IO_Read		# line 90, column 12
	movl	12(%ebp),%eax
	movb	$2,(%eax) 
.LN113:
	.stabn  68,0,91,.LN113-Int64IO_Read		# line 91, column 7
	leave
	ret
.Lab72:
.LN114:
	.stabn  68,0,93,.LN114-Int64IO_Read		# line 93, column 5
	pushl	12(%ebp)
	pushl	8(%ebp)
	leal	-24(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	INT64_FromCard64
	addl	$16, %esp
.Lab64:
.LN115:
	.stabn  68,0,94,.LN115-Int64IO_Read		# line 94, column 0
.LBE7:
	leave
	ret
	.Lab46 = 48
	.stabs "maxIntMagnitude:22",128,0,8,-48
	.stabs "minIntMagnitude:22",128,0,8,-40
	.stabs "digitVal:22",128,0,8,-32
	.stabs "val:22",128,0,8,-24
	.stabs "ten:22",128,0,8,-16
	.stabs "minusSign:1",128,0,1,-6
	.stabs "ch:2",128,0,1,-5
	.stabs "stat:v23",160,0,1,12
	.stabs "i:v20",160,0,8,8
	.stabn 192,0,0,.LBB7-Int64IO_Read
	.stabn 224,0,0,.LBE7-Int64IO_Read
	.stabs "Int64IO:F16",36,0,0,Int64IO
	.align 4
Int64IO:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab74, %esp
.LN116:
	.stabn  68,0,276,.LN116-Int64IO		# line 276, column 1
.LBB8:
.LN117:
	.stabn  68,0,277,.LN117-Int64IO		# line 277, column 18
	.data
.Lab75:
 	.ascii	"9223372036854775808\000"
	.text
	leal	.Lab75,%esi
	leal	Int64IO_s,%edi
	movl	$5,%ecx
	cld
	repz
	movsl
.LN118:
	.stabn  68,0,278,.LN118-Int64IO		# line 278, column 0
.LBE8:
	leave
	ret
	.Lab74 = 4
	.stabn 192,0,0,.LBB8-Int64IO
	.stabn 224,0,0,.LBE8-Int64IO
	.stabs "Int64IO_s:Gs21minIntDigitSeq:26=ar4;0;20;2,0,168;;",32,0,0,0

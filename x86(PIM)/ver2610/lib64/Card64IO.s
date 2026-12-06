	.text
	.stabs "/mnt/mocka32/ver2610/lib64/",100,0,0,.LBB0
	.stabs "Card64IO.mod",100,0,0,.LBB0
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
	.globl	NumStatus_identString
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
	.globl	Card64IO
	.globl	Card64IO_WriteFmtHex
	.globl	Card64IO_WriteFmtDec
	.globl	Card64IO_GetDigitSeq
	.globl	Card64IO_WriteF
	.globl	Card64IO_Write
	.globl	Card64IO_Read
	.stabs "Card64IO_WriteFmtHex:F16",36,0,0,Card64IO_WriteFmtHex
	.align 4
Card64IO_WriteFmtHex:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,187,.LN1-Card64IO_WriteFmtHex		# line 187, column 1
.LBB1:
.LN2:
	.stabn  68,0,188,.LN2-Card64IO_WriteFmtHex		# line 188, column 3
	pushl	$48
	call	InOut_Write
	addl	$4, %esp
.LN3:
	.stabn  68,0,189,.LN3-Card64IO_WriteFmtHex		# line 189, column 3
	pushl	$120
	call	InOut_Write
	addl	$4, %esp
.LN4:
	.stabn  68,0,190,.LN4-Card64IO_WriteFmtHex		# line 190, column 3
	pushl	8(%ebp)
	call	LongCardIO_WriteHex
	addl	$4, %esp
.LN5:
	.stabn  68,0,191,.LN5-Card64IO_WriteFmtHex		# line 191, column 3
	pushl	$58
	call	InOut_Write
	addl	$4, %esp
.LN6:
	.stabn  68,0,192,.LN6-Card64IO_WriteFmtHex		# line 192, column 3
	pushl	12(%ebp)
	call	LongCardIO_WriteHex
	addl	$4, %esp
.LN7:
	.stabn  68,0,193,.LN7-Card64IO_WriteFmtHex		# line 193, column 0
.LBE1:
	leave
	ret
	.Lab1 = 4
	.stabs "CARD64T:t19=s8lowBits:4,32,32;highBits:4,0,32;;",128,0,0,0
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB1-Card64IO_WriteFmtHex
	.stabn 224,0,0,.LBE1-Card64IO_WriteFmtHex
	.stabs "Card64IO_WriteFmtDec:F16",36,0,0,Card64IO_WriteFmtDec
	.align 4
Card64IO_WriteFmtDec:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab2, %esp
.LN8:
	.stabn  68,0,166,.LN8-Card64IO_WriteFmtDec		# line 166, column 1
.LBB2:
.LN9:
	.stabn  68,0,167,.LN9-Card64IO_WriteFmtDec		# line 167, column 9
	movl	$0,-8(%ebp) 
.LN10:
	.stabn  68,0,168,.LN10-Card64IO_WriteFmtDec		# line 168, column 3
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
	call	Card64IO_GetDigitSeq
	addl	$20, %esp
	jmp	.Lab3
.Lab4:
.LN11:
	.stabn  68,0,170,.LN11-Card64IO_WriteFmtDec		# line 170, column 5
	movl	-8(%ebp),%eax
	movzbl	-33(%ebp,%eax,1),%eax
	pushl	%eax
	call	InOut_Write
	addl	$4, %esp
.LN12:
	.stabn  68,0,171,.LN12-Card64IO_WriteFmtDec		# line 171, column 5
	decl	-12(%ebp) 
.LN13:
	.stabn  68,0,172,.LN13-Card64IO_WriteFmtDec		# line 172, column 5
	movl	-12(%ebp),%eax
	movl	$3,%ebx
	xorl	%edx,%edx
	divl	%ebx
	cmpl	$0,%edx
	jne	.Lab6
.Lab8:
	cmpl	$0,-12(%ebp)
	jbe	.Lab6
.Lab7:
.LN14:
	.stabn  68,0,173,.LN14-Card64IO_WriteFmtDec		# line 173, column 7
	movzbl	8(%ebp),%eax
	pushl	%eax
	call	InOut_Write
	addl	$4, %esp
.Lab6:
.LN15:
	.stabn  68,0,175,.LN15-Card64IO_WriteFmtDec		# line 175, column 5
	incl	-8(%ebp) 
.Lab3:
.LN16:
	.stabn  68,0,169,.LN16-Card64IO_WriteFmtDec		# line 169, column 23
	movl	-8(%ebp),%eax
	cmpb	$0,-33(%ebp,%eax,1)
	jne	.Lab4
.Lab5:
.LN17:
	.stabn  68,0,170,.LN17-Card64IO_WriteFmtDec		# line 170, column 0
.LBE2:
	leave
	ret
	.Lab2 = 36
	.stabs "digits:20=ar4;0;20;2",128,0,21,-33
	.stabs "weight:4",128,0,4,-12
	.stabs "index:4",128,0,4,-8
	.stabs "n:p19",160,0,8,12
	.stabs "fmt:p2",160,0,1,8
	.stabn 192,0,0,.LBB2-Card64IO_WriteFmtDec
	.stabn 224,0,0,.LBE2-Card64IO_WriteFmtDec
	.stabs "Card64IO_GetDigitSeq:F16",36,0,0,Card64IO_GetDigitSeq
	.align 4
Card64IO_GetDigitSeq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab9, %esp
.LN18:
	.stabn  68,0,126,.LN18-Card64IO_GetDigitSeq		# line 126, column 1
.LBB3:
.LN19:
	.stabn  68,0,127,.LN19-Card64IO_GetDigitSeq		# line 127, column 13
	movl	16(%ebp),%eax
	movb	$0,1(%eax) 
.LN20:
	.stabn  68,0,128,.LN20-Card64IO_GetDigitSeq		# line 128, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_isZero
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab12
.Lab11:
.LN21:
	.stabn  68,0,129,.LN21-Card64IO_GetDigitSeq		# line 129, column 15
	movl	16(%ebp),%eax
	movb	$48,(%eax) 
.LN22:
	.stabn  68,0,130,.LN22-Card64IO_GetDigitSeq		# line 130, column 11
	movl	24(%ebp),%eax
	movl	$1,(%eax) 
.LN23:
	.stabn  68,0,131,.LN23-Card64IO_GetDigitSeq		# line 131, column 5
	leave
	ret
	jmp	.Lab10
.Lab12:
.LN24:
	.stabn  68,0,132,.LN24-Card64IO_GetDigitSeq		# line 132, column 3
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_isOne
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab13
.Lab14:
.LN25:
	.stabn  68,0,133,.LN25-Card64IO_GetDigitSeq		# line 133, column 15
	movl	16(%ebp),%eax
	movb	$49,(%eax) 
.LN26:
	.stabn  68,0,134,.LN26-Card64IO_GetDigitSeq		# line 134, column 11
	movl	24(%ebp),%eax
	movl	$1,(%eax) 
.LN27:
	.stabn  68,0,135,.LN27-Card64IO_GetDigitSeq		# line 135, column 5
	leave
	ret
.Lab13:
.Lab10:
.LN28:
	.stabn  68,0,138,.LN28-Card64IO_GetDigitSeq		# line 138, column 7
	movl	8(%ebp),%eax
	movl	%eax,-28(%ebp)
	movl	12(%ebp),%eax
	movl	%eax,-24(%ebp)
.LN29:
	.stabn  68,0,140,.LN29-Card64IO_GetDigitSeq		# line 140, column 16
	movl	$0,-20(%ebp) 
.LN30:
	.stabn  68,0,141,.LN30-Card64IO_GetDigitSeq		# line 141, column 15
	movl	$10,-16(%ebp) 
.LN31:
	.stabn  68,0,143,.LN31-Card64IO_GetDigitSeq		# line 143, column 9
	leal	-28(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_digitCount
	addl	$8, %esp
	movl	%eax,-8(%ebp) 
.LN32:
	.stabn  68,0,144,.LN32-Card64IO_GetDigitSeq		# line 144, column 17
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	$0,(%eax) 
.LN33:
	.stabn  68,0,145,.LN33-Card64IO_GetDigitSeq		# line 145, column 9
	movl	24(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	%eax,(%ebx) 
	jmp	.Lab15
.Lab16:
.LN34:
	.stabn  68,0,148,.LN34-Card64IO_GetDigitSeq		# line 148, column 5
	decl	-8(%ebp) 
.LN35:
	.stabn  68,0,149,.LN35-Card64IO_GetDigitSeq		# line 149, column 5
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
	leal	-28(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Mod
	addl	$24, %esp
.LN36:
	.stabn  68,0,150,.LN36-Card64IO_GetDigitSeq		# line 150, column 5
	leal	-9(%ebp),%eax
	pushl	%eax
	leal	-28(%ebp),%eax
	pushl	%eax
	leal	-20(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	-28(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Div
	addl	$24, %esp
.LN37:
	.stabn  68,0,151,.LN37-Card64IO_GetDigitSeq		# line 151, column 19
	movl	-8(%ebp),%ebx
 	addl	16(%ebp),%ebx 
	movl	-32(%ebp),%eax
 	addl	$48,%eax 
	movb	%al,(%ebx) 
.Lab15:
.LN38:
	.stabn  68,0,147,.LN38-Card64IO_GetDigitSeq		# line 147, column 15
	cmpl	$0,-8(%ebp)
	ja	.Lab16
.Lab17:
.LN39:
	.stabn  68,0,148,.LN39-Card64IO_GetDigitSeq		# line 148, column 0
.LBE3:
	leave
	ret
	.Lab9 = 36
	.stabs "digitVal:19",128,0,8,-36
	.stabs "rem:19",128,0,8,-28
	.stabs "ten:19",128,0,8,-20
	.stabs "Status:t21=eInvalidInput:6,NoInput:5,StrLenTooShort:4,DivByZero:3,Overflow:2,Underflow:1,Success:0,;",128,0,0,0
	.stabs "ignore:21",128,0,1,-9
	.stabs "index:4",128,0,4,-8
	.stabs "count:v4",160,0,4,24
	.stabs "digits:p22=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB3-Card64IO_GetDigitSeq
	.stabn 224,0,0,.LBE3-Card64IO_GetDigitSeq
	.stabs "Card64IO_WriteF:F16",36,0,0,Card64IO_WriteF
	.align 4
Card64IO_WriteF:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab18, %esp
.LN40:
	.stabn  68,0,99,.LN40-Card64IO_WriteF		# line 99, column 1
.LBB4:
.LN41:
	.stabn  68,0,100,.LN41-Card64IO_WriteF		# line 100, column 3
	cmpb	$46,8(%ebp)
	je	.Lab20
.Lab22:
	cmpb	$44,8(%ebp)
	jne	.Lab21
.Lab20:
.LN42:
	.stabn  68,0,101,.LN42-Card64IO_WriteF		# line 101, column 5
	leal	12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	movzbl	8(%ebp),%eax
	pushl	%eax
	call	Card64IO_WriteFmtDec
	addl	$12, %esp
	jmp	.Lab19
.Lab21:
.LN43:
	.stabn  68,0,102,.LN43-Card64IO_WriteF		# line 102, column 3
	cmpb	$120,8(%ebp)
	jne	.Lab25
.Lab24:
.LN44:
	.stabn  68,0,103,.LN44-Card64IO_WriteF		# line 103, column 5
	leal	12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	Card64IO_WriteFmtHex
	addl	$8, %esp
	jmp	.Lab23
.Lab25:
.LN45:
	.stabn  68,0,105,.LN45-Card64IO_WriteF		# line 105, column 5
	leal	12(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	Card64IO_Write
	addl	$8, %esp
.Lab23:
.Lab19:
.LN46:
	.stabn  68,0,106,.LN46-Card64IO_WriteF		# line 106, column 0
.LBE4:
	leave
	ret
	.Lab18 = 4
	.stabs "n:p19",160,0,8,12
	.stabs "fmt:p2",160,0,1,8
	.stabn 192,0,0,.LBB4-Card64IO_WriteF
	.stabn 224,0,0,.LBE4-Card64IO_WriteF
	.stabs "Card64IO_Write:F16",36,0,0,Card64IO_Write
	.align 4
Card64IO_Write:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab26, %esp
.LN47:
	.stabn  68,0,76,.LN47-Card64IO_Write		# line 76, column 1
.LBB5:
.LN48:
	.stabn  68,0,77,.LN48-Card64IO_Write		# line 77, column 9
	movl	$0,-8(%ebp) 
.LN49:
	.stabn  68,0,78,.LN49-Card64IO_Write		# line 78, column 3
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
	call	Card64IO_GetDigitSeq
	addl	$20, %esp
	jmp	.Lab27
.Lab28:
.LN50:
	.stabn  68,0,80,.LN50-Card64IO_Write		# line 80, column 5
	movl	-8(%ebp),%eax
	movzbl	-33(%ebp,%eax,1),%eax
	pushl	%eax
	call	InOut_Write
	addl	$4, %esp
.LN51:
	.stabn  68,0,81,.LN51-Card64IO_Write		# line 81, column 5
	incl	-8(%ebp) 
.Lab27:
.LN52:
	.stabn  68,0,79,.LN52-Card64IO_Write		# line 79, column 23
	movl	-8(%ebp),%eax
	cmpb	$0,-33(%ebp,%eax,1)
	jne	.Lab28
.Lab29:
.LN53:
	.stabn  68,0,80,.LN53-Card64IO_Write		# line 80, column 0
.LBE5:
	leave
	ret
	.Lab26 = 36
	.stabs "digits:23=ar4;0;20;2",128,0,21,-33
	.stabs "count:4",128,0,4,-12
	.stabs "index:4",128,0,4,-8
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB5-Card64IO_Write
	.stabn 224,0,0,.LBE5-Card64IO_Write
	.stabs "Card64IO_Read:F16",36,0,0,Card64IO_Read
	.align 4
Card64IO_Read:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab30, %esp
.LN54:
	.stabn  68,0,25,.LN54-Card64IO_Read		# line 25, column 1
.LBB6:
.LN55:
	.stabn  68,0,26,.LN55-Card64IO_Read		# line 26, column 3
	leal	-24(%ebp),%eax
	pushl	%eax
	call	CARD64_SetZero
	addl	$4, %esp
.LN56:
	.stabn  68,0,27,.LN56-Card64IO_Read		# line 27, column 16
	movl	$0,-16(%ebp) 
.LN57:
	.stabn  68,0,28,.LN57-Card64IO_Read		# line 28, column 15
	movl	$10,-12(%ebp) 
.LN58:
	.stabn  68,0,30,.LN58-Card64IO_Read		# line 30, column 3
	leal	-5(%ebp),%eax
	pushl	%eax
	call	InOut_Read
	addl	$4, %esp
.LN59:
	.stabn  68,0,31,.LN59-Card64IO_Read		# line 31, column 3
	call	InOut_Done
	cmpb	$1,%al
	je	.Lab31
.Lab32:
.LN60:
	.stabn  68,0,32,.LN60-Card64IO_Read		# line 32, column 10
	movl	12(%ebp),%eax
	movb	$5,(%eax) 
.LN61:
	.stabn  68,0,33,.LN61-Card64IO_Read		# line 33, column 5
	leave
	ret
.Lab31:
.LN62:
	.stabn  68,0,36,.LN62-Card64IO_Read		# line 36, column 3
	cmpb	$43,-5(%ebp)
	jne	.Lab33
.Lab34:
.LN63:
	.stabn  68,0,37,.LN63-Card64IO_Read		# line 37, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	call	InOut_Read
	addl	$4, %esp
.Lab33:
.LN64:
	.stabn  68,0,40,.LN64-Card64IO_Read		# line 40, column 3
	cmpb	$48,-5(%ebp)
	jb	.Lab36
.Lab37:
	cmpb	$57,-5(%ebp)
	jbe	.Lab35
.Lab36:
.LN65:
	.stabn  68,0,41,.LN65-Card64IO_Read		# line 41, column 10
	movl	12(%ebp),%eax
	movb	$6,(%eax) 
.LN66:
	.stabn  68,0,42,.LN66-Card64IO_Read		# line 42, column 5
	leave
	ret
.Lab35:
	jmp	.Lab38
.Lab39:
.LN67:
	.stabn  68,0,46,.LN67-Card64IO_Read		# line 46, column 5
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
.LN68:
	.stabn  68,0,47,.LN68-Card64IO_Read		# line 47, column 5
	movl	12(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab41
.Lab42:
.LN69:
	.stabn  68,0,48,.LN69-Card64IO_Read		# line 48, column 7
	leave
	ret
.Lab41:
.LN70:
	.stabn  68,0,51,.LN70-Card64IO_Read		# line 51, column 23
	movl	$0,-32(%ebp) 
.LN71:
	.stabn  68,0,52,.LN71-Card64IO_Read		# line 52, column 22
	movzbl	-5(%ebp),%eax
 	subl	$48,%eax 
	movl	%eax,-28(%ebp) 
.LN72:
	.stabn  68,0,54,.LN72-Card64IO_Read		# line 54, column 5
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
.LN73:
	.stabn  68,0,55,.LN73-Card64IO_Read		# line 55, column 5
	movl	12(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab43
.Lab44:
.LN74:
	.stabn  68,0,56,.LN74-Card64IO_Read		# line 56, column 7
	leave
	ret
.Lab43:
.LN75:
	.stabn  68,0,59,.LN75-Card64IO_Read		# line 59, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	call	InOut_Read
	addl	$4, %esp
.Lab38:
.LN76:
	.stabn  68,0,45,.LN76-Card64IO_Read		# line 45, column 38
	call	InOut_Done
	cmpb	$0,%al
	je	.Lab40
.Lab46:
	cmpb	$48,-5(%ebp)
	jb	.Lab40
.Lab45:
	cmpb	$57,-5(%ebp)
	jbe	.Lab39
.Lab40:
.LN77:
	.stabn  68,0,62,.LN77-Card64IO_Read		# line 62, column 5
	movl	8(%ebp),%eax
	movl	-24(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	-20(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN78:
	.stabn  68,0,63,.LN78-Card64IO_Read		# line 63, column 0
.LBE6:
	leave
	ret
	.Lab30 = 32
	.stabs "digitVal:19",128,0,8,-32
	.stabs "val:19",128,0,8,-24
	.stabs "ten:19",128,0,8,-16
	.stabs "ch:2",128,0,1,-5
	.stabs "stat:v21",160,0,1,12
	.stabs "n:v19",160,0,8,8
	.stabn 192,0,0,.LBB6-Card64IO_Read
	.stabn 224,0,0,.LBE6-Card64IO_Read
	.stabs "Card64IO:F16",36,0,0,Card64IO
	.align 4
Card64IO:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab47, %esp
.LN79:
	.stabn  68,0,196,.LN79-Card64IO		# line 196, column 1
.LBB7:
.LN80:
	.stabn  68,0,197,.LN80-Card64IO		# line 197, column 0
.LBE7:
	leave
	ret
	.Lab47 = 4
	.stabn 192,0,0,.LBB7-Card64IO
	.stabn 224,0,0,.LBE7-Card64IO

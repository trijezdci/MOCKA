	.comm TextIO_s, 16
	.text
	.stabs "/mnt/mocka32/ver2610/lib/",100,0,0,.LBB0
	.stabs "TextIO.mod",100,0,0,.LBB0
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
	.globl	Storage_DEALLOCATE
	.globl	Storage_ALLOCATE
	.globl	ByteIO_Erase
	.globl	ByteIO_Accessible
	.globl	ByteIO_EOF
	.globl	ByteIO_PutBf
	.globl	ByteIO_Done
	.globl	ByteIO_UndoGetByte
	.globl	ByteIO_PutItem
	.globl	ByteIO_PutBytes
	.globl	ByteIO_PutByte
	.globl	ByteIO_GetItem
	.globl	ByteIO_GetBytes
	.globl	ByteIO_GetByte
	.globl	ByteIO_Close
	.globl	ByteIO_OpenOutput
	.globl	ByteIO_OpenInput
	.globl	BasicIO_Accessible
	.globl	BasicIO_Write
	.globl	BasicIO_Read
	.globl	BasicIO_Erase
	.globl	BasicIO_Close
	.globl	BasicIO_OpenOutput
	.globl	BasicIO_OpenInput
	.globl	abort
	.globl	exit
	.globl	system
	.globl	times
	.globl	time
	.globl	fstat
	.globl	stat
	.globl	free
	.globl	malloc
	.globl	sbrk
	.globl	write
	.globl	read
	.globl	unlink
	.globl	close
	.globl	open
	.globl	creat
	.globl	access
	.globl	umask
	.globl	RealConv_LongReal2Str
	.globl	RealConv_Real2Str
	.globl	RealConv_Str2LongReal
	.globl	RealConv_Str2Real
	.globl	RealConv_IsRealInfinity
	.globl	RealConv_IsLongRealInfinity
	.globl	RealConv_IsRealInfinityOrNaN
	.globl	RealConv_IsLongRealInfinityOrNaN
	.globl	TextIO
	.globl	TextIO_ConvertToString
	.globl	TextIO_Erase
	.globl	TextIO_Accessible
	.globl	TextIO_Done
	.globl	TextIO_PutLongReal
	.globl	TextIO_PutReal
	.globl	TextIO_PutInt
	.globl	TextIO_PutHex
	.globl	TextIO_PutOct
	.globl	TextIO_PutCard
	.globl	TextIO_GetLongReal
	.globl	TextIO_GetReal
	.globl	TextIO_GetInt
	.globl	TextIO_GetCard
	.globl	TextIO_EOF
	.globl	TextIO_PutBf
	.globl	TextIO_PutLn
	.globl	TextIO_PutString
	.globl	TextIO_PutChar
	.globl	TextIO_UndoGetChar
	.globl	TextIO_GetString
	.globl	TextIO_SkipBlanks
	.globl	TextIO_GetChar
	.globl	TextIO_Close
	.globl	TextIO_OpenOutput
	.globl	TextIO_OpenInput
	.stabs "TextIO_ConvertToString:F16",36,0,0,TextIO_ConvertToString
	.align 4
TextIO_ConvertToString:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,330,.LN1-TextIO_ConvertToString		# line 330, column 1
.LBB1:
.LN2:
	.stabn  68,0,331,.LN2-TextIO_ConvertToString		# line 331, column 9
	movl	$256,-264(%ebp) 
.LN3:
	.stabn  68,0,332,.LN3-TextIO_ConvertToString		# line 332, column 5
	cmpl	$0,20(%ebp)
	jne	.Lab4
.Lab3:
.LN4:
	.stabn  68,0,333,.LN4-TextIO_ConvertToString		# line 333, column 10
	decl	-264(%ebp) 
.LN5:
	.stabn  68,0,333,.LN5-TextIO_ConvertToString		# line 333, column 27
	movl	-264(%ebp),%eax
	movb	$48,-260(%ebp,%eax,1) 
	jmp	.Lab2
.Lab4:
.Lab5:
.LN6:
	.stabn  68,0,335,.LN6-TextIO_ConvertToString		# line 335, column 12
	decl	-264(%ebp) 
.LN7:
	.stabn  68,0,336,.LN7-TextIO_ConvertToString		# line 336, column 14
	movl	20(%ebp),%eax
	movl	12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%edx,-268(%ebp) 
.LN8:
	.stabn  68,0,337,.LN8-TextIO_ConvertToString		# line 337, column 12
	cmpl	$9,-268(%ebp)
	jbe	.Lab9
.Lab8:
.LN9:
	.stabn  68,0,338,.LN9-TextIO_ConvertToString		# line 338, column 25
	movl	-264(%ebp),%ebx
	movl	-268(%ebp),%eax
	leal	55(%eax),%eax
	movb	%al,-260(%ebp,%ebx,1) 
	jmp	.Lab7
.Lab9:
.LN10:
	.stabn  68,0,339,.LN10-TextIO_ConvertToString		# line 339, column 25
	movl	-264(%ebp),%ebx
	movl	-268(%ebp),%eax
 	addl	$48,%eax 
	movb	%al,-260(%ebp,%ebx,1) 
.Lab7:
.LN11:
	.stabn  68,0,341,.LN11-TextIO_ConvertToString		# line 341, column 14
	movl	20(%ebp),%eax
	movl	12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,20(%ebp) 
.LN12:
	.stabn  68,0,342,.LN12-TextIO_ConvertToString		# line 342, column 18
	cmpl	$0,20(%ebp)
	jne	.Lab5
.Lab6:
.Lab2:
.LN13:
	.stabn  68,0,345,.LN13-TextIO_ConvertToString		# line 345, column 5
	cmpb	$0,8(%ebp)
	je	.Lab10
.Lab11:
.LN14:
	.stabn  68,0,345,.LN14-TextIO_ConvertToString		# line 345, column 17
	decl	-264(%ebp) 
.LN15:
	.stabn  68,0,345,.LN15-TextIO_ConvertToString		# line 345, column 34
	movl	-264(%ebp),%eax
	movb	$45,-260(%ebp,%eax,1) 
.Lab10:
.LN16:
	.stabn  68,0,347,.LN16-TextIO_ConvertToString		# line 347, column 8
	movl	24(%ebp),%eax
	movl	%eax,-272(%ebp) 
.LN17:
	.stabn  68,0,348,.LN17-TextIO_ConvertToString		# line 348, column 5
	movl	$256,%eax
 	subl	-264(%ebp),%eax 
	subl	%eax,-272(%ebp) 
	jmp	.Lab12
.Lab13:
.LN18:
	.stabn  68,0,350,.LN18-TextIO_ConvertToString		# line 350, column 7
	pushl	$32
	pushl	16(%ebp)
	call	TextIO_PutChar
	addl	$8, %esp
.LN19:
	.stabn  68,0,351,.LN19-TextIO_ConvertToString		# line 351, column 7
	cmpb	$1,BasicIO_s
	je	.Lab15
.Lab16:
.LN20:
	.stabn  68,0,351,.LN20-TextIO_ConvertToString		# line 351, column 32
	leave
	ret
.Lab15:
.LN21:
	.stabn  68,0,352,.LN21-TextIO_ConvertToString		# line 352, column 7
	decl	-272(%ebp) 
.Lab12:
.LN22:
	.stabn  68,0,349,.LN22-TextIO_ConvertToString		# line 349, column 14
	cmpl	$0,-272(%ebp)
	jg	.Lab13
.Lab14:
	jmp	.Lab17
.Lab18:
.LN23:
	.stabn  68,0,356,.LN23-TextIO_ConvertToString		# line 356, column 8
	movl	-264(%ebp),%eax
	movzbl	-260(%ebp,%eax,1),%eax
	pushl	%eax
	pushl	16(%ebp)
	call	TextIO_PutChar
	addl	$8, %esp
.LN24:
	.stabn  68,0,357,.LN24-TextIO_ConvertToString		# line 357, column 8
	cmpb	$1,BasicIO_s
	je	.Lab20
.Lab21:
.LN25:
	.stabn  68,0,357,.LN25-TextIO_ConvertToString		# line 357, column 33
	leave
	ret
.Lab20:
.LN26:
	.stabn  68,0,358,.LN26-TextIO_ConvertToString		# line 358, column 8
	incl	-264(%ebp) 
.Lab17:
.LN27:
	.stabn  68,0,355,.LN27-TextIO_ConvertToString		# line 355, column 13
	cmpl	$255,-264(%ebp)
	jbe	.Lab18
.Lab19:
.LN28:
	.stabn  68,0,356,.LN28-TextIO_ConvertToString		# line 356, column 0
.LBE1:
	leave
	ret
	.Lab1 = 272
	.stabs "bl:7",128,0,4,-272
	.stabs "j:4",128,0,4,-268
	.stabs "i:4",128,0,4,-264
	.stabs "buf:19=ar4;0;255;2",128,0,256,-260
	.stabs "BuffSize:c=i255",128,0,0,0
	.stabs "n:p4",160,0,4,24
	.stabs "x:p4",160,0,4,20
	.stabs "file:p7",160,0,4,16
	.stabs "base:p4",160,0,4,12
	.stabs "neg:p1",160,0,1,8
	.stabn 192,0,0,.LBB1-TextIO_ConvertToString
	.stabn 224,0,0,.LBE1-TextIO_ConvertToString
	.stabs "TextIO_Erase:F16",36,0,0,TextIO_Erase
	.align 4
TextIO_Erase:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab22, %esp
.LN29:
	.stabn  68,0,317,.LN29-TextIO_Erase		# line 317, column 1
.LBB2:
.LN30:
	.stabn  68,0,318,.LN30-TextIO_Erase		# line 318, column 3
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	BasicIO_Erase
	addl	$12, %esp
.LN31:
	.stabn  68,0,319,.LN31-TextIO_Erase		# line 319, column 0
.LBE2:
	leave
	ret
	.Lab22 = 4
	.stabs "ok:v1",160,0,1,16
	.stabs "name:p20=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB2-TextIO_Erase
	.stabn 224,0,0,.LBE2-TextIO_Erase
	.stabs "TextIO_Accessible:F1",36,0,0,TextIO_Accessible
	.align 4
TextIO_Accessible:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab23, %esp
.LN32:
	.stabn  68,0,312,.LN32-TextIO_Accessible		# line 312, column 1
.LBB3:
.LN33:
	.stabn  68,0,313,.LN33-TextIO_Accessible		# line 313, column 3
	movzbl	16(%ebp),%eax
	pushl	%eax
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	BasicIO_Accessible
	addl	$12, %esp
	leave
	ret
.LN34:
	.stabn  68,0,314,.LN34-TextIO_Accessible		# line 314, column 0
	call	ReturnErr_
.LBE3:
	leave
	ret
	.Lab23 = 4
	.stabs "ForWriting:p1",160,0,1,16
	.stabs "name:p21=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB3-TextIO_Accessible
	.stabn 224,0,0,.LBE3-TextIO_Accessible
	.stabs "TextIO_Done:F1",36,0,0,TextIO_Done
	.align 4
TextIO_Done:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab24, %esp
.LN35:
	.stabn  68,0,306,.LN35-TextIO_Done		# line 306, column 1
.LBB4:
.LN36:
	.stabn  68,0,307,.LN36-TextIO_Done		# line 307, column 3
	movb	BasicIO_s,%al
	leave
	ret
.LN37:
	.stabn  68,0,308,.LN37-TextIO_Done		# line 308, column 0
	call	ReturnErr_
.LBE4:
	leave
	ret
	.Lab24 = 4
	.stabn 192,0,0,.LBB4-TextIO_Done
	.stabn 224,0,0,.LBE4-TextIO_Done
	.stabs "TextIO_PutLongReal:F16",36,0,0,TextIO_PutLongReal
	.align 4
TextIO_PutLongReal:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab25, %esp
.LN38:
	.stabn  68,0,298,.LN38-TextIO_PutLongReal		# line 298, column 3
.LBB5:
.LN39:
	.stabn  68,0,299,.LN39-TextIO_PutLongReal		# line 299, column 5
	leal	BasicIO_s,%eax
	pushl	%eax
	pushl	$511
	leal	-516(%ebp),%eax
	pushl	%eax
	pushl	24(%ebp)
	pushl	20(%ebp)
	pushl	16(%ebp)
	pushl	12(%ebp)
	call	RealConv_LongReal2Str
	addl	$28, %esp
.LN40:
	.stabn  68,0,300,.LN40-TextIO_PutLongReal		# line 300, column 5
	cmpb	$0,BasicIO_s
	je	.Lab26
.Lab27:
.LN41:
	.stabn  68,0,301,.LN41-TextIO_PutLongReal		# line 301, column 7
	pushl	$511
	leal	-516(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	TextIO_PutString
	addl	$12, %esp
.Lab26:
.LN42:
	.stabn  68,0,302,.LN42-TextIO_PutLongReal		# line 302, column 0
.LBE5:
	leave
	ret
	.Lab25 = 516
	.stabs "wrkstr:22=ar4;0;511;2",128,0,512,-516
	.stabs "k:p7",160,0,4,24
	.stabs "n:p4",160,0,4,20
	.stabs "x:p10",160,0,8,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB5-TextIO_PutLongReal
	.stabn 224,0,0,.LBE5-TextIO_PutLongReal
	.stabs "TextIO_PutReal:F16",36,0,0,TextIO_PutReal
	.align 4
TextIO_PutReal:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab28, %esp
.LN43:
	.stabn  68,0,284,.LN43-TextIO_PutReal		# line 284, column 3
.LBB6:
.LN44:
	.stabn  68,0,285,.LN44-TextIO_PutReal		# line 285, column 5
	pushl	20(%ebp)
	pushl	16(%ebp)
	flds	12(%ebp)
	subl	$8,%esp
	fstpl	(%esp)
	pushl	8(%ebp)
	call	TextIO_PutLongReal
	addl	$20, %esp
.LN45:
	.stabn  68,0,286,.LN45-TextIO_PutReal		# line 286, column 0
.LBE6:
	leave
	ret
	.Lab28 = 44
	.stabs "l:4",128,0,4,-44
	.stabs "i:4",128,0,4,-40
	.stabs "s:23=ar4;0;29;2",128,0,30,-34
	.stabs "k:p7",160,0,4,20
	.stabs "n:p4",160,0,4,16
	.stabs "x:p9",160,0,4,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB6-TextIO_PutReal
	.stabn 224,0,0,.LBE6-TextIO_PutReal
	.stabs "TextIO_PutInt:F16",36,0,0,TextIO_PutInt
	.align 4
TextIO_PutInt:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab29, %esp
.LN46:
	.stabn  68,0,267,.LN46-TextIO_PutInt		# line 267, column 1
.LBB7:
.LN47:
	.stabn  68,0,268,.LN47-TextIO_PutInt		# line 268, column 3
	cmpl	$0,12(%ebp)
	jge	.Lab32
.Lab31:
.LN48:
	.stabn  68,0,269,.LN48-TextIO_PutInt		# line 269, column 8
	cmpl	$-2147483648,12(%ebp)
	jne	.Lab35
.Lab34:
.LN49:
	.stabn  68,0,270,.LN49-TextIO_PutInt		# line 270, column 13
	pushl	16(%ebp)
	pushl	$-2147483648
	pushl	8(%ebp)
	pushl	$10
	pushl	$1
	call	TextIO_ConvertToString
	addl	$20, %esp
	jmp	.Lab33
.Lab35:
.LN50:
	.stabn  68,0,271,.LN50-TextIO_PutInt		# line 271, column 13
	pushl	16(%ebp)
	movl	12(%ebp),%eax
	negl	%eax
	pushl	%eax
	pushl	8(%ebp)
	pushl	$10
	pushl	$1
	call	TextIO_ConvertToString
	addl	$20, %esp
.Lab33:
	jmp	.Lab30
.Lab32:
.LN51:
	.stabn  68,0,273,.LN51-TextIO_PutInt		# line 273, column 8
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	pushl	$10
	pushl	$0
	call	TextIO_ConvertToString
	addl	$20, %esp
.Lab30:
.LN52:
	.stabn  68,0,274,.LN52-TextIO_PutInt		# line 274, column 0
.LBE7:
	leave
	ret
	.Lab29 = 4
	.stabs "n:p4",160,0,4,16
	.stabs "x:p7",160,0,4,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB7-TextIO_PutInt
	.stabn 224,0,0,.LBE7-TextIO_PutInt
	.stabs "TextIO_PutHex:F16",36,0,0,TextIO_PutHex
	.align 4
TextIO_PutHex:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab36, %esp
.LN53:
	.stabn  68,0,262,.LN53-TextIO_PutHex		# line 262, column 3
.LBB8:
.LN54:
	.stabn  68,0,263,.LN54-TextIO_PutHex		# line 263, column 5
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	pushl	$16
	pushl	$0
	call	TextIO_ConvertToString
	addl	$20, %esp
.LN55:
	.stabn  68,0,264,.LN55-TextIO_PutHex		# line 264, column 0
.LBE8:
	leave
	ret
	.Lab36 = 4
	.stabs "n:p4",160,0,4,16
	.stabs "x:p4",160,0,4,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB8-TextIO_PutHex
	.stabn 224,0,0,.LBE8-TextIO_PutHex
	.stabs "TextIO_PutOct:F16",36,0,0,TextIO_PutOct
	.align 4
TextIO_PutOct:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab37, %esp
.LN56:
	.stabn  68,0,257,.LN56-TextIO_PutOct		# line 257, column 3
.LBB9:
.LN57:
	.stabn  68,0,258,.LN57-TextIO_PutOct		# line 258, column 5
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	pushl	$8
	pushl	$0
	call	TextIO_ConvertToString
	addl	$20, %esp
.LN58:
	.stabn  68,0,259,.LN58-TextIO_PutOct		# line 259, column 0
.LBE9:
	leave
	ret
	.Lab37 = 4
	.stabs "n:p4",160,0,4,16
	.stabs "x:p4",160,0,4,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB9-TextIO_PutOct
	.stabn 224,0,0,.LBE9-TextIO_PutOct
	.stabs "TextIO_PutCard:F16",36,0,0,TextIO_PutCard
	.align 4
TextIO_PutCard:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab38, %esp
.LN59:
	.stabn  68,0,252,.LN59-TextIO_PutCard		# line 252, column 3
.LBB10:
.LN60:
	.stabn  68,0,253,.LN60-TextIO_PutCard		# line 253, column 5
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	pushl	$10
	pushl	$0
	call	TextIO_ConvertToString
	addl	$20, %esp
.LN61:
	.stabn  68,0,254,.LN61-TextIO_PutCard		# line 254, column 0
.LBE10:
	leave
	ret
	.Lab38 = 4
	.stabs "n:p4",160,0,4,16
	.stabs "x:p4",160,0,4,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB10-TextIO_PutCard
	.stabn 224,0,0,.LBE10-TextIO_PutCard
	.stabs "TextIO_GetLongReal:F16",36,0,0,TextIO_GetLongReal
	.align 4
TextIO_GetLongReal:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab39, %esp
.LN62:
	.stabn  68,0,246,.LN62-TextIO_GetLongReal		# line 246, column 3
.LBB11:
.LN63:
	.stabn  68,0,247,.LN63-TextIO_GetLongReal		# line 247, column 5
	pushl	$255
	leal	-260(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	TextIO_GetString
	addl	$12, %esp
.LN64:
	.stabn  68,0,247,.LN64-TextIO_GetLongReal		# line 247, column 30
	cmpb	$1,BasicIO_s
	je	.Lab40
.Lab41:
.LN65:
	.stabn  68,0,247,.LN65-TextIO_GetLongReal		# line 247, column 55
	leave
	ret
.Lab40:
.LN66:
	.stabn  68,0,248,.LN66-TextIO_GetLongReal		# line 248, column 6
	movl	12(%ebp),%eax
	pushl	%eax
	leal	BasicIO_s,%eax
	pushl	%eax
	pushl	$255
	leal	-260(%ebp),%eax
	pushl	%eax
	call	RealConv_Str2LongReal
	addl	$12, %esp
	popl	%eax
	fstpl	(%eax)
.LN67:
	.stabn  68,0,249,.LN67-TextIO_GetLongReal		# line 249, column 0
.LBE11:
	leave
	ret
	.Lab39 = 260
	.stabs "wrkstr:24=ar4;0;255;2",128,0,256,-260
	.stabs "x:v10",160,0,8,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB11-TextIO_GetLongReal
	.stabn 224,0,0,.LBE11-TextIO_GetLongReal
	.stabs "TextIO_GetReal:F16",36,0,0,TextIO_GetReal
	.align 4
TextIO_GetReal:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab42, %esp
.LN68:
	.stabn  68,0,227,.LN68-TextIO_GetReal		# line 227, column 3
.LBB12:
.LN69:
	.stabn  68,0,228,.LN69-TextIO_GetReal		# line 228, column 5
	leal	-16(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	TextIO_GetLongReal
	addl	$8, %esp
.LN70:
	.stabn  68,0,229,.LN70-TextIO_GetReal		# line 229, column 5
	cmpb	$1,BasicIO_s
	je	.Lab43
.Lab44:
.LN71:
	.stabn  68,0,229,.LN71-TextIO_GetReal		# line 229, column 30
	leave
	ret
.Lab43:
.LN72:
	.stabn  68,0,230,.LN72-TextIO_GetReal		# line 230, column 5
	fldl	TextIO_s
	fcompl	-16(%ebp)
	fstsw	%ax
	sahf
	ja	.Lab47
.Lab48:
	fldl	-16(%ebp)
	fcompl	TextIO_s + 8
	fstsw	%ax
	sahf
	ja	.Lab47
.Lab46:
.LN73:
	.stabn  68,0,231,.LN73-TextIO_GetReal		# line 231, column 9
	movl	12(%ebp),%eax
	fldl	-16(%ebp)
	fstps	(%eax)
.LN74:
	.stabn  68,0,232,.LN74-TextIO_GetReal		# line 232, column 20
	movb	$1,BasicIO_s 
	jmp	.Lab45
.Lab47:
.LN75:
	.stabn  68,0,234,.LN75-TextIO_GetReal		# line 234, column 20
	movb	$0,BasicIO_s 
.Lab45:
.LN76:
	.stabn  68,0,235,.LN76-TextIO_GetReal		# line 235, column 0
.LBE12:
	leave
	ret
	.Lab42 = 16
	.stabs "y:10",128,0,8,-16
	.stabs "x:v9",160,0,4,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB12-TextIO_GetReal
	.stabn 224,0,0,.LBE12-TextIO_GetReal
	.stabs "TextIO_GetInt:F16",36,0,0,TextIO_GetInt
	.align 4
TextIO_GetInt:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab49, %esp
.LN77:
	.stabn  68,0,174,.LN77-TextIO_GetInt		# line 174, column 3
.LBB13:
.LN78:
	.stabn  68,0,175,.LN78-TextIO_GetInt		# line 175, column 5
	pushl	8(%ebp)
	call	TextIO_SkipBlanks
	addl	$4, %esp
.LN79:
	.stabn  68,0,175,.LN79-TextIO_GetInt		# line 175, column 24
	cmpb	$1,BasicIO_s
	je	.Lab50
.Lab51:
.LN80:
	.stabn  68,0,175,.LN80-TextIO_GetInt		# line 175, column 49
	leave
	ret
.Lab50:
.LN81:
	.stabn  68,0,176,.LN81-TextIO_GetInt		# line 176, column 7
	movl	12(%ebp),%eax
	movl	$0,(%eax) 
.LN82:
	.stabn  68,0,177,.LN82-TextIO_GetInt		# line 177, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	TextIO_GetChar
	addl	$8, %esp
.LN83:
	.stabn  68,0,178,.LN83-TextIO_GetInt		# line 178, column 9
	cmpb	$45,-5(%ebp)
	sete	%al
	movb	%al,-13(%ebp) 
.LN84:
	.stabn  68,0,179,.LN84-TextIO_GetInt		# line 179, column 5
	cmpb	$1,-13(%ebp)
	je	.Lab53
.Lab54:
	cmpb	$43,-5(%ebp)
	jne	.Lab52
.Lab53:
.LN85:
	.stabn  68,0,180,.LN85-TextIO_GetInt		# line 180, column 7
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	TextIO_GetChar
	addl	$8, %esp
.LN86:
	.stabn  68,0,181,.LN86-TextIO_GetInt		# line 181, column 7
	cmpb	$1,BasicIO_s
	je	.Lab55
.Lab56:
.LN87:
	.stabn  68,0,182,.LN87-TextIO_GetInt		# line 182, column 10
	leave
	ret
.Lab55:
.Lab52:
.LN88:
	.stabn  68,0,185,.LN88-TextIO_GetInt		# line 185, column 5
	cmpb	$48,-5(%ebp)
	jb	.Lab58
.Lab59:
	cmpb	$57,-5(%ebp)
	jbe	.Lab57
.Lab58:
.LN89:
	.stabn  68,0,186,.LN89-TextIO_GetInt		# line 186, column 21
	movb	$0,BasicIO_s 
.LN90:
	.stabn  68,0,187,.LN90-TextIO_GetInt		# line 187, column 8
	leave
	ret
.Lab57:
.Lab60:
.LN91:
	.stabn  68,0,190,.LN91-TextIO_GetInt		# line 190, column 9
	movzbl	-5(%ebp),%eax
 	subl	$48,%eax 
	movl	%eax,-12(%ebp) 
.LN92:
	.stabn  68,0,192,.LN92-TextIO_GetInt		# line 192, column 7
	movl	12(%ebp),%eax
	cmpl	$214748364,(%eax)
	jg	.Lab63
.Lab64:
	movl	12(%ebp),%eax
	cmpl	$214748364,(%eax)
	jne	.Lab62
.Lab65:
	cmpl	$7,-12(%ebp)
	jle	.Lab62
.Lab63:
.LN93:
	.stabn  68,0,194,.LN93-TextIO_GetInt		# line 194, column 9
	cmpb	$0,-13(%ebp)
	je	.Lab68
.Lab70:
	movl	12(%ebp),%eax
	cmpl	$214748364,(%eax)
	jne	.Lab68
.Lab69:
	cmpl	$8,-12(%ebp)
	jne	.Lab68
.Lab67:
.LN94:
	.stabn  68,0,196,.LN94-TextIO_GetInt		# line 196, column 13
	movl	12(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	(%eax),%eax
	shll	$1, %eax
	leal	(%eax,%eax,4),%eax
	negl	%eax
 	subl	-12(%ebp),%eax 
	movl	%eax,(%ebx) 
.LN95:
	.stabn  68,0,197,.LN95-TextIO_GetInt		# line 197, column 11
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	TextIO_GetChar
	addl	$8, %esp
.LN96:
	.stabn  68,0,198,.LN96-TextIO_GetInt		# line 198, column 11
	cmpb	$48,-5(%ebp)
	jb	.Lab73
.Lab74:
	cmpb	$57,-5(%ebp)
	ja	.Lab73
.Lab72:
.LN97:
	.stabn  68,0,199,.LN97-TextIO_GetInt		# line 199, column 27
	movb	$0,BasicIO_s 
	jmp	.Lab71
.Lab73:
.LN98:
	.stabn  68,0,200,.LN98-TextIO_GetInt		# line 200, column 16
	pushl	8(%ebp)
	call	TextIO_UndoGetChar
	addl	$4, %esp
.Lab71:
	jmp	.Lab66
.Lab68:
.LN99:
	.stabn  68,0,203,.LN99-TextIO_GetInt		# line 203, column 24
	movb	$0,BasicIO_s 
.Lab66:
.LN100:
	.stabn  68,0,205,.LN100-TextIO_GetInt		# line 205, column 9
	leave
	ret
.Lab62:
.LN101:
	.stabn  68,0,208,.LN101-TextIO_GetInt		# line 208, column 9
	movl	12(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	(%eax),%eax
	shll	$1, %eax
	leal	(%eax,%eax,4),%eax
 	addl	-12(%ebp),%eax 
	movl	%eax,(%ebx) 
.LN102:
	.stabn  68,0,209,.LN102-TextIO_GetInt		# line 209, column 7
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	TextIO_GetChar
	addl	$8, %esp
.LN103:
	.stabn  68,0,210,.LN103-TextIO_GetInt		# line 210, column 7
	cmpb	$1,BasicIO_s
	je	.Lab75
.Lab76:
.LN104:
	.stabn  68,0,211,.LN104-TextIO_GetInt		# line 211, column 23
	pushl	8(%ebp)
	call	TextIO_EOF
	addl	$4, %esp
	movb	%al,BasicIO_s 
.LN105:
	.stabn  68,0,212,.LN105-TextIO_GetInt		# line 212, column 10
	leave
	ret
.Lab75:
.LN106:
	.stabn  68,0,214,.LN106-TextIO_GetInt		# line 214, column 7
	cmpb	$48,-5(%ebp)
	jb	.Lab78
.Lab79:
	cmpb	$57,-5(%ebp)
	jbe	.Lab77
.Lab78:
.LN107:
	.stabn  68,0,215,.LN107-TextIO_GetInt		# line 215, column 9
	pushl	8(%ebp)
	call	TextIO_UndoGetChar
	addl	$4, %esp
.LN108:
	.stabn  68,0,216,.LN108-TextIO_GetInt		# line 216, column 9
	cmpb	$0,-13(%ebp)
	je	.Lab80
.Lab81:
.LN109:
	.stabn  68,0,216,.LN109-TextIO_GetInt		# line 216, column 23
	movl	12(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	(%eax),%eax
	negl	%eax
	movl	%eax,(%ebx) 
.Lab80:
.LN110:
	.stabn  68,0,217,.LN110-TextIO_GetInt		# line 217, column 22
	movb	$1,BasicIO_s 
.LN111:
	.stabn  68,0,218,.LN111-TextIO_GetInt		# line 218, column 9
	leave
	ret
.Lab77:
	jmp	.Lab60
.Lab61:
.LN112:
	.stabn  68,0,219,.LN112-TextIO_GetInt		# line 219, column 0
.LBE13:
	leave
	ret
	.Lab49 = 16
	.stabs "neg:1",128,0,1,-13
	.stabs "y:7",128,0,4,-12
	.stabs "c:2",128,0,1,-5
	.stabs "x:v7",160,0,4,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB13-TextIO_GetInt
	.stabn 224,0,0,.LBE13-TextIO_GetInt
	.stabs "TextIO_GetCard:F16",36,0,0,TextIO_GetCard
	.align 4
TextIO_GetCard:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab82, %esp
.LN113:
	.stabn  68,0,138,.LN113-TextIO_GetCard		# line 138, column 3
.LBB14:
.LN114:
	.stabn  68,0,139,.LN114-TextIO_GetCard		# line 139, column 5
	pushl	8(%ebp)
	call	TextIO_SkipBlanks
	addl	$4, %esp
.LN115:
	.stabn  68,0,139,.LN115-TextIO_GetCard		# line 139, column 24
	cmpb	$1,BasicIO_s
	je	.Lab83
.Lab84:
.LN116:
	.stabn  68,0,139,.LN116-TextIO_GetCard		# line 139, column 49
	leave
	ret
.Lab83:
.LN117:
	.stabn  68,0,141,.LN117-TextIO_GetCard		# line 141, column 7
	movl	12(%ebp),%eax
	movl	$0,(%eax) 
.LN118:
	.stabn  68,0,142,.LN118-TextIO_GetCard		# line 142, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	TextIO_GetChar
	addl	$8, %esp
.LN119:
	.stabn  68,0,143,.LN119-TextIO_GetCard		# line 143, column 5
	cmpb	$48,-5(%ebp)
	jb	.Lab86
.Lab87:
	cmpb	$57,-5(%ebp)
	jbe	.Lab85
.Lab86:
.LN120:
	.stabn  68,0,144,.LN120-TextIO_GetCard		# line 144, column 20
	movb	$0,BasicIO_s 
.LN121:
	.stabn  68,0,145,.LN121-TextIO_GetCard		# line 145, column 7
	leave
	ret
.Lab85:
.Lab88:
.LN122:
	.stabn  68,0,148,.LN122-TextIO_GetCard		# line 148, column 9
	movzbl	-5(%ebp),%eax
 	subl	$48,%eax 
	movl	%eax,-12(%ebp) 
.LN123:
	.stabn  68,0,149,.LN123-TextIO_GetCard		# line 149, column 7
	movl	12(%ebp),%eax
	cmpl	$429496729,(%eax)
	ja	.Lab91
.Lab92:
	movl	12(%ebp),%eax
	cmpl	$429496729,(%eax)
	jne	.Lab90
.Lab93:
	cmpl	$5,-12(%ebp)
	jbe	.Lab90
.Lab91:
.LN124:
	.stabn  68,0,151,.LN124-TextIO_GetCard		# line 151, column 22
	movb	$0,BasicIO_s 
.LN125:
	.stabn  68,0,152,.LN125-TextIO_GetCard		# line 152, column 9
	leave
	ret
.Lab90:
.LN126:
	.stabn  68,0,154,.LN126-TextIO_GetCard		# line 154, column 9
	movl	12(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	(%eax),%eax
	shll	$1, %eax
	leal	(%eax,%eax,4),%eax
 	addl	-12(%ebp),%eax 
	movl	%eax,(%ebx) 
.LN127:
	.stabn  68,0,155,.LN127-TextIO_GetCard		# line 155, column 7
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	TextIO_GetChar
	addl	$8, %esp
.LN128:
	.stabn  68,0,156,.LN128-TextIO_GetCard		# line 156, column 7
	cmpb	$1,BasicIO_s
	je	.Lab94
.Lab95:
.LN129:
	.stabn  68,0,157,.LN129-TextIO_GetCard		# line 157, column 23
	pushl	8(%ebp)
	call	TextIO_EOF
	addl	$4, %esp
	movb	%al,BasicIO_s 
.LN130:
	.stabn  68,0,158,.LN130-TextIO_GetCard		# line 158, column 10
	leave
	ret
.Lab94:
.LN131:
	.stabn  68,0,160,.LN131-TextIO_GetCard		# line 160, column 7
	cmpb	$48,-5(%ebp)
	jb	.Lab97
.Lab98:
	cmpb	$57,-5(%ebp)
	jbe	.Lab96
.Lab97:
.LN132:
	.stabn  68,0,161,.LN132-TextIO_GetCard		# line 161, column 9
	pushl	8(%ebp)
	call	TextIO_UndoGetChar
	addl	$4, %esp
.LN133:
	.stabn  68,0,162,.LN133-TextIO_GetCard		# line 162, column 22
	movb	$1,BasicIO_s 
.LN134:
	.stabn  68,0,163,.LN134-TextIO_GetCard		# line 163, column 9
	leave
	ret
.Lab96:
	jmp	.Lab88
.Lab89:
.LN135:
	.stabn  68,0,164,.LN135-TextIO_GetCard		# line 164, column 0
.LBE14:
	leave
	ret
	.Lab82 = 12
	.stabs "y:4",128,0,4,-12
	.stabs "c:2",128,0,1,-5
	.stabs "x:v4",160,0,4,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB14-TextIO_GetCard
	.stabn 224,0,0,.LBE14-TextIO_GetCard
	.stabs "TextIO_EOF:F1",36,0,0,TextIO_EOF
	.align 4
TextIO_EOF:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab99, %esp
.LN136:
	.stabn  68,0,127,.LN136-TextIO_EOF		# line 127, column 1
.LBB15:
.LN137:
	.stabn  68,0,128,.LN137-TextIO_EOF		# line 128, column 3
	pushl	8(%ebp)
	call	ByteIO_EOF
	addl	$4, %esp
	leave
	ret
.LN138:
	.stabn  68,0,129,.LN138-TextIO_EOF		# line 129, column 0
	call	ReturnErr_
.LBE15:
	leave
	ret
	.Lab99 = 4
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB15-TextIO_EOF
	.stabn 224,0,0,.LBE15-TextIO_EOF
	.stabs "TextIO_PutBf:F16",36,0,0,TextIO_PutBf
	.align 4
TextIO_PutBf:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab100, %esp
.LN139:
	.stabn  68,0,122,.LN139-TextIO_PutBf		# line 122, column 1
.LBB16:
.LN140:
	.stabn  68,0,123,.LN140-TextIO_PutBf		# line 123, column 3
	pushl	8(%ebp)
	call	ByteIO_PutBf
	addl	$4, %esp
.LN141:
	.stabn  68,0,124,.LN141-TextIO_PutBf		# line 124, column 0
.LBE16:
	leave
	ret
	.Lab100 = 4
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB16-TextIO_PutBf
	.stabn 224,0,0,.LBE16-TextIO_PutBf
	.stabs "TextIO_PutLn:F16",36,0,0,TextIO_PutLn
	.align 4
TextIO_PutLn:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab101, %esp
.LN142:
	.stabn  68,0,117,.LN142-TextIO_PutLn		# line 117, column 1
.LBB17:
.LN143:
	.stabn  68,0,118,.LN143-TextIO_PutLn		# line 118, column 3
	pushl	$10
	pushl	8(%ebp)
	call	ByteIO_PutByte
	addl	$8, %esp
.LN144:
	.stabn  68,0,119,.LN144-TextIO_PutLn		# line 119, column 0
.LBE17:
	leave
	ret
	.Lab101 = 4
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB17-TextIO_PutLn
	.stabn 224,0,0,.LBE17-TextIO_PutLn
	.stabs "TextIO_PutString:F16",36,0,0,TextIO_PutString
	.align 4
TextIO_PutString:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab102, %esp
.LN145:
	.stabn  68,0,106,.LN145-TextIO_PutString		# line 106, column 1
.LBB18:
.LN146:
	.stabn  68,0,107,.LN146-TextIO_PutString		# line 107, column 7
	movl	$0,-8(%ebp) 
.Lab103:
.LN147:
	.stabn  68,0,109,.LN147-TextIO_PutString		# line 109, column 7
	movl	-8(%ebp),%eax
 	addl	12(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab105
.Lab106:
.LN148:
	.stabn  68,0,109,.LN148-TextIO_PutString		# line 109, column 31
	movl	-8(%ebp),%eax
	movl	%eax,-12(%ebp) 
.LN149:
	.stabn  68,0,109,.LN149-TextIO_PutString		# line 109, column 37
	jmp	.Lab104
.Lab105:
.LN150:
	.stabn  68,0,110,.LN150-TextIO_PutString		# line 110, column 7
	movl	-8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jne	.Lab107
.Lab108:
.LN151:
	.stabn  68,0,110,.LN151-TextIO_PutString		# line 110, column 29
	movl	$1,%eax
 	addl	-8(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.LN152:
	.stabn  68,0,110,.LN152-TextIO_PutString		# line 110, column 37
	jmp	.Lab104
.Lab107:
.LN153:
	.stabn  68,0,111,.LN153-TextIO_PutString		# line 111, column 7
	incl	-8(%ebp) 
	jmp	.Lab103
.Lab104:
.LN154:
	.stabn  68,0,113,.LN154-TextIO_PutString		# line 113, column 5
	pushl	-12(%ebp)
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	ByteIO_PutBytes
	addl	$16, %esp
.LN155:
	.stabn  68,0,114,.LN155-TextIO_PutString		# line 114, column 0
.LBE18:
	leave
	ret
	.Lab102 = 12
	.stabs "n:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "x:p25=s8start:*2,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB18-TextIO_PutString
	.stabn 224,0,0,.LBE18-TextIO_PutString
	.stabs "TextIO_PutChar:F16",36,0,0,TextIO_PutChar
	.align 4
TextIO_PutChar:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab109, %esp
.LN156:
	.stabn  68,0,99,.LN156-TextIO_PutChar		# line 99, column 1
.LBB19:
.LN157:
	.stabn  68,0,100,.LN157-TextIO_PutChar		# line 100, column 3
	movzbl	12(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	ByteIO_PutByte
	addl	$8, %esp
.LN158:
	.stabn  68,0,101,.LN158-TextIO_PutChar		# line 101, column 0
.LBE19:
	leave
	ret
	.Lab109 = 4
	.stabs "x:p2",160,0,1,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB19-TextIO_PutChar
	.stabn 224,0,0,.LBE19-TextIO_PutChar
	.stabs "TextIO_UndoGetChar:F16",36,0,0,TextIO_UndoGetChar
	.align 4
TextIO_UndoGetChar:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab110, %esp
.LN159:
	.stabn  68,0,94,.LN159-TextIO_UndoGetChar		# line 94, column 1
.LBB20:
.LN160:
	.stabn  68,0,95,.LN160-TextIO_UndoGetChar		# line 95, column 3
	pushl	8(%ebp)
	call	ByteIO_UndoGetByte
	addl	$4, %esp
.LN161:
	.stabn  68,0,96,.LN161-TextIO_UndoGetChar		# line 96, column 0
.LBE20:
	leave
	ret
	.Lab110 = 4
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB20-TextIO_UndoGetChar
	.stabn 224,0,0,.LBE20-TextIO_UndoGetChar
	.stabs "TextIO_GetString:F16",36,0,0,TextIO_GetString
	.align 4
TextIO_GetString:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab111, %esp
.LN162:
	.stabn  68,0,70,.LN162-TextIO_GetString		# line 70, column 3
.LBB21:
.LN163:
	.stabn  68,0,71,.LN163-TextIO_GetString		# line 71, column 5
	pushl	8(%ebp)
	call	TextIO_SkipBlanks
	addl	$4, %esp
.LN164:
	.stabn  68,0,71,.LN164-TextIO_GetString		# line 71, column 24
	cmpb	$1,BasicIO_s
	je	.Lab112
.Lab113:
.LN165:
	.stabn  68,0,71,.LN165-TextIO_GetString		# line 71, column 49
	leave
	ret
.Lab112:
.LN166:
	.stabn  68,0,72,.LN166-TextIO_GetString		# line 72, column 7
	movl	$0,-8(%ebp) 
.Lab114:
.LN167:
	.stabn  68,0,74,.LN167-TextIO_GetString		# line 74, column 7
	movl	-8(%ebp),%eax
 	addl	12(%ebp),%eax 
 	addl	$0,%eax 
	pushl	%eax
	pushl	8(%ebp)
	call	ByteIO_GetByte
	addl	$8, %esp
.LN168:
	.stabn  68,0,75,.LN168-TextIO_GetString		# line 75, column 7
	cmpb	$1,BasicIO_s
	je	.Lab116
.Lab117:
.LN169:
	.stabn  68,0,76,.LN169-TextIO_GetString		# line 76, column 16
	movl	-8(%ebp),%eax
 	addl	12(%ebp),%eax 
	movb	$0,(%eax) 
.LN170:
	.stabn  68,0,77,.LN170-TextIO_GetString		# line 77, column 23
	pushl	8(%ebp)
	call	ByteIO_EOF
	addl	$4, %esp
	movb	%al,BasicIO_s 
.LN171:
	.stabn  68,0,78,.LN171-TextIO_GetString		# line 78, column 10
	leave
	ret
.Lab116:
.LN172:
	.stabn  68,0,80,.LN172-TextIO_GetString		# line 80, column 7
	movl	-8(%ebp),%eax
 	addl	12(%ebp),%eax 
	cmpb	$32,(%eax)
	ja	.Lab118
.Lab119:
.LN173:
	.stabn  68,0,81,.LN173-TextIO_GetString		# line 81, column 16
	movl	-8(%ebp),%eax
 	addl	12(%ebp),%eax 
	movb	$0,(%eax) 
.LN174:
	.stabn  68,0,82,.LN174-TextIO_GetString		# line 82, column 23
	movb	$1,BasicIO_s 
.LN175:
	.stabn  68,0,83,.LN175-TextIO_GetString		# line 83, column 10
	leave
	ret
.Lab118:
.LN176:
	.stabn  68,0,85,.LN176-TextIO_GetString		# line 85, column 7
	movl	-8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jne	.Lab120
.Lab121:
.LN177:
	.stabn  68,0,86,.LN177-TextIO_GetString		# line 86, column 23
	movb	$1,BasicIO_s 
.LN178:
	.stabn  68,0,87,.LN178-TextIO_GetString		# line 87, column 10
	leave
	ret
.Lab120:
.LN179:
	.stabn  68,0,89,.LN179-TextIO_GetString		# line 89, column 7
	incl	-8(%ebp) 
	jmp	.Lab114
.Lab115:
.LN180:
	.stabn  68,0,90,.LN180-TextIO_GetString		# line 90, column 0
.LBE21:
	leave
	ret
	.Lab111 = 12
	.stabs "c:2",128,0,1,-9
	.stabs "i:4",128,0,4,-8
	.stabs "x:p26=s8start:*2,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB21-TextIO_GetString
	.stabn 224,0,0,.LBE21-TextIO_GetString
	.stabs "TextIO_SkipBlanks:F16",36,0,0,TextIO_SkipBlanks
	.align 4
TextIO_SkipBlanks:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab122, %esp
.LN181:
	.stabn  68,0,57,.LN181-TextIO_SkipBlanks		# line 57, column 3
.LBB22:
.LN182:
	.stabn  68,0,58,.LN182-TextIO_SkipBlanks		# line 58, column 5
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	ByteIO_GetByte
	addl	$8, %esp
	jmp	.Lab123
.Lab124:
.LN183:
	.stabn  68,0,59,.LN183-TextIO_SkipBlanks		# line 59, column 42
	leal	-5(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	ByteIO_GetByte
	addl	$8, %esp
.Lab123:
.LN184:
	.stabn  68,0,59,.LN184-TextIO_SkipBlanks		# line 59, column 24
	cmpb	$0,BasicIO_s
	je	.Lab125
.Lab126:
	cmpb	$32,-5(%ebp)
	jbe	.Lab124
.Lab125:
.LN185:
	.stabn  68,0,60,.LN185-TextIO_SkipBlanks		# line 60, column 5
	cmpb	$0,BasicIO_s
	je	.Lab127
.Lab128:
.LN186:
	.stabn  68,0,61,.LN186-TextIO_SkipBlanks		# line 61, column 10
	pushl	8(%ebp)
	call	ByteIO_UndoGetByte
	addl	$4, %esp
.Lab127:
.LN187:
	.stabn  68,0,62,.LN187-TextIO_SkipBlanks		# line 62, column 0
.LBE22:
	leave
	ret
	.Lab122 = 8
	.stabs "c:2",128,0,1,-5
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB22-TextIO_SkipBlanks
	.stabn 224,0,0,.LBE22-TextIO_SkipBlanks
	.stabs "TextIO_GetChar:F16",36,0,0,TextIO_GetChar
	.align 4
TextIO_GetChar:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab129, %esp
.LN188:
	.stabn  68,0,50,.LN188-TextIO_GetChar		# line 50, column 3
.LBB23:
.LN189:
	.stabn  68,0,51,.LN189-TextIO_GetChar		# line 51, column 6
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	ByteIO_GetByte
	addl	$8, %esp
.LN190:
	.stabn  68,0,52,.LN190-TextIO_GetChar		# line 52, column 0
.LBE23:
	leave
	ret
	.Lab129 = 4
	.stabs "x:v2",160,0,1,12
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB23-TextIO_GetChar
	.stabn 224,0,0,.LBE23-TextIO_GetChar
	.stabs "TextIO_Close:F16",36,0,0,TextIO_Close
	.align 4
TextIO_Close:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab130, %esp
.LN191:
	.stabn  68,0,45,.LN191-TextIO_Close		# line 45, column 3
.LBB24:
.LN192:
	.stabn  68,0,46,.LN192-TextIO_Close		# line 46, column 6
	pushl	8(%ebp)
	call	ByteIO_Close
	addl	$4, %esp
.LN193:
	.stabn  68,0,47,.LN193-TextIO_Close		# line 47, column 0
.LBE24:
	leave
	ret
	.Lab130 = 4
	.stabs "file:p7",160,0,4,8
	.stabn 192,0,0,.LBB24-TextIO_Close
	.stabn 224,0,0,.LBE24-TextIO_Close
	.stabs "TextIO_OpenOutput:F16",36,0,0,TextIO_OpenOutput
	.align 4
TextIO_OpenOutput:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab131, %esp
.LN194:
	.stabn  68,0,40,.LN194-TextIO_OpenOutput		# line 40, column 3
.LBB25:
.LN195:
	.stabn  68,0,41,.LN195-TextIO_OpenOutput		# line 41, column 6
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	ByteIO_OpenOutput
	addl	$12, %esp
.LN196:
	.stabn  68,0,42,.LN196-TextIO_OpenOutput		# line 42, column 0
.LBE25:
	leave
	ret
	.Lab131 = 4
	.stabs "name:p27=s8start:*2,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:v7",160,0,4,8
	.stabn 192,0,0,.LBB25-TextIO_OpenOutput
	.stabn 224,0,0,.LBE25-TextIO_OpenOutput
	.stabs "TextIO_OpenInput:F16",36,0,0,TextIO_OpenInput
	.align 4
TextIO_OpenInput:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab132, %esp
.LN197:
	.stabn  68,0,35,.LN197-TextIO_OpenInput		# line 35, column 3
.LBB26:
.LN198:
	.stabn  68,0,36,.LN198-TextIO_OpenInput		# line 36, column 6
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	ByteIO_OpenInput
	addl	$12, %esp
.LN199:
	.stabn  68,0,37,.LN199-TextIO_OpenInput		# line 37, column 0
.LBE26:
	leave
	ret
	.Lab132 = 4
	.stabs "name:p28=s8start:*2,0,32;high:5,32,32;;",160,0,8,12
	.stabs "file:v7",160,0,4,8
	.stabn 192,0,0,.LBB26-TextIO_OpenInput
	.stabn 224,0,0,.LBE26-TextIO_OpenInput
	.stabs "TextIO:F16",36,0,0,TextIO
	.align 4
TextIO:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab133, %esp
.LN200:
	.stabn  68,0,364,.LN200-TextIO		# line 364, column 1
.LBB27:
.LN201:
	.stabn  68,0,365,.LN201-TextIO		# line 365, column 11
	movl	$-536870912,TextIO_s
	movl	$-940572673,TextIO_s + 4	
.LN202:
	.stabn  68,0,366,.LN202-TextIO		# line 366, column 11
	movl	$-536870912,TextIO_s + 8
	movl	$1206910975,TextIO_s + 12	
.LN203:
	.stabn  68,0,367,.LN203-TextIO		# line 367, column 0
.LBE27:
	leave
	ret
	.Lab133 = 4
	.stabs "BUFFSIZE:c=i1024",128,0,0,0
	.stabs "MAXFILE:c=i50",128,0,0,0
	.stabn 192,0,0,.LBB27-TextIO
	.stabn 224,0,0,.LBE27-TextIO
	.stabs "TextIO_s:Gs16MaxReal:10,64,64;MinReal:10,0,64;;",32,0,0,0

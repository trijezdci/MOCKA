	.comm NumConv_s, 16
	.text
	.stabs "/mnt/mocka32/ver2610/lib/",100,0,0,.LBB0
	.stabs "NumConv.mod",100,0,0,.LBB0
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
	.globl	Strings1_CAPS
	.globl	Strings1_compare
	.globl	Strings1_Concat
	.globl	Strings1_Copy
	.globl	Strings1_pos
	.globl	Strings1_Delete
	.globl	Strings1_Insert
	.globl	Strings1_Length
	.globl	Strings1_StrEq
	.globl	Strings1_Append
	.globl	Strings1_Assign
	.globl	Strings1_EmptyString
	.globl	NumConv
	.globl	NumConv_AdjustWidth
	.globl	NumConv_Num2Str
	.globl	NumConv_Str2Num
	.stabs "NumConv_AdjustWidth:F16",36,0,0,NumConv_AdjustWidth
	.align 4
NumConv_AdjustWidth:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,95,.LN1-NumConv_AdjustWidth		# line 95, column 3
.LBB1:
.LN2:
	.stabn  68,0,96,.LN2-NumConv_AdjustWidth		# line 96, column 19
	cmpl	$0,16(%ebp)
	setl	%al
	movb	%al,-5(%ebp) 
.LN3:
	.stabn  68,0,97,.LN3-NumConv_AdjustWidth		# line 97, column 9
	movl	16(%ebp),%eax
	cmpl	$0,%eax
	jg	.Lab2
	negl	%eax
.Lab2:
	movl	%eax,-24(%ebp) 
.LN4:
	.stabn  68,0,98,.LN4-NumConv_AdjustWidth		# line 98, column 9
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	Strings1_Length
	addl	$8, %esp
	movl	%eax,-20(%ebp) 
.LN5:
	.stabn  68,0,99,.LN5-NumConv_AdjustWidth		# line 99, column 5
	movl	-20(%ebp),%eax
	cmpl	-24(%ebp),%eax
	ja	.Lab4
.Lab5:
	movl	-24(%ebp),%eax
	cmpl	12(%ebp),%eax
	jbe	.Lab3
.Lab4:
.LN6:
	.stabn  68,0,99,.LN6-NumConv_AdjustWidth		# line 99, column 55
	leave
	ret
.Lab3:
.LN7:
	.stabn  68,0,101,.LN7-NumConv_AdjustWidth		# line 101, column 5
	cmpb	$0,-5(%ebp)
	je	.Lab8
.Lab7:
.LN8:
	.stabn  68,0,102,.LN8-NumConv_AdjustWidth		# line 102, column 7
	movl	-20(%ebp),%eax
	movl	%eax,-28(%ebp) 
	movl	-24(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-32(%ebp) 
	movl	-28(%ebp),%eax
	cmpl	-32(%ebp),%eax
	jg	.Lab9
	movl	-28(%ebp),%eax
	movl	%eax,-12(%ebp) 
	movl	-32(%ebp),%eax
	movl	%eax,-36(%ebp) 
.Lab10:
.LN9:
	.stabn  68,0,103,.LN9-NumConv_AdjustWidth		# line 103, column 16
	movl	-12(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movb	20(%ebp),%al
	movb	%al,(%ebx) 
.LN10:
	.stabn  68,0,102,.LN10-NumConv_AdjustWidth		# line 102, column 7
	movl	-12(%ebp),%eax
	cmpl	-36(%ebp),%eax
	jge	.Lab9
	incl	-12(%ebp) 
	jmp	.Lab10
.Lab9:
	jmp	.Lab6
.Lab8:
.LN11:
	.stabn  68,0,106,.LN11-NumConv_AdjustWidth		# line 106, column 13
	movl	-24(%ebp),%eax
 	subl	-20(%ebp),%eax 
	movl	%eax,-16(%ebp) 
.LN12:
	.stabn  68,0,107,.LN12-NumConv_AdjustWidth		# line 107, column 7
	movl	-20(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-40(%ebp) 
	cmpl	$0,-40(%ebp)
	jl	.Lab11
	movl	-40(%ebp),%eax
	movl	%eax,-12(%ebp) 
.Lab12:
.LN13:
	.stabn  68,0,108,.LN13-NumConv_AdjustWidth		# line 108, column 22
	movl	-16(%ebp),%ebx
 	addl	-12(%ebp),%ebx 
 	addl	8(%ebp),%ebx 
	movl	-12(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN14:
	.stabn  68,0,107,.LN14-NumConv_AdjustWidth		# line 107, column 7
	cmpl	$0,-12(%ebp)
	jle	.Lab11
	decl	-12(%ebp) 
	jmp	.Lab12
.Lab11:
.LN15:
	.stabn  68,0,110,.LN15-NumConv_AdjustWidth		# line 110, column 7
	movl	-16(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-44(%ebp) 
	cmpl	$0,-44(%ebp)
	jl	.Lab13
	movl	-44(%ebp),%eax
	movl	%eax,-12(%ebp) 
.Lab14:
.LN16:
	.stabn  68,0,111,.LN16-NumConv_AdjustWidth		# line 111, column 16
	movl	-12(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movb	20(%ebp),%al
	movb	%al,(%ebx) 
.LN17:
	.stabn  68,0,110,.LN17-NumConv_AdjustWidth		# line 110, column 7
	cmpl	$0,-12(%ebp)
	jle	.Lab13
	decl	-12(%ebp) 
	jmp	.Lab14
.Lab13:
.Lab6:
.LN18:
	.stabn  68,0,115,.LN18-NumConv_AdjustWidth		# line 115, column 5
	movl	-24(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab15
.Lab16:
.LN19:
	.stabn  68,0,116,.LN19-NumConv_AdjustWidth		# line 116, column 16
	movl	-24(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	$0,(%eax) 
.Lab15:
.LN20:
	.stabn  68,0,117,.LN20-NumConv_AdjustWidth		# line 117, column 0
.LBE1:
	leave
	ret
	.Lab1 = 44
	.stabs "wid:4",128,0,4,-24
	.stabs "len:4",128,0,4,-20
	.stabs "delta:7",128,0,4,-16
	.stabs "i:7",128,0,4,-12
	.stabs "LeftJustified:1",128,0,1,-5
	.stabs "filler:p2",160,0,1,20
	.stabs "width:p7",160,0,4,16
	.stabs "str:p19=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB1-NumConv_AdjustWidth
	.stabn 224,0,0,.LBE1-NumConv_AdjustWidth
	.stabs "NumConv_Num2Str:F16",36,0,0,NumConv_Num2Str
	.align 4
NumConv_Num2Str:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab17, %esp
.LN21:
	.stabn  68,0,60,.LN21-NumConv_Num2Str		# line 60, column 3
.LBB2:
.LN22:
	.stabn  68,0,61,.LN22-NumConv_Num2Str		# line 61, column 10
	movl	24(%ebp),%eax
	movb	$1,(%eax) 
.LN23:
	.stabn  68,0,62,.LN23-NumConv_Num2Str		# line 62, column 7
	movl	$1,%eax
 	addl	20(%ebp),%eax 
	movl	%eax,-8(%ebp) 
.Lab18:
.LN24:
	.stabn  68,0,64,.LN24-NumConv_Num2Str		# line 64, column 7
	cmpl	$0,-8(%ebp)
	ja	.Lab20
.Lab21:
.LN25:
	.stabn  68,0,65,.LN25-NumConv_Num2Str		# line 65, column 14
	movl	24(%ebp),%eax
	movb	$0,(%eax) 
.LN26:
	.stabn  68,0,66,.LN26-NumConv_Num2Str		# line 66, column 9
	leave
	ret
.Lab20:
.LN27:
	.stabn  68,0,68,.LN27-NumConv_Num2Str		# line 68, column 7
	decl	-8(%ebp) 
.LN28:
	.stabn  68,0,69,.LN28-NumConv_Num2Str		# line 69, column 14
	movl	-8(%ebp),%ecx
 	addl	16(%ebp),%ecx 
	movl	8(%ebp),%eax
	movl	12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movb	NumConv_s(%edx),%al
	movb	%al,(%ecx) 
.LN29:
	.stabn  68,0,70,.LN29-NumConv_Num2Str		# line 70, column 11
	movl	8(%ebp),%eax
	movl	12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,8(%ebp) 
.LN30:
	.stabn  68,0,71,.LN30-NumConv_Num2Str		# line 71, column 15
	cmpl	$0,8(%ebp)
	jne	.Lab18
.Lab19:
.LN31:
	.stabn  68,0,74,.LN31-NumConv_Num2Str		# line 74, column 7
	movl	$0,-12(%ebp) 
	jmp	.Lab22
.Lab23:
.LN32:
	.stabn  68,0,76,.LN32-NumConv_Num2Str		# line 76, column 14
	movl	-12(%ebp),%ebx
 	addl	16(%ebp),%ebx 
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN33:
	.stabn  68,0,77,.LN33-NumConv_Num2Str		# line 77, column 7
	incl	-8(%ebp) 
.LN34:
	.stabn  68,0,78,.LN34-NumConv_Num2Str		# line 78, column 7
	incl	-12(%ebp) 
.Lab22:
.LN35:
	.stabn  68,0,75,.LN35-NumConv_Num2Str		# line 75, column 13
	movl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	jbe	.Lab23
.Lab24:
.LN36:
	.stabn  68,0,80,.LN36-NumConv_Num2Str		# line 80, column 5
	movl	-12(%ebp),%eax
	cmpl	20(%ebp),%eax
	ja	.Lab25
.Lab26:
.LN37:
	.stabn  68,0,81,.LN37-NumConv_Num2Str		# line 81, column 14
	movl	-12(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	$0,(%eax) 
.Lab25:
.LN38:
	.stabn  68,0,82,.LN38-NumConv_Num2Str		# line 82, column 0
.LBE2:
	leave
	ret
	.Lab17 = 12
	.stabs "j:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "done:v1",160,0,1,24
	.stabs "str:p20=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "tBase:t21=4",128,0,0,0
	.stabs "base:p21",160,0,4,12
	.stabs "num:p4",160,0,4,8
	.stabn 192,0,0,.LBB2-NumConv_Num2Str
	.stabn 224,0,0,.LBE2-NumConv_Num2Str
	.stabs "NumConv_Str2Num:F16",36,0,0,NumConv_Str2Num
	.align 4
NumConv_Str2Num:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab27, %esp
	movl	20(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	16(%ebp),%esi
	movl	%edi,16(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
.LN39:
	.stabn  68,0,27,.LN39-NumConv_Str2Num		# line 27, column 3
.LBB3:
.LN40:
	.stabn  68,0,28,.LN40-NumConv_Str2Num		# line 28, column 9
	movl	$0,-8(%ebp) 
.LN41:
	.stabn  68,0,29,.LN41-NumConv_Str2Num		# line 29, column 9
	movl	8(%ebp),%eax
	movl	$0,(%eax) 
.Lab28:
.LN42:
	.stabn  68,0,31,.LN42-NumConv_Str2Num		# line 31, column 7
	movl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	ja	.Lab32
.Lab31:
.LN43:
	.stabn  68,0,31,.LN43-NumConv_Str2Num		# line 31, column 33
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%al
	cmpb	$97,%al
	jl	.Lab33
	cmpb	$122,%al
	jg	.Lab33
	subb	$32,%al
.Lab33:
	movb	%al,-13(%ebp) 
	jmp	.Lab30
.Lab32:
.LN44:
	.stabn  68,0,32,.LN44-NumConv_Str2Num		# line 32, column 33
	movb	$0,-13(%ebp) 
.Lab30:
.LN45:
	.stabn  68,0,34,.LN45-NumConv_Str2Num		# line 34, column 7
	cmpb	$48,-13(%ebp)
	jb	.Lab36
.Lab37:
	cmpb	$57,-13(%ebp)
	ja	.Lab36
.Lab35:
.LN46:
	.stabn  68,0,35,.LN46-NumConv_Str2Num		# line 35, column 15
	movzbl	-13(%ebp),%eax
 	subl	$48,%eax 
	movl	%eax,-12(%ebp) 
	jmp	.Lab34
.Lab36:
.LN47:
	.stabn  68,0,36,.LN47-NumConv_Str2Num		# line 36, column 7
	cmpb	$65,-13(%ebp)
	jb	.Lab40
.Lab41:
	cmpb	$70,-13(%ebp)
	ja	.Lab40
.Lab39:
.LN48:
	.stabn  68,0,37,.LN48-NumConv_Str2Num		# line 37, column 15
	movzbl	-13(%ebp),%eax
	leal	-55(%eax),%eax
	movl	%eax,-12(%ebp) 
	jmp	.Lab38
.Lab40:
.LN49:
	.stabn  68,0,39,.LN49-NumConv_Str2Num		# line 39, column 9
	jmp	.Lab29
.Lab38:
.Lab34:
.LN50:
	.stabn  68,0,41,.LN50-NumConv_Str2Num		# line 41, column 7
	incl	-8(%ebp) 
.LN51:
	.stabn  68,0,43,.LN51-NumConv_Str2Num		# line 43, column 7
	movl	-12(%ebp),%eax
	cmpl	12(%ebp),%eax
	jae	.Lab44
.Lab45:
	movl	8(%ebp),%ecx
	movl	$-1,%eax
 	subl	-12(%ebp),%eax 
	movl	12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	cmpl	%eax,(%ecx)
	ja	.Lab44
.Lab43:
.LN52:
	.stabn  68,0,44,.LN52-NumConv_Str2Num		# line 44, column 13
	movl	8(%ebp),%ecx
	movl	8(%ebp),%ebx
	movl	12(%ebp),%eax
	imull	(%ebx),%eax 
 	addl	-12(%ebp),%eax 
	movl	%eax,(%ecx) 
	jmp	.Lab42
.Lab44:
.LN53:
	.stabn  68,0,47,.LN53-NumConv_Str2Num		# line 47, column 9
	jmp	.Lab29
.Lab42:
	jmp	.Lab28
.Lab29:
.LN54:
	.stabn  68,0,51,.LN54-NumConv_Str2Num		# line 51, column 10
	movl	24(%ebp),%ebx
	cmpb	$0,-13(%ebp)
	sete	%al
	movb	%al,(%ebx) 
.LN55:
	.stabn  68,0,52,.LN55-NumConv_Str2Num		# line 52, column 0
.LBE3:
	leave
	ret
	.Lab27 = 16
	.stabs "ch:2",128,0,1,-13
	.stabs "digit:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "done:v1",160,0,1,24
	.stabs "str:p22=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "base:p21",160,0,4,12
	.stabs "num:v4",160,0,4,8
	.stabn 192,0,0,.LBB3-NumConv_Str2Num
	.stabn 224,0,0,.LBE3-NumConv_Str2Num
	.stabs "NumConv:F16",36,0,0,NumConv
	.align 4
NumConv:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab46, %esp
.LN56:
	.stabn  68,0,121,.LN56-NumConv		# line 121, column 1
.LBB4:
.LN57:
	.stabn  68,0,122,.LN57-NumConv		# line 122, column 13
	.data
.Lab47:
 	.ascii	"0123456789ABCDEF\000"
	.text
	leal	.Lab47,%esi
	leal	NumConv_s,%edi
	movl	$4,%ecx
	cld
	repz
	movsl
.LN58:
	.stabn  68,0,123,.LN58-NumConv		# line 123, column 0
.LBE4:
	leave
	ret
	.Lab46 = 4
	.stabs "MaxBase:c=i16",128,0,0,0
	.stabn 192,0,0,.LBB4-NumConv
	.stabn 224,0,0,.LBE4-NumConv
	.stabs "NumConv_s:Gs16DigitChar:23=ar4;0;15;2,0,128;;",32,0,0,0

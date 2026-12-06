	.text
	.stabs "/mnt/mocka32/ver2610/lib/",100,0,0,.LBB0
	.stabs "RealConv.mod",100,0,0,.LBB0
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
	.globl	ATOF
	.globl	LFLOAT
	.globl	LTRUNC
	.globl	RealConv
	.globl	RealConv_LongReal2Str
	.globl	RealConv_Real2Str
	.globl	RealConv_Str2LongReal_old
	.globl	RealConv_Str2LongReal
	.globl	RealConv_Str2Real_old
	.globl	RealConv_Str2Real
	.globl	RealConv_LPow10
	.globl	RealConv_Pow10
	.globl	RealConv_IsRealInfinity
	.globl	RealConv_IsLongRealInfinity
	.globl	RealConv_IsRealInfinityOrNaN
	.globl	RealConv_IsLongRealInfinityOrNaN
	.stabs "RealConv_LongReal2Str:F16",36,0,0,RealConv_LongReal2Str
	.align 4
RealConv_LongReal2Str:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,369,.LN1-RealConv_LongReal2Str		# line 369, column 3
.LBB1:
.LN2:
	.stabn  68,0,370,.LN2-RealConv_LongReal2Str		# line 370, column 9
	movl	32(%ebp),%eax
	movb	$0,(%eax) 
.LN3:
	.stabn  68,0,370,.LN3-RealConv_LongReal2Str		# line 370, column 22
	movl	24(%ebp),%eax
	movb	$0,(%eax) 
.LN4:
	.stabn  68,0,371,.LN4-RealConv_LongReal2Str		# line 371, column 5
	movl	$1,%eax
 	addl	28(%ebp),%eax 
	cmpl	16(%ebp),%eax
	jae	.Lab2
.Lab3:
.LN5:
	.stabn  68,0,371,.LN5-RealConv_LongReal2Str		# line 371, column 25
	leave
	ret
.Lab2:
.LN6:
	.stabn  68,0,374,.LN6-RealConv_LongReal2Str		# line 374, column 5
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	RealConv_IsLongRealInfinityOrNaN
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab4
.Lab5:
.LN7:
	.stabn  68,0,376,.LN7-RealConv_LongReal2Str		# line 376, column 9
	cmpl	$8,28(%ebp)
	jb	.Lab8
.Lab7:
.LN8:
	.stabn  68,0,378,.LN8-RealConv_LongReal2Str		# line 378, column 13
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	RealConv_IsLongRealInfinity
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab11
.Lab10:
.LN9:
	.stabn  68,0,380,.LN9-RealConv_LongReal2Str		# line 380, column 17
	cmpl	$9,16(%ebp)
	jbe	.Lab14
.Lab13:
.LN10:
	.stabn  68,0,380,.LN10-RealConv_LongReal2Str		# line 380, column 33
	movl	16(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-36(%ebp) 
	jmp	.Lab12
.Lab14:
.LN11:
	.stabn  68,0,380,.LN11-RealConv_LongReal2Str		# line 380, column 47
	movl	$8,-36(%ebp) 
.Lab12:
.LN12:
	.stabn  68,0,381,.LN12-RealConv_LongReal2Str		# line 381, column 17
	movl	-36(%ebp),%eax
 	subl	$9,%eax 
	movl	%eax,-68(%ebp) 
	cmpl	$0,-68(%ebp)
	jl	.Lab15
	movl	$0,-32(%ebp) 
	movl	-68(%ebp),%eax
	movl	%eax,-72(%ebp) 
.Lab16:
.LN13:
	.stabn  68,0,381,.LN13-RealConv_LongReal2Str		# line 381, column 43
	movl	-32(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$32,(%eax) 
.LN14:
	.stabn  68,0,381,.LN14-RealConv_LongReal2Str		# line 381, column 17
	movl	-32(%ebp),%eax
	cmpl	-72(%ebp),%eax
	jge	.Lab15
	incl	-32(%ebp) 
	jmp	.Lab16
.Lab15:
.LN15:
	.stabn  68,0,382,.LN15-RealConv_LongReal2Str		# line 382, column 17
	fldl	8(%ebp)
	.data
	.align 4
.Lab20:
	.long	0,0		# +0.0E0
	.text
	fcompl	.Lab20
	fstsw	%ax
	sahf
	jbe	.Lab19
.Lab18:
.LN16:
	.stabn  68,0,382,.LN16-RealConv_LongReal2Str		# line 382, column 40
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$32,-8(%ebx,%eax,1) 
	jmp	.Lab17
.Lab19:
.LN17:
	.stabn  68,0,382,.LN17-RealConv_LongReal2Str		# line 382, column 59
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$45,-8(%ebx,%eax,1) 
.Lab17:
.LN18:
	.stabn  68,0,383,.LN18-RealConv_LongReal2Str		# line 383, column 24
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$73,-7(%ebx,%eax,1) 
.LN19:
	.stabn  68,0,384,.LN19-RealConv_LongReal2Str		# line 384, column 24
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$110,-6(%ebx,%eax,1) 
.LN20:
	.stabn  68,0,385,.LN20-RealConv_LongReal2Str		# line 385, column 24
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$102,-5(%ebx,%eax,1) 
.LN21:
	.stabn  68,0,386,.LN21-RealConv_LongReal2Str		# line 386, column 24
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$105,-4(%ebx,%eax,1) 
.LN22:
	.stabn  68,0,387,.LN22-RealConv_LongReal2Str		# line 387, column 24
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$110,-3(%ebx,%eax,1) 
.LN23:
	.stabn  68,0,388,.LN23-RealConv_LongReal2Str		# line 388, column 24
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$105,-2(%ebx,%eax,1) 
.LN24:
	.stabn  68,0,389,.LN24-RealConv_LongReal2Str		# line 389, column 24
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$116,-1(%ebx,%eax,1) 
.LN25:
	.stabn  68,0,390,.LN25-RealConv_LongReal2Str		# line 390, column 24
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$121,(%eax) 
	jmp	.Lab9
.Lab11:
.LN26:
	.stabn  68,0,392,.LN26-RealConv_LongReal2Str		# line 392, column 17
	cmpl	$3,16(%ebp)
	jbe	.Lab23
.Lab22:
.LN27:
	.stabn  68,0,392,.LN27-RealConv_LongReal2Str		# line 392, column 33
	movl	16(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-36(%ebp) 
	jmp	.Lab21
.Lab23:
.LN28:
	.stabn  68,0,392,.LN28-RealConv_LongReal2Str		# line 392, column 47
	movl	$3,-36(%ebp) 
.Lab21:
.LN29:
	.stabn  68,0,393,.LN29-RealConv_LongReal2Str		# line 393, column 17
	movl	-36(%ebp),%eax
 	subl	$3,%eax 
	movl	%eax,-76(%ebp) 
	cmpl	$0,-76(%ebp)
	jl	.Lab24
	movl	$0,-32(%ebp) 
	movl	-76(%ebp),%eax
	movl	%eax,-80(%ebp) 
.Lab25:
.LN30:
	.stabn  68,0,393,.LN30-RealConv_LongReal2Str		# line 393, column 43
	movl	-32(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$32,(%eax) 
.LN31:
	.stabn  68,0,393,.LN31-RealConv_LongReal2Str		# line 393, column 17
	movl	-32(%ebp),%eax
	cmpl	-80(%ebp),%eax
	jge	.Lab24
	incl	-32(%ebp) 
	jmp	.Lab25
.Lab24:
.LN32:
	.stabn  68,0,394,.LN32-RealConv_LongReal2Str		# line 394, column 24
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$78,-2(%ebx,%eax,1) 
.LN33:
	.stabn  68,0,395,.LN33-RealConv_LongReal2Str		# line 395, column 24
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$97,-1(%ebx,%eax,1) 
.LN34:
	.stabn  68,0,396,.LN34-RealConv_LongReal2Str		# line 396, column 24
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$78,(%eax) 
.Lab9:
.LN35:
	.stabn  68,0,398,.LN35-RealConv_LongReal2Str		# line 398, column 13
	movl	$1,%eax
 	addl	-36(%ebp),%eax 
	cmpl	28(%ebp),%eax
	jg	.Lab26
.Lab27:
.LN36:
	.stabn  68,0,398,.LN36-RealConv_LongReal2Str		# line 398, column 57
	movl	24(%ebp),%ebx
	movl	-36(%ebp),%eax
	movb	$0,1(%ebx,%eax,1) 
.Lab26:
.LN37:
	.stabn  68,0,399,.LN37-RealConv_LongReal2Str		# line 399, column 18
	movl	32(%ebp),%eax
	movb	$1,(%eax) 
	jmp	.Lab6
.Lab8:
.LN38:
	.stabn  68,0,401,.LN38-RealConv_LongReal2Str		# line 401, column 18
	movl	24(%ebp),%eax
	movb	$0,(%eax) 
.LN39:
	.stabn  68,0,402,.LN39-RealConv_LongReal2Str		# line 402, column 18
	movl	32(%ebp),%eax
	movb	$0,(%eax) 
.Lab6:
.LN40:
	.stabn  68,0,404,.LN40-RealConv_LongReal2Str		# line 404, column 9
	leave
	ret
.Lab4:
.LN41:
	.stabn  68,0,408,.LN41-RealConv_LongReal2Str		# line 408, column 6
	movl	$0,-36(%ebp) 
.LN42:
	.stabn  68,0,410,.LN42-RealConv_LongReal2Str		# line 410, column 9
	movl	16(%ebp),%eax
	movl	%eax,-52(%ebp) 
.LN43:
	.stabn  68,0,411,.LN43-RealConv_LongReal2Str		# line 411, column 9
	movl	20(%ebp),%eax
	movl	%eax,-60(%ebp) 
.LN44:
	.stabn  68,0,412,.LN44-RealConv_LongReal2Str		# line 412, column 9
	fldl	8(%ebp)
	.data
	.align 4
.Lab28:
	.long	0,0		# +0.0E0
	.text
	fcompl	.Lab28
	fstsw	%ax
	sahf
	setb	%bl
	movb	%bl,-21(%ebp) 
.LN45:
	.stabn  68,0,413,.LN45-RealConv_LongReal2Str		# line 413, column 5
	cmpb	$0,-21(%ebp)
	je	.Lab29
.Lab30:
.LN46:
	.stabn  68,0,413,.LN46-RealConv_LongReal2Str		# line 413, column 19
	fldl	8(%ebp)
	fchs 
	fstpl	8(%ebp)
.Lab29:
.LN47:
	.stabn  68,0,415,.LN47-RealConv_LongReal2Str		# line 415, column 5
	cmpl	$0,20(%ebp)
	jl	.Lab31
.Lab32:
.LN48:
	.stabn  68,0,416,.LN48-RealConv_LongReal2Str		# line 416, column 8
	.data
	.align 4
.Lab33:
	.long	-1,1071644671		# +0.49999999999999991E0
	.text
	movl	20(%ebp),%eax
	negl	%eax
	pushl	%eax
	call	RealConv_LPow10
	addl	$4, %esp
	fmull	.Lab33 
	faddl	8(%ebp) 
	fstpl	8(%ebp)
.Lab31:
.LN49:
	.stabn  68,0,420,.LN49-RealConv_LongReal2Str		# line 420, column 9
	movl	$0,-28(%ebp) 
.LN50:
	.stabn  68,0,421,.LN50-RealConv_LongReal2Str		# line 421, column 5
	fldl	8(%ebp)
	.data
	.align 4
.Lab37:
	.long	0,1076101120		# +0.09999999999999998E2
	.text
	fcompl	.Lab37
	fstsw	%ax
	sahf
	jb	.Lab36
.Lab35:
.Lab38:
.LN51:
	.stabn  68,0,423,.LN51-RealConv_LongReal2Str		# line 423, column 9
	incl	-28(%ebp) 
.LN52:
	.stabn  68,0,423,.LN52-RealConv_LongReal2Str		# line 423, column 22
	fldl	8(%ebp)
	.data
	.align 4
.Lab40:
	.long	0,1076101120		# +0.09999999999999998E2
	.text
	fdivl	.Lab40 
	fstpl	8(%ebp)
.LN53:
	.stabn  68,0,424,.LN53-RealConv_LongReal2Str		# line 424, column 15
	fldl	8(%ebp)
	.data
	.align 4
.Lab41:
	.long	0,1076101120		# +0.09999999999999998E2
	.text
	fcompl	.Lab41
	fstsw	%ax
	sahf
	jae	.Lab38
.Lab39:
	jmp	.Lab34
.Lab36:
.LN54:
	.stabn  68,0,425,.LN54-RealConv_LongReal2Str		# line 425, column 5
	fldl	8(%ebp)
	.data
	.align 4
.Lab45:
	.long	0,1072693248		# +0.09999999999999998E1
	.text
	fcompl	.Lab45
	fstsw	%ax
	sahf
	jae	.Lab42
.Lab44:
	fldl	8(%ebp)
	.data
	.align 4
.Lab46:
	.long	0,0		# +0.0E0
	.text
	fcompl	.Lab46
	fstsw	%ax
	sahf
	je	.Lab42
.Lab43:
.Lab47:
.LN55:
	.stabn  68,0,427,.LN55-RealConv_LongReal2Str		# line 427, column 9
	decl	-28(%ebp) 
.LN56:
	.stabn  68,0,427,.LN56-RealConv_LongReal2Str		# line 427, column 22
	.data
	.align 4
.Lab49:
	.long	0,1076101120		# +0.09999999999999998E2
	.text
	fldl	.Lab49
	fmull	8(%ebp) 
	fstpl	8(%ebp)
.LN57:
	.stabn  68,0,428,.LN57-RealConv_LongReal2Str		# line 428, column 15
	fldl	8(%ebp)
	.data
	.align 4
.Lab50:
	.long	0,1072693248		# +0.09999999999999998E1
	.text
	fcompl	.Lab50
	fstsw	%ax
	sahf
	jb	.Lab47
.Lab48:
.Lab42:
.Lab34:
.LN58:
	.stabn  68,0,431,.LN58-RealConv_LongReal2Str		# line 431, column 5
	cmpl	$0,20(%ebp)
	jge	.Lab51
.Lab52:
.LN59:
	.stabn  68,0,432,.LN59-RealConv_LongReal2Str		# line 432, column 8
	.data
	.align 4
.Lab53:
	.long	-1,1071644671		# +0.49999999999999991E0
	.text
	pushl	20(%ebp)
	call	RealConv_LPow10
	addl	$4, %esp
	fmull	.Lab53 
	faddl	8(%ebp) 
	fstpl	8(%ebp)
.Lab51:
.LN60:
	.stabn  68,0,435,.LN60-RealConv_LongReal2Str		# line 435, column 5
	fldl	8(%ebp)
	.data
	.align 4
.Lab56:
	.long	0,1076101120		# +0.09999999999999998E2
	.text
	fcompl	.Lab56
	fstsw	%ax
	sahf
	jb	.Lab54
.Lab55:
.LN61:
	.stabn  68,0,436,.LN61-RealConv_LongReal2Str		# line 436, column 7
	incl	-28(%ebp) 
.LN62:
	.stabn  68,0,436,.LN62-RealConv_LongReal2Str		# line 436, column 18
	fldl	8(%ebp)
	.data
	.align 4
.Lab57:
	.long	0,1076101120		# +0.09999999999999998E2
	.text
	fdivl	.Lab57 
	fstpl	8(%ebp)
.Lab54:
.LN63:
	.stabn  68,0,440,.LN63-RealConv_LongReal2Str		# line 440, column 10
	movl	-28(%ebp),%eax
	movl	%eax,-64(%ebp) 
.LN64:
	.stabn  68,0,441,.LN64-RealConv_LongReal2Str		# line 441, column 15
	movl	$0,-48(%ebp) 
.Lab58:
.LN65:
	.stabn  68,0,443,.LN65-RealConv_LongReal2Str		# line 443, column 7
	incl	-48(%ebp) 
.LN66:
	.stabn  68,0,443,.LN66-RealConv_LongReal2Str		# line 443, column 29
	movl	-64(%ebp),%eax
	movl	$10,%ebx
	cdq
	idivl	%ebx
	movl	%eax,-64(%ebp) 
.LN67:
	.stabn  68,0,444,.LN67-RealConv_LongReal2Str		# line 444, column 16
	cmpl	$0,-64(%ebp)
	jne	.Lab58
.Lab59:
.LN68:
	.stabn  68,0,445,.LN68-RealConv_LongReal2Str		# line 445, column 5
	cmpl	$0,20(%ebp)
	jge	.Lab62
.Lab61:
.LN69:
	.stabn  68,0,446,.LN69-RealConv_LongReal2Str		# line 446, column 14
	movl	-52(%ebp),%ebx
	movl	-60(%ebp),%eax
	negl	%eax
 	addl	$3,%eax 
 	addl	-48(%ebp),%eax 
 	subl	%eax,%ebx 
	movl	%ebx,-44(%ebp) 
.LN70:
	.stabn  68,0,447,.LN70-RealConv_LongReal2Str		# line 447, column 7
	cmpl	$0,-28(%ebp)
	jge	.Lab63
.Lab64:
.LN71:
	.stabn  68,0,447,.LN71-RealConv_LongReal2Str		# line 447, column 23
	decl	-44(%ebp) 
.Lab63:
	jmp	.Lab60
.Lab62:
.LN72:
	.stabn  68,0,449,.LN72-RealConv_LongReal2Str		# line 449, column 7
	cmpl	$0,20(%ebp)
	jle	.Lab67
.Lab66:
.LN73:
	.stabn  68,0,450,.LN73-RealConv_LongReal2Str		# line 450, column 9
	cmpl	$0,-28(%ebp)
	jge	.Lab70
.Lab69:
.LN74:
	.stabn  68,0,451,.LN74-RealConv_LongReal2Str		# line 451, column 18
	movl	-52(%ebp),%ebx
	movl	$2,%eax
 	addl	-60(%ebp),%eax 
 	subl	%eax,%ebx 
	movl	%ebx,-44(%ebp) 
	jmp	.Lab68
.Lab70:
.LN75:
	.stabn  68,0,453,.LN75-RealConv_LongReal2Str		# line 453, column 18
	movl	-52(%ebp),%ebx
	movl	$2,%eax
 	addl	-28(%ebp),%eax 
 	addl	-60(%ebp),%eax 
 	subl	%eax,%ebx 
	movl	%ebx,-44(%ebp) 
.Lab68:
	jmp	.Lab65
.Lab67:
.LN76:
	.stabn  68,0,456,.LN76-RealConv_LongReal2Str		# line 456, column 9
	cmpl	$0,-28(%ebp)
	jge	.Lab73
.Lab72:
.LN77:
	.stabn  68,0,458,.LN77-RealConv_LongReal2Str		# line 458, column 18
	movb	$0,-21(%ebp) 
.LN78:
	.stabn  68,0,459,.LN78-RealConv_LongReal2Str		# line 459, column 18
	movl	-52(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-44(%ebp) 
	jmp	.Lab71
.Lab73:
.LN79:
	.stabn  68,0,461,.LN79-RealConv_LongReal2Str		# line 461, column 18
	movl	-52(%ebp),%ebx
	movl	$1,%eax
 	addl	-28(%ebp),%eax 
 	subl	%eax,%ebx 
	movl	%ebx,-44(%ebp) 
.Lab71:
.Lab65:
.Lab60:
.LN80:
	.stabn  68,0,465,.LN80-RealConv_LongReal2Str		# line 465, column 5
	cmpb	$0,-21(%ebp)
	je	.Lab74
.Lab75:
.LN81:
	.stabn  68,0,465,.LN81-RealConv_LongReal2Str		# line 465, column 17
	decl	-44(%ebp) 
.Lab74:
.LN82:
	.stabn  68,0,467,.LN82-RealConv_LongReal2Str		# line 467, column 5
	cmpl	$0,-44(%ebp)
	jge	.Lab76
.Lab78:
	movl	16(%ebp),%eax
 	subl	28(%ebp),%eax 
	cmpl	-44(%ebp),%eax
	jle	.Lab76
.Lab77:
.LN83:
	.stabn  68,0,468,.LN83-RealConv_LongReal2Str		# line 468, column 7
	leave
	ret
.Lab76:
.LN84:
	.stabn  68,0,470,.LN84-RealConv_LongReal2Str		# line 470, column 9
	movl	32(%ebp),%eax
	movb	$1,(%eax) 
	jmp	.Lab79
.Lab80:
.LN85:
	.stabn  68,0,474,.LN85-RealConv_LongReal2Str		# line 474, column 11
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$32,(%eax) 
.LN86:
	.stabn  68,0,474,.LN86-RealConv_LongReal2Str		# line 474, column 18
	incl	-36(%ebp) 
.LN87:
	.stabn  68,0,475,.LN87-RealConv_LongReal2Str		# line 475, column 7
	decl	-44(%ebp) 
.Lab79:
.LN88:
	.stabn  68,0,473,.LN88-RealConv_LongReal2Str		# line 473, column 18
	cmpl	$0,-44(%ebp)
	jg	.Lab80
.Lab81:
.LN89:
	.stabn  68,0,479,.LN89-RealConv_LongReal2Str		# line 479, column 5
	cmpb	$0,-21(%ebp)
	je	.Lab82
.Lab83:
.LN90:
	.stabn  68,0,480,.LN90-RealConv_LongReal2Str		# line 480, column 11
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$45,(%eax) 
.LN91:
	.stabn  68,0,480,.LN91-RealConv_LongReal2Str		# line 480, column 18
	incl	-36(%ebp) 
.Lab82:
.LN92:
	.stabn  68,0,484,.LN92-RealConv_LongReal2Str		# line 484, column 5
	cmpl	$0,20(%ebp)
	jl	.Lab86
.Lab85:
.LN93:
	.stabn  68,0,485,.LN93-RealConv_LongReal2Str		# line 485, column 7
	cmpl	$0,-28(%ebp)
	jge	.Lab89
.Lab88:
.LN94:
	.stabn  68,0,486,.LN94-RealConv_LongReal2Str		# line 486, column 13
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$48,(%eax) 
.LN95:
	.stabn  68,0,486,.LN95-RealConv_LongReal2Str		# line 486, column 20
	incl	-36(%ebp) 
	jmp	.Lab87
.Lab89:
.LN96:
	.stabn  68,0,488,.LN96-RealConv_LongReal2Str		# line 488, column 9
	movl	-28(%ebp),%eax
	movl	%eax,-84(%ebp) 
	cmpl	$0,-84(%ebp)
	jl	.Lab90
	movl	$0,-32(%ebp) 
	movl	-84(%ebp),%eax
	movl	%eax,-88(%ebp) 
.Lab91:
.LN97:
	.stabn  68,0,489,.LN97-RealConv_LongReal2Str		# line 489, column 13
	fldl	8(%ebp)
	subl	$4,%esp
	fldcw	fpucw_round_to_zero
	fistpl	(%esp)
	popl	%eax
	movl	%eax,-20(%ebp) 
.LN98:
	.stabn  68,0,490,.LN98-RealConv_LongReal2Str		# line 490, column 15
	movl	-36(%ebp),%ebx
 	addl	24(%ebp),%ebx 
	movl	-20(%ebp),%eax
 	addl	$48,%eax 
	movb	%al,(%ebx) 
.LN99:
	.stabn  68,0,490,.LN99-RealConv_LongReal2Str		# line 490, column 44
	incl	-36(%ebp) 
.LN100:
	.stabn  68,0,491,.LN100-RealConv_LongReal2Str		# line 491, column 14
	fildl	-20(%ebp)
	fstpl	-16(%ebp)
.LN101:
	.stabn  68,0,492,.LN101-RealConv_LongReal2Str		# line 492, column 13
	fldl	8(%ebp)
	fsubl	-16(%ebp) 
	.data
	.align 4
.Lab92:
	.long	0,1076101120		# +0.09999999999999998E2
	.text
	fmull	.Lab92 
	fstpl	8(%ebp)
.LN102:
	.stabn  68,0,488,.LN102-RealConv_LongReal2Str		# line 488, column 9
	movl	-32(%ebp),%eax
	cmpl	-88(%ebp),%eax
	jge	.Lab90
	incl	-32(%ebp) 
	jmp	.Lab91
.Lab90:
.Lab87:
	jmp	.Lab84
.Lab86:
.LN103:
	.stabn  68,0,496,.LN103-RealConv_LongReal2Str		# line 496, column 9
	fldl	8(%ebp)
	subl	$4,%esp
	fldcw	fpucw_round_to_zero
	fistpl	(%esp)
	popl	%eax
	movl	%eax,-20(%ebp) 
.LN104:
	.stabn  68,0,497,.LN104-RealConv_LongReal2Str		# line 497, column 11
	movl	-36(%ebp),%ebx
 	addl	24(%ebp),%ebx 
	movl	-20(%ebp),%eax
 	addl	$48,%eax 
	movb	%al,(%ebx) 
.LN105:
	.stabn  68,0,497,.LN105-RealConv_LongReal2Str		# line 497, column 40
	incl	-36(%ebp) 
.LN106:
	.stabn  68,0,498,.LN106-RealConv_LongReal2Str		# line 498, column 10
	fildl	-20(%ebp)
	fstpl	-16(%ebp)
.LN107:
	.stabn  68,0,499,.LN107-RealConv_LongReal2Str		# line 499, column 9
	fldl	8(%ebp)
	fsubl	-16(%ebp) 
	.data
	.align 4
.Lab93:
	.long	0,1076101120		# +0.09999999999999998E2
	.text
	fmull	.Lab93 
	fstpl	8(%ebp)
.Lab84:
.LN108:
	.stabn  68,0,501,.LN108-RealConv_LongReal2Str		# line 501, column 5
	cmpl	$0,20(%ebp)
	je	.Lab94
.Lab95:
.LN109:
	.stabn  68,0,502,.LN109-RealConv_LongReal2Str		# line 502, column 11
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$46,(%eax) 
.LN110:
	.stabn  68,0,502,.LN110-RealConv_LongReal2Str		# line 502, column 18
	incl	-36(%ebp) 
.LN111:
	.stabn  68,0,503,.LN111-RealConv_LongReal2Str		# line 503, column 7
	cmpl	$0,20(%ebp)
	jle	.Lab96
.Lab98:
	cmpl	$0,-28(%ebp)
	jge	.Lab96
.Lab97:
.LN112:
	.stabn  68,0,504,.LN112-RealConv_LongReal2Str		# line 504, column 9
	movl	-28(%ebp),%eax
	cmpl	$0,%eax
	jg	.Lab102
	negl	%eax
.Lab102:
	cmpl	%eax,20(%ebp)
	jge	.Lab101
.Lab100:
.LN113:
	.stabn  68,0,505,.LN113-RealConv_LongReal2Str		# line 505, column 11
	movl	20(%ebp),%eax
	movl	%eax,-92(%ebp) 
	cmpl	$1,-92(%ebp)
	jl	.Lab103
	movl	$1,-32(%ebp) 
	movl	-92(%ebp),%eax
	movl	%eax,-96(%ebp) 
.Lab104:
.LN114:
	.stabn  68,0,506,.LN114-RealConv_LongReal2Str		# line 506, column 17
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$48,(%eax) 
.LN115:
	.stabn  68,0,506,.LN115-RealConv_LongReal2Str		# line 506, column 24
	incl	-36(%ebp) 
.LN116:
	.stabn  68,0,505,.LN116-RealConv_LongReal2Str		# line 505, column 11
	movl	-32(%ebp),%eax
	cmpl	-96(%ebp),%eax
	jge	.Lab103
	incl	-32(%ebp) 
	jmp	.Lab104
.Lab103:
.LN117:
	.stabn  68,0,508,.LN117-RealConv_LongReal2Str		# line 508, column 11
	movl	-36(%ebp),%eax
	cmpl	28(%ebp),%eax
	jg	.Lab105
.Lab106:
.LN118:
	.stabn  68,0,508,.LN118-RealConv_LongReal2Str		# line 508, column 47
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$0,(%eax) 
.Lab105:
.LN119:
	.stabn  68,0,509,.LN119-RealConv_LongReal2Str		# line 509, column 11
	leave
	ret
	jmp	.Lab99
.Lab101:
.LN120:
	.stabn  68,0,511,.LN120-RealConv_LongReal2Str		# line 511, column 11
	movl	-28(%ebp),%eax
	cmpl	$0,%eax
	jg	.Lab107
	negl	%eax
.Lab107:
 	subl	$1,%eax 
	movl	%eax,-100(%ebp) 
	cmpl	$1,-100(%ebp)
	jl	.Lab108
	movl	$1,-32(%ebp) 
	movl	-100(%ebp),%eax
	movl	%eax,-104(%ebp) 
.Lab109:
.LN121:
	.stabn  68,0,512,.LN121-RealConv_LongReal2Str		# line 512, column 17
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$48,(%eax) 
.LN122:
	.stabn  68,0,512,.LN122-RealConv_LongReal2Str		# line 512, column 24
	incl	-36(%ebp) 
.LN123:
	.stabn  68,0,511,.LN123-RealConv_LongReal2Str		# line 511, column 11
	movl	-32(%ebp),%eax
	cmpl	-104(%ebp),%eax
	jge	.Lab108
	incl	-32(%ebp) 
	jmp	.Lab109
.Lab108:
.LN124:
	.stabn  68,0,514,.LN124-RealConv_LongReal2Str		# line 514, column 13
	movl	-28(%ebp),%eax
 	addl	20(%ebp),%eax 
 	addl	$1,%eax 
	movl	%eax,20(%ebp) 
.Lab99:
.Lab96:
.LN125:
	.stabn  68,0,517,.LN125-RealConv_LongReal2Str		# line 517, column 7
	movl	20(%ebp),%eax
	cmpl	$0,%eax
	jg	.Lab110
	negl	%eax
.Lab110:
	movl	%eax,-108(%ebp) 
	cmpl	$1,-108(%ebp)
	jl	.Lab111
	movl	$1,-32(%ebp) 
	movl	-108(%ebp),%eax
	movl	%eax,-112(%ebp) 
.Lab112:
.LN126:
	.stabn  68,0,518,.LN126-RealConv_LongReal2Str		# line 518, column 11
	fldl	8(%ebp)
	subl	$4,%esp
	fldcw	fpucw_round_to_zero
	fistpl	(%esp)
	popl	%eax
	movl	%eax,-20(%ebp) 
.LN127:
	.stabn  68,0,519,.LN127-RealConv_LongReal2Str		# line 519, column 13
	movl	-36(%ebp),%ebx
 	addl	24(%ebp),%ebx 
	movl	-20(%ebp),%eax
 	addl	$48,%eax 
	movb	%al,(%ebx) 
.LN128:
	.stabn  68,0,519,.LN128-RealConv_LongReal2Str		# line 519, column 42
	incl	-36(%ebp) 
.LN129:
	.stabn  68,0,520,.LN129-RealConv_LongReal2Str		# line 520, column 12
	fildl	-20(%ebp)
	fstpl	-16(%ebp)
.LN130:
	.stabn  68,0,521,.LN130-RealConv_LongReal2Str		# line 521, column 11
	fldl	8(%ebp)
	fsubl	-16(%ebp) 
	.data
	.align 4
.Lab113:
	.long	0,1076101120		# +0.09999999999999998E2
	.text
	fmull	.Lab113 
	fstpl	8(%ebp)
.LN131:
	.stabn  68,0,517,.LN131-RealConv_LongReal2Str		# line 517, column 7
	movl	-32(%ebp),%eax
	cmpl	-112(%ebp),%eax
	jge	.Lab111
	incl	-32(%ebp) 
	jmp	.Lab112
.Lab111:
.LN132:
	.stabn  68,0,523,.LN132-RealConv_LongReal2Str		# line 523, column 7
	cmpl	$0,20(%ebp)
	jge	.Lab114
.Lab115:
.LN133:
	.stabn  68,0,524,.LN133-RealConv_LongReal2Str		# line 524, column 13
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$69,(%eax) 
.LN134:
	.stabn  68,0,524,.LN134-RealConv_LongReal2Str		# line 524, column 20
	incl	-36(%ebp) 
.LN135:
	.stabn  68,0,525,.LN135-RealConv_LongReal2Str		# line 525, column 9
	cmpl	$0,-28(%ebp)
	jge	.Lab116
.Lab117:
.LN136:
	.stabn  68,0,525,.LN136-RealConv_LongReal2Str		# line 525, column 26
	movl	-28(%ebp),%eax
	negl	%eax
	movl	%eax,-28(%ebp) 
.LN137:
	.stabn  68,0,526,.LN137-RealConv_LongReal2Str		# line 526, column 15
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$45,(%eax) 
.LN138:
	.stabn  68,0,526,.LN138-RealConv_LongReal2Str		# line 526, column 22
	incl	-36(%ebp) 
.Lab116:
.LN139:
	.stabn  68,0,528,.LN139-RealConv_LongReal2Str		# line 528, column 10
	movl	-48(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-32(%ebp) 
	jmp	.Lab118
.Lab119:
.LN140:
	.stabn  68,0,530,.LN140-RealConv_LongReal2Str		# line 530, column 17
	movl	-32(%ebp),%ecx
 	addl	-36(%ebp),%ecx 
 	addl	24(%ebp),%ecx 
	movl	-28(%ebp),%eax
	movl	$10,%ebx
	cdq
	idivl	%ebx
 	addl	$48,%edx 
	movb	%dl,(%ecx) 
.LN141:
	.stabn  68,0,530,.LN141-RealConv_LongReal2Str		# line 530, column 54
	movl	-28(%ebp),%eax
	movl	$10,%ebx
	cdq
	idivl	%ebx
	movl	%eax,-28(%ebp) 
.LN142:
	.stabn  68,0,531,.LN142-RealConv_LongReal2Str		# line 531, column 11
	decl	-32(%ebp) 
.Lab118:
.LN143:
	.stabn  68,0,529,.LN143-RealConv_LongReal2Str		# line 529, column 16
	cmpl	$0,-32(%ebp)
	jge	.Lab119
.Lab120:
.LN144:
	.stabn  68,0,533,.LN144-RealConv_LongReal2Str		# line 533, column 9
	movl	-48(%ebp),%eax
	addl	%eax,-36(%ebp) 
.Lab114:
.Lab94:
.LN145:
	.stabn  68,0,536,.LN145-RealConv_LongReal2Str		# line 536, column 5
	movl	-36(%ebp),%eax
	cmpl	28(%ebp),%eax
	jg	.Lab121
.Lab122:
.LN146:
	.stabn  68,0,536,.LN146-RealConv_LongReal2Str		# line 536, column 41
	movl	-36(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$0,(%eax) 
.Lab121:
.LN147:
	.stabn  68,0,537,.LN147-RealConv_LongReal2Str		# line 537, column 0
.LBE1:
	leave
	ret
	.Lab1 = 112
	.stabs "exp0:7",128,0,4,-64
	.stabs "k0:7",128,0,4,-60
	.stabs "i0:7",128,0,4,-56
	.stabs "n0:7",128,0,4,-52
	.stabs "ExpLength:7",128,0,4,-48
	.stabs "blanks:7",128,0,4,-44
	.stabs "rexp:7",128,0,4,-40
	.stabs "p:7",128,0,4,-36
	.stabs "i:7",128,0,4,-32
	.stabs "exp:7",128,0,4,-28
	.stabs "neg:1",128,0,1,-21
	.stabs "c:4",128,0,4,-20
	.stabs "xl:10",128,0,8,-16
	.stabs "done:v1",160,0,1,32
	.stabs "S:p19=s8start:*2,0,32;high:5,32,32;;",160,0,8,24
	.stabs "k:p7",160,0,4,20
	.stabs "n:p4",160,0,4,16
	.stabs "x:p10",160,0,8,8
	.stabn 192,0,0,.LBB1-RealConv_LongReal2Str
	.stabn 224,0,0,.LBE1-RealConv_LongReal2Str
	.stabs "RealConv_Real2Str:F16",36,0,0,RealConv_Real2Str
	.align 4
RealConv_Real2Str:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab123, %esp
.LN148:
	.stabn  68,0,350,.LN148-RealConv_Real2Str		# line 350, column 3
.LBB2:
.LN149:
	.stabn  68,0,351,.LN149-RealConv_Real2Str		# line 351, column 5
	pushl	28(%ebp)
	pushl	24(%ebp)
	pushl	20(%ebp)
	pushl	16(%ebp)
	pushl	12(%ebp)
	flds	8(%ebp)
	subl	$8,%esp
	fstpl	(%esp)
	call	RealConv_LongReal2Str
	addl	$28, %esp
.LN150:
	.stabn  68,0,352,.LN150-RealConv_Real2Str		# line 352, column 0
.LBE2:
	leave
	ret
	.Lab123 = 4
	.stabs "done:v1",160,0,1,28
	.stabs "S:p20=s8start:*2,0,32;high:5,32,32;;",160,0,8,20
	.stabs "k:p7",160,0,4,16
	.stabs "n:p4",160,0,4,12
	.stabs "x:p9",160,0,4,8
	.stabn 192,0,0,.LBB2-RealConv_Real2Str
	.stabn 224,0,0,.LBE2-RealConv_Real2Str
	.stabs "RealConv_Str2LongReal_old:F10",36,0,0,RealConv_Str2LongReal_old
	.align 4
RealConv_Str2LongReal_old:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab124, %esp
	movl	12(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	8(%ebp),%esi
	movl	%edi,8(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
.LN151:
	.stabn  68,0,264,.LN151-RealConv_Str2LongReal_old		# line 264, column 3
.LBB3:
.LN152:
	.stabn  68,0,265,.LN152-RealConv_Str2LongReal_old		# line 265, column 9
	movl	16(%ebp),%eax
	movb	$0,(%eax) 
.LN153:
	.stabn  68,0,265,.LN153-RealConv_Str2LongReal_old		# line 265, column 25
	movb	$0,-57(%ebp) 
.LN154:
	.stabn  68,0,266,.LN154-RealConv_Str2LongReal_old		# line 266, column 6
	movl	$0,-8(%ebp) 
.LN155:
	.stabn  68,0,267,.LN155-RealConv_Str2LongReal_old		# line 267, column 19
	movl	$0,-16(%ebp) 
.LN156:
	.stabn  68,0,267,.LN156-RealConv_Str2LongReal_old		# line 267, column 39
	movl	$0,-20(%ebp) 
.LN157:
	.stabn  68,0,268,.LN157-RealConv_Str2LongReal_old		# line 268, column 5
	movl	$0,-44(%ebp) 
.Lab125:
.LN158:
	.stabn  68,0,268,.LN158-RealConv_Str2LongReal_old		# line 268, column 30
	movl	-44(%ebp),%eax
	movl	$0,-32(%ebp,%eax,4) 
.LN159:
	.stabn  68,0,268,.LN159-RealConv_Str2LongReal_old		# line 268, column 39
	movl	-44(%ebp),%eax
	movl	$0,-40(%ebp,%eax,4) 
.LN160:
	.stabn  68,0,268,.LN160-RealConv_Str2LongReal_old		# line 268, column 5
	cmpl	$1,-44(%ebp)
	jae	.Lab126
	incl	-44(%ebp) 
	jmp	.Lab125
.Lab126:
.LN161:
	.stabn  68,0,269,.LN161-RealConv_Str2LongReal_old		# line 269, column 6
	movl	$0,-44(%ebp) 
.LN162:
	.stabn  68,0,271,.LN162-RealConv_Str2LongReal_old		# line 271, column 11
	movb	$0,-21(%ebp) 
.LN163:
	.stabn  68,0,273,.LN163-RealConv_Str2LongReal_old		# line 273, column 5
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$45,(%eax)
	jne	.Lab129
.Lab128:
.LN164:
	.stabn  68,0,274,.LN164-RealConv_Str2LongReal_old		# line 274, column 7
	incl	-8(%ebp) 
.LN165:
	.stabn  68,0,275,.LN165-RealConv_Str2LongReal_old		# line 275, column 15
	movb	$1,-57(%ebp) 
	jmp	.Lab127
.Lab129:
.LN166:
	.stabn  68,0,276,.LN166-RealConv_Str2LongReal_old		# line 276, column 5
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$43,(%eax)
	jne	.Lab130
.Lab131:
.LN167:
	.stabn  68,0,277,.LN167-RealConv_Str2LongReal_old		# line 277, column 7
	incl	-8(%ebp) 
.Lab130:
.Lab127:
.LN168:
	.stabn  68,0,280,.LN168-RealConv_Str2LongReal_old		# line 280, column 5
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab132
.Lab134:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	je	.Lab132
.Lab133:
.Lab135:
.LN169:
	.stabn  68,0,282,.LN169-RealConv_Str2LongReal_old		# line 282, column 9
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$48,(%eax)
	jb	.Lab139
.Lab140:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$57,(%eax)
	ja	.Lab139
.Lab138:
.LN170:
	.stabn  68,0,283,.LN170-RealConv_Str2LongReal_old		# line 283, column 11
	cmpb	$1,-21(%ebp)
	jne	.Lab141
.Lab142:
.LN171:
	.stabn  68,0,284,.LN171-RealConv_Str2LongReal_old		# line 284, column 13
	incl	-16(%ebp) 
.Lab141:
.LN172:
	.stabn  68,0,287,.LN172-RealConv_Str2LongReal_old		# line 287, column 11
	cmpl	$1,-44(%ebp)
	jae	.Lab143
.Lab145:
	movl	-44(%ebp),%eax
	cmpl	$214748364,-32(%ebp,%eax,4)
	jb	.Lab143
.Lab144:
.LN173:
	.stabn  68,0,288,.LN173-RealConv_Str2LongReal_old		# line 288, column 13
	incl	-44(%ebp) 
.Lab143:
.LN174:
	.stabn  68,0,291,.LN174-RealConv_Str2LongReal_old		# line 291, column 11
	movl	-44(%ebp),%eax
	cmpl	$214748364,-32(%ebp,%eax,4)
	jae	.Lab148
.Lab147:
.LN175:
	.stabn  68,0,292,.LN175-RealConv_Str2LongReal_old		# line 292, column 18
	movl	-44(%ebp),%ecx
	movl	-44(%ebp),%eax
	movl	-32(%ebp,%eax,4),%eax
	shll	$1, %eax
	leal	(%eax,%eax,4),%ebx
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movzbl	(%eax),%eax
	leal	-48(%ebx,%eax,1),%eax
	movl	%eax,-32(%ebp,%ecx,4) 
.LN176:
	.stabn  68,0,292,.LN176-RealConv_Str2LongReal_old		# line 292, column 55
	movl	-44(%ebp),%eax
	incl	-40(%ebp,%eax,4) 
	jmp	.Lab146
.Lab148:
.LN177:
	.stabn  68,0,294,.LN177-RealConv_Str2LongReal_old		# line 294, column 13
	incl	-20(%ebp) 
.Lab146:
	jmp	.Lab137
.Lab139:
.LN178:
	.stabn  68,0,296,.LN178-RealConv_Str2LongReal_old		# line 296, column 9
	cmpb	$0,-21(%ebp)
	jne	.Lab151
.Lab152:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$46,(%eax)
	jne	.Lab151
.Lab150:
.LN179:
	.stabn  68,0,297,.LN179-RealConv_Str2LongReal_old		# line 297, column 17
	movb	$1,-21(%ebp) 
	jmp	.Lab149
.Lab151:
.LN180:
	.stabn  68,0,299,.LN180-RealConv_Str2LongReal_old		# line 299, column 11
	.data
	.align 4
.Lab153:
	.long	0,0		# +0.0E0
	.text
	fldl	.Lab153
	leave
	ret
.Lab149:
.Lab137:
.LN181:
	.stabn  68,0,301,.LN181-RealConv_Str2LongReal_old		# line 301, column 9
	incl	-8(%ebp) 
.LN182:
	.stabn  68,0,302,.LN182-RealConv_Str2LongReal_old		# line 302, column 42
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab136
.Lab155:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	je	.Lab136
.Lab154:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$69,(%eax)
	jne	.Lab135
.Lab136:
.Lab132:
.LN183:
	.stabn  68,0,305,.LN183-RealConv_Str2LongReal_old		# line 305, column 6
	movl	$0,-12(%ebp) 
.LN184:
	.stabn  68,0,305,.LN184-RealConv_Str2LongReal_old		# line 305, column 17
	movb	$0,-58(%ebp) 
.LN185:
	.stabn  68,0,306,.LN185-RealConv_Str2LongReal_old		# line 306, column 5
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab156
.Lab158:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$69,(%eax)
	jne	.Lab156
.Lab157:
.LN186:
	.stabn  68,0,307,.LN186-RealConv_Str2LongReal_old		# line 307, column 7
	incl	-8(%ebp) 
.LN187:
	.stabn  68,0,308,.LN187-RealConv_Str2LongReal_old		# line 308, column 7
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab160
.Lab161:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab159
.Lab160:
.LN188:
	.stabn  68,0,308,.LN188-RealConv_Str2LongReal_old		# line 308, column 44
	.data
	.align 4
.Lab162:
	.long	0,0		# +0.0E0
	.text
	fldl	.Lab162
	leave
	ret
.Lab159:
.LN189:
	.stabn  68,0,309,.LN189-RealConv_Str2LongReal_old		# line 309, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$45,(%eax)
	jne	.Lab165
.Lab164:
.LN190:
	.stabn  68,0,310,.LN190-RealConv_Str2LongReal_old		# line 310, column 9
	incl	-8(%ebp) 
.LN191:
	.stabn  68,0,311,.LN191-RealConv_Str2LongReal_old		# line 311, column 16
	movb	$1,-58(%ebp) 
	jmp	.Lab163
.Lab165:
.LN192:
	.stabn  68,0,312,.LN192-RealConv_Str2LongReal_old		# line 312, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$43,(%eax)
	jne	.Lab166
.Lab167:
.LN193:
	.stabn  68,0,313,.LN193-RealConv_Str2LongReal_old		# line 313, column 9
	incl	-8(%ebp) 
.Lab166:
.Lab163:
.LN194:
	.stabn  68,0,315,.LN194-RealConv_Str2LongReal_old		# line 315, column 7
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab169
.Lab170:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab168
.Lab169:
.LN195:
	.stabn  68,0,315,.LN195-RealConv_Str2LongReal_old		# line 315, column 44
	.data
	.align 4
.Lab171:
	.long	0,0		# +0.0E0
	.text
	fldl	.Lab171
	leave
	ret
.Lab168:
.Lab172:
.LN196:
	.stabn  68,0,317,.LN196-RealConv_Str2LongReal_old		# line 317, column 9
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$48,(%eax)
	jb	.Lab176
.Lab177:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$57,(%eax)
	ja	.Lab176
.Lab175:
.LN197:
	.stabn  68,0,318,.LN197-RealConv_Str2LongReal_old		# line 318, column 12
	movl	-12(%ebp),%eax
	shll	$1, %eax
	leal	(%eax,%eax,4),%ebx
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movzbl	(%eax),%eax
	leal	-48(%ebx,%eax,1),%eax
	movl	%eax,-12(%ebp) 
	jmp	.Lab174
.Lab176:
.LN198:
	.stabn  68,0,321,.LN198-RealConv_Str2LongReal_old		# line 321, column 11
	.data
	.align 4
.Lab178:
	.long	0,0		# +0.0E0
	.text
	fldl	.Lab178
	leave
	ret
.Lab174:
.LN199:
	.stabn  68,0,323,.LN199-RealConv_Str2LongReal_old		# line 323, column 9
	incl	-8(%ebp) 
.LN200:
	.stabn  68,0,324,.LN200-RealConv_Str2LongReal_old		# line 324, column 25
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab173
.Lab179:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab172
.Lab173:
.LN201:
	.stabn  68,0,325,.LN201-RealConv_Str2LongReal_old		# line 325, column 7
	cmpb	$0,-58(%ebp)
	je	.Lab180
.Lab181:
.LN202:
	.stabn  68,0,325,.LN202-RealConv_Str2LongReal_old		# line 325, column 23
	movl	-12(%ebp),%eax
	negl	%eax
	movl	%eax,-12(%ebp) 
.Lab180:
.Lab156:
.LN203:
	.stabn  68,0,327,.LN203-RealConv_Str2LongReal_old		# line 327, column 6
	movl	-12(%ebp),%eax
 	subl	-16(%ebp),%eax 
 	addl	-20(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.LN204:
	.stabn  68,0,329,.LN204-RealConv_Str2LongReal_old		# line 329, column 6
	movl	$0,-56(%ebp)
	movl	$0,-52(%ebp)	
.Lab182:
.LN205:
	.stabn  68,0,331,.LN205-RealConv_Str2LongReal_old		# line 331, column 8
	movl	-44(%ebp),%eax
	fildl	-32(%ebp,%eax,4)
	pushl	-12(%ebp)
	fstpl	-68(%ebp)
	call	RealConv_LPow10
	addl	$4, %esp
	fmull	-68(%ebp)
	faddl	-56(%ebp) 
	fstpl	-56(%ebp)
.LN206:
	.stabn  68,0,332,.LN206-RealConv_Str2LongReal_old		# line 332, column 7
	cmpl	$0,-44(%ebp)
	jne	.Lab184
.Lab185:
.LN207:
	.stabn  68,0,332,.LN207-RealConv_Str2LongReal_old		# line 332, column 19
	jmp	.Lab183
.Lab184:
.LN208:
	.stabn  68,0,333,.LN208-RealConv_Str2LongReal_old		# line 333, column 8
	movl	-44(%ebp),%eax
	movl	-40(%ebp,%eax,4),%eax
 	addl	-12(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.LN209:
	.stabn  68,0,334,.LN209-RealConv_Str2LongReal_old		# line 334, column 7
	decl	-44(%ebp) 
	jmp	.Lab182
.Lab183:
.LN210:
	.stabn  68,0,336,.LN210-RealConv_Str2LongReal_old		# line 336, column 10
	movl	16(%ebp),%eax
	movb	$1,(%eax) 
.LN211:
	.stabn  68,0,337,.LN211-RealConv_Str2LongReal_old		# line 337, column 5
	cmpb	$0,-57(%ebp)
	je	.Lab188
.Lab187:
.LN212:
	.stabn  68,0,338,.LN212-RealConv_Str2LongReal_old		# line 338, column 7
	fldl	-56(%ebp)
	fchs 
	leave
	ret
	jmp	.Lab186
.Lab188:
.LN213:
	.stabn  68,0,340,.LN213-RealConv_Str2LongReal_old		# line 340, column 7
	fldl	-56(%ebp)
	leave
	ret
.Lab186:
.LN214:
	.stabn  68,0,341,.LN214-RealConv_Str2LongReal_old		# line 341, column 0
	call	ReturnErr_
.LBE3:
	leave
	ret
	.Lab124 = 68
	.stabs "expNeg:1",128,0,1,-58
	.stabs "mantNeg:1",128,0,1,-57
	.stabs "x:10",128,0,8,-56
	.stabs "m:4",128,0,4,-44
	.stabs "N:21=ar4;0;1;7",128,0,8,-40
	.stabs "M:22=ar4;0;1;4",128,0,8,-32
	.stabs "phase:23=eFractional:1,Integral:0,;",128,0,1,-21
	.stabs "Fractional:c=i1",128,0,0,0
	.stabs "Integral:c=i0",128,0,0,0
	.stabs "truncatedDigits:7",128,0,4,-20
	.stabs "fractionDigits:7",128,0,4,-16
	.stabs "e:7",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "HighM:c=i1",128,0,0,0
	.stabs "done:v1",160,0,1,16
	.stabs "s:p24=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB3-RealConv_Str2LongReal_old
	.stabn 224,0,0,.LBE3-RealConv_Str2LongReal_old
	.stabs "RealConv_Str2LongReal:F10",36,0,0,RealConv_Str2LongReal
	.align 4
RealConv_Str2LongReal:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab189, %esp
	movl	12(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	8(%ebp),%esi
	movl	%edi,8(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
.LN215:
	.stabn  68,0,228,.LN215-RealConv_Str2LongReal		# line 228, column 3
.LBB4:
.LN216:
	.stabn  68,0,229,.LN216-RealConv_Str2LongReal		# line 229, column 9
	pushl	16(%ebp)
	pushl	8(%ebp)
	call	ATOF
	addl	$8, %esp
	fstpl	-16(%ebp)
.LN217:
	.stabn  68,0,235,.LN217-RealConv_Str2LongReal		# line 235, column 5
	fldl	-16(%ebp)
	leave
	ret
.LN218:
	.stabn  68,0,236,.LN218-RealConv_Str2LongReal		# line 236, column 0
	call	ReturnErr_
.LBE4:
	leave
	ret
	.Lab189 = 16
	.stabs "res:10",128,0,8,-16
	.stabs "done:v1",160,0,1,16
	.stabs "s:p25=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB4-RealConv_Str2LongReal
	.stabn 224,0,0,.LBE4-RealConv_Str2LongReal
	.stabs "RealConv_Str2Real_old:F9",36,0,0,RealConv_Str2Real_old
	.align 4
RealConv_Str2Real_old:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab190, %esp
	movl	12(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	8(%ebp),%esi
	movl	%edi,8(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
.LN219:
	.stabn  68,0,142,.LN219-RealConv_Str2Real_old		# line 142, column 3
.LBB5:
.LN220:
	.stabn  68,0,143,.LN220-RealConv_Str2Real_old		# line 143, column 9
	movl	16(%ebp),%eax
	movb	$0,(%eax) 
.LN221:
	.stabn  68,0,143,.LN221-RealConv_Str2Real_old		# line 143, column 25
	movb	$0,-41(%ebp) 
.LN222:
	.stabn  68,0,144,.LN222-RealConv_Str2Real_old		# line 144, column 6
	movl	$0,-8(%ebp) 
.LN223:
	.stabn  68,0,145,.LN223-RealConv_Str2Real_old		# line 145, column 19
	movl	$0,-16(%ebp) 
.LN224:
	.stabn  68,0,145,.LN224-RealConv_Str2Real_old		# line 145, column 39
	movl	$0,-20(%ebp) 
.LN225:
	.stabn  68,0,146,.LN225-RealConv_Str2Real_old		# line 146, column 5
	movl	$0,-36(%ebp) 
.LN226:
	.stabn  68,0,146,.LN226-RealConv_Str2Real_old		# line 146, column 30
	movl	-36(%ebp),%eax
	movl	$0,-28(%ebp,%eax,4) 
.LN227:
	.stabn  68,0,146,.LN227-RealConv_Str2Real_old		# line 146, column 39
	movl	-36(%ebp),%eax
	movl	$0,-32(%ebp,%eax,4) 
.LN228:
	.stabn  68,0,147,.LN228-RealConv_Str2Real_old		# line 147, column 6
	movl	$0,-36(%ebp) 
.LN229:
	.stabn  68,0,149,.LN229-RealConv_Str2Real_old		# line 149, column 11
	movb	$0,-21(%ebp) 
.LN230:
	.stabn  68,0,151,.LN230-RealConv_Str2Real_old		# line 151, column 5
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$45,(%eax)
	jne	.Lab193
.Lab192:
.LN231:
	.stabn  68,0,152,.LN231-RealConv_Str2Real_old		# line 152, column 7
	incl	-8(%ebp) 
.LN232:
	.stabn  68,0,153,.LN232-RealConv_Str2Real_old		# line 153, column 15
	movb	$1,-41(%ebp) 
	jmp	.Lab191
.Lab193:
.LN233:
	.stabn  68,0,154,.LN233-RealConv_Str2Real_old		# line 154, column 5
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$43,(%eax)
	jne	.Lab194
.Lab195:
.LN234:
	.stabn  68,0,155,.LN234-RealConv_Str2Real_old		# line 155, column 7
	incl	-8(%ebp) 
.Lab194:
.Lab191:
.LN235:
	.stabn  68,0,158,.LN235-RealConv_Str2Real_old		# line 158, column 5
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab196
.Lab198:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	je	.Lab196
.Lab197:
.Lab199:
.LN236:
	.stabn  68,0,160,.LN236-RealConv_Str2Real_old		# line 160, column 9
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$48,(%eax)
	jb	.Lab203
.Lab204:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$57,(%eax)
	ja	.Lab203
.Lab202:
.LN237:
	.stabn  68,0,161,.LN237-RealConv_Str2Real_old		# line 161, column 11
	cmpb	$1,-21(%ebp)
	jne	.Lab205
.Lab206:
.LN238:
	.stabn  68,0,162,.LN238-RealConv_Str2Real_old		# line 162, column 13
	incl	-16(%ebp) 
.Lab205:
.LN239:
	.stabn  68,0,165,.LN239-RealConv_Str2Real_old		# line 165, column 11
	cmpl	$0,-36(%ebp)
	jae	.Lab207
.Lab209:
	movl	-36(%ebp),%eax
	cmpl	$214748364,-28(%ebp,%eax,4)
	jb	.Lab207
.Lab208:
.LN240:
	.stabn  68,0,168,.LN240-RealConv_Str2Real_old		# line 168, column 13
	incl	-36(%ebp) 
.Lab207:
.LN241:
	.stabn  68,0,171,.LN241-RealConv_Str2Real_old		# line 171, column 11
	movl	-36(%ebp),%eax
	cmpl	$214748364,-28(%ebp,%eax,4)
	jae	.Lab212
.Lab211:
.LN242:
	.stabn  68,0,172,.LN242-RealConv_Str2Real_old		# line 172, column 18
	movl	-36(%ebp),%ecx
	movl	-36(%ebp),%eax
	movl	-28(%ebp,%eax,4),%eax
	shll	$1, %eax
	leal	(%eax,%eax,4),%ebx
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movzbl	(%eax),%eax
	leal	-48(%ebx,%eax,1),%eax
	movl	%eax,-28(%ebp,%ecx,4) 
.LN243:
	.stabn  68,0,172,.LN243-RealConv_Str2Real_old		# line 172, column 55
	movl	-36(%ebp),%eax
	incl	-32(%ebp,%eax,4) 
	jmp	.Lab210
.Lab212:
.LN244:
	.stabn  68,0,174,.LN244-RealConv_Str2Real_old		# line 174, column 13
	incl	-20(%ebp) 
.Lab210:
	jmp	.Lab201
.Lab203:
.LN245:
	.stabn  68,0,176,.LN245-RealConv_Str2Real_old		# line 176, column 9
	cmpb	$0,-21(%ebp)
	jne	.Lab215
.Lab216:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$46,(%eax)
	jne	.Lab215
.Lab214:
.LN246:
	.stabn  68,0,177,.LN246-RealConv_Str2Real_old		# line 177, column 17
	movb	$1,-21(%ebp) 
	jmp	.Lab213
.Lab215:
.LN247:
	.stabn  68,0,179,.LN247-RealConv_Str2Real_old		# line 179, column 11
	.data
	.align 4
.Lab217:
	.long	0		# +0.0E0
	.text
	flds	.Lab217
	leave
	ret
.Lab213:
.Lab201:
.LN248:
	.stabn  68,0,181,.LN248-RealConv_Str2Real_old		# line 181, column 9
	incl	-8(%ebp) 
.LN249:
	.stabn  68,0,182,.LN249-RealConv_Str2Real_old		# line 182, column 42
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab200
.Lab219:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	je	.Lab200
.Lab218:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$69,(%eax)
	jne	.Lab199
.Lab200:
.Lab196:
.LN250:
	.stabn  68,0,185,.LN250-RealConv_Str2Real_old		# line 185, column 6
	movl	$0,-12(%ebp) 
.LN251:
	.stabn  68,0,185,.LN251-RealConv_Str2Real_old		# line 185, column 17
	movb	$0,-42(%ebp) 
.LN252:
	.stabn  68,0,186,.LN252-RealConv_Str2Real_old		# line 186, column 5
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab220
.Lab223:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	je	.Lab220
.Lab222:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$69,(%eax)
	jne	.Lab220
.Lab221:
.LN253:
	.stabn  68,0,187,.LN253-RealConv_Str2Real_old		# line 187, column 7
	incl	-8(%ebp) 
.LN254:
	.stabn  68,0,188,.LN254-RealConv_Str2Real_old		# line 188, column 7
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab225
.Lab226:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab224
.Lab225:
.LN255:
	.stabn  68,0,188,.LN255-RealConv_Str2Real_old		# line 188, column 44
	.data
	.align 4
.Lab227:
	.long	0		# +0.0E0
	.text
	flds	.Lab227
	leave
	ret
.Lab224:
.LN256:
	.stabn  68,0,189,.LN256-RealConv_Str2Real_old		# line 189, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$45,(%eax)
	jne	.Lab230
.Lab229:
.LN257:
	.stabn  68,0,190,.LN257-RealConv_Str2Real_old		# line 190, column 9
	incl	-8(%ebp) 
.LN258:
	.stabn  68,0,191,.LN258-RealConv_Str2Real_old		# line 191, column 16
	movb	$1,-42(%ebp) 
	jmp	.Lab228
.Lab230:
.LN259:
	.stabn  68,0,192,.LN259-RealConv_Str2Real_old		# line 192, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$43,(%eax)
	jne	.Lab231
.Lab232:
.LN260:
	.stabn  68,0,193,.LN260-RealConv_Str2Real_old		# line 193, column 9
	incl	-8(%ebp) 
.Lab231:
.Lab228:
.LN261:
	.stabn  68,0,195,.LN261-RealConv_Str2Real_old		# line 195, column 7
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab234
.Lab235:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab233
.Lab234:
.LN262:
	.stabn  68,0,195,.LN262-RealConv_Str2Real_old		# line 195, column 44
	.data
	.align 4
.Lab236:
	.long	0		# +0.0E0
	.text
	flds	.Lab236
	leave
	ret
.Lab233:
.Lab237:
.LN263:
	.stabn  68,0,197,.LN263-RealConv_Str2Real_old		# line 197, column 9
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$48,(%eax)
	jb	.Lab241
.Lab242:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$57,(%eax)
	ja	.Lab241
.Lab240:
.LN264:
	.stabn  68,0,198,.LN264-RealConv_Str2Real_old		# line 198, column 12
	movl	-12(%ebp),%eax
	shll	$1, %eax
	leal	(%eax,%eax,4),%ebx
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movzbl	(%eax),%eax
	leal	-48(%ebx,%eax,1),%eax
	movl	%eax,-12(%ebp) 
	jmp	.Lab239
.Lab241:
.LN265:
	.stabn  68,0,201,.LN265-RealConv_Str2Real_old		# line 201, column 11
	.data
	.align 4
.Lab243:
	.long	0		# +0.0E0
	.text
	flds	.Lab243
	leave
	ret
.Lab239:
.LN266:
	.stabn  68,0,203,.LN266-RealConv_Str2Real_old		# line 203, column 9
	incl	-8(%ebp) 
.LN267:
	.stabn  68,0,204,.LN267-RealConv_Str2Real_old		# line 204, column 25
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab238
.Lab244:
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab237
.Lab238:
.LN268:
	.stabn  68,0,205,.LN268-RealConv_Str2Real_old		# line 205, column 7
	cmpb	$0,-42(%ebp)
	je	.Lab245
.Lab246:
.LN269:
	.stabn  68,0,205,.LN269-RealConv_Str2Real_old		# line 205, column 23
	movl	-12(%ebp),%eax
	negl	%eax
	movl	%eax,-12(%ebp) 
.Lab245:
.Lab220:
.LN270:
	.stabn  68,0,207,.LN270-RealConv_Str2Real_old		# line 207, column 6
	movl	-12(%ebp),%eax
 	subl	-16(%ebp),%eax 
 	addl	-20(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.LN271:
	.stabn  68,0,209,.LN271-RealConv_Str2Real_old		# line 209, column 6
	movl	$0,-40(%ebp)
.Lab247:
.LN272:
	.stabn  68,0,211,.LN272-RealConv_Str2Real_old		# line 211, column 8
	movl	-36(%ebp),%eax
	fildl	-28(%ebp,%eax,4)
	cmpl	$0x7fffffff,-28(%ebp,%eax,4)
	jbe	.Lab249
	faddl	TwoExp32_
.Lab249:
	pushl	-12(%ebp)
	fstpl	-52(%ebp)
	call	RealConv_Pow10
	addl	$4, %esp
	fmull	-52(%ebp)
	fadds	-40(%ebp) 
	fstps	-40(%ebp)
.LN273:
	.stabn  68,0,212,.LN273-RealConv_Str2Real_old		# line 212, column 7
	cmpl	$0,-36(%ebp)
	jne	.Lab250
.Lab251:
.LN274:
	.stabn  68,0,212,.LN274-RealConv_Str2Real_old		# line 212, column 19
	jmp	.Lab248
.Lab250:
.LN275:
	.stabn  68,0,213,.LN275-RealConv_Str2Real_old		# line 213, column 8
	movl	-36(%ebp),%eax
	movl	-32(%ebp,%eax,4),%eax
 	addl	-12(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.LN276:
	.stabn  68,0,214,.LN276-RealConv_Str2Real_old		# line 214, column 7
	decl	-36(%ebp) 
	jmp	.Lab247
.Lab248:
.LN277:
	.stabn  68,0,216,.LN277-RealConv_Str2Real_old		# line 216, column 10
	movl	16(%ebp),%eax
	movb	$1,(%eax) 
.LN278:
	.stabn  68,0,217,.LN278-RealConv_Str2Real_old		# line 217, column 5
	cmpb	$0,-41(%ebp)
	je	.Lab254
.Lab253:
.LN279:
	.stabn  68,0,218,.LN279-RealConv_Str2Real_old		# line 218, column 7
	flds	-40(%ebp)
	fchs 
	leave
	ret
	jmp	.Lab252
.Lab254:
.LN280:
	.stabn  68,0,220,.LN280-RealConv_Str2Real_old		# line 220, column 7
	flds	-40(%ebp)
	leave
	ret
.Lab252:
.LN281:
	.stabn  68,0,221,.LN281-RealConv_Str2Real_old		# line 221, column 0
	call	ReturnErr_
.LBE5:
	leave
	ret
	.Lab190 = 52
	.stabs "expNeg:1",128,0,1,-42
	.stabs "mantNeg:1",128,0,1,-41
	.stabs "x:9",128,0,4,-40
	.stabs "m:4",128,0,4,-36
	.stabs "N:26=ar4;0;0;7",128,0,4,-32
	.stabs "M:27=ar4;0;0;4",128,0,4,-28
	.stabs "phase:28=eFractional:1,Integral:0,;",128,0,1,-21
	.stabs "Fractional:c=i1",128,0,0,0
	.stabs "Integral:c=i0",128,0,0,0
	.stabs "truncatedDigits:7",128,0,4,-20
	.stabs "fractionDigits:7",128,0,4,-16
	.stabs "e:7",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "HighM:c=i0",128,0,0,0
	.stabs "done:v1",160,0,1,16
	.stabs "s:p29=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB5-RealConv_Str2Real_old
	.stabn 224,0,0,.LBE5-RealConv_Str2Real_old
	.stabs "RealConv_Str2Real:F9",36,0,0,RealConv_Str2Real
	.align 4
RealConv_Str2Real:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab255, %esp
	movl	12(%ebp),%ecx
	incl	%ecx
	addl	$3,%ecx
	andl	$0xfffffffc, %ecx
	subl 	%ecx,%esp
	movl	%esp,%edi
	movl	8(%ebp),%esi
	movl	%edi,8(%ebp)
	shrl	$2,%ecx
	cld
	repz
	movsl
.LN282:
	.stabn  68,0,112,.LN282-RealConv_Str2Real		# line 112, column 3
.LBB6:
.LN283:
	.stabn  68,0,113,.LN283-RealConv_Str2Real		# line 113, column 5
	pushl	16(%ebp)
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	RealConv_Str2LongReal
	addl	$12, %esp
	leave
	ret
.LN284:
	.stabn  68,0,114,.LN284-RealConv_Str2Real		# line 114, column 0
	call	ReturnErr_
.LBE6:
	leave
	ret
	.Lab255 = 4
	.stabs "done:v1",160,0,1,16
	.stabs "s:p30=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB6-RealConv_Str2Real
	.stabn 224,0,0,.LBE6-RealConv_Str2Real
	.stabs "RealConv_LPow10:F10",36,0,0,RealConv_LPow10
	.align 4
RealConv_LPow10:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab256, %esp
.LN285:
	.stabn  68,0,93,.LN285-RealConv_LPow10		# line 93, column 3
.LBB7:
.LN286:
	.stabn  68,0,94,.LN286-RealConv_LPow10		# line 94, column 12
	cmpl	$0,8(%ebp)
	setl	%al
	movb	%al,-5(%ebp) 
.LN287:
	.stabn  68,0,95,.LN287-RealConv_LPow10		# line 95, column 7
	movl	8(%ebp),%eax
	cmpl	$0,%eax
	jg	.Lab257
	negl	%eax
.Lab257:
	movl	%eax,8(%ebp) 
.LN288:
	.stabn  68,0,96,.LN288-RealConv_LPow10		# line 96, column 7
	movl	$0,-16(%ebp)
	movl	$1076101120,-12(%ebp)	
.LN289:
	.stabn  68,0,97,.LN289-RealConv_LPow10		# line 97, column 7
	movl	$0,-24(%ebp)
	movl	$1072693248,-20(%ebp)	
	jmp	.Lab258
.Lab259:
.LN290:
	.stabn  68,0,99,.LN290-RealConv_LPow10		# line 99, column 7
	movl	8(%ebp),%eax
	andl	$1,%eax
	xorl	$1,%eax
	jnz	.Lab261
.Lab262:
.LN291:
	.stabn  68,0,100,.LN291-RealConv_LPow10		# line 100, column 11
	fldl	-16(%ebp)
	fmull	-24(%ebp) 
	fstpl	-24(%ebp)
.Lab261:
.LN292:
	.stabn  68,0,102,.LN292-RealConv_LPow10		# line 102, column 9
	fldl	-16(%ebp)
	fmull	-16(%ebp) 
	fstpl	-16(%ebp)
.LN293:
	.stabn  68,0,102,.LN293-RealConv_LPow10		# line 102, column 19
	sarl	$1, 8(%ebp)
.Lab258:
.LN294:
	.stabn  68,0,98,.LN294-RealConv_LPow10		# line 98, column 12
	cmpl	$0,8(%ebp)
	jne	.Lab259
.Lab260:
.LN295:
	.stabn  68,0,104,.LN295-RealConv_LPow10		# line 104, column 5
	cmpb	$0,-5(%ebp)
	je	.Lab265
.Lab264:
.LN296:
	.stabn  68,0,105,.LN296-RealConv_LPow10		# line 105, column 7
	.data
	.align 4
.Lab266:
	.long	0,1072693248		# +0.09999999999999998E1
	.text
	fldl	.Lab266
	fdivl	-24(%ebp) 
	leave
	ret
	jmp	.Lab263
.Lab265:
.LN297:
	.stabn  68,0,107,.LN297-RealConv_LPow10		# line 107, column 7
	fldl	-24(%ebp)
	leave
	ret
.Lab263:
.LN298:
	.stabn  68,0,108,.LN298-RealConv_LPow10		# line 108, column 0
	call	ReturnErr_
.LBE7:
	leave
	ret
	.Lab256 = 24
	.stabs "x:10",128,0,8,-24
	.stabs "b:10",128,0,8,-16
	.stabs "expNeg:1",128,0,1,-5
	.stabs "e:p7",160,0,4,8
	.stabn 192,0,0,.LBB7-RealConv_LPow10
	.stabn 224,0,0,.LBE7-RealConv_LPow10
	.stabs "RealConv_Pow10:F9",36,0,0,RealConv_Pow10
	.align 4
RealConv_Pow10:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab267, %esp
.LN299:
	.stabn  68,0,70,.LN299-RealConv_Pow10		# line 70, column 3
.LBB8:
.LN300:
	.stabn  68,0,71,.LN300-RealConv_Pow10		# line 71, column 12
	cmpl	$0,8(%ebp)
	setl	%al
	movb	%al,-5(%ebp) 
.LN301:
	.stabn  68,0,72,.LN301-RealConv_Pow10		# line 72, column 7
	movl	8(%ebp),%eax
	cmpl	$0,%eax
	jg	.Lab268
	negl	%eax
.Lab268:
	movl	%eax,8(%ebp) 
.LN302:
	.stabn  68,0,73,.LN302-RealConv_Pow10		# line 73, column 7
	movl	$1092616192,-12(%ebp)
.LN303:
	.stabn  68,0,74,.LN303-RealConv_Pow10		# line 74, column 7
	movl	$1065353216,-16(%ebp)
	jmp	.Lab269
.Lab270:
.LN304:
	.stabn  68,0,76,.LN304-RealConv_Pow10		# line 76, column 7
	movl	8(%ebp),%eax
	andl	$1,%eax
	xorl	$1,%eax
	jnz	.Lab272
.Lab273:
.LN305:
	.stabn  68,0,77,.LN305-RealConv_Pow10		# line 77, column 11
	flds	-12(%ebp)
	fmuls	-16(%ebp) 
	fstps	-16(%ebp)
.Lab272:
.LN306:
	.stabn  68,0,79,.LN306-RealConv_Pow10		# line 79, column 9
	flds	-12(%ebp)
	fmuls	-12(%ebp) 
	fstps	-12(%ebp)
.LN307:
	.stabn  68,0,79,.LN307-RealConv_Pow10		# line 79, column 19
	sarl	$1, 8(%ebp)
.Lab269:
.LN308:
	.stabn  68,0,75,.LN308-RealConv_Pow10		# line 75, column 12
	cmpl	$0,8(%ebp)
	jne	.Lab270
.Lab271:
.LN309:
	.stabn  68,0,81,.LN309-RealConv_Pow10		# line 81, column 5
	cmpb	$0,-5(%ebp)
	je	.Lab276
.Lab275:
.LN310:
	.stabn  68,0,82,.LN310-RealConv_Pow10		# line 82, column 7
	.data
	.align 4
.Lab277:
	.long	1065353216		# +0.09999999999999998E1
	.text
	flds	.Lab277
	fdivs	-16(%ebp) 
	leave
	ret
	jmp	.Lab274
.Lab276:
.LN311:
	.stabn  68,0,84,.LN311-RealConv_Pow10		# line 84, column 7
	flds	-16(%ebp)
	leave
	ret
.Lab274:
.LN312:
	.stabn  68,0,85,.LN312-RealConv_Pow10		# line 85, column 0
	call	ReturnErr_
.LBE8:
	leave
	ret
	.Lab267 = 16
	.stabs "x:9",128,0,4,-16
	.stabs "b:9",128,0,4,-12
	.stabs "expNeg:1",128,0,1,-5
	.stabs "e:p7",160,0,4,8
	.stabn 192,0,0,.LBB8-RealConv_Pow10
	.stabn 224,0,0,.LBE8-RealConv_Pow10
	.stabs "RealConv_IsRealInfinity:F1",36,0,0,RealConv_IsRealInfinity
	.align 4
RealConv_IsRealInfinity:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab278, %esp
.LN313:
	.stabn  68,0,57,.LN313-RealConv_IsRealInfinity		# line 57, column 3
.LBB9:
.LN314:
	.stabn  68,0,58,.LN314-RealConv_IsRealInfinity		# line 58, column 10
	movl	8(%ebp),%eax
	movl	%eax,-8(%ebp)
.LN315:
	.stabn  68,0,59,.LN315-RealConv_IsRealInfinity		# line 59, column 5
	movl	-8(%ebp),%eax
	shrl	$23, %eax 
	andl	$255, %eax 
	cmpl	$255,%eax
	jne	.Lab281
.Lab279:
	movl	-8(%ebp),%eax
	andl	$8388607, %eax 
	cmpl	$0,%eax
	jne	.Lab281
.Lab280:
	movb	$1,-12(%ebp) 
	jmp	.Lab282
.Lab281:
	movb	$0,-12(%ebp) 
.Lab282:
	movb	-12(%ebp),%al
	leave
	ret
.LN316:
	.stabn  68,0,60,.LN316-RealConv_IsRealInfinity		# line 60, column 0
	call	ReturnErr_
.LBE9:
	leave
	ret
	.Lab278 = 12
	.stabs "RTRANSLATE:t31=s4c:4,0,32;r:9,0,32;;",128,0,0,0
	.stabs "tr:31",128,0,4,-8
	.stabs "x:p9",160,0,4,8
	.stabn 192,0,0,.LBB9-RealConv_IsRealInfinity
	.stabn 224,0,0,.LBE9-RealConv_IsRealInfinity
	.stabs "RealConv_IsLongRealInfinity:F1",36,0,0,RealConv_IsLongRealInfinity
	.align 4
RealConv_IsLongRealInfinity:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab283, %esp
.LN317:
	.stabn  68,0,49,.LN317-RealConv_IsLongRealInfinity		# line 49, column 3
.LBB10:
.LN318:
	.stabn  68,0,50,.LN318-RealConv_IsLongRealInfinity		# line 50, column 10
	movl	8(%ebp),%eax
	movl	%eax,-16(%ebp)
	movl	12(%ebp),%eax
	movl	%eax,-12(%ebp)
.LN319:
	.stabn  68,0,51,.LN319-RealConv_IsLongRealInfinity		# line 51, column 5
	movl	-12(%ebp),%eax
	shrl	$20, %eax 
	andl	$2047, %eax 
	cmpl	$2047,%eax
	jne	.Lab286
.Lab284:
	movl	-12(%ebp),%eax
	andl	$1048575, %eax 
	cmpl	$0,%eax
	jne	.Lab286
.Lab285:
	movb	$1,-20(%ebp) 
	jmp	.Lab287
.Lab286:
	movb	$0,-20(%ebp) 
.Lab287:
	movb	-20(%ebp),%al
	leave
	ret
.LN320:
	.stabn  68,0,52,.LN320-RealConv_IsLongRealInfinity		# line 52, column 0
	call	ReturnErr_
.LBE10:
	leave
	ret
	.Lab283 = 20
	.stabs "LRTRANSLATE:t32=s8c1:4,32,32;c2:4,0,32;r:10,0,64;;",128,0,0,0
	.stabs "tr:32",128,0,8,-16
	.stabs "x:p10",160,0,8,8
	.stabn 192,0,0,.LBB10-RealConv_IsLongRealInfinity
	.stabn 224,0,0,.LBE10-RealConv_IsLongRealInfinity
	.stabs "RealConv_IsRealInfinityOrNaN:F1",36,0,0,RealConv_IsRealInfinityOrNaN
	.align 4
RealConv_IsRealInfinityOrNaN:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab288, %esp
.LN321:
	.stabn  68,0,42,.LN321-RealConv_IsRealInfinityOrNaN		# line 42, column 3
.LBB11:
.LN322:
	.stabn  68,0,43,.LN322-RealConv_IsRealInfinityOrNaN		# line 43, column 10
	movl	8(%ebp),%eax
	movl	%eax,-8(%ebp)
.LN323:
	.stabn  68,0,44,.LN323-RealConv_IsRealInfinityOrNaN		# line 44, column 5
	movl	-8(%ebp),%eax
	shrl	$23, %eax 
	andl	$255, %eax 
	cmpl	$255,%eax
	sete	%al
	leave
	ret
.LN324:
	.stabn  68,0,45,.LN324-RealConv_IsRealInfinityOrNaN		# line 45, column 0
	call	ReturnErr_
.LBE11:
	leave
	ret
	.Lab288 = 8
	.stabs "tr:31",128,0,4,-8
	.stabs "x:p9",160,0,4,8
	.stabn 192,0,0,.LBB11-RealConv_IsRealInfinityOrNaN
	.stabn 224,0,0,.LBE11-RealConv_IsRealInfinityOrNaN
	.stabs "RealConv_IsLongRealInfinityOrNaN:F1",36,0,0,RealConv_IsLongRealInfinityOrNaN
	.align 4
RealConv_IsLongRealInfinityOrNaN:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab289, %esp
.LN325:
	.stabn  68,0,35,.LN325-RealConv_IsLongRealInfinityOrNaN		# line 35, column 3
.LBB12:
.LN326:
	.stabn  68,0,36,.LN326-RealConv_IsLongRealInfinityOrNaN		# line 36, column 10
	movl	8(%ebp),%eax
	movl	%eax,-16(%ebp)
	movl	12(%ebp),%eax
	movl	%eax,-12(%ebp)
.LN327:
	.stabn  68,0,37,.LN327-RealConv_IsLongRealInfinityOrNaN		# line 37, column 5
	movl	-12(%ebp),%eax
	shrl	$20, %eax 
	andl	$2047, %eax 
	cmpl	$2047,%eax
	sete	%al
	leave
	ret
.LN328:
	.stabn  68,0,38,.LN328-RealConv_IsLongRealInfinityOrNaN		# line 38, column 0
	call	ReturnErr_
.LBE12:
	leave
	ret
	.Lab289 = 16
	.stabs "tr:32",128,0,8,-16
	.stabs "x:p10",160,0,8,8
	.stabn 192,0,0,.LBB12-RealConv_IsLongRealInfinityOrNaN
	.stabn 224,0,0,.LBE12-RealConv_IsLongRealInfinityOrNaN
	.stabs "RealConv:F16",36,0,0,RealConv
	.align 4
RealConv:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab290, %esp
.LN329:
	.stabn  68,0,539,.LN329-RealConv		# line 539, column 1
.LBB13:
.LN330:
	.stabn  68,0,540,.LN330-RealConv		# line 540, column 0
.LBE13:
	leave
	ret
	.Lab290 = 4
	.stabn 192,0,0,.LBB13-RealConv
	.stabn 224,0,0,.LBE13-RealConv

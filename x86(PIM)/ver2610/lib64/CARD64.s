	.comm CARD64_s, 680
	.text
	.stabs "/mnt/mocka32/ver2610/lib64/",100,0,0,.LBB0
	.stabs "CARD64.mod",100,0,0,.LBB0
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
	.globl	LongCardMath_log10
	.globl	LongCardMath_pow10
	.globl	LongCardMath_log2
	.globl	LongCardMath_pow2
	.globl	NumStatus_identString
	.globl	CARD64
	.globl	CARD64_InitPow10Table
	.globl	CARD64_InitPow2Table
	.globl	CARD64_DivMod
	.globl	CARD64_CrossProdMul
	.globl	CARD64_CrossProdMulLC
	.globl	CARD64_prodOverflows
	.globl	CARD64_prodOverflowsLC
	.globl	CARD64_sumOverflows
	.globl	CARD64_sumOverflowsLC
	.globl	CARD64_TwosComplement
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
	.stabs "CARD64_InitPow10Table:F16",36,0,0,CARD64_InitPow10Table
	.align 4
CARD64_InitPow10Table:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,1153,.LN1-CARD64_InitPow10Table		# line 1153, column 1
.LBB1:
.LN2:
	.stabn  68,0,1154,.LN2-CARD64_InitPow10Table		# line 1154, column 16
	movl	$0,-20(%ebp) 
.LN3:
	.stabn  68,0,1155,.LN3-CARD64_InitPow10Table		# line 1155, column 15
	movl	$10,-16(%ebp) 
.LN4:
	.stabn  68,0,1157,.LN4-CARD64_InitPow10Table		# line 1157, column 25
	movl	$0,CARD64_s + 512 
.LN5:
	.stabn  68,0,1158,.LN5-CARD64_InitPow10Table		# line 1158, column 24
	movl	$1,CARD64_s + 516 
.LN6:
	.stabn  68,0,1160,.LN6-CARD64_InitPow10Table		# line 1160, column 3
	movl	$1,-8(%ebp) 
.Lab2:
.LN7:
	.stabn  68,0,1161,.LN7-CARD64_InitPow10Table		# line 1161, column 31
	movl	-8(%ebp),%eax
	movl	$0,CARD64_s + 512(,%eax,8) 
.LN8:
	.stabn  68,0,1162,.LN8-CARD64_InitPow10Table		# line 1162, column 30
	movl	-8(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	CARD64_s + 508(,%eax,8),%eax
	shll	$1, %eax
	leal	(%eax,%eax,4),%eax
	movl	%eax,CARD64_s + 516(,%ebx,8) 
.LN9:
	.stabn  68,0,1160,.LN9-CARD64_InitPow10Table		# line 1160, column 3
	cmpl	$9,-8(%ebp)
	jae	.Lab3
	incl	-8(%ebp) 
	jmp	.Lab2
.Lab3:
.LN10:
	.stabn  68,0,1165,.LN10-CARD64_InitPow10Table		# line 1165, column 3
	movl	$10,-8(%ebp) 
.Lab4:
.LN11:
	.stabn  68,0,1166,.LN11-CARD64_InitPow10Table		# line 1166, column 5
	leal	-9(%ebp),%eax
	pushl	%eax
	movl	-8(%ebp),%eax
	leal	CARD64_s + 512(,%eax,8),%eax
	pushl	%eax
	leal	-20(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	movl	-8(%ebp),%eax
	leal	CARD64_s + 504(,%eax,8),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_CrossProdMul
	addl	$24, %esp
.LN12:
	.stabn  68,0,1165,.LN12-CARD64_InitPow10Table		# line 1165, column 3
	cmpl	$20,-8(%ebp)
	jae	.Lab5
	incl	-8(%ebp) 
	jmp	.Lab4
.Lab5:
.LN13:
	.stabn  68,0,1166,.LN13-CARD64_InitPow10Table		# line 1166, column 0
.LBE1:
	leave
	ret
	.Lab1 = 20
	.stabs "CARD64T:t19=s8lowBits:4,32,32;highBits:4,0,32;;",128,0,0,0
	.stabs "ten:19",128,0,8,-20
	.stabs "Status:t20=eInvalidInput:6,NoInput:5,StrLenTooShort:4,DivByZero:3,Overflow:2,Underflow:1,Success:0,;",128,0,0,0
	.stabs "ignore:20",128,0,1,-9
	.stabs "DigitRange:t21=4",128,0,0,0
	.stabs "index:21",128,0,4,-8
	.stabn 192,0,0,.LBB1-CARD64_InitPow10Table
	.stabn 224,0,0,.LBE1-CARD64_InitPow10Table
	.stabs "CARD64_InitPow2Table:F16",36,0,0,CARD64_InitPow2Table
	.align 4
CARD64_InitPow2Table:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab6, %esp
.LN14:
	.stabn  68,0,1115,.LN14-CARD64_InitPow2Table		# line 1115, column 1
.LBB2:
.LN15:
	.stabn  68,0,1116,.LN15-CARD64_InitPow2Table		# line 1116, column 24
	movl	$0,CARD64_s 
.LN16:
	.stabn  68,0,1117,.LN16-CARD64_InitPow2Table		# line 1117, column 23
	movl	$1,CARD64_s + 4 
.LN17:
	.stabn  68,0,1119,.LN17-CARD64_InitPow2Table		# line 1119, column 3
	movl	$1,-8(%ebp) 
.Lab7:
.LN18:
	.stabn  68,0,1120,.LN18-CARD64_InitPow2Table		# line 1120, column 30
	movl	-8(%ebp),%eax
	movl	$0,CARD64_s(,%eax,8) 
.LN19:
	.stabn  68,0,1121,.LN19-CARD64_InitPow2Table		# line 1121, column 29
	movl	-8(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	CARD64_s - 4(,%eax,8),%eax
	addl	%eax, %eax 
	movl	%eax,CARD64_s + 4(,%ebx,8) 
.LN20:
	.stabn  68,0,1119,.LN20-CARD64_InitPow2Table		# line 1119, column 3
	cmpl	$31,-8(%ebp)
	jae	.Lab8
	incl	-8(%ebp) 
	jmp	.Lab7
.Lab8:
.LN21:
	.stabn  68,0,1124,.LN21-CARD64_InitPow2Table		# line 1124, column 25
	movl	$1,CARD64_s + 256 
.LN22:
	.stabn  68,0,1125,.LN22-CARD64_InitPow2Table		# line 1125, column 24
	movl	$0,CARD64_s + 260 
.LN23:
	.stabn  68,0,1127,.LN23-CARD64_InitPow2Table		# line 1127, column 3
	movl	$33,-8(%ebp) 
.Lab9:
.LN24:
	.stabn  68,0,1128,.LN24-CARD64_InitPow2Table		# line 1128, column 30
	movl	-8(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	CARD64_s - 8(,%eax,8),%eax
	addl	%eax, %eax 
	movl	%eax,CARD64_s(,%ebx,8) 
.LN25:
	.stabn  68,0,1129,.LN25-CARD64_InitPow2Table		# line 1129, column 29
	movl	-8(%ebp),%eax
	movl	$0,CARD64_s + 4(,%eax,8) 
.LN26:
	.stabn  68,0,1127,.LN26-CARD64_InitPow2Table		# line 1127, column 3
	cmpl	$63,-8(%ebp)
	jae	.Lab10
	incl	-8(%ebp) 
	jmp	.Lab9
.Lab10:
.LN27:
	.stabn  68,0,1128,.LN27-CARD64_InitPow2Table		# line 1128, column 0
.LBE2:
	leave
	ret
	.Lab6 = 8
	.stabs "BitIndex:t22=4",128,0,0,0
	.stabs "index:22",128,0,4,-8
	.stabn 192,0,0,.LBB2-CARD64_InitPow2Table
	.stabn 224,0,0,.LBE2-CARD64_InitPow2Table
	.stabs "CARD64_DivMod:F16",36,0,0,CARD64_DivMod
	.align 4
CARD64_DivMod:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab11, %esp
.LN28:
	.stabn  68,0,945,.LN28-CARD64_DivMod		# line 945, column 1
.LBB3:
.LN29:
	.stabn  68,0,947,.LN29-CARD64_DivMod		# line 947, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_lt
	addl	$16, %esp
	cmpb	$0,%al
	je	.Lab12
.Lab13:
.LN30:
	.stabn  68,0,948,.LN30-CARD64_DivMod		# line 948, column 9
	movl	28(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN31:
	.stabn  68,0,949,.LN31-CARD64_DivMod		# line 949, column 5
	pushl	24(%ebp)
	call	CARD64_SetZero
	addl	$4, %esp
.LN32:
	.stabn  68,0,950,.LN32-CARD64_DivMod		# line 950, column 5
	leave
	ret
.Lab12:
.LN33:
	.stabn  68,0,954,.LN33-CARD64_DivMod		# line 954, column 3
	cmpl	$0,8(%ebp)
	jne	.Lab14
.Lab16:
	cmpl	$0,16(%ebp)
	jne	.Lab14
.Lab15:
.LN34:
	.stabn  68,0,955,.LN34-CARD64_DivMod		# line 955, column 19
	movl	24(%ebp),%eax
	movl	$0,(%eax) 
.LN35:
	.stabn  68,0,956,.LN35-CARD64_DivMod		# line 956, column 18
	movl	24(%ebp),%ecx
	movl	12(%ebp),%eax
	movl	20(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,4(%ecx) 
.LN36:
	.stabn  68,0,957,.LN36-CARD64_DivMod		# line 957, column 18
	movl	28(%ebp),%eax
	movl	$0,(%eax) 
.LN37:
	.stabn  68,0,958,.LN37-CARD64_DivMod		# line 958, column 17
	movl	28(%ebp),%ecx
	movl	12(%ebp),%eax
	movl	20(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%edx,4(%ecx) 
.LN38:
	.stabn  68,0,959,.LN38-CARD64_DivMod		# line 959, column 5
	leave
	ret
.Lab14:
.LN39:
	.stabn  68,0,963,.LN39-CARD64_DivMod		# line 963, column 8
	movl	12(%ebp),%eax
	andl	$65535, %eax 
	movl	%eax,-20(%ebp) 
.LN40:
	.stabn  68,0,964,.LN40-CARD64_DivMod		# line 964, column 8
	movl	12(%ebp),%eax
	shrl	$16, %eax 
	movl	%eax,-16(%ebp) 
.LN41:
	.stabn  68,0,965,.LN41-CARD64_DivMod		# line 965, column 8
	movl	8(%ebp),%eax
	andl	$65535, %eax 
	movl	%eax,-12(%ebp) 
.LN42:
	.stabn  68,0,966,.LN42-CARD64_DivMod		# line 966, column 8
	movl	8(%ebp),%eax
	shrl	$16, %eax 
	movl	%eax,-8(%ebp) 
.LN43:
	.stabn  68,0,968,.LN43-CARD64_DivMod		# line 968, column 8
	movl	20(%ebp),%eax
	andl	$65535, %eax 
	movl	%eax,-36(%ebp) 
.LN44:
	.stabn  68,0,969,.LN44-CARD64_DivMod		# line 969, column 8
	movl	20(%ebp),%eax
	shrl	$16, %eax 
	movl	%eax,-32(%ebp) 
.LN45:
	.stabn  68,0,970,.LN45-CARD64_DivMod		# line 970, column 8
	movl	16(%ebp),%eax
	andl	$65535, %eax 
	movl	%eax,-28(%ebp) 
.LN46:
	.stabn  68,0,971,.LN46-CARD64_DivMod		# line 971, column 8
	movl	16(%ebp),%eax
	shrl	$16, %eax 
	movl	%eax,-24(%ebp) 
.LN47:
	.stabn  68,0,974,.LN47-CARD64_DivMod		# line 974, column 10
	movl	$4,-108(%ebp) 
	jmp	.Lab17
.Lab18:
.LN48:
	.stabn  68,0,976,.LN48-CARD64_DivMod		# line 976, column 5
	decl	-108(%ebp) 
.Lab17:
.LN49:
	.stabn  68,0,975,.LN49-CARD64_DivMod		# line 975, column 21
	movl	-108(%ebp),%eax
	cmpl	$0,-24(%ebp,%eax,4)
	je	.Lab18
.Lab19:
.LN50:
	.stabn  68,0,979,.LN50-CARD64_DivMod		# line 979, column 10
	movl	$4,-112(%ebp) 
	jmp	.Lab20
.Lab21:
.LN51:
	.stabn  68,0,981,.LN51-CARD64_DivMod		# line 981, column 5
	decl	-112(%ebp) 
.Lab20:
.LN52:
	.stabn  68,0,980,.LN52-CARD64_DivMod		# line 980, column 21
	movl	-112(%ebp),%eax
	cmpl	$0,-40(%ebp,%eax,4)
	je	.Lab21
.Lab22:
.LN53:
	.stabn  68,0,984,.LN53-CARD64_DivMod		# line 984, column 3
	movl	$0,-116(%ebp) 
.Lab23:
.LN54:
	.stabn  68,0,985,.LN54-CARD64_DivMod		# line 985, column 10
	movl	-116(%ebp),%eax
	movl	$0,-52(%ebp,%eax,4) 
.LN55:
	.stabn  68,0,986,.LN55-CARD64_DivMod		# line 986, column 10
	movl	-116(%ebp),%eax
	movl	$0,-68(%ebp,%eax,4) 
.LN56:
	.stabn  68,0,984,.LN56-CARD64_DivMod		# line 984, column 3
	cmpl	$3,-116(%ebp)
	jae	.Lab24
	incl	-116(%ebp) 
	jmp	.Lab23
.Lab24:
.LN57:
	.stabn  68,0,989,.LN57-CARD64_DivMod		# line 989, column 3
	cmpl	$1,-112(%ebp)
	jne	.Lab27
.Lab26:
.LN58:
	.stabn  68,0,991,.LN58-CARD64_DivMod		# line 991, column 10
	movl	$0,-132(%ebp) 
.LN59:
	.stabn  68,0,992,.LN59-CARD64_DivMod		# line 992, column 5
	movl	-108(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-168(%ebp) 
	cmpl	$0,-168(%ebp)
	jb	.Lab28
	movl	$0,-116(%ebp) 
	movl	-168(%ebp),%eax
	movl	%eax,-172(%ebp) 
.Lab29:
.LN60:
	.stabn  68,0,993,.LN60-CARD64_DivMod		# line 993, column 9
	movl	-108(%ebp),%eax
 	subl	$1,%eax 
 	subl	-116(%ebp),%eax 
	movl	%eax,-120(%ebp) 
.LN61:
	.stabn  68,0,994,.LN61-CARD64_DivMod		# line 994, column 11
	movl	-132(%ebp),%ebx
	shll	$16, %ebx 
	movl	-120(%ebp),%eax
 	addl	-20(%ebp,%eax,4),%ebx 
	movl	%ebx,-136(%ebp) 
.LN62:
	.stabn  68,0,995,.LN62-CARD64_DivMod		# line 995, column 12
	movl	-120(%ebp),%ecx
	movl	-136(%ebp),%eax
	movl	-36(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,-52(%ebp,%ecx,4) 
.LN63:
	.stabn  68,0,996,.LN63-CARD64_DivMod		# line 996, column 12
	movl	-136(%ebp),%eax
	movl	-36(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%edx,-132(%ebp) 
.LN64:
	.stabn  68,0,992,.LN64-CARD64_DivMod		# line 992, column 5
	movl	-116(%ebp),%eax
	cmpl	-172(%ebp),%eax
	jae	.Lab28
	incl	-116(%ebp) 
	jmp	.Lab29
.Lab28:
.LN65:
	.stabn  68,0,998,.LN65-CARD64_DivMod		# line 998, column 10
	movl	-132(%ebp),%eax
	movl	%eax,-68(%ebp) 
	jmp	.Lab25
.Lab27:
.LN66:
	.stabn  68,0,1002,.LN66-CARD64_DivMod		# line 1002, column 10
	movl	$1,-152(%ebp) 
.LN67:
	.stabn  68,0,1003,.LN67-CARD64_DivMod		# line 1003, column 10
	movl	-112(%ebp),%eax
	movl	-40(%ebp,%eax,4),%eax
	movl	%eax,-160(%ebp) 
	jmp	.Lab30
.Lab31:
.LN68:
	.stabn  68,0,1005,.LN68-CARD64_DivMod		# line 1005, column 12
	shll	$1, -160(%ebp)
.LN69:
	.stabn  68,0,1006,.LN69-CARD64_DivMod		# line 1006, column 12
	shll	$1, -152(%ebp)
.Lab30:
.LN70:
	.stabn  68,0,1004,.LN70-CARD64_DivMod		# line 1004, column 16
	cmpl	$32768,-160(%ebp)
	jb	.Lab31
.Lab32:
.LN71:
	.stabn  68,0,1008,.LN71-CARD64_DivMod		# line 1008, column 10
	movl	$65536,%eax
	movl	-152(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,-156(%ebp) 
.LN72:
	.stabn  68,0,1010,.LN72-CARD64_DivMod		# line 1010, column 11
	movl	-152(%ebp),%eax
	imull	-36(%ebp),%eax 
	andl	$65535, %eax 
	movl	%eax,-104(%ebp) 
.LN73:
	.stabn  68,0,1011,.LN73-CARD64_DivMod		# line 1011, column 5
	movl	-112(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-176(%ebp) 
	cmpl	$1,-176(%ebp)
	jb	.Lab33
	movl	$1,-116(%ebp) 
	movl	-176(%ebp),%eax
	movl	%eax,-180(%ebp) 
.Lab34:
.LN74:
	.stabn  68,0,1012,.LN74-CARD64_DivMod		# line 1012, column 13
	movl	-116(%ebp),%esi
	movl	-116(%ebp),%eax
	movl	-152(%ebp),%ecx
	imull	-36(%ebp,%eax,4),%ecx 
	andl	$65535, %ecx 
	movl	-116(%ebp),%eax
	movl	-40(%ebp,%eax,4),%eax
	movl	-156(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
 	addl	%ecx,%eax 
	movl	%eax,-104(%ebp,%esi,4) 
.LN75:
	.stabn  68,0,1011,.LN75-CARD64_DivMod		# line 1011, column 5
	movl	-116(%ebp),%eax
	cmpl	-180(%ebp),%eax
	jae	.Lab33
	incl	-116(%ebp) 
	jmp	.Lab34
.Lab33:
.LN76:
	.stabn  68,0,1015,.LN76-CARD64_DivMod		# line 1015, column 11
	movl	-152(%ebp),%eax
	imull	-20(%ebp),%eax 
	andl	$65535, %eax 
	movl	%eax,-88(%ebp) 
.LN77:
	.stabn  68,0,1016,.LN77-CARD64_DivMod		# line 1016, column 5
	movl	-108(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-184(%ebp) 
	cmpl	$1,-184(%ebp)
	jb	.Lab35
	movl	$1,-116(%ebp) 
	movl	-184(%ebp),%eax
	movl	%eax,-188(%ebp) 
.Lab36:
.LN78:
	.stabn  68,0,1017,.LN78-CARD64_DivMod		# line 1017, column 13
	movl	-116(%ebp),%esi
	movl	-116(%ebp),%eax
	movl	-152(%ebp),%ecx
	imull	-20(%ebp,%eax,4),%ecx 
	andl	$65535, %ecx 
	movl	-116(%ebp),%eax
	movl	-24(%ebp,%eax,4),%eax
	movl	-156(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
 	addl	%ecx,%eax 
	movl	%eax,-88(%ebp,%esi,4) 
.LN79:
	.stabn  68,0,1016,.LN79-CARD64_DivMod		# line 1016, column 5
	movl	-116(%ebp),%eax
	cmpl	-188(%ebp),%eax
	jae	.Lab35
	incl	-116(%ebp) 
	jmp	.Lab36
.Lab35:
.LN80:
	.stabn  68,0,1019,.LN80-CARD64_DivMod		# line 1019, column 16
	movl	-108(%ebp),%ecx
	movl	-108(%ebp),%eax
	movl	-24(%ebp,%eax,4),%eax
	movl	-156(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,-88(%ebp,%ecx,4) 
.LN81:
	.stabn  68,0,1022,.LN81-CARD64_DivMod		# line 1022, column 5
	movl	-108(%ebp),%eax
 	subl	-112(%ebp),%eax 
	movl	%eax,-192(%ebp) 
	cmpl	$0,-192(%ebp)
	jb	.Lab37
	movl	$0,-124(%ebp) 
	movl	-192(%ebp),%eax
	movl	%eax,-196(%ebp) 
.Lab38:
.LN82:
	.stabn  68,0,1023,.LN82-CARD64_DivMod		# line 1023, column 9
	movl	-108(%ebp),%eax
 	subl	-112(%ebp),%eax 
 	subl	-124(%ebp),%eax 
	movl	%eax,-120(%ebp) 
.LN83:
	.stabn  68,0,1026,.LN83-CARD64_DivMod		# line 1026, column 11
	movl	-112(%ebp),%eax
 	addl	-120(%ebp),%eax 
	movl	-88(%ebp,%eax,4),%ebx
	shll	$16, %ebx 
	movl	-112(%ebp),%eax
 	addl	-120(%ebp),%eax 
 	addl	-92(%ebp,%eax,4),%ebx 
	movl	%ebx,-136(%ebp) 
.LN84:
	.stabn  68,0,1027,.LN84-CARD64_DivMod		# line 1027, column 12
	movl	-136(%ebp),%ecx
	movl	-112(%ebp),%eax
	movl	-108(%ebp,%eax,4),%ebx
 	movl	%ecx, %eax
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,-128(%ebp) 
.LN85:
	.stabn  68,0,1028,.LN85-CARD64_DivMod		# line 1028, column 12
	movl	-136(%ebp),%ecx
	movl	-112(%ebp),%eax
	movl	-108(%ebp,%eax,4),%ebx
 	movl	%ecx, %eax
	xorl	%edx,%edx
	divl	%ebx
	movl	%edx,-132(%ebp) 
.LN86:
	.stabn  68,0,1029,.LN86-CARD64_DivMod		# line 1029, column 12
	movb	$0,-161(%ebp) 
	jmp	.Lab39
.Lab40:
.LN87:
	.stabn  68,0,1032,.LN87-CARD64_DivMod		# line 1032, column 9
	cmpl	$65536,-128(%ebp)
	jae	.Lab43
.Lab45:
	movl	-112(%ebp),%eax
	movl	-112(%ebp,%eax,4),%ecx
	imull	-128(%ebp),%ecx 
	movl	-132(%ebp),%ebx
	shll	$16, %ebx 
	movl	-112(%ebp),%eax
 	addl	-120(%ebp),%eax 
 	addl	-96(%ebp,%eax,4),%ebx 
	cmpl	%ebx,%ecx
	jbe	.Lab44
.Lab43:
.LN88:
	.stabn  68,0,1034,.LN88-CARD64_DivMod		# line 1034, column 16
	decl	-128(%ebp)
.LN89:
	.stabn  68,0,1035,.LN89-CARD64_DivMod		# line 1035, column 16
	movl	-112(%ebp),%eax
	movl	-108(%ebp,%eax,4),%eax
 	addl	-132(%ebp),%eax 
	movl	%eax,-132(%ebp) 
.LN90:
	.stabn  68,0,1036,.LN90-CARD64_DivMod		# line 1036, column 16
	cmpl	$65536,-132(%ebp)
	setae	%al
	movb	%al,-161(%ebp) 
	jmp	.Lab42
.Lab44:
.LN91:
	.stabn  68,0,1038,.LN91-CARD64_DivMod		# line 1038, column 16
	movb	$1,-161(%ebp) 
.Lab42:
.Lab39:
.LN92:
	.stabn  68,0,1030,.LN92-CARD64_DivMod		# line 1030, column 13
	cmpb	$0,-161(%ebp)
	je	.Lab40
.Lab41:
.LN93:
	.stabn  68,0,1043,.LN93-CARD64_DivMod		# line 1043, column 13
	movl	$0,-144(%ebp) 
.LN94:
	.stabn  68,0,1044,.LN94-CARD64_DivMod		# line 1044, column 14
	movl	$0,-148(%ebp) 
.LN95:
	.stabn  68,0,1045,.LN95-CARD64_DivMod		# line 1045, column 7
	movl	-112(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-200(%ebp) 
	cmpl	$0,-200(%ebp)
	jb	.Lab46
	movl	$0,-116(%ebp) 
	movl	-200(%ebp),%eax
	movl	%eax,-204(%ebp) 
.Lab47:
.LN96:
	.stabn  68,0,1046,.LN96-CARD64_DivMod		# line 1046, column 14
	movl	-116(%ebp),%eax
	movl	-104(%ebp,%eax,4),%eax
	imull	-128(%ebp),%eax 
 	addl	-144(%ebp),%eax 
	movl	%eax,-140(%ebp) 
.LN97:
	.stabn  68,0,1047,.LN97-CARD64_DivMod		# line 1047, column 15
	movl	-140(%ebp),%eax
	shrl	$16, %eax 
	movl	%eax,-144(%ebp) 
.LN98:
	.stabn  68,0,1048,.LN98-CARD64_DivMod		# line 1048, column 14
	movl	-140(%ebp),%eax
	andl	$65535, %eax 
 	addl	-148(%ebp),%eax 
	movl	%eax,-140(%ebp) 
.LN99:
	.stabn  68,0,1049,.LN99-CARD64_DivMod		# line 1049, column 9
	movl	-120(%ebp),%eax
 	addl	-116(%ebp),%eax 
	movl	-88(%ebp,%eax,4),%eax
	cmpl	-140(%ebp),%eax
	jb	.Lab50
.Lab49:
.LN100:
	.stabn  68,0,1050,.LN100-CARD64_DivMod		# line 1050, column 19
	movl	-120(%ebp),%ebx
 	addl	-116(%ebp),%ebx 
	movl	-120(%ebp),%eax
 	addl	-116(%ebp),%eax 
	movl	-88(%ebp,%eax,4),%eax
 	subl	-140(%ebp),%eax 
	movl	%eax,-88(%ebp,%ebx,4) 
.LN101:
	.stabn  68,0,1051,.LN101-CARD64_DivMod		# line 1051, column 18
	movl	$0,-148(%ebp) 
	jmp	.Lab48
.Lab50:
.LN102:
	.stabn  68,0,1053,.LN102-CARD64_DivMod		# line 1053, column 19
	movl	-120(%ebp),%ecx
 	addl	-116(%ebp),%ecx 
	movl	-120(%ebp),%ebx
 	addl	-116(%ebp),%ebx 
	movl	$65536,%eax
 	addl	-88(%ebp,%ebx,4),%eax 
 	subl	-140(%ebp),%eax 
	movl	%eax,-88(%ebp,%ecx,4) 
.LN103:
	.stabn  68,0,1054,.LN103-CARD64_DivMod		# line 1054, column 18
	movl	$1,-148(%ebp) 
.Lab48:
.LN104:
	.stabn  68,0,1045,.LN104-CARD64_DivMod		# line 1045, column 7
	movl	-116(%ebp),%eax
	cmpl	-204(%ebp),%eax
	jae	.Lab46
	incl	-116(%ebp) 
	jmp	.Lab47
.Lab46:
.LN105:
	.stabn  68,0,1058,.LN105-CARD64_DivMod		# line 1058, column 12
	movl	-148(%ebp),%eax
 	addl	-144(%ebp),%eax 
	movl	%eax,-140(%ebp) 
.LN106:
	.stabn  68,0,1059,.LN106-CARD64_DivMod		# line 1059, column 7
	movl	-112(%ebp),%eax
 	addl	-120(%ebp),%eax 
	movl	-88(%ebp,%eax,4),%eax
	cmpl	-140(%ebp),%eax
	jb	.Lab53
.Lab52:
.LN107:
	.stabn  68,0,1060,.LN107-CARD64_DivMod		# line 1060, column 22
	movl	-112(%ebp),%ebx
 	addl	-120(%ebp),%ebx 
	movl	-112(%ebp),%eax
 	addl	-120(%ebp),%eax 
	movl	-88(%ebp,%eax,4),%eax
 	subl	-140(%ebp),%eax 
	movl	%eax,-88(%ebp,%ebx,4) 
.LN108:
	.stabn  68,0,1061,.LN108-CARD64_DivMod		# line 1061, column 16
	movl	$0,-148(%ebp) 
	jmp	.Lab51
.Lab53:
.LN109:
	.stabn  68,0,1063,.LN109-CARD64_DivMod		# line 1063, column 22
	movl	-112(%ebp),%ecx
 	addl	-120(%ebp),%ecx 
	movl	-112(%ebp),%ebx
 	addl	-120(%ebp),%ebx 
	movl	$65536,%eax
 	addl	-88(%ebp,%ebx,4),%eax 
 	subl	-140(%ebp),%eax 
	movl	%eax,-88(%ebp,%ecx,4) 
.LN110:
	.stabn  68,0,1064,.LN110-CARD64_DivMod		# line 1064, column 16
	movl	$1,-148(%ebp) 
.Lab51:
.LN111:
	.stabn  68,0,1070,.LN111-CARD64_DivMod		# line 1070, column 7
	cmpl	$1,-148(%ebp)
	jne	.Lab54
.Lab55:
.LN112:
	.stabn  68,0,1071,.LN112-CARD64_DivMod		# line 1071, column 14
	decl	-128(%ebp)
.LN113:
	.stabn  68,0,1072,.LN113-CARD64_DivMod		# line 1072, column 15
	movl	$0,-144(%ebp) 
.LN114:
	.stabn  68,0,1073,.LN114-CARD64_DivMod		# line 1073, column 9
	movl	-112(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-208(%ebp) 
	cmpl	$0,-208(%ebp)
	jb	.Lab56
	movl	$0,-116(%ebp) 
	movl	-208(%ebp),%eax
	movl	%eax,-212(%ebp) 
.Lab57:
.LN115:
	.stabn  68,0,1074,.LN115-CARD64_DivMod		# line 1074, column 15
	movl	-120(%ebp),%ebx
 	addl	-116(%ebp),%ebx 
	movl	-116(%ebp),%eax
	movl	-104(%ebp,%eax,4),%eax
 	addl	-88(%ebp,%ebx,4),%eax 
 	addl	-144(%ebp),%eax 
	movl	%eax,-136(%ebp) 
.LN116:
	.stabn  68,0,1075,.LN116-CARD64_DivMod		# line 1075, column 19
	movl	-120(%ebp),%ebx
 	addl	-116(%ebp),%ebx 
	movl	-136(%ebp),%eax
	andl	$65535, %eax 
	movl	%eax,-88(%ebp,%ebx,4) 
.LN117:
	.stabn  68,0,1076,.LN117-CARD64_DivMod		# line 1076, column 17
	movl	-136(%ebp),%eax
	shrl	$16, %eax 
	movl	%eax,-144(%ebp) 
.LN118:
	.stabn  68,0,1073,.LN118-CARD64_DivMod		# line 1073, column 9
	movl	-116(%ebp),%eax
	cmpl	-212(%ebp),%eax
	jae	.Lab56
	incl	-116(%ebp) 
	jmp	.Lab57
.Lab56:
.LN119:
	.stabn  68,0,1078,.LN119-CARD64_DivMod		# line 1078, column 22
	movl	-112(%ebp),%ecx
 	addl	-120(%ebp),%ecx 
	movl	-112(%ebp),%ebx
 	addl	-120(%ebp),%ebx 
	movl	-144(%ebp),%eax
 	addl	-88(%ebp,%ebx,4),%eax 
	andl	$65535, %eax 
	movl	%eax,-88(%ebp,%ecx,4) 
.Lab54:
.LN120:
	.stabn  68,0,1081,.LN120-CARD64_DivMod		# line 1081, column 12
	movl	-120(%ebp),%ebx
	movl	-128(%ebp),%eax
	movl	%eax,-52(%ebp,%ebx,4) 
.LN121:
	.stabn  68,0,1022,.LN121-CARD64_DivMod		# line 1022, column 5
	movl	-124(%ebp),%eax
	cmpl	-196(%ebp),%eax
	jae	.Lab37
	incl	-124(%ebp) 
	jmp	.Lab38
.Lab37:
.LN122:
	.stabn  68,0,1085,.LN122-CARD64_DivMod		# line 1085, column 5
	movl	-112(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-216(%ebp) 
	cmpl	$0,-216(%ebp)
	jb	.Lab58
	movl	$0,-116(%ebp) 
	movl	-216(%ebp),%eax
	movl	%eax,-220(%ebp) 
.Lab59:
.LN123:
	.stabn  68,0,1086,.LN123-CARD64_DivMod		# line 1086, column 12
	movl	-116(%ebp),%esi
	movl	-116(%ebp),%eax
	movl	-88(%ebp,%eax,4),%eax
	movl	-152(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
 	movl	%eax, %ecx
	movl	-116(%ebp),%eax
	movl	-84(%ebp,%eax,4),%eax
	movl	-152(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	imull	-156(%ebp),%edx 
 	addl	%ecx,%edx 
	movl	%edx,-68(%ebp,%esi,4) 
.LN124:
	.stabn  68,0,1085,.LN124-CARD64_DivMod		# line 1085, column 5
	movl	-116(%ebp),%eax
	cmpl	-220(%ebp),%eax
	jae	.Lab58
	incl	-116(%ebp) 
	jmp	.Lab59
.Lab58:
.Lab25:
.LN125:
	.stabn  68,0,1091,.LN125-CARD64_DivMod		# line 1091, column 16
	movl	24(%ebp),%ebx
	movl	-48(%ebp),%eax
	shll	$16, %eax 
 	addl	-52(%ebp),%eax 
	movl	%eax,4(%ebx) 
.LN126:
	.stabn  68,0,1092,.LN126-CARD64_DivMod		# line 1092, column 17
	movl	24(%ebp),%ebx
	movl	-40(%ebp),%eax
	shll	$16, %eax 
 	addl	-44(%ebp),%eax 
	movl	%eax,(%ebx) 
.LN127:
	.stabn  68,0,1093,.LN127-CARD64_DivMod		# line 1093, column 15
	movl	28(%ebp),%ebx
	movl	-64(%ebp),%eax
	shll	$16, %eax 
 	addl	-68(%ebp),%eax 
	movl	%eax,4(%ebx) 
.LN128:
	.stabn  68,0,1094,.LN128-CARD64_DivMod		# line 1094, column 16
	movl	28(%ebp),%ebx
	movl	-56(%ebp),%eax
	shll	$16, %eax 
 	addl	-60(%ebp),%eax 
	movl	%eax,(%ebx) 
.LN129:
	.stabn  68,0,1095,.LN129-CARD64_DivMod		# line 1095, column 0
.LBE3:
	leave
	ret
	.Lab11 = 220
	.stabs "done:1",128,0,1,-161
	.stabs "vTop:4",128,0,4,-160
	.stabs "divS:4",128,0,4,-156
	.stabs "mulS:4",128,0,4,-152
	.stabs "borrow:4",128,0,4,-148
	.stabs "carry:4",128,0,4,-144
	.stabs "prod:4",128,0,4,-140
	.stabs "cur:4",128,0,4,-136
	.stabs "rhat:4",128,0,4,-132
	.stabs "qhat:4",128,0,4,-128
	.stabs "k:4",128,0,4,-124
	.stabs "j:4",128,0,4,-120
	.stabs "i:4",128,0,4,-116
	.stabs "denLen:4",128,0,4,-112
	.stabs "numLen:4",128,0,4,-108
	.stabs "vn:23=ar4;0;3;4",128,0,16,-104
	.stabs "un:24=ar4;0;4;4",128,0,20,-88
	.stabs "r:25=ar4;0;3;4",128,0,16,-68
	.stabs "q:25",128,0,16,-52
	.stabs "v:25",128,0,16,-36
	.stabs "u:25",128,0,16,-20
	.stabs "Base:c=i65536",128,0,0,0
	.stabs "rem:v19",160,0,8,28
	.stabs "quot:v19",160,0,8,24
	.stabs "m:p19",160,0,8,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB3-CARD64_DivMod
	.stabn 224,0,0,.LBE3-CARD64_DivMod
	.stabs "CARD64_CrossProdMul:F16",36,0,0,CARD64_CrossProdMul
	.align 4
CARD64_CrossProdMul:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab60, %esp
.LN130:
	.stabn  68,0,894,.LN130-CARD64_CrossProdMul		# line 894, column 1
.LBB4:
.LN131:
	.stabn  68,0,895,.LN131-CARD64_CrossProdMul		# line 895, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_prodOverflows
	addl	$16, %esp
	cmpb	$0,%al
	je	.Lab61
.Lab62:
.LN132:
	.stabn  68,0,896,.LN132-CARD64_CrossProdMul		# line 896, column 10
	movl	28(%ebp),%eax
	movb	$2,(%eax) 
.LN133:
	.stabn  68,0,897,.LN133-CARD64_CrossProdMul		# line 897, column 5
	leave
	ret
.Lab61:
.LN134:
	.stabn  68,0,900,.LN134-CARD64_CrossProdMul		# line 900, column 10
	movl	16(%ebp),%eax
	imull	12(%ebp),%eax 
	movl	%eax,-8(%ebp) 
.LN135:
	.stabn  68,0,901,.LN135-CARD64_CrossProdMul		# line 901, column 10
	movl	20(%ebp),%eax
	imull	8(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.LN136:
	.stabn  68,0,902,.LN136-CARD64_CrossProdMul		# line 902, column 3
	leal	-24(%ebp),%eax
	pushl	%eax
	pushl	20(%ebp)
	pushl	12(%ebp)
	call	CARD64_CrossProdMulLC
	addl	$12, %esp
.LN137:
	.stabn  68,0,904,.LN137-CARD64_CrossProdMul		# line 904, column 3
	movl	$-1,%eax
 	subl	-24(%ebp),%eax 
	cmpl	-8(%ebp),%eax
	jae	.Lab63
.Lab64:
.LN138:
	.stabn  68,0,905,.LN138-CARD64_CrossProdMul		# line 905, column 10
	movl	28(%ebp),%eax
	movb	$2,(%eax) 
.LN139:
	.stabn  68,0,906,.LN139-CARD64_CrossProdMul		# line 906, column 5
	leave
	ret
.Lab63:
.LN140:
	.stabn  68,0,908,.LN140-CARD64_CrossProdMul		# line 908, column 11
	movl	-8(%ebp),%eax
 	addl	-24(%ebp),%eax 
	movl	%eax,-16(%ebp) 
.LN141:
	.stabn  68,0,910,.LN141-CARD64_CrossProdMul		# line 910, column 3
	movl	$-1,%eax
 	subl	-16(%ebp),%eax 
	cmpl	-12(%ebp),%eax
	jae	.Lab65
.Lab66:
.LN142:
	.stabn  68,0,911,.LN142-CARD64_CrossProdMul		# line 911, column 10
	movl	28(%ebp),%eax
	movb	$2,(%eax) 
.LN143:
	.stabn  68,0,912,.LN143-CARD64_CrossProdMul		# line 912, column 5
	leave
	ret
.Lab65:
.LN144:
	.stabn  68,0,914,.LN144-CARD64_CrossProdMul		# line 914, column 11
	movl	-12(%ebp),%eax
 	addl	-16(%ebp),%eax 
	movl	%eax,-16(%ebp) 
.LN145:
	.stabn  68,0,916,.LN145-CARD64_CrossProdMul		# line 916, column 16
	movl	24(%ebp),%ebx
	movl	-20(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN146:
	.stabn  68,0,917,.LN146-CARD64_CrossProdMul		# line 917, column 16
	movl	24(%ebp),%ebx
	movl	-16(%ebp),%eax
	movl	%eax,(%ebx) 
.LN147:
	.stabn  68,0,918,.LN147-CARD64_CrossProdMul		# line 918, column 16
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN148:
	.stabn  68,0,919,.LN148-CARD64_CrossProdMul		# line 919, column 0
.LBE4:
	leave
	ret
	.Lab60 = 24
	.stabs "prodLL:19",128,0,8,-24
	.stabs "resHigh:4",128,0,4,-16
	.stabs "prodHL:4",128,0,4,-12
	.stabs "prodLH:4",128,0,4,-8
	.stabs "stat:v20",160,0,1,28
	.stabs "res:v19",160,0,8,24
	.stabs "m:p19",160,0,8,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB4-CARD64_CrossProdMul
	.stabn 224,0,0,.LBE4-CARD64_CrossProdMul
	.stabs "CARD64_CrossProdMulLC:F16",36,0,0,CARD64_CrossProdMulLC
	.align 4
CARD64_CrossProdMulLC:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab67, %esp
.LN149:
	.stabn  68,0,852,.LN149-CARD64_CrossProdMulLC		# line 852, column 1
.LBB5:
.LN150:
	.stabn  68,0,854,.LN150-CARD64_CrossProdMulLC		# line 854, column 9
	movl	8(%ebp),%eax
	andl	$65535, %eax 
	movl	%eax,-16(%ebp) 
.LN151:
	.stabn  68,0,855,.LN151-CARD64_CrossProdMulLC		# line 855, column 9
	movl	8(%ebp),%eax
	shrl	$16, %eax 
	movl	%eax,-20(%ebp) 
.LN152:
	.stabn  68,0,856,.LN152-CARD64_CrossProdMulLC		# line 856, column 9
	movl	12(%ebp),%eax
	andl	$65535, %eax 
	movl	%eax,-24(%ebp) 
.LN153:
	.stabn  68,0,857,.LN153-CARD64_CrossProdMulLC		# line 857, column 9
	movl	12(%ebp),%eax
	shrl	$16, %eax 
	movl	%eax,-28(%ebp) 
.LN154:
	.stabn  68,0,860,.LN154-CARD64_CrossProdMulLC		# line 860, column 10
	movl	-24(%ebp),%eax
	imull	-16(%ebp),%eax 
	movl	%eax,-32(%ebp) 
.LN155:
	.stabn  68,0,861,.LN155-CARD64_CrossProdMulLC		# line 861, column 10
	movl	-28(%ebp),%eax
	imull	-16(%ebp),%eax 
	movl	%eax,-36(%ebp) 
.LN156:
	.stabn  68,0,862,.LN156-CARD64_CrossProdMulLC		# line 862, column 10
	movl	-24(%ebp),%eax
	imull	-20(%ebp),%eax 
	movl	%eax,-40(%ebp) 
.LN157:
	.stabn  68,0,863,.LN157-CARD64_CrossProdMulLC		# line 863, column 10
	movl	-28(%ebp),%eax
	imull	-20(%ebp),%eax 
	movl	%eax,-44(%ebp) 
.LN158:
	.stabn  68,0,866,.LN158-CARD64_CrossProdMulLC		# line 866, column 16
	movl	-40(%ebp),%eax
 	addl	-36(%ebp),%eax 
	movl	%eax,-8(%ebp) 
.LN159:
	.stabn  68,0,867,.LN159-CARD64_CrossProdMulLC		# line 867, column 3
	movl	-8(%ebp),%eax
	cmpl	-36(%ebp),%eax
	jae	.Lab70
.Lab69:
.LN160:
	.stabn  68,0,868,.LN160-CARD64_CrossProdMulLC		# line 868, column 11
	movl	$65536,-12(%ebp) 
	jmp	.Lab68
.Lab70:
.LN161:
	.stabn  68,0,870,.LN161-CARD64_CrossProdMulLC		# line 870, column 11
	movl	$0,-12(%ebp) 
.Lab68:
.LN162:
	.stabn  68,0,874,.LN162-CARD64_CrossProdMulLC		# line 874, column 15
	movl	16(%ebp),%ebx
	movl	-8(%ebp),%eax
	andl	$65535, %eax 
	shll	$16, %eax 
 	addl	-32(%ebp),%eax 
	movl	%eax,4(%ebx) 
.LN163:
	.stabn  68,0,875,.LN163-CARD64_CrossProdMulLC		# line 875, column 3
	movl	16(%ebp),%eax
	movl	4(%eax),%eax
	cmpl	-32(%ebp),%eax
	jae	.Lab71
.Lab72:
.LN164:
	.stabn  68,0,876,.LN164-CARD64_CrossProdMulLC		# line 876, column 11
	incl	-12(%ebp)
.Lab71:
.LN165:
	.stabn  68,0,879,.LN165-CARD64_CrossProdMulLC		# line 879, column 16
	movl	16(%ebp),%ebx
	movl	-8(%ebp),%eax
	shrl	$16, %eax 
 	addl	-44(%ebp),%eax 
 	addl	-12(%ebp),%eax 
	movl	%eax,(%ebx) 
.LN166:
	.stabn  68,0,880,.LN166-CARD64_CrossProdMulLC		# line 880, column 0
.LBE5:
	leave
	ret
	.Lab67 = 44
	.stabs "prodHH:4",128,0,4,-44
	.stabs "prodHL:4",128,0,4,-40
	.stabs "prodLH:4",128,0,4,-36
	.stabs "prodLL:4",128,0,4,-32
	.stabs "mHigh:4",128,0,4,-28
	.stabs "mLow:4",128,0,4,-24
	.stabs "nHigh:4",128,0,4,-20
	.stabs "nLow:4",128,0,4,-16
	.stabs "carry:4",128,0,4,-12
	.stabs "sumOfLHandHL:4",128,0,4,-8
	.stabs "res:v19",160,0,8,16
	.stabs "m:p4",160,0,4,12
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB5-CARD64_CrossProdMulLC
	.stabn 224,0,0,.LBE5-CARD64_CrossProdMulLC
	.stabs "CARD64_prodOverflows:F1",36,0,0,CARD64_prodOverflows
	.align 4
CARD64_prodOverflows:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab73, %esp
.LN167:
	.stabn  68,0,822,.LN167-CARD64_prodOverflows		# line 822, column 1
.LBB6:
.LN168:
	.stabn  68,0,824,.LN168-CARD64_prodOverflows		# line 824, column 3
	cmpl	$0,8(%ebp)
	je	.Lab74
.Lab76:
	cmpl	$0,16(%ebp)
	je	.Lab74
.Lab75:
.LN169:
	.stabn  68,0,825,.LN169-CARD64_prodOverflows		# line 825, column 5
	movb	$1,%al
	leave
	ret
.Lab74:
.LN170:
	.stabn  68,0,828,.LN170-CARD64_prodOverflows		# line 828, column 3
	cmpl	$0,16(%ebp)
	je	.Lab77
.Lab79:
	movl	$-1,%eax
	movl	16(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	cmpl	%eax,12(%ebp)
	jbe	.Lab77
.Lab78:
.LN171:
	.stabn  68,0,829,.LN171-CARD64_prodOverflows		# line 829, column 5
	movb	$1,%al
	leave
	ret
.Lab77:
.LN172:
	.stabn  68,0,832,.LN172-CARD64_prodOverflows		# line 832, column 3
	cmpl	$0,8(%ebp)
	je	.Lab80
.Lab82:
	movl	$-1,%eax
	movl	8(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	cmpl	%eax,20(%ebp)
	jbe	.Lab80
.Lab81:
.LN173:
	.stabn  68,0,833,.LN173-CARD64_prodOverflows		# line 833, column 5
	movb	$1,%al
	leave
	ret
.Lab80:
.LN174:
	.stabn  68,0,836,.LN174-CARD64_prodOverflows		# line 836, column 3
	movb	$0,%al
	leave
	ret
.LN175:
	.stabn  68,0,837,.LN175-CARD64_prodOverflows		# line 837, column 0
	call	ReturnErr_
.LBE6:
	leave
	ret
	.Lab73 = 4
	.stabs "m:p19",160,0,8,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB6-CARD64_prodOverflows
	.stabn 224,0,0,.LBE6-CARD64_prodOverflows
	.stabs "CARD64_prodOverflowsLC:F1",36,0,0,CARD64_prodOverflowsLC
	.align 4
CARD64_prodOverflowsLC:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab83, %esp
.LN176:
	.stabn  68,0,806,.LN176-CARD64_prodOverflowsLC		# line 806, column 1
.LBB7:
.LN177:
	.stabn  68,0,807,.LN177-CARD64_prodOverflowsLC		# line 807, column 3
	cmpl	$0,8(%ebp)
	je	.Lab85
.Lab86:
	cmpl	$0,12(%ebp)
	jne	.Lab84
.Lab85:
.LN178:
	.stabn  68,0,808,.LN178-CARD64_prodOverflowsLC		# line 808, column 5
	movb	$0,%al
	leave
	ret
.Lab84:
.LN179:
	.stabn  68,0,811,.LN179-CARD64_prodOverflowsLC		# line 811, column 3
	movl	$-1,%eax
	movl	12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	cmpl	%eax,8(%ebp)
	seta	%al
	leave
	ret
.LN180:
	.stabn  68,0,812,.LN180-CARD64_prodOverflowsLC		# line 812, column 0
	call	ReturnErr_
.LBE7:
	leave
	ret
	.Lab83 = 4
	.stabs "m:p4",160,0,4,12
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB7-CARD64_prodOverflowsLC
	.stabn 224,0,0,.LBE7-CARD64_prodOverflowsLC
	.stabs "CARD64_sumOverflows:F1",36,0,0,CARD64_sumOverflows
	.align 4
CARD64_sumOverflows:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab87, %esp
.LN181:
	.stabn  68,0,792,.LN181-CARD64_sumOverflows		# line 792, column 1
.LBB8:
.LN182:
	.stabn  68,0,793,.LN182-CARD64_sumOverflows		# line 793, column 3
	leal	-24(%ebp),%eax
	pushl	%eax
	call	CARD64_SetMax
	addl	$4, %esp
.LN183:
	.stabn  68,0,794,.LN183-CARD64_sumOverflows		# line 794, column 3
	leal	-5(%ebp),%eax
	pushl	%eax
	leal	-16(%ebp),%eax
	pushl	%eax
	leal	16(%ebp),%esi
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
	call	CARD64_Sub
	addl	$24, %esp
.LN184:
	.stabn  68,0,795,.LN184-CARD64_sumOverflows		# line 795, column 3
	leal	-16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_gt
	addl	$16, %esp
	leave
	ret
.LN185:
	.stabn  68,0,796,.LN185-CARD64_sumOverflows		# line 796, column 0
	call	ReturnErr_
.LBE8:
	leave
	ret
	.Lab87 = 24
	.stabs "maxCard64:19",128,0,8,-24
	.stabs "diff:19",128,0,8,-16
	.stabs "ignore:20",128,0,1,-5
	.stabs "m:p19",160,0,8,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB8-CARD64_sumOverflows
	.stabn 224,0,0,.LBE8-CARD64_sumOverflows
	.stabs "CARD64_sumOverflowsLC:F1",36,0,0,CARD64_sumOverflowsLC
	.align 4
CARD64_sumOverflowsLC:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab88, %esp
.LN186:
	.stabn  68,0,777,.LN186-CARD64_sumOverflowsLC		# line 777, column 1
.LBB9:
.LN187:
	.stabn  68,0,778,.LN187-CARD64_sumOverflowsLC		# line 778, column 3
	movl	$-1,%eax
 	subl	12(%ebp),%eax 
	cmpl	%eax,8(%ebp)
	seta	%al
	leave
	ret
.LN188:
	.stabn  68,0,779,.LN188-CARD64_sumOverflowsLC		# line 779, column 0
	call	ReturnErr_
.LBE9:
	leave
	ret
	.Lab88 = 4
	.stabs "m:p4",160,0,4,12
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB9-CARD64_sumOverflowsLC
	.stabn 224,0,0,.LBE9-CARD64_sumOverflowsLC
	.stabs "CARD64_TwosComplement:F16",36,0,0,CARD64_TwosComplement
	.align 4
CARD64_TwosComplement:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab89, %esp
.LN189:
	.stabn  68,0,751,.LN189-CARD64_TwosComplement		# line 751, column 1
.LBB10:
.LN190:
	.stabn  68,0,752,.LN190-CARD64_TwosComplement		# line 752, column 3
	cmpl	$-2147483648,8(%ebp)
	jne	.Lab90
.Lab92:
	cmpl	$0,12(%ebp)
	jne	.Lab90
.Lab91:
.LN191:
	.stabn  68,0,753,.LN191-CARD64_TwosComplement		# line 753, column 10
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN192:
	.stabn  68,0,754,.LN192-CARD64_TwosComplement		# line 754, column 5
	leave
	ret
.Lab90:
.LN193:
	.stabn  68,0,757,.LN193-CARD64_TwosComplement		# line 757, column 16
	movl	16(%ebp),%ebx
	movl	$-1,%eax
 	subl	8(%ebp),%eax 
	movl	%eax,(%ebx) 
.LN194:
	.stabn  68,0,758,.LN194-CARD64_TwosComplement		# line 758, column 16
	movl	16(%ebp),%ebx
	movl	$-1,%eax
 	subl	12(%ebp),%eax 
	movl	%eax,4(%ebx) 
.LN195:
	.stabn  68,0,760,.LN195-CARD64_TwosComplement		# line 760, column 3
	movl	16(%ebp),%eax
	cmpl	$-1,4(%eax)
	jne	.Lab95
.Lab94:
.LN196:
	.stabn  68,0,761,.LN196-CARD64_TwosComplement		# line 761, column 17
	movl	16(%ebp),%eax
	movl	$0,4(%eax) 
.LN197:
	.stabn  68,0,762,.LN197-CARD64_TwosComplement		# line 762, column 5
	movl	16(%ebp),%eax
	incl	(%eax) 
	jmp	.Lab93
.Lab95:
.LN198:
	.stabn  68,0,764,.LN198-CARD64_TwosComplement		# line 764, column 5
	movl	16(%ebp),%eax
	incl	4(%eax) 
.Lab93:
.LN199:
	.stabn  68,0,766,.LN199-CARD64_TwosComplement		# line 766, column 8
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.LN200:
	.stabn  68,0,767,.LN200-CARD64_TwosComplement		# line 767, column 0
.LBE10:
	leave
	ret
	.Lab89 = 4
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v19",160,0,8,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB10-CARD64_TwosComplement
	.stabn 224,0,0,.LBE10-CARD64_TwosComplement
	.stabs "CARD64_Shr:F16",36,0,0,CARD64_Shr
	.align 4
CARD64_Shr:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab96, %esp
.LN201:
	.stabn  68,0,716,.LN201-CARD64_Shr		# line 716, column 1
.LBB11:
.LN202:
	.stabn  68,0,717,.LN202-CARD64_Shr		# line 717, column 3
	cmpl	$0,16(%ebp)
	jne	.Lab99
.Lab98:
.LN203:
	.stabn  68,0,718,.LN203-CARD64_Shr		# line 718, column 9
	movl	20(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN204:
	.stabn  68,0,719,.LN204-CARD64_Shr		# line 719, column 5
	leave
	ret
	jmp	.Lab97
.Lab99:
.LN205:
	.stabn  68,0,720,.LN205-CARD64_Shr		# line 720, column 3
	cmpl	$64,16(%ebp)
	jb	.Lab102
.Lab101:
.LN206:
	.stabn  68,0,721,.LN206-CARD64_Shr		# line 721, column 18
	movl	20(%ebp),%eax
	movl	$0,(%eax) 
.LN207:
	.stabn  68,0,722,.LN207-CARD64_Shr		# line 722, column 17
	movl	20(%ebp),%eax
	movl	$0,4(%eax) 
.LN208:
	.stabn  68,0,723,.LN208-CARD64_Shr		# line 723, column 5
	leave
	ret
	jmp	.Lab100
.Lab102:
.LN209:
	.stabn  68,0,724,.LN209-CARD64_Shr		# line 724, column 3
	cmpl	$32,16(%ebp)
	jb	.Lab105
.Lab104:
.LN210:
	.stabn  68,0,725,.LN210-CARD64_Shr		# line 725, column 18
	movl	20(%ebp),%eax
	movl	$0,(%eax) 
.LN211:
	.stabn  68,0,726,.LN211-CARD64_Shr		# line 726, column 10
	movl	16(%ebp),%eax
	movl	CARD64_s - 252(,%eax,8),%eax
	movl	%eax,-8(%ebp) 
.LN212:
	.stabn  68,0,727,.LN212-CARD64_Shr		# line 727, column 17
	movl	20(%ebp),%ecx
	movl	8(%ebp),%eax
	movl	-8(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,4(%ecx) 
.LN213:
	.stabn  68,0,728,.LN213-CARD64_Shr		# line 728, column 5
	leave
	ret
	jmp	.Lab103
.Lab105:
.LN214:
	.stabn  68,0,730,.LN214-CARD64_Shr		# line 730, column 10
	movl	16(%ebp),%eax
	movl	CARD64_s + 4(,%eax,8),%eax
	movl	%eax,-8(%ebp) 
.LN215:
	.stabn  68,0,731,.LN215-CARD64_Shr		# line 731, column 12
	movl	$32,%eax
 	subl	16(%ebp),%eax 
	movl	CARD64_s + 4(,%eax,8),%eax
	movl	%eax,-12(%ebp) 
.LN216:
	.stabn  68,0,732,.LN216-CARD64_Shr		# line 732, column 15
	movl	8(%ebp),%eax
	movl	-8(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%edx,-16(%ebp) 
.LN217:
	.stabn  68,0,733,.LN217-CARD64_Shr		# line 733, column 18
	movl	20(%ebp),%ecx
	movl	8(%ebp),%eax
	movl	-8(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,(%ecx) 
.LN218:
	.stabn  68,0,734,.LN218-CARD64_Shr		# line 734, column 17
	movl	20(%ebp),%ecx
	movl	12(%ebp),%eax
	movl	-8(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
 	movl	%eax, %ebx
	movl	-12(%ebp),%eax
	imull	-16(%ebp),%eax 
 	addl	%ebx,%eax 
	movl	%eax,4(%ecx) 
.LN219:
	.stabn  68,0,735,.LN219-CARD64_Shr		# line 735, column 5
	leave
	ret
.Lab103:
.Lab100:
.Lab97:
.LN220:
	.stabn  68,0,736,.LN220-CARD64_Shr		# line 736, column 0
.LBE11:
	leave
	ret
	.Lab96 = 16
	.stabs "carryBits:4",128,0,4,-16
	.stabs "powInv:4",128,0,4,-12
	.stabs "powS:4",128,0,4,-8
	.stabs "res:v19",160,0,8,20
	.stabs "shift:p4",160,0,4,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB11-CARD64_Shr
	.stabn 224,0,0,.LBE11-CARD64_Shr
	.stabs "CARD64_Shl:F16",36,0,0,CARD64_Shl
	.align 4
CARD64_Shl:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab106, %esp
.LN221:
	.stabn  68,0,678,.LN221-CARD64_Shl		# line 678, column 1
.LBB12:
.LN222:
	.stabn  68,0,679,.LN222-CARD64_Shl		# line 679, column 3
	cmpl	$0,16(%ebp)
	jne	.Lab109
.Lab108:
.LN223:
	.stabn  68,0,680,.LN223-CARD64_Shl		# line 680, column 9
	movl	20(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN224:
	.stabn  68,0,681,.LN224-CARD64_Shl		# line 681, column 5
	leave
	ret
	jmp	.Lab107
.Lab109:
.LN225:
	.stabn  68,0,682,.LN225-CARD64_Shl		# line 682, column 3
	cmpl	$64,16(%ebp)
	jb	.Lab112
.Lab111:
.LN226:
	.stabn  68,0,683,.LN226-CARD64_Shl		# line 683, column 18
	movl	20(%ebp),%eax
	movl	$0,(%eax) 
.LN227:
	.stabn  68,0,684,.LN227-CARD64_Shl		# line 684, column 17
	movl	20(%ebp),%eax
	movl	$0,4(%eax) 
.LN228:
	.stabn  68,0,685,.LN228-CARD64_Shl		# line 685, column 5
	leave
	ret
	jmp	.Lab110
.Lab112:
.LN229:
	.stabn  68,0,686,.LN229-CARD64_Shl		# line 686, column 3
	cmpl	$32,16(%ebp)
	jne	.Lab115
.Lab114:
.LN230:
	.stabn  68,0,687,.LN230-CARD64_Shl		# line 687, column 18
	movl	20(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	%eax,(%ebx) 
.LN231:
	.stabn  68,0,688,.LN231-CARD64_Shl		# line 688, column 17
	movl	20(%ebp),%eax
	movl	$0,4(%eax) 
.LN232:
	.stabn  68,0,689,.LN232-CARD64_Shl		# line 689, column 5
	leave
	ret
	jmp	.Lab113
.Lab115:
.LN233:
	.stabn  68,0,690,.LN233-CARD64_Shl		# line 690, column 3
	cmpl	$32,16(%ebp)
	jbe	.Lab118
.Lab117:
.LN234:
	.stabn  68,0,691,.LN234-CARD64_Shl		# line 691, column 17
	movl	20(%ebp),%eax
	movl	$0,4(%eax) 
.LN235:
	.stabn  68,0,692,.LN235-CARD64_Shl		# line 692, column 10
	movl	16(%ebp),%eax
	movl	CARD64_s - 252(,%eax,8),%eax
	movl	%eax,-8(%ebp) 
.LN236:
	.stabn  68,0,693,.LN236-CARD64_Shl		# line 693, column 12
	movl	$64,%eax
 	subl	16(%ebp),%eax 
	movl	CARD64_s + 4(,%eax,8),%eax
	movl	%eax,-12(%ebp) 
.LN237:
	.stabn  68,0,694,.LN237-CARD64_Shl		# line 694, column 18
	movl	20(%ebp),%ecx
	movl	12(%ebp),%eax
	movl	-12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	imull	-8(%ebp),%edx 
	movl	%edx,(%ecx) 
.LN238:
	.stabn  68,0,695,.LN238-CARD64_Shl		# line 695, column 5
	leave
	ret
	jmp	.Lab116
.Lab118:
.LN239:
	.stabn  68,0,697,.LN239-CARD64_Shl		# line 697, column 10
	movl	16(%ebp),%eax
	movl	CARD64_s + 4(,%eax,8),%eax
	movl	%eax,-8(%ebp) 
.LN240:
	.stabn  68,0,698,.LN240-CARD64_Shl		# line 698, column 12
	movl	$32,%eax
 	subl	16(%ebp),%eax 
	movl	CARD64_s + 4(,%eax,8),%eax
	movl	%eax,-12(%ebp) 
.LN241:
	.stabn  68,0,699,.LN241-CARD64_Shl		# line 699, column 15
	movl	12(%ebp),%eax
	movl	-12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	movl	%eax,-16(%ebp) 
.LN242:
	.stabn  68,0,700,.LN242-CARD64_Shl		# line 700, column 17
	movl	20(%ebp),%ecx
	movl	12(%ebp),%eax
	movl	-12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	imull	-8(%ebp),%edx 
	movl	%edx,4(%ecx) 
.LN243:
	.stabn  68,0,701,.LN243-CARD64_Shl		# line 701, column 18
	movl	20(%ebp),%ecx
	movl	8(%ebp),%eax
	movl	-12(%ebp),%ebx
	xorl	%edx,%edx
	divl	%ebx
	imull	-8(%ebp),%edx 
 	addl	-16(%ebp),%edx 
	movl	%edx,(%ecx) 
.LN244:
	.stabn  68,0,702,.LN244-CARD64_Shl		# line 702, column 5
	leave
	ret
.Lab116:
.Lab113:
.Lab110:
.Lab107:
.LN245:
	.stabn  68,0,703,.LN245-CARD64_Shl		# line 703, column 0
.LBE12:
	leave
	ret
	.Lab106 = 16
	.stabs "carryBits:4",128,0,4,-16
	.stabs "powInv:4",128,0,4,-12
	.stabs "powS:4",128,0,4,-8
	.stabs "res:v19",160,0,8,20
	.stabs "shift:p4",160,0,4,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB12-CARD64_Shl
	.stabn 224,0,0,.LBE12-CARD64_Shl
	.stabs "CARD64_Log10:F16",36,0,0,CARD64_Log10
	.align 4
CARD64_Log10:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab119, %esp
.LN246:
	.stabn  68,0,646,.LN246-CARD64_Log10		# line 646, column 1
.LBB13:
.LN247:
	.stabn  68,0,647,.LN247-CARD64_Log10		# line 647, column 3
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
	je	.Lab120
.Lab121:
.LN248:
	.stabn  68,0,648,.LN248-CARD64_Log10		# line 648, column 10
	movl	20(%ebp),%eax
	movb	$3,(%eax) 
.LN249:
	.stabn  68,0,649,.LN249-CARD64_Log10		# line 649, column 5
	leave
	ret
.Lab120:
.LN250:
	.stabn  68,0,653,.LN250-CARD64_Log10		# line 653, column 3
	leal	-5(%ebp),%eax
	pushl	%eax
	leal	-12(%ebp),%eax
	pushl	%eax
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Log2
	addl	$16, %esp
.LN251:
	.stabn  68,0,654,.LN251-CARD64_Log10		# line 654, column 10
	imull	$77,-12(%ebp),%eax 
	shrl	$8, %eax 
	movl	%eax,-16(%ebp) 
.LN252:
	.stabn  68,0,657,.LN252-CARD64_Log10		# line 657, column 3
	movl	8(%ebp),%ebx
	movl	-16(%ebp),%eax
	cmpl	CARD64_s + 520(,%eax,8),%ebx
	ja	.Lab123
.Lab125:
	movl	8(%ebp),%ebx
	movl	-16(%ebp),%eax
	cmpl	CARD64_s + 520(,%eax,8),%ebx
	jne	.Lab124
.Lab126:
	movl	12(%ebp),%ebx
	movl	-16(%ebp),%eax
	cmpl	CARD64_s + 524(,%eax,8),%ebx
	jb	.Lab124
.Lab123:
.LN253:
	.stabn  68,0,660,.LN253-CARD64_Log10		# line 660, column 9
	movl	16(%ebp),%ebx
	movl	$1,%eax
 	addl	-16(%ebp),%eax 
	movl	%eax,(%ebx) 
	jmp	.Lab122
.Lab124:
.LN254:
	.stabn  68,0,662,.LN254-CARD64_Log10		# line 662, column 9
	movl	16(%ebp),%ebx
	movl	-16(%ebp),%eax
	movl	%eax,(%ebx) 
.Lab122:
.LN255:
	.stabn  68,0,665,.LN255-CARD64_Log10		# line 665, column 8
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.LN256:
	.stabn  68,0,666,.LN256-CARD64_Log10		# line 666, column 0
.LBE13:
	leave
	ret
	.Lab119 = 16
	.stabs "approx:4",128,0,4,-16
	.stabs "log:4",128,0,4,-12
	.stabs "ignore:20",128,0,1,-5
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v4",160,0,4,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB13-CARD64_Log10
	.stabn 224,0,0,.LBE13-CARD64_Log10
	.stabs "CARD64_Pow10:F16",36,0,0,CARD64_Pow10
	.align 4
CARD64_Pow10:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab127, %esp
.LN257:
	.stabn  68,0,631,.LN257-CARD64_Pow10		# line 631, column 1
.LBB14:
.LN258:
	.stabn  68,0,632,.LN258-CARD64_Pow10		# line 632, column 7
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	CARD64_s + 512(,%eax,8),%ecx
	movl	%ecx,(%ebx)
	movl	CARD64_s + 516(,%eax,8),%ecx
	movl	%ecx,4(%ebx)
.LN259:
	.stabn  68,0,633,.LN259-CARD64_Pow10		# line 633, column 0
.LBE14:
	leave
	ret
	.Lab127 = 4
	.stabs "res:v19",160,0,8,12
	.stabs "n:p21",160,0,4,8
	.stabn 192,0,0,.LBB14-CARD64_Pow10
	.stabn 224,0,0,.LBE14-CARD64_Pow10
	.stabs "CARD64_Log2:F16",36,0,0,CARD64_Log2
	.align 4
CARD64_Log2:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab128, %esp
.LN260:
	.stabn  68,0,608,.LN260-CARD64_Log2		# line 608, column 1
.LBB15:
.LN261:
	.stabn  68,0,609,.LN261-CARD64_Log2		# line 609, column 3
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
	je	.Lab129
.Lab130:
.LN262:
	.stabn  68,0,610,.LN262-CARD64_Log2		# line 610, column 10
	movl	20(%ebp),%eax
	movb	$3,(%eax) 
.LN263:
	.stabn  68,0,611,.LN263-CARD64_Log2		# line 611, column 5
	leave
	ret
.Lab129:
.LN264:
	.stabn  68,0,614,.LN264-CARD64_Log2		# line 614, column 3
	cmpl	$0,8(%ebp)
	je	.Lab133
.Lab132:
.LN265:
	.stabn  68,0,615,.LN265-CARD64_Log2		# line 615, column 9
	movl	16(%ebp),%eax
	pushl	%eax
	pushl	8(%ebp)
	call	LongCardMath_log2
	addl	$4, %esp
 	addl	$32,%eax 
	popl	%ebx
	movl	%eax,(%ebx) 
	jmp	.Lab131
.Lab133:
.LN266:
	.stabn  68,0,617,.LN266-CARD64_Log2		# line 617, column 9
	movl	16(%ebp),%eax
	pushl	%eax
	pushl	12(%ebp)
	call	LongCardMath_log2
	addl	$4, %esp
	popl	%ebx
	movl	%eax,(%ebx) 
.Lab131:
.LN267:
	.stabn  68,0,620,.LN267-CARD64_Log2		# line 620, column 8
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.LN268:
	.stabn  68,0,621,.LN268-CARD64_Log2		# line 621, column 0
.LBE15:
	leave
	ret
	.Lab128 = 4
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v4",160,0,4,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB15-CARD64_Log2
	.stabn 224,0,0,.LBE15-CARD64_Log2
	.stabs "CARD64_Pow2:F16",36,0,0,CARD64_Pow2
	.align 4
CARD64_Pow2:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab134, %esp
.LN269:
	.stabn  68,0,596,.LN269-CARD64_Pow2		# line 596, column 1
.LBB16:
.LN270:
	.stabn  68,0,597,.LN270-CARD64_Pow2		# line 597, column 7
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	CARD64_s(,%eax,8),%ecx
	movl	%ecx,(%ebx)
	movl	CARD64_s + 4(,%eax,8),%ecx
	movl	%ecx,4(%ebx)
.LN271:
	.stabn  68,0,598,.LN271-CARD64_Pow2		# line 598, column 0
.LBE16:
	leave
	ret
	.Lab134 = 4
	.stabs "res:v19",160,0,8,12
	.stabs "n:p22",160,0,4,8
	.stabn 192,0,0,.LBB16-CARD64_Pow2
	.stabn 224,0,0,.LBE16-CARD64_Pow2
	.stabs "CARD64_Mod:F16",36,0,0,CARD64_Mod
	.align 4
CARD64_Mod:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab135, %esp
.LN272:
	.stabn  68,0,567,.LN272-CARD64_Mod		# line 567, column 1
.LBB17:
.LN273:
	.stabn  68,0,568,.LN273-CARD64_Mod		# line 568, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_isZero
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab136
.Lab137:
.LN274:
	.stabn  68,0,569,.LN274-CARD64_Mod		# line 569, column 10
	movl	28(%ebp),%eax
	movb	$3,(%eax) 
.LN275:
	.stabn  68,0,570,.LN275-CARD64_Mod		# line 570, column 5
	leave
	ret
.Lab136:
.LN276:
	.stabn  68,0,573,.LN276-CARD64_Mod		# line 573, column 3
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
	je	.Lab140
.Lab139:
.LN277:
	.stabn  68,0,574,.LN277-CARD64_Mod		# line 574, column 9
	movl	24(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
	jmp	.Lab138
.Lab140:
.LN278:
	.stabn  68,0,575,.LN278-CARD64_Mod		# line 575, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_isOne
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab143
.Lab142:
.LN279:
	.stabn  68,0,576,.LN279-CARD64_Mod		# line 576, column 5
	pushl	24(%ebp)
	call	CARD64_SetZero
	addl	$4, %esp
	jmp	.Lab141
.Lab143:
.LN280:
	.stabn  68,0,577,.LN280-CARD64_Mod		# line 577, column 3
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
	je	.Lab146
.Lab145:
.LN281:
	.stabn  68,0,578,.LN281-CARD64_Mod		# line 578, column 9
	movl	24(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
	jmp	.Lab144
.Lab146:
.LN282:
	.stabn  68,0,579,.LN282-CARD64_Mod		# line 579, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_eq
	addl	$16, %esp
	cmpb	$0,%al
	je	.Lab149
.Lab148:
.LN283:
	.stabn  68,0,580,.LN283-CARD64_Mod		# line 580, column 5
	pushl	24(%ebp)
	call	CARD64_SetZero
	addl	$4, %esp
	jmp	.Lab147
.Lab149:
.LN284:
	.stabn  68,0,582,.LN284-CARD64_Mod		# line 582, column 5
	pushl	24(%ebp)
	leal	-12(%ebp),%eax
	pushl	%eax
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_DivMod
	addl	$24, %esp
.Lab147:
.Lab144:
.Lab141:
.Lab138:
.LN285:
	.stabn  68,0,585,.LN285-CARD64_Mod		# line 585, column 8
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN286:
	.stabn  68,0,586,.LN286-CARD64_Mod		# line 586, column 0
.LBE17:
	leave
	ret
	.Lab135 = 12
	.stabs "ignore:19",128,0,8,-12
	.stabs "stat:v20",160,0,1,28
	.stabs "res:v19",160,0,8,24
	.stabs "right:p19",160,0,8,16
	.stabs "left:p19",160,0,8,8
	.stabn 192,0,0,.LBB17-CARD64_Mod
	.stabn 224,0,0,.LBE17-CARD64_Mod
	.stabs "CARD64_Div:F16",36,0,0,CARD64_Div
	.align 4
CARD64_Div:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab150, %esp
.LN287:
	.stabn  68,0,536,.LN287-CARD64_Div		# line 536, column 1
.LBB18:
.LN288:
	.stabn  68,0,537,.LN288-CARD64_Div		# line 537, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_isZero
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab151
.Lab152:
.LN289:
	.stabn  68,0,538,.LN289-CARD64_Div		# line 538, column 10
	movl	28(%ebp),%eax
	movb	$3,(%eax) 
.LN290:
	.stabn  68,0,539,.LN290-CARD64_Div		# line 539, column 5
	leave
	ret
.Lab151:
.LN291:
	.stabn  68,0,542,.LN291-CARD64_Div		# line 542, column 3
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
	je	.Lab155
.Lab154:
.LN292:
	.stabn  68,0,543,.LN292-CARD64_Div		# line 543, column 9
	movl	24(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
	jmp	.Lab153
.Lab155:
.LN293:
	.stabn  68,0,544,.LN293-CARD64_Div		# line 544, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_isOne
	addl	$8, %esp
	cmpb	$0,%al
	je	.Lab158
.Lab157:
.LN294:
	.stabn  68,0,545,.LN294-CARD64_Div		# line 545, column 9
	movl	24(%ebp),%eax
	movl	8(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	12(%ebp),%ebx
	movl	%ebx,4(%eax)
	jmp	.Lab156
.Lab158:
.LN295:
	.stabn  68,0,546,.LN295-CARD64_Div		# line 546, column 3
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
	je	.Lab161
.Lab160:
.LN296:
	.stabn  68,0,547,.LN296-CARD64_Div		# line 547, column 5
	pushl	24(%ebp)
	call	CARD64_SetZero
	addl	$4, %esp
	jmp	.Lab159
.Lab161:
.LN297:
	.stabn  68,0,548,.LN297-CARD64_Div		# line 548, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_eq
	addl	$16, %esp
	cmpb	$0,%al
	je	.Lab164
.Lab163:
.LN298:
	.stabn  68,0,549,.LN298-CARD64_Div		# line 549, column 5
	pushl	24(%ebp)
	call	CARD64_SetOne
	addl	$4, %esp
	jmp	.Lab162
.Lab164:
.LN299:
	.stabn  68,0,551,.LN299-CARD64_Div		# line 551, column 5
	leal	-12(%ebp),%eax
	pushl	%eax
	pushl	24(%ebp)
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_DivMod
	addl	$24, %esp
.Lab162:
.Lab159:
.Lab156:
.Lab153:
.LN300:
	.stabn  68,0,554,.LN300-CARD64_Div		# line 554, column 8
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN301:
	.stabn  68,0,555,.LN301-CARD64_Div		# line 555, column 0
.LBE18:
	leave
	ret
	.Lab150 = 12
	.stabs "ignore:19",128,0,8,-12
	.stabs "stat:v20",160,0,1,28
	.stabs "res:v19",160,0,8,24
	.stabs "right:p19",160,0,8,16
	.stabs "left:p19",160,0,8,8
	.stabn 192,0,0,.LBB18-CARD64_Div
	.stabn 224,0,0,.LBE18-CARD64_Div
	.stabs "CARD64_Mul:F16",36,0,0,CARD64_Mul
	.align 4
CARD64_Mul:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab165, %esp
.LN302:
	.stabn  68,0,512,.LN302-CARD64_Mul		# line 512, column 1
.LBB19:
.LN303:
	.stabn  68,0,513,.LN303-CARD64_Mul		# line 513, column 3
	cmpl	$0,8(%ebp)
	jne	.Lab168
.Lab169:
	cmpl	$0,12(%ebp)
	je	.Lab167
.Lab168:
	cmpl	$0,16(%ebp)
	jne	.Lab166
.Lab170:
	cmpl	$0,20(%ebp)
	jne	.Lab166
.Lab167:
.LN304:
	.stabn  68,0,515,.LN304-CARD64_Mul		# line 515, column 5
	pushl	24(%ebp)
	call	CARD64_SetZero
	addl	$4, %esp
.LN305:
	.stabn  68,0,516,.LN305-CARD64_Mul		# line 516, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN306:
	.stabn  68,0,517,.LN306-CARD64_Mul		# line 517, column 5
	leave
	ret
.Lab166:
.LN307:
	.stabn  68,0,520,.LN307-CARD64_Mul		# line 520, column 3
	pushl	28(%ebp)
	leal	-12(%ebp),%eax
	pushl	%eax
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_CrossProdMul
	addl	$24, %esp
.LN308:
	.stabn  68,0,521,.LN308-CARD64_Mul		# line 521, column 3
	movl	28(%ebp),%eax
	cmpb	$0,(%eax)
	jne	.Lab171
.Lab172:
.LN309:
	.stabn  68,0,522,.LN309-CARD64_Mul		# line 522, column 9
	movl	24(%ebp),%eax
	movl	-12(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	-8(%ebp),%ebx
	movl	%ebx,4(%eax)
.Lab171:
.LN310:
	.stabn  68,0,523,.LN310-CARD64_Mul		# line 523, column 0
.LBE19:
	leave
	ret
	.Lab165 = 12
	.stabs "prod:19",128,0,8,-12
	.stabs "stat:v20",160,0,1,28
	.stabs "res:v19",160,0,8,24
	.stabs "right:p19",160,0,8,16
	.stabs "left:p19",160,0,8,8
	.stabn 192,0,0,.LBB19-CARD64_Mul
	.stabn 224,0,0,.LBE19-CARD64_Mul
	.stabs "CARD64_Sub:F16",36,0,0,CARD64_Sub
	.align 4
CARD64_Sub:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab173, %esp
.LN311:
	.stabn  68,0,483,.LN311-CARD64_Sub		# line 483, column 1
.LBB20:
.LN312:
	.stabn  68,0,484,.LN312-CARD64_Sub		# line 484, column 3
	leal	16(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_lt
	addl	$16, %esp
	cmpb	$0,%al
	je	.Lab174
.Lab175:
.LN313:
	.stabn  68,0,485,.LN313-CARD64_Sub		# line 485, column 10
	movl	28(%ebp),%eax
	movb	$1,(%eax) 
.LN314:
	.stabn  68,0,486,.LN314-CARD64_Sub		# line 486, column 5
	leave
	ret
.Lab174:
.LN315:
	.stabn  68,0,489,.LN315-CARD64_Sub		# line 489, column 3
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	jae	.Lab178
.Lab177:
.LN316:
	.stabn  68,0,490,.LN316-CARD64_Sub		# line 490, column 13
	movl	$-1,%eax
 	subl	20(%ebp),%eax 
 	addl	12(%ebp),%eax 
 	addl	$1,%eax 
	movl	%eax,-8(%ebp) 
.LN317:
	.stabn  68,0,491,.LN317-CARD64_Sub		# line 491, column 12
	movl	$1,-12(%ebp) 
	jmp	.Lab176
.Lab178:
.LN318:
	.stabn  68,0,493,.LN318-CARD64_Sub		# line 493, column 13
	movl	12(%ebp),%eax
 	subl	20(%ebp),%eax 
	movl	%eax,-8(%ebp) 
.LN319:
	.stabn  68,0,494,.LN319-CARD64_Sub		# line 494, column 12
	movl	$0,-12(%ebp) 
.Lab176:
.LN320:
	.stabn  68,0,497,.LN320-CARD64_Sub		# line 497, column 15
	movl	24(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN321:
	.stabn  68,0,498,.LN321-CARD64_Sub		# line 498, column 16
	movl	24(%ebp),%ebx
	movl	8(%ebp),%eax
 	subl	16(%ebp),%eax 
 	subl	-12(%ebp),%eax 
	movl	%eax,(%ebx) 
.LN322:
	.stabn  68,0,499,.LN322-CARD64_Sub		# line 499, column 8
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.LN323:
	.stabn  68,0,500,.LN323-CARD64_Sub		# line 500, column 0
.LBE20:
	leave
	ret
	.Lab173 = 12
	.stabs "borrow:4",128,0,4,-12
	.stabs "diffLow:4",128,0,4,-8
	.stabs "stat:v20",160,0,1,28
	.stabs "res:v19",160,0,8,24
	.stabs "right:p19",160,0,8,16
	.stabs "left:p19",160,0,8,8
	.stabn 192,0,0,.LBB20-CARD64_Sub
	.stabn 224,0,0,.LBE20-CARD64_Sub
	.stabs "CARD64_Dec:F16",36,0,0,CARD64_Dec
	.align 4
CARD64_Dec:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab179, %esp
.LN324:
	.stabn  68,0,456,.LN324-CARD64_Dec		# line 456, column 1
.LBB21:
.LN325:
	.stabn  68,0,457,.LN325-CARD64_Dec		# line 457, column 3
	movl	8(%ebp),%eax
	cmpl	$0,(%eax)
	jne	.Lab180
.Lab182:
	movl	8(%ebp),%eax
	cmpl	$0,4(%eax)
	jne	.Lab180
.Lab181:
.LN326:
	.stabn  68,0,458,.LN326-CARD64_Dec		# line 458, column 10
	movl	12(%ebp),%eax
	movb	$1,(%eax) 
.LN327:
	.stabn  68,0,459,.LN327-CARD64_Dec		# line 459, column 5
	leave
	ret
.Lab180:
.LN328:
	.stabn  68,0,462,.LN328-CARD64_Dec		# line 462, column 3
	movl	8(%ebp),%eax
	cmpl	$0,4(%eax)
	jne	.Lab185
.Lab184:
.LN329:
	.stabn  68,0,463,.LN329-CARD64_Dec		# line 463, column 15
	movl	8(%ebp),%eax
	movl	$-1,4(%eax) 
.LN330:
	.stabn  68,0,464,.LN330-CARD64_Dec		# line 464, column 5
	movl	8(%ebp),%eax
	decl	(%eax) 
	jmp	.Lab183
.Lab185:
.LN331:
	.stabn  68,0,466,.LN331-CARD64_Dec		# line 466, column 5
	movl	8(%ebp),%eax
	decl	4(%eax) 
.Lab183:
.LN332:
	.stabn  68,0,469,.LN332-CARD64_Dec		# line 469, column 8
	movl	12(%ebp),%eax
	movb	$0,(%eax) 
.LN333:
	.stabn  68,0,470,.LN333-CARD64_Dec		# line 470, column 0
.LBE21:
	leave
	ret
	.Lab179 = 4
	.stabs "stat:v20",160,0,1,12
	.stabs "n:v19",160,0,8,8
	.stabn 192,0,0,.LBB21-CARD64_Dec
	.stabn 224,0,0,.LBE21-CARD64_Dec
	.stabs "CARD64_Add:F16",36,0,0,CARD64_Add
	.align 4
CARD64_Add:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab186, %esp
.LN334:
	.stabn  68,0,425,.LN334-CARD64_Add		# line 425, column 1
.LBB22:
.LN335:
	.stabn  68,0,426,.LN335-CARD64_Add		# line 426, column 10
	movl	20(%ebp),%eax
 	addl	12(%ebp),%eax 
	movl	%eax,-8(%ebp) 
.LN336:
	.stabn  68,0,427,.LN336-CARD64_Add		# line 427, column 3
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	jae	.Lab189
.Lab188:
.LN337:
	.stabn  68,0,428,.LN337-CARD64_Add		# line 428, column 11
	movl	$1,-12(%ebp) 
	jmp	.Lab187
.Lab189:
.LN338:
	.stabn  68,0,430,.LN338-CARD64_Add		# line 430, column 11
	movl	$0,-12(%ebp) 
.Lab187:
.LN339:
	.stabn  68,0,433,.LN339-CARD64_Add		# line 433, column 3
	movl	$-1,%eax
 	subl	16(%ebp),%eax 
	cmpl	%eax,8(%ebp)
	jbe	.Lab192
.Lab191:
.LN340:
	.stabn  68,0,434,.LN340-CARD64_Add		# line 434, column 10
	movl	28(%ebp),%eax
	movb	$2,(%eax) 
.LN341:
	.stabn  68,0,435,.LN341-CARD64_Add		# line 435, column 5
	leave
	ret
	jmp	.Lab190
.Lab192:
.LN342:
	.stabn  68,0,436,.LN342-CARD64_Add		# line 436, column 3
	cmpl	$1,-12(%ebp)
	jne	.Lab195
.Lab196:
	movl	16(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpl	$-1,%eax
	jne	.Lab195
.Lab194:
.LN343:
	.stabn  68,0,437,.LN343-CARD64_Add		# line 437, column 10
	movl	28(%ebp),%eax
	movb	$2,(%eax) 
.LN344:
	.stabn  68,0,438,.LN344-CARD64_Add		# line 438, column 5
	leave
	ret
	jmp	.Lab193
.Lab195:
.LN345:
	.stabn  68,0,440,.LN345-CARD64_Add		# line 440, column 10
	movl	28(%ebp),%eax
	movb	$0,(%eax) 
.Lab193:
.Lab190:
.LN346:
	.stabn  68,0,443,.LN346-CARD64_Add		# line 443, column 15
	movl	24(%ebp),%ebx
	movl	-8(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN347:
	.stabn  68,0,444,.LN347-CARD64_Add		# line 444, column 16
	movl	24(%ebp),%ebx
	movl	16(%ebp),%eax
 	addl	8(%ebp),%eax 
 	addl	-12(%ebp),%eax 
	movl	%eax,(%ebx) 
.LN348:
	.stabn  68,0,445,.LN348-CARD64_Add		# line 445, column 0
.LBE22:
	leave
	ret
	.Lab186 = 12
	.stabs "carry:4",128,0,4,-12
	.stabs "sumLow:4",128,0,4,-8
	.stabs "stat:v20",160,0,1,28
	.stabs "res:v19",160,0,8,24
	.stabs "right:p19",160,0,8,16
	.stabs "left:p19",160,0,8,8
	.stabn 192,0,0,.LBB22-CARD64_Add
	.stabn 224,0,0,.LBE22-CARD64_Add
	.stabs "CARD64_Inc:F16",36,0,0,CARD64_Inc
	.align 4
CARD64_Inc:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab197, %esp
.LN349:
	.stabn  68,0,398,.LN349-CARD64_Inc		# line 398, column 1
.LBB23:
.LN350:
	.stabn  68,0,399,.LN350-CARD64_Inc		# line 399, column 3
	movl	8(%ebp),%eax
	cmpl	$-1,(%eax)
	jne	.Lab198
.Lab200:
	movl	8(%ebp),%eax
	cmpl	$-1,4(%eax)
	jne	.Lab198
.Lab199:
.LN351:
	.stabn  68,0,400,.LN351-CARD64_Inc		# line 400, column 10
	movl	12(%ebp),%eax
	movb	$2,(%eax) 
.LN352:
	.stabn  68,0,401,.LN352-CARD64_Inc		# line 401, column 5
	leave
	ret
.Lab198:
.LN353:
	.stabn  68,0,404,.LN353-CARD64_Inc		# line 404, column 3
	movl	8(%ebp),%eax
	cmpl	$-1,4(%eax)
	jne	.Lab203
.Lab202:
.LN354:
	.stabn  68,0,405,.LN354-CARD64_Inc		# line 405, column 15
	movl	8(%ebp),%eax
	movl	$0,4(%eax) 
.LN355:
	.stabn  68,0,406,.LN355-CARD64_Inc		# line 406, column 5
	movl	8(%ebp),%eax
	incl	(%eax) 
	jmp	.Lab201
.Lab203:
.LN356:
	.stabn  68,0,408,.LN356-CARD64_Inc		# line 408, column 5
	movl	8(%ebp),%eax
	incl	4(%eax) 
.Lab201:
.LN357:
	.stabn  68,0,411,.LN357-CARD64_Inc		# line 411, column 8
	movl	12(%ebp),%eax
	movb	$0,(%eax) 
.LN358:
	.stabn  68,0,412,.LN358-CARD64_Inc		# line 412, column 0
.LBE23:
	leave
	ret
	.Lab197 = 4
	.stabs "stat:v20",160,0,1,12
	.stabs "n:v19",160,0,8,8
	.stabn 192,0,0,.LBB23-CARD64_Inc
	.stabn 224,0,0,.LBE23-CARD64_Inc
	.stabs "CARD64_digitCount:F4",36,0,0,CARD64_digitCount
	.align 4
CARD64_digitCount:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab204, %esp
.LN359:
	.stabn  68,0,380,.LN359-CARD64_digitCount		# line 380, column 1
.LBB24:
.LN360:
	.stabn  68,0,381,.LN360-CARD64_digitCount		# line 381, column 3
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
	je	.Lab207
.Lab206:
.LN361:
	.stabn  68,0,382,.LN361-CARD64_digitCount		# line 382, column 5
	movl	$1,%eax
	leave
	ret
	jmp	.Lab205
.Lab207:
.LN362:
	.stabn  68,0,384,.LN362-CARD64_digitCount		# line 384, column 5
	leal	-9(%ebp),%eax
	pushl	%eax
	leal	-8(%ebp),%eax
	pushl	%eax
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_Log10
	addl	$16, %esp
.LN363:
	.stabn  68,0,385,.LN363-CARD64_digitCount		# line 385, column 5
	movl	$1,%eax
 	addl	-8(%ebp),%eax 
	leave
	ret
.Lab205:
.LN364:
	.stabn  68,0,386,.LN364-CARD64_digitCount		# line 386, column 0
	call	ReturnErr_
.LBE24:
	leave
	ret
	.Lab204 = 12
	.stabs "ignore:20",128,0,1,-9
	.stabs "count:4",128,0,4,-8
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB24-CARD64_digitCount
	.stabn 224,0,0,.LBE24-CARD64_digitCount
	.stabs "CARD64_lteq:F1",36,0,0,CARD64_lteq
	.align 4
CARD64_lteq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab208, %esp
.LN365:
	.stabn  68,0,359,.LN365-CARD64_lteq		# line 359, column 1
.LBB25:
.LN366:
	.stabn  68,0,360,.LN366-CARD64_lteq		# line 360, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jae	.Lab211
.Lab210:
.LN367:
	.stabn  68,0,361,.LN367-CARD64_lteq		# line 361, column 5
	movb	$1,%al
	leave
	ret
	jmp	.Lab209
.Lab211:
.LN368:
	.stabn  68,0,362,.LN368-CARD64_lteq		# line 362, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jbe	.Lab214
.Lab213:
.LN369:
	.stabn  68,0,363,.LN369-CARD64_lteq		# line 363, column 5
	movb	$0,%al
	leave
	ret
	jmp	.Lab212
.Lab214:
.LN370:
	.stabn  68,0,365,.LN370-CARD64_lteq		# line 365, column 5
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	setbe	%al
	leave
	ret
.Lab212:
.Lab209:
.LN371:
	.stabn  68,0,366,.LN371-CARD64_lteq		# line 366, column 0
	call	ReturnErr_
.LBE25:
	leave
	ret
	.Lab208 = 4
	.stabs "right:p19",160,0,8,16
	.stabs "left:p19",160,0,8,8
	.stabn 192,0,0,.LBB25-CARD64_lteq
	.stabn 224,0,0,.LBE25-CARD64_lteq
	.stabs "CARD64_lt:F1",36,0,0,CARD64_lt
	.align 4
CARD64_lt:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab215, %esp
.LN372:
	.stabn  68,0,341,.LN372-CARD64_lt		# line 341, column 1
.LBB26:
.LN373:
	.stabn  68,0,342,.LN373-CARD64_lt		# line 342, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jae	.Lab218
.Lab217:
.LN374:
	.stabn  68,0,343,.LN374-CARD64_lt		# line 343, column 5
	movb	$1,%al
	leave
	ret
	jmp	.Lab216
.Lab218:
.LN375:
	.stabn  68,0,344,.LN375-CARD64_lt		# line 344, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jbe	.Lab221
.Lab220:
.LN376:
	.stabn  68,0,345,.LN376-CARD64_lt		# line 345, column 5
	movb	$0,%al
	leave
	ret
	jmp	.Lab219
.Lab221:
.LN377:
	.stabn  68,0,347,.LN377-CARD64_lt		# line 347, column 5
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	setb	%al
	leave
	ret
.Lab219:
.Lab216:
.LN378:
	.stabn  68,0,348,.LN378-CARD64_lt		# line 348, column 0
	call	ReturnErr_
.LBE26:
	leave
	ret
	.Lab215 = 4
	.stabs "right:p19",160,0,8,16
	.stabs "left:p19",160,0,8,8
	.stabn 192,0,0,.LBB26-CARD64_lt
	.stabn 224,0,0,.LBE26-CARD64_lt
	.stabs "CARD64_gteq:F1",36,0,0,CARD64_gteq
	.align 4
CARD64_gteq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab222, %esp
.LN379:
	.stabn  68,0,323,.LN379-CARD64_gteq		# line 323, column 1
.LBB27:
.LN380:
	.stabn  68,0,324,.LN380-CARD64_gteq		# line 324, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jbe	.Lab225
.Lab224:
.LN381:
	.stabn  68,0,325,.LN381-CARD64_gteq		# line 325, column 5
	movb	$1,%al
	leave
	ret
	jmp	.Lab223
.Lab225:
.LN382:
	.stabn  68,0,326,.LN382-CARD64_gteq		# line 326, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jae	.Lab228
.Lab227:
.LN383:
	.stabn  68,0,327,.LN383-CARD64_gteq		# line 327, column 5
	movb	$0,%al
	leave
	ret
	jmp	.Lab226
.Lab228:
.LN384:
	.stabn  68,0,329,.LN384-CARD64_gteq		# line 329, column 5
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	setae	%al
	leave
	ret
.Lab226:
.Lab223:
.LN385:
	.stabn  68,0,330,.LN385-CARD64_gteq		# line 330, column 0
	call	ReturnErr_
.LBE27:
	leave
	ret
	.Lab222 = 4
	.stabs "right:p19",160,0,8,16
	.stabs "left:p19",160,0,8,8
	.stabn 192,0,0,.LBB27-CARD64_gteq
	.stabn 224,0,0,.LBE27-CARD64_gteq
	.stabs "CARD64_gt:F1",36,0,0,CARD64_gt
	.align 4
CARD64_gt:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab229, %esp
.LN386:
	.stabn  68,0,305,.LN386-CARD64_gt		# line 305, column 1
.LBB28:
.LN387:
	.stabn  68,0,306,.LN387-CARD64_gt		# line 306, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jbe	.Lab232
.Lab231:
.LN388:
	.stabn  68,0,307,.LN388-CARD64_gt		# line 307, column 5
	movb	$1,%al
	leave
	ret
	jmp	.Lab230
.Lab232:
.LN389:
	.stabn  68,0,308,.LN389-CARD64_gt		# line 308, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jae	.Lab235
.Lab234:
.LN390:
	.stabn  68,0,309,.LN390-CARD64_gt		# line 309, column 5
	movb	$0,%al
	leave
	ret
	jmp	.Lab233
.Lab235:
.LN391:
	.stabn  68,0,311,.LN391-CARD64_gt		# line 311, column 5
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	seta	%al
	leave
	ret
.Lab233:
.Lab230:
.LN392:
	.stabn  68,0,312,.LN392-CARD64_gt		# line 312, column 0
	call	ReturnErr_
.LBE28:
	leave
	ret
	.Lab229 = 4
	.stabs "right:p19",160,0,8,16
	.stabs "left:p19",160,0,8,8
	.stabn 192,0,0,.LBB28-CARD64_gt
	.stabn 224,0,0,.LBE28-CARD64_gt
	.stabs "CARD64_neq:F1",36,0,0,CARD64_neq
	.align 4
CARD64_neq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab236, %esp
.LN393:
	.stabn  68,0,293,.LN393-CARD64_neq		# line 293, column 1
.LBB29:
.LN394:
	.stabn  68,0,294,.LN394-CARD64_neq		# line 294, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jne	.Lab238
.Lab237:
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	je	.Lab239
.Lab238:
	movb	$1,-8(%ebp) 
	jmp	.Lab240
.Lab239:
	movb	$0,-8(%ebp) 
.Lab240:
	movb	-8(%ebp),%al
	leave
	ret
.LN395:
	.stabn  68,0,295,.LN395-CARD64_neq		# line 295, column 0
	call	ReturnErr_
.LBE29:
	leave
	ret
	.Lab236 = 8
	.stabs "right:p19",160,0,8,16
	.stabs "left:p19",160,0,8,8
	.stabn 192,0,0,.LBB29-CARD64_neq
	.stabn 224,0,0,.LBE29-CARD64_neq
	.stabs "CARD64_eq:F1",36,0,0,CARD64_eq
	.align 4
CARD64_eq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab241, %esp
.LN396:
	.stabn  68,0,281,.LN396-CARD64_eq		# line 281, column 1
.LBB30:
.LN397:
	.stabn  68,0,282,.LN397-CARD64_eq		# line 282, column 3
	movl	8(%ebp),%eax
	cmpl	16(%ebp),%eax
	jne	.Lab244
.Lab242:
	movl	12(%ebp),%eax
	cmpl	20(%ebp),%eax
	jne	.Lab244
.Lab243:
	movb	$1,-8(%ebp) 
	jmp	.Lab245
.Lab244:
	movb	$0,-8(%ebp) 
.Lab245:
	movb	-8(%ebp),%al
	leave
	ret
.LN398:
	.stabn  68,0,283,.LN398-CARD64_eq		# line 283, column 0
	call	ReturnErr_
.LBE30:
	leave
	ret
	.Lab241 = 8
	.stabs "right:p19",160,0,8,16
	.stabs "left:p19",160,0,8,8
	.stabn 192,0,0,.LBB30-CARD64_eq
	.stabn 224,0,0,.LBE30-CARD64_eq
	.stabs "CARD64_odd:F1",36,0,0,CARD64_odd
	.align 4
CARD64_odd:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab246, %esp
.LN399:
	.stabn  68,0,269,.LN399-CARD64_odd		# line 269, column 1
.LBB31:
.LN400:
	.stabn  68,0,270,.LN400-CARD64_odd		# line 270, column 3
	movl	12(%ebp),%eax
	andl	$1,%eax
	leave
	ret
.LN401:
	.stabn  68,0,271,.LN401-CARD64_odd		# line 271, column 0
	call	ReturnErr_
.LBE31:
	leave
	ret
	.Lab246 = 4
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB31-CARD64_odd
	.stabn 224,0,0,.LBE31-CARD64_odd
	.stabs "CARD64_isMax:F1",36,0,0,CARD64_isMax
	.align 4
CARD64_isMax:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab247, %esp
.LN402:
	.stabn  68,0,257,.LN402-CARD64_isMax		# line 257, column 1
.LBB32:
.LN403:
	.stabn  68,0,258,.LN403-CARD64_isMax		# line 258, column 3
	cmpl	$-1,8(%ebp)
	jne	.Lab250
.Lab248:
	cmpl	$-1,12(%ebp)
	jne	.Lab250
.Lab249:
	movb	$1,-8(%ebp) 
	jmp	.Lab251
.Lab250:
	movb	$0,-8(%ebp) 
.Lab251:
	movb	-8(%ebp),%al
	leave
	ret
.LN404:
	.stabn  68,0,259,.LN404-CARD64_isMax		# line 259, column 0
	call	ReturnErr_
.LBE32:
	leave
	ret
	.Lab247 = 8
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB32-CARD64_isMax
	.stabn 224,0,0,.LBE32-CARD64_isMax
	.stabs "CARD64_isOne:F1",36,0,0,CARD64_isOne
	.align 4
CARD64_isOne:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab252, %esp
.LN405:
	.stabn  68,0,245,.LN405-CARD64_isOne		# line 245, column 1
.LBB33:
.LN406:
	.stabn  68,0,246,.LN406-CARD64_isOne		# line 246, column 3
	cmpl	$0,8(%ebp)
	jne	.Lab255
.Lab253:
	cmpl	$1,12(%ebp)
	jne	.Lab255
.Lab254:
	movb	$1,-8(%ebp) 
	jmp	.Lab256
.Lab255:
	movb	$0,-8(%ebp) 
.Lab256:
	movb	-8(%ebp),%al
	leave
	ret
.LN407:
	.stabn  68,0,247,.LN407-CARD64_isOne		# line 247, column 0
	call	ReturnErr_
.LBE33:
	leave
	ret
	.Lab252 = 8
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB33-CARD64_isOne
	.stabn 224,0,0,.LBE33-CARD64_isOne
	.stabs "CARD64_isZero:F1",36,0,0,CARD64_isZero
	.align 4
CARD64_isZero:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab257, %esp
.LN408:
	.stabn  68,0,233,.LN408-CARD64_isZero		# line 233, column 1
.LBB34:
.LN409:
	.stabn  68,0,234,.LN409-CARD64_isZero		# line 234, column 3
	cmpl	$0,8(%ebp)
	jne	.Lab260
.Lab258:
	cmpl	$0,12(%ebp)
	jne	.Lab260
.Lab259:
	movb	$1,-8(%ebp) 
	jmp	.Lab261
.Lab260:
	movb	$0,-8(%ebp) 
.Lab261:
	movb	-8(%ebp),%al
	leave
	ret
.LN410:
	.stabn  68,0,235,.LN410-CARD64_isZero		# line 235, column 0
	call	ReturnErr_
.LBE34:
	leave
	ret
	.Lab257 = 8
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB34-CARD64_isZero
	.stabn 224,0,0,.LBE34-CARD64_isZero
	.stabs "CARD64_ToString:F16",36,0,0,CARD64_ToString
	.align 4
CARD64_ToString:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab262, %esp
.LN411:
	.stabn  68,0,188,.LN411-CARD64_ToString		# line 188, column 1
.LBB35:
.LN412:
	.stabn  68,0,190,.LN412-CARD64_ToString		# line 190, column 9
	leal	8(%ebp),%esi
	subl	$8,%esp
	movl	%esp,%edi
	movl	$2,%ecx
	cld
	repz
	movsl
	call	CARD64_digitCount
	addl	$8, %esp
	movl	%eax,-8(%ebp) 
.LN413:
	.stabn  68,0,191,.LN413-CARD64_ToString		# line 191, column 3
	movl	20(%ebp),%eax
	cmpl	-8(%ebp),%eax
	jae	.Lab263
.Lab264:
.LN414:
	.stabn  68,0,192,.LN414-CARD64_ToString		# line 192, column 10
	movl	24(%ebp),%eax
	movb	$4,(%eax) 
.LN415:
	.stabn  68,0,193,.LN415-CARD64_ToString		# line 193, column 5
	leave
	ret
.Lab263:
.LN416:
	.stabn  68,0,197,.LN416-CARD64_ToString		# line 197, column 10
	movl	16(%ebp),%eax
	movb	$0,1(%eax) 
.LN417:
	.stabn  68,0,198,.LN417-CARD64_ToString		# line 198, column 3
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
	je	.Lab267
.Lab266:
.LN418:
	.stabn  68,0,199,.LN418-CARD64_ToString		# line 199, column 12
	movl	16(%ebp),%eax
	movb	$48,(%eax) 
.LN419:
	.stabn  68,0,200,.LN419-CARD64_ToString		# line 200, column 10
	movl	24(%ebp),%eax
	movb	$0,(%eax) 
.LN420:
	.stabn  68,0,201,.LN420-CARD64_ToString		# line 201, column 5
	leave
	ret
	jmp	.Lab265
.Lab267:
.LN421:
	.stabn  68,0,202,.LN421-CARD64_ToString		# line 202, column 3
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
	je	.Lab268
.Lab269:
.LN422:
	.stabn  68,0,203,.LN422-CARD64_ToString		# line 203, column 12
	movl	16(%ebp),%eax
	movb	$49,(%eax) 
.LN423:
	.stabn  68,0,204,.LN423-CARD64_ToString		# line 204, column 10
	movl	24(%ebp),%eax
	movb	$0,(%eax) 
.LN424:
	.stabn  68,0,205,.LN424-CARD64_ToString		# line 205, column 5
	leave
	ret
.Lab268:
.Lab265:
.LN425:
	.stabn  68,0,208,.LN425-CARD64_ToString		# line 208, column 16
	movl	$0,-16(%ebp) 
.LN426:
	.stabn  68,0,209,.LN426-CARD64_ToString		# line 209, column 15
	movl	$10,-12(%ebp) 
.LN427:
	.stabn  68,0,211,.LN427-CARD64_ToString		# line 211, column 7
	movl	8(%ebp),%eax
	movl	%eax,-24(%ebp)
	movl	12(%ebp),%eax
	movl	%eax,-20(%ebp)
.LN428:
	.stabn  68,0,214,.LN428-CARD64_ToString		# line 214, column 14
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	$0,(%eax) 
	jmp	.Lab270
.Lab271:
.LN429:
	.stabn  68,0,218,.LN429-CARD64_ToString		# line 218, column 5
	decl	-8(%ebp) 
.LN430:
	.stabn  68,0,219,.LN430-CARD64_ToString		# line 219, column 5
	pushl	24(%ebp)
	leal	-32(%ebp),%eax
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
	call	CARD64_Mod
	addl	$24, %esp
.LN431:
	.stabn  68,0,220,.LN431-CARD64_ToString		# line 220, column 5
	pushl	24(%ebp)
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
	call	CARD64_Div
	addl	$24, %esp
.LN432:
	.stabn  68,0,221,.LN432-CARD64_ToString		# line 221, column 16
	movl	-8(%ebp),%ebx
 	addl	16(%ebp),%ebx 
	movl	-28(%ebp),%eax
 	addl	$48,%eax 
	movb	%al,(%ebx) 
.Lab270:
.LN433:
	.stabn  68,0,217,.LN433-CARD64_ToString		# line 217, column 15
	cmpl	$0,-8(%ebp)
	ja	.Lab271
.Lab272:
.LN434:
	.stabn  68,0,218,.LN434-CARD64_ToString		# line 218, column 0
.LBE35:
	leave
	ret
	.Lab262 = 32
	.stabs "digitVal:19",128,0,8,-32
	.stabs "rem:19",128,0,8,-24
	.stabs "ten:19",128,0,8,-16
	.stabs "index:4",128,0,4,-8
	.stabs "stat:v20",160,0,1,24
	.stabs "res:p26=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB35-CARD64_ToString
	.stabn 224,0,0,.LBE35-CARD64_ToString
	.stabs "CARD64_ToLongCard:F16",36,0,0,CARD64_ToLongCard
	.align 4
CARD64_ToLongCard:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab273, %esp
.LN435:
	.stabn  68,0,166,.LN435-CARD64_ToLongCard		# line 166, column 1
.LBB36:
.LN436:
	.stabn  68,0,167,.LN436-CARD64_ToLongCard		# line 167, column 3
	cmpl	$0,8(%ebp)
	je	.Lab276
.Lab275:
.LN437:
	.stabn  68,0,168,.LN437-CARD64_ToLongCard		# line 168, column 10
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN438:
	.stabn  68,0,169,.LN438-CARD64_ToLongCard		# line 169, column 5
	leave
	ret
	jmp	.Lab274
.Lab276:
.LN439:
	.stabn  68,0,171,.LN439-CARD64_ToLongCard		# line 171, column 9
	movl	16(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	%eax,(%ebx) 
.LN440:
	.stabn  68,0,172,.LN440-CARD64_ToLongCard		# line 172, column 10
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.Lab274:
.LN441:
	.stabn  68,0,173,.LN441-CARD64_ToLongCard		# line 173, column 0
.LBE36:
	leave
	ret
	.Lab273 = 4
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v4",160,0,4,16
	.stabs "n:p19",160,0,8,8
	.stabn 192,0,0,.LBB36-CARD64_ToLongCard
	.stabn 224,0,0,.LBE36-CARD64_ToLongCard
	.stabs "CARD64_ToCard:F16",36,0,0,CARD64_ToCard
	.align 4
CARD64_ToCard:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab277, %esp
.LN442:
	.stabn  68,0,145,.LN442-CARD64_ToCard		# line 145, column 1
.LBB37:
.LN443:
	.stabn  68,0,146,.LN443-CARD64_ToCard		# line 146, column 3
	cmpl	$0,8(%ebp)
	je	.Lab280
.Lab279:
.LN444:
	.stabn  68,0,147,.LN444-CARD64_ToCard		# line 147, column 10
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN445:
	.stabn  68,0,148,.LN445-CARD64_ToCard		# line 148, column 5
	leave
	ret
	jmp	.Lab278
.Lab280:
.LN446:
	.stabn  68,0,149,.LN446-CARD64_ToCard		# line 149, column 3
	cmpl	$-1,12(%ebp)
	jbe	.Lab283
.Lab282:
.LN447:
	.stabn  68,0,150,.LN447-CARD64_ToCard		# line 150, column 10
	movl	20(%ebp),%eax
	movb	$2,(%eax) 
.LN448:
	.stabn  68,0,151,.LN448-CARD64_ToCard		# line 151, column 5
	leave
	ret
	jmp	.Lab281
.Lab283:
.LN449:
	.stabn  68,0,153,.LN449-CARD64_ToCard		# line 153, column 9
	movl	16(%ebp),%ebx
	movl	12(%ebp),%eax
	movl	%eax,(%ebx) 
.LN450:
	.stabn  68,0,154,.LN450-CARD64_ToCard		# line 154, column 10
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.Lab281:
.Lab278:
.LN451:
	.stabn  68,0,155,.LN451-CARD64_ToCard		# line 155, column 0
.LBE37:
	leave
	ret
	.Lab277 = 4
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v4",160,0,4,16
	.stabs "c:p19",160,0,8,8
	.stabn 192,0,0,.LBB37-CARD64_ToCard
	.stabn 224,0,0,.LBE37-CARD64_ToCard
	.stabs "CARD64_FromString:F16",36,0,0,CARD64_FromString
	.align 4
CARD64_FromString:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab284, %esp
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
.LN452:
	.stabn  68,0,93,.LN452-CARD64_FromString		# line 93, column 1
.LBB38:
.LN453:
	.stabn  68,0,94,.LN453-CARD64_FromString		# line 94, column 3
	movl	8(%ebp),%eax
	cmpb	$0,(%eax)
	jne	.Lab285
.Lab286:
.LN454:
	.stabn  68,0,95,.LN454-CARD64_FromString		# line 95, column 10
	movl	20(%ebp),%eax
	movb	$5,(%eax) 
.LN455:
	.stabn  68,0,96,.LN455-CARD64_FromString		# line 96, column 5
	leave
	ret
.Lab285:
.LN456:
	.stabn  68,0,99,.LN456-CARD64_FromString		# line 99, column 16
	movl	$0,-20(%ebp) 
.LN457:
	.stabn  68,0,100,.LN457-CARD64_FromString		# line 100, column 15
	movl	$10,-16(%ebp) 
.LN458:
	.stabn  68,0,102,.LN458-CARD64_FromString		# line 102, column 3
	leal	-28(%ebp),%eax
	pushl	%eax
	call	CARD64_SetZero
	addl	$4, %esp
.LN459:
	.stabn  68,0,103,.LN459-CARD64_FromString		# line 103, column 21
	movl	$0,-36(%ebp) 
.LN460:
	.stabn  68,0,105,.LN460-CARD64_FromString		# line 105, column 9
	movl	$0,-12(%ebp) 
.LN461:
	.stabn  68,0,106,.LN461-CARD64_FromString		# line 106, column 6
	movl	-12(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,-5(%ebp) 
	jmp	.Lab287
.Lab288:
.LN462:
	.stabn  68,0,108,.LN462-CARD64_FromString		# line 108, column 5
	cmpb	$48,-5(%ebp)
	jb	.Lab291
.Lab292:
	cmpb	$57,-5(%ebp)
	jbe	.Lab290
.Lab291:
.LN463:
	.stabn  68,0,109,.LN463-CARD64_FromString		# line 109, column 12
	movl	20(%ebp),%eax
	movb	$6,(%eax) 
.LN464:
	.stabn  68,0,110,.LN464-CARD64_FromString		# line 110, column 7
	leave
	ret
.Lab290:
.LN465:
	.stabn  68,0,113,.LN465-CARD64_FromString		# line 113, column 5
	pushl	20(%ebp)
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
	call	CARD64_Mul
	addl	$24, %esp
.LN466:
	.stabn  68,0,114,.LN466-CARD64_FromString		# line 114, column 5
	movl	20(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab293
.Lab294:
.LN467:
	.stabn  68,0,115,.LN467-CARD64_FromString		# line 115, column 7
	leave
	ret
.Lab293:
.LN468:
	.stabn  68,0,118,.LN468-CARD64_FromString		# line 118, column 22
	movzbl	-5(%ebp),%eax
 	subl	$48,%eax 
	movl	%eax,-32(%ebp) 
.LN469:
	.stabn  68,0,120,.LN469-CARD64_FromString		# line 120, column 5
	pushl	20(%ebp)
	leal	-28(%ebp),%eax
	pushl	%eax
	leal	-36(%ebp),%esi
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
	call	CARD64_Add
	addl	$24, %esp
.LN470:
	.stabn  68,0,121,.LN470-CARD64_FromString		# line 121, column 5
	movl	20(%ebp),%eax
	cmpb	$0,(%eax)
	je	.Lab295
.Lab296:
.LN471:
	.stabn  68,0,122,.LN471-CARD64_FromString		# line 122, column 7
	leave
	ret
.Lab295:
.LN472:
	.stabn  68,0,125,.LN472-CARD64_FromString		# line 125, column 5
	incl	-12(%ebp) 
.LN473:
	.stabn  68,0,126,.LN473-CARD64_FromString		# line 126, column 5
	movl	-12(%ebp),%eax
	cmpl	12(%ebp),%eax
	jbe	.Lab299
.Lab298:
.LN474:
	.stabn  68,0,127,.LN474-CARD64_FromString		# line 127, column 10
	movb	$0,-5(%ebp) 
	jmp	.Lab297
.Lab299:
.LN475:
	.stabn  68,0,129,.LN475-CARD64_FromString		# line 129, column 10
	movl	-12(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,-5(%ebp) 
.Lab297:
.Lab287:
.LN476:
	.stabn  68,0,107,.LN476-CARD64_FromString		# line 107, column 12
	cmpb	$0,-5(%ebp)
	jne	.Lab288
.Lab289:
.LN477:
	.stabn  68,0,133,.LN477-CARD64_FromString		# line 133, column 7
	movl	16(%ebp),%eax
	movl	-28(%ebp),%ebx
	movl	%ebx,(%eax)
	movl	-24(%ebp),%ebx
	movl	%ebx,4(%eax)
.LN478:
	.stabn  68,0,134,.LN478-CARD64_FromString		# line 134, column 8
	movl	20(%ebp),%eax
	movb	$0,(%eax) 
.LN479:
	.stabn  68,0,135,.LN479-CARD64_FromString		# line 135, column 0
.LBE38:
	leave
	ret
	.Lab284 = 36
	.stabs "digitVal:19",128,0,8,-36
	.stabs "val:19",128,0,8,-28
	.stabs "ten:19",128,0,8,-20
	.stabs "index:4",128,0,4,-12
	.stabs "ch:2",128,0,1,-5
	.stabs "stat:v20",160,0,1,20
	.stabs "res:v19",160,0,8,16
	.stabs "str:p27=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB38-CARD64_FromString
	.stabn 224,0,0,.LBE38-CARD64_FromString
	.stabs "CARD64_FromLongCard:F16",36,0,0,CARD64_FromLongCard
	.align 4
CARD64_FromLongCard:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab300, %esp
.LN480:
	.stabn  68,0,73,.LN480-CARD64_FromLongCard		# line 73, column 1
.LBB39:
.LN481:
	.stabn  68,0,74,.LN481-CARD64_FromLongCard		# line 74, column 16
	movl	12(%ebp),%eax
	movl	$0,(%eax) 
.LN482:
	.stabn  68,0,75,.LN482-CARD64_FromLongCard		# line 75, column 15
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN483:
	.stabn  68,0,76,.LN483-CARD64_FromLongCard		# line 76, column 0
.LBE39:
	leave
	ret
	.Lab300 = 4
	.stabs "res:v19",160,0,8,12
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB39-CARD64_FromLongCard
	.stabn 224,0,0,.LBE39-CARD64_FromLongCard
	.stabs "CARD64_FromCard:F16",36,0,0,CARD64_FromCard
	.align 4
CARD64_FromCard:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab301, %esp
.LN484:
	.stabn  68,0,60,.LN484-CARD64_FromCard		# line 60, column 1
.LBB40:
.LN485:
	.stabn  68,0,61,.LN485-CARD64_FromCard		# line 61, column 16
	movl	12(%ebp),%eax
	movl	$0,(%eax) 
.LN486:
	.stabn  68,0,62,.LN486-CARD64_FromCard		# line 62, column 15
	movl	12(%ebp),%ebx
	movl	8(%ebp),%eax
	movl	%eax,4(%ebx) 
.LN487:
	.stabn  68,0,63,.LN487-CARD64_FromCard		# line 63, column 0
.LBE40:
	leave
	ret
	.Lab301 = 4
	.stabs "res:v19",160,0,8,12
	.stabs "n:p4",160,0,4,8
	.stabn 192,0,0,.LBB40-CARD64_FromCard
	.stabn 224,0,0,.LBE40-CARD64_FromCard
	.stabs "CARD64_SetMax:F16",36,0,0,CARD64_SetMax
	.align 4
CARD64_SetMax:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab302, %esp
.LN488:
	.stabn  68,0,47,.LN488-CARD64_SetMax		# line 47, column 1
.LBB41:
.LN489:
	.stabn  68,0,48,.LN489-CARD64_SetMax		# line 48, column 16
	movl	8(%ebp),%eax
	movl	$-1,(%eax) 
.LN490:
	.stabn  68,0,49,.LN490-CARD64_SetMax		# line 49, column 15
	movl	8(%ebp),%eax
	movl	$-1,4(%eax) 
.LN491:
	.stabn  68,0,50,.LN491-CARD64_SetMax		# line 50, column 0
.LBE41:
	leave
	ret
	.Lab302 = 4
	.stabs "res:v19",160,0,8,8
	.stabn 192,0,0,.LBB41-CARD64_SetMax
	.stabn 224,0,0,.LBE41-CARD64_SetMax
	.stabs "CARD64_SetOne:F16",36,0,0,CARD64_SetOne
	.align 4
CARD64_SetOne:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab303, %esp
.LN492:
	.stabn  68,0,34,.LN492-CARD64_SetOne		# line 34, column 1
.LBB42:
.LN493:
	.stabn  68,0,35,.LN493-CARD64_SetOne		# line 35, column 16
	movl	8(%ebp),%eax
	movl	$0,(%eax) 
.LN494:
	.stabn  68,0,36,.LN494-CARD64_SetOne		# line 36, column 15
	movl	8(%ebp),%eax
	movl	$1,4(%eax) 
.LN495:
	.stabn  68,0,37,.LN495-CARD64_SetOne		# line 37, column 0
.LBE42:
	leave
	ret
	.Lab303 = 4
	.stabs "res:v19",160,0,8,8
	.stabn 192,0,0,.LBB42-CARD64_SetOne
	.stabn 224,0,0,.LBE42-CARD64_SetOne
	.stabs "CARD64_SetZero:F16",36,0,0,CARD64_SetZero
	.align 4
CARD64_SetZero:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab304, %esp
.LN496:
	.stabn  68,0,21,.LN496-CARD64_SetZero		# line 21, column 1
.LBB43:
.LN497:
	.stabn  68,0,22,.LN497-CARD64_SetZero		# line 22, column 16
	movl	8(%ebp),%eax
	movl	$0,(%eax) 
.LN498:
	.stabn  68,0,23,.LN498-CARD64_SetZero		# line 23, column 15
	movl	8(%ebp),%eax
	movl	$0,4(%eax) 
.LN499:
	.stabn  68,0,24,.LN499-CARD64_SetZero		# line 24, column 0
.LBE43:
	leave
	ret
	.Lab304 = 4
	.stabs "res:v19",160,0,8,8
	.stabn 192,0,0,.LBB43-CARD64_SetZero
	.stabn 224,0,0,.LBE43-CARD64_SetZero
	.stabs "CARD64:F16",36,0,0,CARD64
	.align 4
CARD64:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab305, %esp
.LN500:
	.stabn  68,0,1173,.LN500-CARD64		# line 1173, column 1
.LBB44:
.LN501:
	.stabn  68,0,1175,.LN501-CARD64		# line 1175, column 3
	jmp	.Lab306
.Lab307:
.LN502:
	.stabn  68,0,1176,.LN502-CARD64		# line 1176, column 5
	call	exit_
.Lab306:
.LN503:
	.stabn  68,0,1180,.LN503-CARD64		# line 1180, column 3
	call	CARD64_InitPow2Table
.LN504:
	.stabn  68,0,1181,.LN504-CARD64		# line 1181, column 3
	call	CARD64_InitPow10Table
.LN505:
	.stabn  68,0,1182,.LN505-CARD64		# line 1182, column 0
.LBE44:
	leave
	ret
	.Lab305 = 4
	.stabs "Bitwidth:c=i64",128,0,0,0
	.stabs "MaxDecimalDigits:c=i20",128,0,0,0
	.stabn 192,0,0,.LBB44-CARD64
	.stabn 224,0,0,.LBE44-CARD64
	.stabs "CARD64_s:Gs680powerOf10:28=ar4;0;20;19,4096,1344;powerOf2:29=ar4;0;63;19,0,4096;;",32,0,0,0

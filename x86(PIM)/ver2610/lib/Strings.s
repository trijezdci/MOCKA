	.text
	.stabs "/mnt/mocka32/ver2610/lib/",100,0,0,.LBB0
	.stabs "Strings.mod",100,0,0,.LBB0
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
	.globl	Strings
	.globl	Strings_CAPS
	.globl	Strings_compare
	.globl	Strings_Concat
	.globl	Strings_Copy
	.globl	Strings_pos
	.globl	Strings_Delete
	.globl	Strings_Insert
	.globl	Strings_Length
	.globl	Strings_StrEq
	.globl	Strings_Append
	.globl	Strings_Assign
	.globl	Strings_EmptyString
	.stabs "Strings_CAPS:F16",36,0,0,Strings_CAPS
	.align 4
Strings_CAPS:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab1, %esp
.LN1:
	.stabn  68,0,215,.LN1-Strings_CAPS		# line 215, column 3
.LBB1:
.LN2:
	.stabn  68,0,216,.LN2-Strings_CAPS		# line 216, column 5
	movl	12(%ebp),%eax
	movl	%eax,-12(%ebp) 
	cmpl	$0,-12(%ebp)
	jb	.Lab2
	movl	$0,-8(%ebp) 
	movl	-12(%ebp),%eax
	movl	%eax,-16(%ebp) 
.Lab3:
.LN3:
	.stabn  68,0,217,.LN3-Strings_CAPS		# line 217, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab4
.Lab5:
.LN4:
	.stabn  68,0,217,.LN4-Strings_CAPS		# line 217, column 32
	leave
	ret
.Lab4:
.LN5:
	.stabn  68,0,218,.LN5-Strings_CAPS		# line 218, column 15
	movl	-8(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	cmpb	$97,%al
	jl	.Lab6
	cmpb	$122,%al
	jg	.Lab6
	subb	$32,%al
.Lab6:
	movb	%al,(%ebx) 
.LN6:
	.stabn  68,0,216,.LN6-Strings_CAPS		# line 216, column 5
	movl	-8(%ebp),%eax
	cmpl	-16(%ebp),%eax
	jae	.Lab2
	incl	-8(%ebp) 
	jmp	.Lab3
.Lab2:
.LN7:
	.stabn  68,0,217,.LN7-Strings_CAPS		# line 217, column 0
.LBE1:
	leave
	ret
	.Lab1 = 16
	.stabs "ix:4",128,0,4,-8
	.stabs "str:p19=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB1-Strings_CAPS
	.stabn 224,0,0,.LBE1-Strings_CAPS
	.stabs "Strings_compare:F7",36,0,0,Strings_compare
	.align 4
Strings_compare:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab7, %esp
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
.LN8:
	.stabn  68,0,191,.LN8-Strings_compare		# line 191, column 3
.LBB2:
.LN9:
	.stabn  68,0,192,.LN9-Strings_compare		# line 192, column 8
	movl	$0,-8(%ebp) 
	jmp	.Lab8
.Lab9:
.LN10:
	.stabn  68,0,194,.LN10-Strings_compare		# line 194, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%bl
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	(%eax),%bl
	jae	.Lab13
.Lab12:
.LN11:
	.stabn  68,0,195,.LN11-Strings_compare		# line 195, column 9
	movl	$-1,%eax
	leave
	ret
	jmp	.Lab11
.Lab13:
.LN12:
	.stabn  68,0,196,.LN12-Strings_compare		# line 196, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%bl
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	(%eax),%bl
	jbe	.Lab16
.Lab15:
.LN13:
	.stabn  68,0,197,.LN13-Strings_compare		# line 197, column 9
	movl	$1,%eax
	leave
	ret
	jmp	.Lab14
.Lab16:
.LN14:
	.stabn  68,0,198,.LN14-Strings_compare		# line 198, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab17
.Lab18:
.LN15:
	.stabn  68,0,199,.LN15-Strings_compare		# line 199, column 9
	movl	$0,%eax
	leave
	ret
.Lab17:
.Lab14:
.Lab11:
.LN16:
	.stabn  68,0,201,.LN16-Strings_compare		# line 201, column 7
	incl	-8(%ebp) 
.Lab8:
.LN17:
	.stabn  68,0,193,.LN17-Strings_compare		# line 193, column 29
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab10
.Lab19:
	movl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	jbe	.Lab9
.Lab10:
.LN18:
	.stabn  68,0,203,.LN18-Strings_compare		# line 203, column 5
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab22
.Lab21:
.LN19:
	.stabn  68,0,204,.LN19-Strings_compare		# line 204, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab25
.Lab24:
.LN20:
	.stabn  68,0,204,.LN20-Strings_compare		# line 204, column 31
	movl	$0,%eax
	leave
	ret
	jmp	.Lab23
.Lab25:
.LN21:
	.stabn  68,0,204,.LN21-Strings_compare		# line 204, column 45
	movl	$1,%eax
	leave
	ret
.Lab23:
	jmp	.Lab20
.Lab22:
.LN22:
	.stabn  68,0,205,.LN22-Strings_compare		# line 205, column 5
	movl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	ja	.Lab28
.Lab27:
.LN23:
	.stabn  68,0,206,.LN23-Strings_compare		# line 206, column 7
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab31
.Lab30:
.LN24:
	.stabn  68,0,206,.LN24-Strings_compare		# line 206, column 31
	movl	$0,%eax
	leave
	ret
	jmp	.Lab29
.Lab31:
.LN25:
	.stabn  68,0,206,.LN25-Strings_compare		# line 206, column 45
	movl	$-1,%eax
	leave
	ret
.Lab29:
	jmp	.Lab26
.Lab28:
.LN26:
	.stabn  68,0,208,.LN26-Strings_compare		# line 208, column 7
	movl	$0,%eax
	leave
	ret
.Lab26:
.Lab20:
.LN27:
	.stabn  68,0,209,.LN27-Strings_compare		# line 209, column 0
	call	ReturnErr_
.LBE2:
	leave
	ret
	.Lab7 = 8
	.stabs "ix:4",128,0,4,-8
	.stabs "s2:p20=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "s1:p20",160,0,8,8
	.stabn 192,0,0,.LBB2-Strings_compare
	.stabn 224,0,0,.LBE2-Strings_compare
	.stabs "Strings_Concat:F16",36,0,0,Strings_Concat
	.align 4
Strings_Concat:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab32, %esp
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
.LN28:
	.stabn  68,0,169,.LN28-Strings_Concat		# line 169, column 3
.LBB3:
.LN29:
	.stabn  68,0,171,.LN29-Strings_Concat		# line 171, column 7
	movl	$0,-8(%ebp) 
.Lab33:
.LN30:
	.stabn  68,0,173,.LN30-Strings_Concat		# line 173, column 17
	movl	-8(%ebp),%ebx
 	addl	24(%ebp),%ebx 
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN31:
	.stabn  68,0,174,.LN31-Strings_Concat		# line 174, column 7
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab35
.Lab36:
.LN32:
	.stabn  68,0,174,.LN32-Strings_Concat		# line 174, column 30
	jmp	.Lab34
.Lab35:
.LN33:
	.stabn  68,0,175,.LN33-Strings_Concat		# line 175, column 7
	movl	-8(%ebp),%eax
	cmpl	28(%ebp),%eax
	jne	.Lab37
.Lab38:
.LN34:
	.stabn  68,0,175,.LN34-Strings_Concat		# line 175, column 33
	leave
	ret
.Lab37:
.LN35:
	.stabn  68,0,176,.LN35-Strings_Concat		# line 176, column 7
	incl	-8(%ebp) 
.LN36:
	.stabn  68,0,177,.LN36-Strings_Concat		# line 177, column 7
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	jbe	.Lab39
.Lab40:
.LN37:
	.stabn  68,0,177,.LN37-Strings_Concat		# line 177, column 29
	jmp	.Lab34
.Lab39:
	jmp	.Lab33
.Lab34:
.LN38:
	.stabn  68,0,180,.LN38-Strings_Concat		# line 180, column 5
	movl	20(%ebp),%eax
	movl	%eax,-16(%ebp) 
	cmpl	$0,-16(%ebp)
	jb	.Lab41
	movl	$0,-12(%ebp) 
	movl	-16(%ebp),%eax
	movl	%eax,-20(%ebp) 
.Lab42:
.LN39:
	.stabn  68,0,181,.LN39-Strings_Concat		# line 181, column 17
	movl	-8(%ebp),%ebx
 	addl	24(%ebp),%ebx 
	movl	-12(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN40:
	.stabn  68,0,182,.LN40-Strings_Concat		# line 182, column 7
	movl	-12(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab43
.Lab44:
.LN41:
	.stabn  68,0,182,.LN41-Strings_Concat		# line 182, column 30
	leave
	ret
.Lab43:
.LN42:
	.stabn  68,0,183,.LN42-Strings_Concat		# line 183, column 7
	incl	-8(%ebp) 
.LN43:
	.stabn  68,0,184,.LN43-Strings_Concat		# line 184, column 7
	movl	-8(%ebp),%eax
	cmpl	28(%ebp),%eax
	jbe	.Lab45
.Lab46:
.LN44:
	.stabn  68,0,184,.LN44-Strings_Concat		# line 184, column 33
	leave
	ret
.Lab45:
.LN45:
	.stabn  68,0,180,.LN45-Strings_Concat		# line 180, column 5
	movl	-12(%ebp),%eax
	cmpl	-20(%ebp),%eax
	jae	.Lab41
	incl	-12(%ebp) 
	jmp	.Lab42
.Lab41:
.LN46:
	.stabn  68,0,186,.LN46-Strings_Concat		# line 186, column 15
	movl	-8(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$0,(%eax) 
.LN47:
	.stabn  68,0,187,.LN47-Strings_Concat		# line 187, column 0
.LBE3:
	leave
	ret
	.Lab32 = 20
	.stabs "j:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "result:p21=s8start:*2,0,32;high:5,32,32;;",160,0,8,24
	.stabs "s2:p22=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "s1:p22",160,0,8,8
	.stabn 192,0,0,.LBB3-Strings_Concat
	.stabn 224,0,0,.LBE3-Strings_Concat
	.stabs "Strings_Copy:F16",36,0,0,Strings_Copy
	.align 4
Strings_Copy:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab47, %esp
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
.LN48:
	.stabn  68,0,149,.LN48-Strings_Copy		# line 149, column 3
.LBB4:
.LN49:
	.stabn  68,0,149,.LN49-Strings_Copy		# line 149, column 16
	movl	24(%ebp),%eax
	movb	$0,(%eax) 
.LN50:
	.stabn  68,0,151,.LN50-Strings_Copy		# line 151, column 5
	cmpl	$0,20(%ebp)
	jne	.Lab48
.Lab49:
.LN51:
	.stabn  68,0,151,.LN51-Strings_Copy		# line 151, column 21
	leave
	ret
.Lab48:
.LN52:
	.stabn  68,0,152,.LN52-Strings_Copy		# line 152, column 7
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	Strings_Length
	addl	$8, %esp
	movl	%eax,-12(%ebp) 
.LN53:
	.stabn  68,0,154,.LN53-Strings_Copy		# line 154, column 5
	movl	16(%ebp),%eax
	cmpl	-12(%ebp),%eax
	jb	.Lab50
.Lab51:
.LN54:
	.stabn  68,0,154,.LN54-Strings_Copy		# line 154, column 22
	leave
	ret
.Lab50:
.LN55:
	.stabn  68,0,156,.LN55-Strings_Copy		# line 156, column 5
	movl	-12(%ebp),%eax
 	subl	16(%ebp),%eax 
	cmpl	%eax,20(%ebp)
	jbe	.Lab52
.Lab53:
.LN56:
	.stabn  68,0,156,.LN56-Strings_Copy		# line 156, column 31
	movl	-12(%ebp),%eax
 	subl	16(%ebp),%eax 
	movl	%eax,20(%ebp) 
.Lab52:
.LN57:
	.stabn  68,0,158,.LN57-Strings_Copy		# line 158, column 5
	movl	20(%ebp),%eax
	cmpl	28(%ebp),%eax
	jbe	.Lab56
.Lab55:
.LN58:
	.stabn  68,0,159,.LN58-Strings_Copy		# line 159, column 11
	movl	$1,%eax
 	addl	28(%ebp),%eax 
	movl	%eax,20(%ebp) 
	jmp	.Lab54
.Lab56:
.LN59:
	.stabn  68,0,161,.LN59-Strings_Copy		# line 161, column 16
	movl	20(%ebp),%eax
 	addl	24(%ebp),%eax 
	movb	$0,(%eax) 
.Lab54:
.LN60:
	.stabn  68,0,163,.LN60-Strings_Copy		# line 163, column 5
	movl	20(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-16(%ebp) 
	cmpl	$0,-16(%ebp)
	jb	.Lab57
	movl	$0,-8(%ebp) 
	movl	-16(%ebp),%eax
	movl	%eax,-20(%ebp) 
.Lab58:
.LN61:
	.stabn  68,0,163,.LN61-Strings_Copy		# line 163, column 37
	movl	-8(%ebp),%ebx
 	addl	24(%ebp),%ebx 
	movl	16(%ebp),%eax
 	addl	-8(%ebp),%eax 
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN62:
	.stabn  68,0,163,.LN62-Strings_Copy		# line 163, column 5
	movl	-8(%ebp),%eax
	cmpl	-20(%ebp),%eax
	jae	.Lab57
	incl	-8(%ebp) 
	jmp	.Lab58
.Lab57:
.LN63:
	.stabn  68,0,164,.LN63-Strings_Copy		# line 164, column 0
.LBE4:
	leave
	ret
	.Lab47 = 20
	.stabs "L:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "res:p23=s8start:*2,0,32;high:5,32,32;;",160,0,8,24
	.stabs "len:p4",160,0,4,20
	.stabs "inx:p4",160,0,4,16
	.stabs "str:p24=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB4-Strings_Copy
	.stabn 224,0,0,.LBE4-Strings_Copy
	.stabs "Strings_pos:F4",36,0,0,Strings_pos
	.align 4
Strings_pos:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab59, %esp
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
.LN64:
	.stabn  68,0,120,.LN64-Strings_pos		# line 120, column 3
.LBB5:
.LN65:
	.stabn  68,0,121,.LN65-Strings_pos		# line 121, column 11
	movl	$0,-8(%ebp) 
.LN66:
	.stabn  68,0,122,.LN66-Strings_pos		# line 122, column 14
	movl	$1,%eax
 	addl	20(%ebp),%eax 
	movl	%eax,-20(%ebp) 
.Lab60:
	jmp	.Lab62
.Lab63:
.LN67:
	.stabn  68,0,126,.LN67-Strings_pos		# line 126, column 9
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	je	.Lab66
.Lab67:
	movl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	jne	.Lab65
.Lab66:
.LN68:
	.stabn  68,0,127,.LN68-Strings_pos		# line 127, column 11
	movl	-20(%ebp),%eax
	leave
	ret
.Lab65:
.LN69:
	.stabn  68,0,129,.LN69-Strings_pos		# line 129, column 9
	incl	-8(%ebp) 
.Lab62:
.LN70:
	.stabn  68,0,125,.LN70-Strings_pos		# line 125, column 24
	movl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%bl
	movl	8(%ebp),%eax
	cmpb	(%eax),%bl
	jne	.Lab63
.Lab64:
.LN71:
	.stabn  68,0,132,.LN71-Strings_pos		# line 132, column 9
	movl	$1,%eax
 	addl	-8(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.LN72:
	.stabn  68,0,132,.LN72-Strings_pos		# line 132, column 26
	movl	$1,-16(%ebp) 
.Lab68:
.LN73:
	.stabn  68,0,134,.LN73-Strings_pos		# line 134, column 9
	movl	-16(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab71
.Lab73:
	movl	-16(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab72
.Lab71:
.LN74:
	.stabn  68,0,135,.LN74-Strings_pos		# line 135, column 11
	movl	-8(%ebp),%eax
	leave
	ret
	jmp	.Lab70
.Lab72:
.LN75:
	.stabn  68,0,136,.LN75-Strings_pos		# line 136, column 9
	movl	-12(%ebp),%eax
	cmpl	20(%ebp),%eax
	ja	.Lab75
.Lab76:
	movl	-12(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab74
.Lab75:
.LN76:
	.stabn  68,0,137,.LN76-Strings_pos		# line 137, column 11
	movl	-20(%ebp),%eax
	leave
	ret
.Lab74:
.Lab70:
.LN77:
	.stabn  68,0,139,.LN77-Strings_pos		# line 139, column 9
	movl	-12(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%bl
	movl	-16(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	(%eax),%bl
	je	.Lab77
.Lab78:
.LN78:
	.stabn  68,0,139,.LN78-Strings_pos		# line 139, column 36
	jmp	.Lab69
.Lab77:
.LN79:
	.stabn  68,0,140,.LN79-Strings_pos		# line 140, column 9
	incl	-12(%ebp) 
.LN80:
	.stabn  68,0,140,.LN80-Strings_pos		# line 140, column 19
	incl	-16(%ebp) 
	jmp	.Lab68
.Lab69:
.LN81:
	.stabn  68,0,142,.LN81-Strings_pos		# line 142, column 7
	incl	-8(%ebp) 
	jmp	.Lab60
.Lab61:
.LN82:
	.stabn  68,0,143,.LN82-Strings_pos		# line 143, column 0
	call	ReturnErr_
.LBE5:
	leave
	ret
	.Lab59 = 20
	.stabs "NotFound:4",128,0,4,-20
	.stabs "j:4",128,0,4,-16
	.stabs "i:4",128,0,4,-12
	.stabs "Found:4",128,0,4,-8
	.stabs "str:p25=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "substr:p25",160,0,8,8
	.stabn 192,0,0,.LBB5-Strings_pos
	.stabn 224,0,0,.LBE5-Strings_pos
	.stabs "Strings_Delete:F16",36,0,0,Strings_Delete
	.align 4
Strings_Delete:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab79, %esp
.LN83:
	.stabn  68,0,107,.LN83-Strings_Delete		# line 107, column 3
.LBB6:
.LN84:
	.stabn  68,0,108,.LN84-Strings_Delete		# line 108, column 5
	cmpl	$0,20(%ebp)
	jne	.Lab80
.Lab81:
.LN85:
	.stabn  68,0,108,.LN85-Strings_Delete		# line 108, column 21
	leave
	ret
.Lab80:
.LN86:
	.stabn  68,0,109,.LN86-Strings_Delete		# line 109, column 7
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	Strings_Length
	addl	$8, %esp
	movl	%eax,-12(%ebp) 
.LN87:
	.stabn  68,0,110,.LN87-Strings_Delete		# line 110, column 5
	movl	16(%ebp),%eax
	cmpl	-12(%ebp),%eax
	ja	.Lab83
.Lab84:
	cmpl	$0,-12(%ebp)
	jne	.Lab82
.Lab83:
.LN88:
	.stabn  68,0,110,.LN88-Strings_Delete		# line 110, column 34
	leave
	ret
.Lab82:
.LN89:
	.stabn  68,0,111,.LN89-Strings_Delete		# line 111, column 5
	movl	20(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpl	-12(%ebp),%eax
	jb	.Lab85
.Lab86:
.LN90:
	.stabn  68,0,111,.LN90-Strings_Delete		# line 111, column 37
	movl	16(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	$0,(%eax) 
.LN91:
	.stabn  68,0,111,.LN91-Strings_Delete		# line 111, column 48
	leave
	ret
.Lab85:
.LN92:
	.stabn  68,0,112,.LN92-Strings_Delete		# line 112, column 5
	movl	20(%ebp),%eax
 	addl	16(%ebp),%eax 
	movl	%eax,-16(%ebp) 
	movl	-12(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-20(%ebp) 
	movl	-16(%ebp),%eax
	cmpl	-20(%ebp),%eax
	ja	.Lab87
	movl	-16(%ebp),%eax
	movl	%eax,-8(%ebp) 
	movl	-20(%ebp),%eax
	movl	%eax,-24(%ebp) 
.Lab88:
.LN93:
	.stabn  68,0,113,.LN93-Strings_Delete		# line 113, column 18
	movl	-8(%ebp),%ebx
 	subl	20(%ebp),%ebx 
 	addl	8(%ebp),%ebx 
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN94:
	.stabn  68,0,112,.LN94-Strings_Delete		# line 112, column 5
	movl	-8(%ebp),%eax
	cmpl	-24(%ebp),%eax
	jae	.Lab87
	incl	-8(%ebp) 
	jmp	.Lab88
.Lab87:
.LN95:
	.stabn  68,0,115,.LN95-Strings_Delete		# line 115, column 16
	movl	-12(%ebp),%eax
 	subl	20(%ebp),%eax 
 	addl	8(%ebp),%eax 
	movb	$0,(%eax) 
.LN96:
	.stabn  68,0,116,.LN96-Strings_Delete		# line 116, column 0
.LBE6:
	leave
	ret
	.Lab79 = 24
	.stabs "L:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "len:p4",160,0,4,20
	.stabs "inx:p4",160,0,4,16
	.stabs "str:p26=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB6-Strings_Delete
	.stabn 224,0,0,.LBE6-Strings_Delete
	.stabs "Strings_Insert:F16",36,0,0,Strings_Insert
	.align 4
Strings_Insert:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab89, %esp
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
.LN97:
	.stabn  68,0,94,.LN97-Strings_Insert		# line 94, column 3
.LBB7:
.LN98:
	.stabn  68,0,95,.LN98-Strings_Insert		# line 95, column 9
	movl	24(%ebp),%eax
	movl	%eax,-8(%ebp) 
.LN99:
	.stabn  68,0,96,.LN99-Strings_Insert		# line 96, column 7
	pushl	20(%ebp)
	pushl	16(%ebp)
	call	Strings_Length
	addl	$8, %esp
	movl	%eax,-20(%ebp) 
.LN100:
	.stabn  68,0,97,.LN100-Strings_Insert		# line 97, column 7
	pushl	12(%ebp)
	pushl	8(%ebp)
	call	Strings_Length
	addl	$8, %esp
	movl	%eax,-16(%ebp) 
.LN101:
	.stabn  68,0,98,.LN101-Strings_Insert		# line 98, column 5
	movl	-8(%ebp),%eax
	cmpl	-20(%ebp),%eax
	ja	.Lab91
.Lab92:
	cmpl	$0,-16(%ebp)
	jne	.Lab90
.Lab91:
.LN102:
	.stabn  68,0,98,.LN102-Strings_Insert		# line 98, column 34
	leave
	ret
.Lab90:
.LN103:
	.stabn  68,0,99,.LN103-Strings_Insert		# line 99, column 5
	movl	20(%ebp),%eax
 	subl	-16(%ebp),%eax 
	cmpl	%eax,-20(%ebp)
	jbe	.Lab93
.Lab94:
.LN104:
	.stabn  68,0,99,.LN104-Strings_Insert		# line 99, column 34
	movl	20(%ebp),%eax
 	subl	-16(%ebp),%eax 
	movl	%eax,-20(%ebp) 
.Lab93:
.LN105:
	.stabn  68,0,100,.LN105-Strings_Insert		# line 100, column 5
	movl	-20(%ebp),%eax
	movl	%eax,-24(%ebp) 
	movl	-8(%ebp),%eax
	movl	%eax,-28(%ebp) 
	movl	-24(%ebp),%eax
	cmpl	-28(%ebp),%eax
	jb	.Lab95
	movl	-24(%ebp),%eax
	movl	%eax,-12(%ebp) 
	movl	-28(%ebp),%eax
	movl	%eax,-32(%ebp) 
.Lab96:
.LN106:
	.stabn  68,0,100,.LN106-Strings_Insert		# line 100, column 41
	movl	-16(%ebp),%ebx
 	addl	-12(%ebp),%ebx 
 	addl	16(%ebp),%ebx 
	movl	-12(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN107:
	.stabn  68,0,100,.LN107-Strings_Insert		# line 100, column 5
	movl	-12(%ebp),%eax
	cmpl	-32(%ebp),%eax
	jbe	.Lab95
	decl	-12(%ebp) 
	jmp	.Lab96
.Lab95:
.LN108:
	.stabn  68,0,101,.LN108-Strings_Insert		# line 101, column 5
	movl	20(%ebp),%eax
 	subl	-8(%ebp),%eax 
	cmpl	%eax,-16(%ebp)
	jbe	.Lab97
.Lab98:
.LN109:
	.stabn  68,0,101,.LN109-Strings_Insert		# line 101, column 36
	movl	20(%ebp),%eax
 	subl	-8(%ebp),%eax 
 	addl	$1,%eax 
	movl	%eax,-16(%ebp) 
.Lab97:
.LN110:
	.stabn  68,0,102,.LN110-Strings_Insert		# line 102, column 5
	movl	-16(%ebp),%eax
 	subl	$1,%eax 
	movl	%eax,-36(%ebp) 
	cmpl	$0,-36(%ebp)
	jb	.Lab99
	movl	$0,-12(%ebp) 
	movl	-36(%ebp),%eax
	movl	%eax,-40(%ebp) 
.Lab100:
.LN111:
	.stabn  68,0,102,.LN111-Strings_Insert		# line 102, column 39
	movl	-12(%ebp),%ebx
 	addl	-8(%ebp),%ebx 
 	addl	16(%ebp),%ebx 
	movl	-12(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN112:
	.stabn  68,0,102,.LN112-Strings_Insert		# line 102, column 5
	movl	-12(%ebp),%eax
	cmpl	-40(%ebp),%eax
	jae	.Lab99
	incl	-12(%ebp) 
	jmp	.Lab100
.Lab99:
.LN113:
	.stabn  68,0,103,.LN113-Strings_Insert		# line 103, column 0
.LBE7:
	leave
	ret
	.Lab89 = 40
	.stabs "L:4",128,0,4,-20
	.stabs "l:4",128,0,4,-16
	.stabs "i:4",128,0,4,-12
	.stabs "inx:4",128,0,4,-8
	.stabs "Inx:p4",160,0,4,24
	.stabs "str:p27=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "substr:p28=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB7-Strings_Insert
	.stabn 224,0,0,.LBE7-Strings_Insert
	.stabs "Strings_Length:F4",36,0,0,Strings_Length
	.align 4
Strings_Length:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab101, %esp
.LN114:
	.stabn  68,0,77,.LN114-Strings_Length		# line 77, column 1
.LBB8:
.LN115:
	.stabn  68,0,78,.LN115-Strings_Length		# line 78, column 5
	movl	$0,-8(%ebp) 
.Lab102:
.LN116:
	.stabn  68,0,80,.LN116-Strings_Length		# line 80, column 5
	movl	-8(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab106
.Lab105:
.LN117:
	.stabn  68,0,81,.LN117-Strings_Length		# line 81, column 15
	movl	-8(%ebp),%eax
	movl	%eax,-12(%ebp) 
.LN118:
	.stabn  68,0,81,.LN118-Strings_Length		# line 81, column 21
	jmp	.Lab103
	jmp	.Lab104
.Lab106:
.LN119:
	.stabn  68,0,82,.LN119-Strings_Length		# line 82, column 5
	movl	-8(%ebp),%eax
	cmpl	12(%ebp),%eax
	jne	.Lab109
.Lab108:
.LN120:
	.stabn  68,0,83,.LN120-Strings_Length		# line 83, column 15
	movl	$1,%eax
 	addl	-8(%ebp),%eax 
	movl	%eax,-12(%ebp) 
.LN121:
	.stabn  68,0,83,.LN121-Strings_Length		# line 83, column 25
	jmp	.Lab103
	jmp	.Lab107
.Lab109:
.LN122:
	.stabn  68,0,85,.LN122-Strings_Length		# line 85, column 11
	incl	-8(%ebp) 
.Lab107:
.Lab104:
	jmp	.Lab102
.Lab103:
.LN123:
	.stabn  68,0,88,.LN123-Strings_Length		# line 88, column 3
	movl	-12(%ebp),%eax
	leave
	ret
.LN124:
	.stabn  68,0,89,.LN124-Strings_Length		# line 89, column 0
	call	ReturnErr_
.LBE8:
	leave
	ret
	.Lab101 = 12
	.stabs "len:4",128,0,4,-12
	.stabs "i:4",128,0,4,-8
	.stabs "str:p29=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB8-Strings_Length
	.stabn 224,0,0,.LBE8-Strings_Length
	.stabs "Strings_StrEq:F1",36,0,0,Strings_StrEq
	.align 4
Strings_StrEq:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab110, %esp
.LN125:
	.stabn  68,0,59,.LN125-Strings_StrEq		# line 59, column 4
.LBB9:
.LN126:
	.stabn  68,0,60,.LN126-Strings_StrEq		# line 60, column 13
	movl	12(%ebp),%eax
	movw	%ax,-8(%ebp) 
.LN127:
	.stabn  68,0,60,.LN127-Strings_StrEq		# line 60, column 32
	movl	20(%ebp),%eax
	movw	%ax,-10(%ebp) 
.LN128:
	.stabn  68,0,61,.LN128-Strings_StrEq		# line 61, column 9
	movw	$0,-6(%ebp) 
.Lab111:
.LN129:
	.stabn  68,0,63,.LN129-Strings_StrEq		# line 63, column 10
	movw	-6(%ebp),%ax
	cmpw	-8(%ebp),%ax
	ja	.Lab114
.Lab115:
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab113
.Lab114:
.LN130:
	.stabn  68,0,64,.LN130-Strings_StrEq		# line 64, column 13
	movw	-6(%ebp),%ax
	cmpw	-10(%ebp),%ax
	ja	.Lab117
.Lab116:
	movzwl	-6(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab118
.Lab117:
	movb	$1,-16(%ebp) 
	jmp	.Lab119
.Lab118:
	movb	$0,-16(%ebp) 
.Lab119:
	movb	-16(%ebp),%al
	leave
	ret
.Lab113:
.LN131:
	.stabn  68,0,66,.LN131-Strings_StrEq		# line 66, column 10
	movw	-6(%ebp),%ax
	cmpw	-10(%ebp),%ax
	ja	.Lab121
.Lab122:
	movzwl	-6(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab120
.Lab121:
.LN132:
	.stabn  68,0,67,.LN132-Strings_StrEq		# line 67, column 13
	movw	-6(%ebp),%ax
	cmpw	-8(%ebp),%ax
	ja	.Lab124
.Lab123:
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab125
.Lab124:
	movb	$1,-20(%ebp) 
	jmp	.Lab126
.Lab125:
	movb	$0,-20(%ebp) 
.Lab126:
	movb	-20(%ebp),%al
	leave
	ret
.Lab120:
.LN133:
	.stabn  68,0,69,.LN133-Strings_StrEq		# line 69, column 10
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	(%eax),%bl
	movzwl	-6(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	(%eax),%bl
	je	.Lab127
.Lab128:
.LN134:
	.stabn  68,0,69,.LN134-Strings_StrEq		# line 69, column 30
	movb	$0,%al
	leave
	ret
.Lab127:
.LN135:
	.stabn  68,0,70,.LN135-Strings_StrEq		# line 70, column 10
	incw	-6(%ebp) 
	jmp	.Lab111
.Lab112:
.LN136:
	.stabn  68,0,71,.LN136-Strings_StrEq		# line 71, column 0
	call	ReturnErr_
.LBE9:
	leave
	ret
	.Lab110 = 20
	.stabs "yhigh:3",128,0,2,-10
	.stabs "xhigh:3",128,0,2,-8
	.stabs "i:3",128,0,2,-6
	.stabs "y:p30=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "x:p30",160,0,8,8
	.stabn 192,0,0,.LBB9-Strings_StrEq
	.stabn 224,0,0,.LBE9-Strings_StrEq
	.stabs "Strings_Append:F16",36,0,0,Strings_Append
	.align 4
Strings_Append:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab129, %esp
.LN137:
	.stabn  68,0,44,.LN137-Strings_Append		# line 44, column 4
.LBB10:
.LN138:
	.stabn  68,0,45,.LN138-Strings_Append		# line 45, column 9
	movw	$0,-6(%ebp) 
.LN139:
	.stabn  68,0,45,.LN139-Strings_Append		# line 45, column 26
	movl	20(%ebp),%eax
	movw	%ax,-10(%ebp) 
	jmp	.Lab130
.Lab131:
.LN140:
	.stabn  68,0,46,.LN140-Strings_Append		# line 46, column 33
	incw	-6(%ebp) 
.Lab130:
.LN141:
	.stabn  68,0,46,.LN141-Strings_Append		# line 46, column 21
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab131
.Lab132:
.LN142:
	.stabn  68,0,47,.LN142-Strings_Append		# line 47, column 9
	movw	$0,-8(%ebp) 
.Lab133:
.LN143:
	.stabn  68,0,49,.LN143-Strings_Append		# line 49, column 10
	movw	-8(%ebp),%ax
	cmpw	-10(%ebp),%ax
	jbe	.Lab135
.Lab136:
.LN144:
	.stabn  68,0,49,.LN144-Strings_Append		# line 49, column 41
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	$0,(%eax) 
.LN145:
	.stabn  68,0,49,.LN145-Strings_Append		# line 49, column 52
	jmp	.Lab134
.Lab135:
.LN146:
	.stabn  68,0,50,.LN146-Strings_Append		# line 50, column 18
	movzwl	-6(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movzwl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN147:
	.stabn  68,0,50,.LN147-Strings_Append		# line 50, column 32
	incw	-6(%ebp) 
.LN148:
	.stabn  68,0,51,.LN148-Strings_Append		# line 51, column 10
	movzwl	-8(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab137
.Lab138:
.LN149:
	.stabn  68,0,51,.LN149-Strings_Append		# line 51, column 37
	jmp	.Lab134
.Lab137:
.LN150:
	.stabn  68,0,52,.LN150-Strings_Append		# line 52, column 10
	incw	-8(%ebp) 
	jmp	.Lab133
.Lab134:
.LN151:
	.stabn  68,0,53,.LN151-Strings_Append		# line 53, column 0
.LBE10:
	leave
	ret
	.Lab129 = 12
	.stabs "suffixhigh:3",128,0,2,-10
	.stabs "k:3",128,0,2,-8
	.stabs "i:3",128,0,2,-6
	.stabs "suffix:p31=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "dest:p31",160,0,8,8
	.stabn 192,0,0,.LBB10-Strings_Append
	.stabn 224,0,0,.LBE10-Strings_Append
	.stabs "Strings_Assign:F16",36,0,0,Strings_Assign
	.align 4
Strings_Assign:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab139, %esp
.LN152:
	.stabn  68,0,24,.LN152-Strings_Assign		# line 24, column 4
.LBB11:
.LN153:
	.stabn  68,0,26,.LN153-Strings_Assign		# line 26, column 11
	movl	12(%ebp),%eax
	movw	%ax,-8(%ebp) 
.LN154:
	.stabn  68,0,27,.LN154-Strings_Assign		# line 27, column 6
	movzwl	-8(%ebp),%eax
	cmpl	20(%ebp),%eax
	jbe	.Lab140
.Lab141:
.LN155:
	.stabn  68,0,28,.LN155-Strings_Assign		# line 28, column 13
	movl	20(%ebp),%eax
	movw	%ax,-8(%ebp) 
.Lab140:
.LN156:
	.stabn  68,0,31,.LN156-Strings_Assign		# line 31, column 8
	movw	$0,-6(%ebp) 
	jmp	.Lab142
.Lab143:
.LN157:
	.stabn  68,0,33,.LN157-Strings_Assign		# line 33, column 15
	movzwl	-6(%ebp),%ebx
 	addl	8(%ebp),%ebx 
	movzwl	-6(%ebp),%eax
 	addl	16(%ebp),%eax 
	movb	(%eax),%al
	movb	%al,(%ebx) 
.LN158:
	.stabn  68,0,34,.LN158-Strings_Assign		# line 34, column 8
	incw	-6(%ebp) 
.Lab142:
.LN159:
	.stabn  68,0,32,.LN159-Strings_Assign		# line 32, column 24
	movw	-6(%ebp),%ax
	cmpw	-8(%ebp),%ax
	ja	.Lab144
.Lab145:
	movzwl	-6(%ebp),%eax
 	addl	16(%ebp),%eax 
	cmpb	$0,(%eax)
	jne	.Lab143
.Lab144:
.LN160:
	.stabn  68,0,36,.LN160-Strings_Assign		# line 36, column 6
	movzwl	-6(%ebp),%eax
	cmpl	12(%ebp),%eax
	ja	.Lab146
.Lab147:
.LN161:
	.stabn  68,0,37,.LN161-Strings_Assign		# line 37, column 15
	movzwl	-6(%ebp),%eax
 	addl	8(%ebp),%eax 
	movb	$0,(%eax) 
.Lab146:
.LN162:
	.stabn  68,0,38,.LN162-Strings_Assign		# line 38, column 0
.LBE11:
	leave
	ret
	.Lab139 = 8
	.stabs "high:3",128,0,2,-8
	.stabs "i:3",128,0,2,-6
	.stabs "src:p32=s8start:*2,0,32;high:5,32,32;;",160,0,8,16
	.stabs "dst:p32",160,0,8,8
	.stabn 192,0,0,.LBB11-Strings_Assign
	.stabn 224,0,0,.LBE11-Strings_Assign
	.stabs "Strings_EmptyString:F16",36,0,0,Strings_EmptyString
	.align 4
Strings_EmptyString:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab148, %esp
.LN163:
	.stabn  68,0,15,.LN163-Strings_EmptyString		# line 15, column 4
.LBB12:
.LN164:
	.stabn  68,0,16,.LN164-Strings_EmptyString		# line 16, column 14
	movl	8(%ebp),%eax
	movb	$0,(%eax) 
.LN165:
	.stabn  68,0,17,.LN165-Strings_EmptyString		# line 17, column 0
.LBE12:
	leave
	ret
	.Lab148 = 4
	.stabs "str:p33=s8start:*2,0,32;high:5,32,32;;",160,0,8,8
	.stabn 192,0,0,.LBB12-Strings_EmptyString
	.stabn 224,0,0,.LBE12-Strings_EmptyString
	.stabs "Strings:F16",36,0,0,Strings
	.align 4
Strings:
	pushl	%ebp
	movl	%esp,%ebp
	subl	$.Lab149, %esp
.LN166:
	.stabn  68,0,222,.LN166-Strings		# line 222, column 1
.LBB13:
.LN167:
	.stabn  68,0,223,.LN167-Strings		# line 223, column 0
.LBE13:
	leave
	ret
	.Lab149 = 4
	.stabs "String:t34=ar4;0;255;2",128,0,0,0
	.stabn 192,0,0,.LBB13-Strings
	.stabn 224,0,0,.LBE13-Strings

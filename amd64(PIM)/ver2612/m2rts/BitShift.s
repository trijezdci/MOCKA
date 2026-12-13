/* BitShift.s - 8, 16, 32, and 64-bit shift primitives for AMD64 (SysV ABI) */

        .globl  Shl8_, Shr8_, AShr8_
        .globl  Shl16_, Shr16_, AShr16_
        .globl  Shl32_, Shr32_, AShr32_
        .globl  Shl64_, Shr64_, AShr64_
        .globl  Shl8, Shr8, AShr8, Shl16, Shr16, AShr16
        .globl  Shl32, Shr32, AShr32, Shl64, Shr64, AShr64
        .set    Shl8, Shl8_
        .set    Shr8, Shr8_
        .set    AShr8, AShr8_
        .set    Shl16, Shl16_
        .set    Shr16, Shr16_
        .set    AShr16, AShr16_
        .set    Shl32, Shl32_
        .set    Shr32, Shr32_
        .set    AShr32, AShr32_
        .set    Shl64, Shl64_
        .set    Shr64, Shr64_
        .set    AShr64, AShr64_

        .text
        .balign 8
Shl8_:
        movl    %esi, %ecx
        cmpl    $8, %ecx
        jae     .Lzero8
        movzbl  %dil, %eax
        shlb    %cl, %al
        movzbl  %al, %eax
        ret
.Lzero8:
        xorl    %eax, %eax
        ret

        .balign 8
Shr8_:
        movl    %esi, %ecx
        cmpl    $8, %ecx
        jae     .Lzero8
        movzbl  %dil, %eax
        shrb    %cl, %al
        ret

        .balign 8
AShr8_:
        movl    %esi, %ecx
        movsbl  %dil, %eax
        cmpl    $8, %ecx
        jae     .Lasign8
        sarb    %cl, %al
        movzbl  %al, %eax
        ret
.Lasign8:
        sarl    $31, %eax
        movzbl  %al, %eax
        ret

        .balign 8
Shl16_:
        movl    %esi, %ecx
        cmpl    $16, %ecx
        jae     .Lzero16
        movzwl  %di, %eax
        shlw    %cl, %ax
        movzwl  %ax, %eax
        ret
.Lzero16:
        xorl    %eax, %eax
        ret

        .balign 8
Shr16_:
        movl    %esi, %ecx
        cmpl    $16, %ecx
        jae     .Lzero16
        movzwl  %di, %eax
        shrw    %cl, %ax
        ret

        .balign 8
AShr16_:
        movl    %esi, %ecx
        movswl  %di, %eax
        cmpl    $16, %ecx
        jae     .Lasign16
        sarw    %cl, %ax
        movzwl  %ax, %eax
        ret
.Lasign16:
        sarl    $31, %eax
        movzwl  %ax, %eax
        ret

        .balign 8
Shl32_:
        movl    %esi, %ecx
        cmpl    $32, %ecx
        jae     .Lzero32
        movl    %edi, %eax
        shll    %cl, %eax
        ret
.Lzero32:
        xorl    %eax, %eax
        ret

        .balign 8
Shr32_:
        movl    %esi, %ecx
        cmpl    $32, %ecx
        jae     .Lzero32
        movl    %edi, %eax
        shrl    %cl, %eax
        ret

        .balign 8
AShr32_:
        movl    %esi, %ecx
        movl    %edi, %eax
        cmpl    $32, %ecx
        jae     .Lasign32
        sarl    %cl, %eax
        ret
.Lasign32:
        sarl    $31, %eax
        ret

        .balign 8
Shl64_:
        movl    %esi, %ecx
        cmpl    $64, %ecx
        jae     .Lzero64
        movq    %rdi, %rax
        shlq    %cl, %rax
        ret
.Lzero64:
        xorl    %eax, %eax
        ret

        .balign 8
Shr64_:
        movl    %esi, %ecx
        cmpl    $64, %ecx
        jae     .Lzero64
        movq    %rdi, %rax
        shrq    %cl, %rax
        ret

        .balign 8
AShr64_:
        movl    %esi, %ecx
        movq    %rdi, %rax
        cmpl    $64, %ecx
        jae     .Lasign64
        sarq    %cl, %rax
        ret
.Lasign64:
        sarq    $63, %rax
        ret
/* EOF */

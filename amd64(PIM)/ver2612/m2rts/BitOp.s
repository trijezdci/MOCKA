/* BitOp.s - Support Library for BWAND, BWOR and BWNOT (AMD64 SysV ABI) */

        .text
        .globl BwAnd8_, BwOr8_, BwNot8_, BwAnd16_, BwOr16_, BwNot16_
        .globl BwAnd32_, BwOr32_, BwNot32_, BwAnd64_, BwOr64_, BwNot64_
        .globl BwAnd8, BwOr8, BwNot8, BwAnd16, BwOr16, BwNot16
        .globl BwAnd32, BwOr32, BwNot32, BwAnd64, BwOr64, BwNot64
        .set BwAnd8, BwAnd8_
        .set BwOr8, BwOr8_
        .set BwNot8, BwNot8_
        .set BwAnd16, BwAnd16_
        .set BwOr16, BwOr16_
        .set BwNot16, BwNot16_
        .set BwAnd32, BwAnd32_
        .set BwOr32, BwOr32_
        .set BwNot32, BwNot32_
        .set BwAnd64, BwAnd64_
        .set BwOr64, BwOr64_
        .set BwNot64, BwNot64_

        .balign 8
BwAnd8_:
        movl    %edi, %eax
        andl    %esi, %eax
        movzbl  %al, %eax
        ret

        .balign 8
BwOr8_:
        movl    %edi, %eax
        orl     %esi, %eax
        movzbl  %al, %eax
        ret

        .balign 8
BwNot8_:
        movl    %edi, %eax
        notl    %eax
        movzbl  %al, %eax
        ret

        .balign 8
BwAnd16_:
        movl    %edi, %eax
        andl    %esi, %eax
        movzwl  %ax, %eax
        ret

        .balign 8
BwOr16_:
        movl    %edi, %eax
        orl     %esi, %eax
        movzwl  %ax, %eax
        ret

        .balign 8
BwNot16_:
        movl    %edi, %eax
        notl    %eax
        movzwl  %ax, %eax
        ret

        .balign 8
BwAnd32_:
        movl    %edi, %eax
        andl    %esi, %eax
        ret

        .balign 8
BwOr32_:
        movl    %edi, %eax
        orl     %esi, %eax
        ret

        .balign 8
BwNot32_:
        movl    %edi, %eax
        notl    %eax
        ret

        .balign 8
BwAnd64_:
        movq    %rdi, %rax
        andq    %rsi, %rax
        ret

        .balign 8
BwOr64_:
        movq    %rdi, %rax
        orq     %rsi, %rax
        ret

        .balign 8
BwNot64_:
        movq    %rdi, %rax
        notq    %rax
        ret
/* EOF */

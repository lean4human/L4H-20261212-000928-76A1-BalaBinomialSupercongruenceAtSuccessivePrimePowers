# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Supercongruence at successive prime powers in OEIS A397436

## Original statement

    For each nonnegative integer $n$, define
    $$
    a(n)=\sum_{k=0}^{n}\binom{-n}{k}\binom{-3n}{k}.
    $$
    Is it true that, for every prime $p\ge 5$ and every integer $r\ge 2$,
    $$
    a(p^r)\equiv a(p^{r-1})\pmod{p^{3r+3}}?
    $$

## Source or original work

    Peter Bala, OEIS entry A397436, revision forty-four, first conjecture in the comments. The definition of the sequence is in the formulas section.

## Definitions and assumptions

    For an integer $m$ and a nonnegative integer $k$, the generalized binomial coefficient is
    $$
    \binom{m}{k}=\frac{\prod_{j=0}^{k-1}(m-j)}{k!}.
    $$
    The empty product is one. The sum defining $a(n)$ includes both endpoints.

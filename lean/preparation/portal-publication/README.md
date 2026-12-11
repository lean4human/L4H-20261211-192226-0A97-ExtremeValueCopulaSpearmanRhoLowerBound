# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Spearman’s rho lower bound for bivariate extreme-value copulas

## Original statement

    The lower inequality of Conjecture C Two asserts that for every bivariate extreme-value copula $C$,
    
    $$\frac{3\,\tau(C)}{2+\tau(C)}\le \rho(C).$$

## Source or original work

    Manuela Schreyer, Roland Paulin and Wolfgang Trutschnig, On the exact region determined by Kendall’s tau and Spearman’s rho. Version two, 2017. Section Six, printed page eighteen, left-hand inequality of Conjecture C Two. Equations One and Two on printed page two define the rank correlations.

## Definitions and assumptions

    Let $\mu_C$ be the probability measure on $[0,1]^2$ with distribution function $C(u,v)=\mu_C([0,u]\times[0,v])$ and two uniform margins on $[0,1]$. Extreme-value copulas satisfy max-stability for all unit-square coordinates and every positive real exponent.
    
    $$C(u^r,v^r)=C(u,v)^r \qquad (u,v\in[0,1],\ r>0).$$
    
    Kendall’s tau and Spearman’s rho are computed from that same measure.
    
    $$\tau(C)=4\int_{[0,1]^2} C(u,v)\,d\mu_C(u,v)-1,\qquad \rho(C)=12\int_{[0,1]^2} uv\,d\mu_C(u,v)-3.$$

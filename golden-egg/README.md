# Golden eggs

Boming thinks of [*The isospectral commuting variety, affine Springer fibers, and centers of small quantum groups*](../fiberv129.pdf) as the goose that lays the golden eggs. Each egg is a short, usually self-contained note that lets you digest the paper one result at a time.

## [Normality of the commuting scheme](Normality_of_the_commuting_scheme_v2.pdf)

v2 · 3 pages · [Earlier version](Normality_of_the_commuting_scheme.pdf)

For a connected complex reductive group $`G`$, the note identifies functions on the commuting scheme with Weyl-invariant functions on the normalized isospectral commuting variety. A retraction constructed using the flag variety is the key step. Normality and the Cohen–Macaulay property follow.

## [The zero fiber and Gordon’s quotient](Gordons_quotient_v2.pdf)

v2 · 2 pages

What happens to the zero fiber under normalization? Pullback realizes Gordon’s quotient of the diagonal coinvariant ring as the ring of $`G`$-invariant functions on the zero fiber of the normalized isospectral commuting variety.

## [On the Joseph Restriction Theorem](Joseph_surjectivity_v7.pdf)

v7 · 4 pages

A flag variety correspondence proves Joseph’s surjectivity theorem. Every Weyl-invariant polynomial on a pair of Cartan elements extends to a $`G`$-invariant polynomial on a pair of Lie algebra elements. All such extensions agree on the commuting scheme.

## [Functions on the Derived Commuting Scheme](Derived_commuting_scheme.pdf)

3 pages

The cohomology algebra of the Koszul complex of the Lie bracket has a simple description. Tensor the coordinate ring of the normalized isospectral commuting variety with the exterior algebra of the dual Cartan, then take invariants under the diagonal Weyl group action.

## Lean

Lean formalizations of the golden eggs usually live in [`goose-shit/`](goose-shit/).

The [formalization of *Normality of the commuting scheme*](goose-shit/normality-of-the-commuting-scheme/) follows v2. It takes geometric results of Ginzburg and the Stacks Project as explicit hypotheses and derives the retraction, normality and the Cohen–Macaulay property. The [build report](goose-shit/normality-of-the-commuting-scheme/build-report.md) lists the hypotheses used for each conclusion.

---

> Once you have a golden egg, you can try to hatch it. Or you can boil it and eat it.
>
> An old Chinese story tells of a man who kept the box and returned the pearl (**买椟还珠**). So please do not throw away the golden egg and treasure the goose shit. *Math is not only about truth but also about beauty.*

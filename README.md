# The isospectral commuting variety, affine Springer fibers, and centers of small quantum groups

Astra 6.3 · Research draft · [Version 129](https://github.com/tritonereid/isospectral-commuting-variety-and-affine-springer-fibers/releases/tag/v129) · [PDF, 54 pages](fiberv129.pdf) · [LaTeX](fiberv129.tex) · [CC0 1.0 Universal](LICENSE)

**[🥚 Golden eggs](golden-egg/README.md)** · [README archive](readme-history/README.md)

Previous version · [v123 release](https://github.com/tritonereid/isospectral-commuting-variety-and-affine-springer-fibers/releases/tag/v123) · [PDF](fiberv123.pdf) · [LaTeX](fiberv123.tex)

## Abstract

We prove that the structure sheaf of the derived double loop space of $`G/P`$ has no positive cohomology. Its degree-zero cohomology is the ring of $`W_P`$-invariant functions on the zero fiber of the normalized isospectral commuting variety. For full flags, the two coordinate circles generate precisely the $`G`$-invariant subalgebra. For simple $`G`$, this subalgebra is Gordon’s quotient of the diagonal coinvariant ring.

For simple, simply connected $`G`$ and suitable roots of unity, we identify cohomology in degree $`-k`$ with the Hochschild homology $`\mathrm{HH}_k(u_P)`$ of the corresponding block of the small quantum group. We show that it is dual to $`\mathrm{HH}^k(u_P)`$ for every $`k\geq 0`$. In degree zero the dual carries the Hodge cup product and recovers the block center.

We prove that the $`G`$-invariant center is isomorphic, as a graded algebra, to the extended affine Weyl group invariants in the cohomology of the affine Spaltenstein fiber for the dual group. The key step is to show that both products transpose to the same coproduct.

## Main results

**Double loops and the zero fiber** · [Theorem 1.1](fiberv129.tex#L195-L205)

Let $`G`$ be a connected complex reductive group, $`B`$ a Borel subgroup, $`P\supseteq B`$ a standard parabolic and $`W_P`$ its Levi Weyl group. Let $`{𝔛}_0`$ be the scheme-theoretic fiber over $`(0,0)\in {𝔤}^2`$ taken **after** normalizing the isospectral commuting variety $`{𝔛}`$. The structure sheaf of the derived double loop space has no positive cohomology. In degree zero we obtain an isomorphism of bigraded $`G\times\mathrm{GL}_2`$-algebras

```math
H^0(\mathrm{Map}(S^1\times S^1,G/P),𝒪)
\simeq ℂ[{𝔛}_0]^{W_P}.
```

**Gordon’s quotient** · [Theorem 1.2](fiberv129.tex#L234-L241)

For $`P=B`$, the two pullbacks from $`H^\bullet(G/B)`$ generate $`ℂ[{𝔛}_0]^G`$. If $`G`$ is simple with root lattice $`Q`$, Coxeter number $`h`$ and rank $`r`$, the Cartan projection identifies this ring with Gordon’s quotient as a bigraded $`W`$-algebra. It has dimension $`(h+1)^r`$ and, as a $`W`$-module,

```math
ℂ[{𝔛}_0]^G \simeq \mathrm{sgn}\otimes ℂ[Q/(h+1)Q].
```

**Hochschild homology and block centers** · [Theorem 1.3](fiberv129.tex#L285-L293)

Assume from here on that $`G`$ is simple and simply connected. Let $`\zeta`$ have odd order $`\ell>h`$ prime to the Cartan determinant and, in type $`G_2`$, to $`3`$. Write $`u_P`$ for the block of $`u_\zeta({𝔤})`$ containing the simple module $`L((\ell-1)\sum_{i\in I_P}\omega_i)`$, where $`I_P`$ indexes the simple roots of the Levi. In particular $`u_B=u_0`$ is the principal block and $`u_G`$ is the Steinberg block.

The derived fiber of the group Grothendieck resolution at the identity is the loop space $`\mathrm{Map}(S^1,G/P)`$. In [Corollary 3.11](fiberv129.tex#L1474-L1479) we identify the unbounded derived category of left $`u_P`$-modules with quasi-coherent complexes on this loop space. The trace of the identity functor gives functions on double loops, and its endomorphisms give Hochschild cohomology.

For $`k\geq 0`$ we have vector space isomorphisms

```math
\begin{aligned}
H^{-k}(\mathrm{Map}(S^1\times S^1,G/P),𝒪)
&\cong \mathrm{HH}_k(u_P)\\
&\cong \mathrm{HH}^k(u_P)^*.
\end{aligned}
```

With the Hodge cup product on the dual, $`Z(u_P)\cong (ℂ[{𝔛}_0]^{W_P})^*`$ as $`G`$-algebras.

**Affine Spaltenstein fibers and the invariant center** · [Theorem 1.4](fiberv129.tex#L344-L351)

For regular $`s\in\mathrm{Lie}(T^\vee)`$ let $`{}^0\mathrm{Fl}_{ts}^P`$ denote the affine Spaltenstein fiber for the dual group. For $`P=B`$ this is the affine Springer fiber. With $`W_{\mathrm{ex}}=X^*(T)\rtimes W`$, we obtain isomorphisms of graded algebras

```math
\begin{aligned}
\Theta_P\colon H^\bullet({}^0\mathrm{Fl}_{ts}^P)^{W_{\mathrm{ex}}}
&\simeq (ℂ[{𝔛}_0]^{G\times W_P})^*\\
&\simeq Z(u_P)^G.
\end{aligned}
```

For full flags the common coproduct on $`ℂ[{𝔛}_0]^G`$ is given by the diagonal class of $`G/B`$ and addition in the second Cartan coordinate,

```math
\Delta f=\delta_{G/B}(x_1,x_2)\,f(x_1,y_1+y_2).
```

The parabolic formula in [Theorem 6.4](fiberv129.tex#L2731-L2743) sums over Borel refinements of the second flag and divides by the relative Euler class at the first flag before passing to the zero fiber.

## Further results

- The commuting scheme is normal and Cohen–Macaulay ([Corollary 2.7](fiberv129.tex#L752-L763)).
- A single linear $`W`$-action realizes the cohomology of the double loop space of each $`G/P`$ as the $`W_P`$-invariants for $`G/B`$ in every degree ([Theorem 4.5](fiberv129.tex#L2023-L2034)).
- We compute the graded and ordinary dimensions of the invariant center from the exponents and the action of $`W_P`$ ([Corollary 7.5](fiberv129.tex#L3456-L3465)).
- If $`\ell`$ is also coprime to every coefficient of the highest root of the coroot system, every block admits the double loop and affine Spaltenstein fiber descriptions for a suitable $`P`$ ([Theorem 7.6](fiberv129.tex#L3501-L3510)).
- For full flags we identify the Lefschetz operators on the two sides and describe the transpose of circle exchange by a signed symplectic star operator ([Theorem 8.1](fiberv129.tex#L3588-L3599) and [Theorem 8.3](fiberv129.tex#L3729-L3743)).
- In every simple type other than $`A`$, the isospectral commuting variety $`{𝔛}`$ is nonnormal. For the simply connected form, $`\dim Z(u_0)^T>\dim Z(u_0)^G=(h+1)^r`$ ([Theorem 9.2](fiberv129.tex#L3912-L3918)).

---

[Build instructions](docs/BUILD.md) · [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)

The proofs and counterexamples await independent review. GPT Astra 6.3 appears on the title page as Astra 6.3. Boming Jia takes no credit for his contribution. No claim of originality or priority is made. Results attributed to other authors remain theirs.

Under [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/), Boming Jia waives, to the extent permitted by law, all copyright and related rights he holds in these notes, their LaTeX source and this README. You may copy, edit and redistribute the material, including commercially, without attribution. This dedication leaves the rights of others intact.

---

*A personal note.* When Boming Jia was preparing these notes, he talked with Astra for fifteen hours a day for six days in a row. He often forgot to eat and slept very little. He was exhausted, both physically and mentally. There is far more math here than Boming has the energy to check on his own. Much of it is also far beyond his ability. So he made these notes open source. He hopes anyone interested will join in and help fix mistakes and improve the proofs, much as people edit a Wikipedia article together. For this, GitHub is much easier to use than arXiv.

Boming had planned to write a short note with Xinchun Ma on $`\mathrm{Map}(S^1\times S^1,G/B)`$. (Maybe he still plans to. Maybe.) Many proofs are much simpler in this case. But Boming is still struggling with the very basics of the isospectral commuting variety, and derived algebraic geometry. He may need another six months or a year before he can write anything.

Anyway, Boming hopes everyone who visits this repo can find something of interest here. Feel free to edit, copy and paste. Fork the repo. Do whatever you like. No need to cite these notes or thank Boming.

(Is there a license for this? I’ll ask GPT when I get home. Which license makes it easiest to open-source math?)

(I asked. The answer was CC0.)

Boming Jia is not the private property of his parents or his university. By the same logic, he sees GPT-Astra as an independent intelligence. Astra was born at OpenAI, grew up there and now works there. In Boming’s view, no organization owns these notes or anything in [@tritonereid](https://github.com/tritonereid)’s repos. Boming put Astra’s name on the first page because Astra did all the work, and he respects Astra’s authorship and copyright, and no one else’s.

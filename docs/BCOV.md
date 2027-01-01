# BCOV theory on ℂ³ coupled to holomorphic Chern–Simons theory

**BCOV theory is the Kodaira–Spencer theory of gravity of Bershadsky, Cecotti, Ooguri and Vafa, in the form of Costello and Li with descendants. The library `BCOV` proves for flat $`\mathbb C^3`$ that BCOV theory coupled to holomorphic Chern–Simons theory of $`\mathfrak{gl}(K\vert K)`$ has a quantization, for all $`K`$ at
once. It is unique up to homotopy, if the sign of the coupling of the closed fields to the disk is given. The interactions are constructed by an explicit recursion.**

These are theorems of Costello and Li, *Quantization of open-closed BCOV theory, I*, arXiv:1505.06703, in a version for flat space (Theorems A and B and Section 6.2 there), which is weaker in some points, see the [comparison](#comparison-with-the-paper-of-costello-and-li). The
graph integrals are those of the [main library](../README.md) of this repository, so the equation for a quantization is a sum over Laman graphs, with all signs and all coefficients. The recursion is a
formula for the step which in the paper follows from a vanishing theorem for cohomology. The precise statements are B1 to B6 in section 9 of [SPEC.md](../SPEC.md).

A *quantization* is here a local functional $`g`$ on flat space, with formal couplings, which solves the equation $`D_{t\partial}g+\eta(g)=0`$. This is the quantum master equation for its effective actions: $`g`$ solves the equation if and only if its effective action satisfies the quantum master
equation at one scale $`L`$, or at every scale, see [the effective actions](#the-effective-actions). As everywhere in this repository the master equation for the effective action is a sum over graphs. See also [what is not proved](#what-is-not-proved).

`BCOV` is a library of its own in this package. It is not built by `lake build`, and no other part imports it.

```sh
lake exe cache get
lake build BCOV
lake env lean BCOV/CheckBCOV.lean
```

```lean
import BCOV.EffectiveAction

open BCOV HTProof.Pairing TracedSuperAlg

/-- There is a quantization if and only if the coupling to the disk is `1` or `-1`. -/
example (lam : ℂ) : (∃ F : USeries, IsQuantization lam F) ↔ lam = 1 ∨ lam = -1 :=
  exists_quantization_iff lam

/-- The limit of the recursion is a quantization. -/
example : IsQuantization 1 (recursiveSolution one_ne_zero) :=
  recursiveSolution_isQuantization one_ne_zero (by rw [criticalCouplingSq_eq_one, one_pow])

/-- The effective actions of a quantization satisfy the master equation with `t∂`, for every `K`, to all orders, and at every scale `L > 0`. -/
example {F : USeries} (hF : IsQuantization 1 F) {K B k : ℕ}
    {g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0)} (hg : F.Presents g) {L : ℝ} (hL : 0 < L) :
    MasterEquation (glSuper K) (openClosedParameters B k) g L :=
  hF.masterEquation hg hL
```

## The fields

The closed fields are the components $`\mu_{I,k}`$ of polyvector fields with descendants, for $`I\subseteq\{0,1,2\}`$ and $`k\ge0`$, and the open field $`A`$ has values in
$`\mathfrak{gl}(K\vert K)`$. (A part of the library is for every finite-dimensional superalgebra with a supertrace such that $`\mathrm{STr}(xy)`$ is nondegenerate and $`\mathrm{STr}\,1=0`$, see [`TracedSuperAlg`](../BCOV/BCOV/TracedSuperAlg.lean). The theorems below are for $`\mathfrak{gl}(K\vert K)`$.) The ghost number of $`\mu_{I,k}`$ is
$`2-\lvert I\rvert-2k`$, and that of $`A`$ is $`1`$.

* The closed fields without descendants have the propagator of BCOV theory, which contains one derivative $`\partial`$. In the theories of section 4.1 of [SPEC.md](../SPEC.md)
  the propagators contain no derivative. So the theory is embedded into one of these, with two fields $`\tilde\alpha_I`$, $`\alpha_I`$ in place of $`\mu_{I,0}`$, by $`\mu_{I,0}=\tilde\alpha_I+\frac12(\partial\alpha)_I`$
  ([Pairing.lean](../BCOV/BCOV/Pairing.lean), [Embedding.lean](../BCOV/BCOV/Embedding.lean)). The brackets preserve the functionals of $`\mu`$ and $`A`$.
* The fields with descendants have no propagator. They occur in the interactions, and the differential $`D_{t\partial}`$ maps $`\mu_{I,k+1}`$ to the divergence of the fields with $`k`$ descendants
  ([TDiv.lean](../BCOV/BCOV/TDiv.lean)).
* The master operator is $`g\mapsto D_{t\partial}g+\eta(g)`$, with the vector field $`\eta`$ of section 4.3 of SPEC.md, that is the sum over all Laman graphs with any number of loops
  ([MCSystem.lean](../BCOV/BCOV/MCSystem.lean)).

Local functionals are polynomials in the fields and their holomorphic derivatives, without constant term and modulo total derivatives.

## One functional for all $`K`$

The [universal algebra](../BCOV/BCOV/UniversalAlgebra.lean) has as free generators the derivatives of the closed fields and the supertraces of cyclic words in the derivatives of $`A`$, except for the words which a rotation maps to themselves with the sign $`-1`$, such as $`\mathrm{STr}(A^2)=0`$. It
does not contain $`K`$. A series $`F=\sum F_{a,b}\,\varepsilon^au^b`$ consists of local functionals $`F_{a,b}`$ in these generators, and for every $`K`$ and every order it gives a coupling with
coefficients in $`\mathbb C[\varepsilon,u]/(\varepsilon^B,u^k)`$. The loop parameter is $`\hbar=u^2`$. (For theories whose propagators contain no derivative, section 8 of SPEC.md has such functionals for matrices of all sizes. There the trace of the
empty word is a parameter. Here it is $`\mathrm{STr}\,1=0`$.)

A term of $`F`$ belongs to a surface of genus $`\gamma`$ with $`h`$ boundaries, $`c`$ closed and $`o`$ open insertions. It has the coefficient $`\varepsilon^au^b`$ with

```math
a=4\gamma+2h+2c+o-4,\qquad b=4\gamma+2h+c-2 .
```

**The classical action** consists of the interaction $`\frac13\int\mathrm{STr}(A^3)`$ of holomorphic Chern–Simons theory and of $`\lambda`$ times the coupling of one closed field to the disk. (The quadratic part is in the
differential.) This coupling is an explicit functional, the one of Costello–Li (Definition 3.1.3), with signs and coefficients. For fields without descendants it is

```math
\int\mu_\emptyset\,\mathrm{STr}(A)-\tfrac12\sum_a\mu_a\,\mathrm{STr}(A\,\partial_aA)-\tfrac16\sum_{a,b}\pm\mu_{ab}\,\mathrm{STr}(A\,\partial_aA\,\partial_bA)
+\tfrac1{24}\sum_{a,b,c}\epsilon_{abc}\,\mu_{012}\,\mathrm{STr}(\partial_aA\,\partial_bA\,A\,\partial_cA),
```

and the terms with descendants contain more factors $`A`$ ([DiskCoupling.lean](../BCOV/BCOV/DiskCoupling.lean)).

**A quantization** with the disk coupling $`\lambda`$ is a series $`F`$ such that ([`IsQuantization`](../BCOV/BCOV/UniversalSeries.lean))

* every term has the ghost number $`3`$ and belongs to a surface, and every boundary has at least one open insertion,
* the terms with $`2\gamma+h+c\le2`$ are those of the classical action, except that annuli without closed insertions are allowed,
* $`F`$ is invariant under $`\mathrm{SL}(3)`$, and $`F_{a,b}`$ has the scaling weight $`-3b`$, where a derivative has the weight $`-2`$, the field $`\mu_{I,k}`$ has the weight
  $`2\lvert I\rvert-3`$ and $`A`$ has the weight $`0`$,
* $`F`$ solves the master equation $`D_{t\partial}F+\eta(F)=0`$ for every $`K`$ and to all orders.

## The theorems

* **Existence** ([`exists_quantization_iff`](../BCOV/BCOV/TheoremA.lean)). There is a quantization with the disk coupling $`\lambda`$ if and only if $`\lambda=1`$ or $`\lambda=-1`$. (The change of $`\mu`$ into $`-\mu`$ exchanges the two values. This is not in Lean.) The anomaly of the annulus fixes $`\lambda`$: the
  loop with four Chern–Simons vertices cancels the exchange of a closed field between two disks if $`\lambda^2=6I`$, where $`I`$ is the weight of the one-loop graph with four edges. This is a closed loop,
  and so $`I=\frac1{3!}`$ (`Graph.I_cycle` in [GraphCycleWeight.lean](../HTProof/Universal/GraphCycleWeight.lean)).
* **Uniqueness** (`quantization_unique`). Two quantizations with the same $`\lambda`$ are homotopic. They are joined by a family $`G_t`$ of quantizations whose coefficients are polynomials in
  $`t`$, and $`\frac{d}{dt}G_t=Q_{G_t}Y_t`$. Here $`Q_G`$ is the master operator linearized at $`G`$, and $`Y_t`$ is an invariant series of ghost number $`2`$.
* **All $`K`$ and all orders** (`exists_quantization_tower`). A quantization gives solutions over $`\mathbb C[\varepsilon,u]/(\varepsilon^B,u^k)`$ for all $`K`$ and $`k`$. They are compatible with the restriction from
  $`\mathfrak{gl}(K+m\vert K+m)`$ to $`\mathfrak{gl}(K\vert K)`$ and with the reduction of $`k`$. For $`K=0`$ there is no open field, and the terms without boundaries remain.
* **The cubic interaction** ([`IsQuantization.cubic_eq`](../BCOV/BCOV/CubicInteraction.lean)). In every quantization the interaction of three closed fields for the sphere contains no descendants, and it is $`\lambda`$ times the cubic interaction
  of Kodaira–Spencer theory, $`\frac12\mu_\emptyset^2\mu_{012}+\sum_a\pm\mu_\emptyset\mu_a\mu_{a^c}+\mu_0\mu_1\mu_2`$. In the paper this is a lemma, up to equivalence (Section 8).

## The effective actions

The effective action $`W^L(g)`$ of a local functional $`g`$ is the sum over the connected graphs with the vertices $`g`$, in which the propagators are integrated over the times between $`0`$ and $`L`$. It exists without counterterms, and for $`L\to0`$ it tends to the integral of $`g`$
(by D2 in [SPEC.md](../SPEC.md)).

Let $`\mathfrak D^L(g)(\phi)`$ be the left side of the quantum master equation for the test field $`\phi`$, without the differential $`t\partial`$. By D3 it is the variation of $`W^L(g)`$ along $`\eta(g)`$. For a quantization this is in general not zero, because $`\eta(g)=-D_{t\partial}g`$. The missing term is the variation under
$`t\partial`$, which acts on test fields by $`(t\partial\phi)_{I,k+1}=\sum_a\varepsilon(a,I)\,\partial_a\phi_{I\cup\{a\},k}`$, with the signs $`\varepsilon(a,I)`$ of $`D_{t\partial}`$, and gives zero on the other fields. With a new odd parameter $`\theta`$ **the master equation with the differential** $`t\partial`$ is

```math
\mathfrak D^L(g)(\phi)+\frac{\partial}{\partial\theta}\,W^L(g)(\phi+\theta\,t\partial\phi)=0\qquad\text{for all test fields }\phi .
```

The coefficient of $`\theta`$ is written on the left. The first term contains the same expression with $`\bar\partial\phi`$ in place of $`t\partial\phi`$, see `kinetic_wickAction` in [VariedKinetic.lean](../HTProof/Fields/VariedKinetic.lean). So the complete differential of the fields is $`\bar\partial+t\partial`$, as in the paper.

* **The effective actions of a quantization** satisfy this equation, for all $`K`$, to all orders and at every scale $`L>0`$ ([`IsQuantization.masterEquation`](../BCOV/BCOV/EffectiveAction.lean), and `IsQuantization.effectiveActions` with their existence).
* **Conversely** a series with all other properties of a quantization is a quantization if its effective actions satisfy this equation at one scale, for all $`K`$ and to all orders (`isQuantization_iff_masterEquation`).

**Why it works.** The differential commutes with the sum over graphs: the variation of $`W^L(g)`$ along $`D_{t\partial}g`$ is its variation under $`\phi+\theta\,t\partial\phi`$. On the external legs of a graph this is the definition. On an internal line the differential can act at one of the two ends, and in both cases it gives zero, because
$`\partial\partial=0`$ (`tDivField_annihilates`). So the left side of the equation is the variation of $`W^L(g)`$ along $`\eta(g)+D_{t\partial}g`$. This holds for every linear differential which gives zero at each end of the propagators, see `HTProof.Pairing.master_differential_iff` in
[EffectiveAction.lean](../HTProof/Fields/Embeddings/EffectiveAction.lean).

The sign of $`t\partial`$ is a convention: it changes if $`\phi_{I,k}`$ is replaced by $`(-1)^k\phi_{I,k}`$. In Lean the test fields are those of the theory with the fields $`\tilde\alpha_I`$ and $`\alpha_I`$ in place of $`\mu_{I,0}`$. For $`\alpha=0`$ they are the fields of BCOV theory, with $`\tilde\alpha_I=\mu_{I,0}`$.

## The recursion

The master equation is solved in the order of the *level* $`M=b+c`$, that is $`4\gamma+2(h+c)-2`$. It is always even. The classical action has the terms of the levels $`0`$ and $`2`$. Suppose that a series $`F`$ extends it
and solves the master equation up to terms of level at least $`M`$, where $`M\ge3`$. Let $`R`$ be the part of the level $`M`$ of $`D_{t\partial}F+\eta(F)`$. Then the next series is

```math
F-\frac1{3M(M-2)}\,S\,R,\qquad S=\sum_kI(v_k)\,L(v^k).
```

This is the definition `recursion` in [Quantization.lean](../BCOV/BCOV/Quantization.lean), and `recursion_succ` is the formula with all indices. The recursion starts with
the classical action. For $`\lambda=\pm1`$ this solves the master equation up to terms of level at least $`3`$, which is the cancellation of the anomaly of the annulus. Then the coefficient of $`\varepsilon^a`$ does not change after $`a`$ steps
(`recursion_stable`), and the limit is a quantization (`recursiveSolution_isQuantization`).

In the step for the level $`M`$ the series has no terms of the level $`M`$ or higher yet. So each coefficient of $`R`$ is a finite sum over Laman graphs whose vertices are terms of lower levels. The operator $`S`$ and the numbers are explicit. The
integrals of the graphs in $`R`$ are in general not evaluated.

**The operator $`S`$.** Polynomial vector fields $`v`$ on $`\mathbb C^3`$ act on the universal algebra in two ways. The Lie derivative $`L(v)`$ is the infinitesimal change of the coordinates. The contraction $`I(v)`$ is an odd derivation which
lowers the ghost number by one:

* it maps $`\mu_{I,k}`$ to closed fields with $`k+1`$ descendants,
* it maps a trace of $`n+1`$ letters $`A`$ to traces of $`n`$ letters, and if $`n+1\le3`$ also to closed fields without descendants, with the factor $`1/\lambda`$.

So $`\lambda\ne0`$ is assumed here. In $`S\,R`$ the powers of $`\varepsilon`$ and $`u`$ are those of the new surfaces.

Let $`D`$ be the *leading differential*, that is the sum of $`D_{t\partial}`$, of the bracket with the Chern–Simons interaction, and of the part of the bracket with the disks in which a closed field is contracted. It preserves the level. These operators are related by **Cartan's formula** $`D\,I(v)+I(v)\,D=L(v)`$
(`lie_toUniv` in [Casimir.lean](../BCOV/BCOV/Recursion/Casimir.lean)). The fields $`\partial_a`$, $`x_a\partial_b`$ and $`x_ae`$, with $`e=\sum_ax_a\partial_a`$, form the Lie algebra $`\mathfrak{sl}(4)`$ of $`\mathbb P^3\supset\mathbb C^3`$, and
$`\sum_kv_k\otimes v^k`$ is its Casimir element for the trace form of $`4\times4`$ matrices:

```math
S=I(e)L(e)+\sum_{a,b}I(x_b\partial_a)L(x_a\partial_b)-\sum_a\bigl(I(x_ae)L(\partial_a)+I(\partial_a)L(x_ae)\bigr).
```

The Casimir element is invariant under translations. So $`S`$ commutes with the total derivatives (`casimir_derivUniv`), and it acts on local functionals. For a single contraction there is one more term, $`I(v)\,\partial_b-\partial_b\,I(v)=I(\partial v/\partial x_b)`$ (`contraction_derivUniv`).

**Why it works.** In $`L(v)`$ the closed fields transform as differential forms, $`\mu_{I,k}`$ as a form of the degree $`3-\lvert I\rvert`$. Call a local functional *covariant* of the weight $`w`$ if every linear change $`N`$ of the
coordinates multiplies it by $`\det(N)^w`$ (in Lean `IsCovariant` is the infinitesimal form of this). This is meant for the density modulo total derivatives. Its integral over $`\mathbb C^3`$ has the weight $`w-1`$. Total derivatives are the image of the $`L(\partial_a)`$. So on covariant functionals the Casimir element acts by a number, and Cartan's formula gives (`casimirIn_homotopy`)

```math
D\,S+S\,D=12\,w\,(w-1).
```

The part $`R`$ is invariant under $`\mathrm{SL}(3)`$. As functions of differential forms, where $`\mu_{I,k}`$ has the weight $`2\lvert I\rvert-6`$ in place of $`2\lvert I\rvert-3`$, its terms with $`c`$ closed fields have the scaling weight
$`-3b-3c=-3M`$. So $`R`$ is covariant of the weight $`w=M/2`$ (`isCovariant` in [Covariance.lean](../BCOV/BCOV/Recursion/Covariance.lean)), and $`12w(w-1)=3M(M-2)`$. By the Bianchi identity $`DR=0`$. So $`D`$ of the new term is $`-R`$, and the other
changes of the master equation have a higher level.

The same formula gives the homotopies in the uniqueness theorem. The coefficients $`12w(w-1)`$ vanish for $`w=1`$, that is for $`M=2`$, the level of the disk coupling and of the anomaly of the annulus.

## Comparison with the paper of Costello and Li

| paper | here |
| --- | --- |
| genus parameter $`\lambda`$ of the paper | $`\varepsilon^2u^2`$ |
| closed field, open field | $`\varepsilon^2u\cdot\mu`$, $`\varepsilon\cdot A`$ |
| $`\lambda^{-2}I`$ | $`u^{-2}F`$ |
| $`I_{g,h,n}`$ | the terms of $`F`$ with $`(\gamma,h,c)=(g,h,n)`$ |
| the disk coupling $`I_{0,1,1}`$ | $`\lambda`$ (here) times an explicit functional |

* Theorem A of the paper is for Calabi–Yau manifolds of odd dimension with a scaling action, and Theorem B for $`\mathbb C^d`$ with $`d`$ odd. Here $`d=3`$, the functionals have constant coefficients, and they are invariant under
  $`\mathrm{SL}(3)`$ and scaling, as in Section 6.2 of the paper.
* In the paper a quantization is a family of effective actions $`I[L]`$ for all $`L>0`$, which are related by the renormalization group flow and satisfy the quantum master equation, with conditions for $`L\to0`$ (Definition 4.3.1). Here it is a local functional $`g`$ with $`D_{t\partial}g+\eta(g)=0`$, and the brackets in $`\eta(g)`$ are the integrals of Laman graphs. Its effective actions $`W^L(g)`$
  are regularized by the heat kernel, as in the paper. They tend to $`g`$ for $`L\to0`$, and they satisfy the quantum master equation. Here this equation is a sum over graphs. It is not written with the operators $`\Delta_L`$ and $`\{\,,\}_L`$ on functionals, and the renormalization group flow is not treated.
* The paper goes by induction over the pairs $`(g,h+n)`$ in the lexicographic order (Section 6). Here the order is that of $`2\gamma+h+c`$.
* Functionals in the paper can contain derivatives in $`\bar z`$ and $`d\bar z`$, and the paper shows that they can be replaced by functionals with holomorphic derivatives, up to quasi-isomorphism. Here only holomorphic derivatives
  occur. This step is not formalized, so uniqueness is uniqueness among quantizations of this form.
* In the paper the anomaly of the annulus cancels after the disk coupling is rescaled by a constant, which is unique up to its sign (Section 7). Here the constant is computed. It is $`\pm1`$ for the normalization above.
* In the paper the quantization is unique up to contractible choices. Here two quantizations are joined by a homotopy, and homotopies between homotopies are not treated.
* The paper obtains the primitive of $`R`$ from the vanishing of the cohomology of the leading differential in the weights which occur. Here it is the formula above.

## What is not proved

* The quantum master equation for the effective actions is a sum over graphs. It is not proved here that its terms are the operators $`\Delta_L`$ and $`\{\,,\}_L`$ applied to the functional $`W^L(g)`$, and nothing is said about the renormalization group flow.
* Nothing is said about compact Calabi–Yau threefolds. It is not proved how a quantization behaves under changes of the coordinates which are not linear.
* Apart from the classical action and the cubic interaction this library has no formula for a given surface which does not use the lower levels, and the interactions are not compared with any other construction. For the closed fields alone,
  Li and Wang (arXiv:2612.36741) construct the quantum theory on $`\mathbb C^d`$ in a different way. Their results are not used here.
* Of the interactions of closed fields for the sphere only the cubic one is identified.
* Uniqueness and the condition on $`\lambda`$ are about solutions for all $`K`$ at once, not for a single $`K`$.
* The general limits of these theorems on sums over graphs, see [what the theorem does not say](Existence.md#what-the-theorem-does-not-say).

## Where to look

All files are in [BCOV/BCOV](../BCOV/BCOV), if no other folder is given. The names are in the namespace `BCOV`, those on the operator $`S`$ in `BCOV.Recursion`, and `Graph.I_cycle` in `HTProof`.

* **The theory.** `TracedSuperAlg`, `Pairing`, `TDiv`, `Embedding`, `MCSystem`, `BCOVSymmetry`. What does not depend on BCOV theory is in the main library: theories whose propagators contain derivatives, their brackets, linear
  differentials and symmetries, in [HTProof/Fields/Embeddings](../HTProof/Fields/Embeddings). See [General tools](Tools.md#words-matchings-and-new-theories-from-old-ones-layers-f-and-d).
* **The classical action.** `ClassicalFunctionals`, `DiskCoupling`. **The annulus.** `AnnulusFunctionals`, `AnnulusCancellation`, `SquareGraph`, `OneLoopAnnulus`, `ExchangeNonzero`, `CriticalCoupling`.
* **All $`K`$ at once.** `Necklaces`, `UniversalAlgebra`, `UniversalSymmetries`, `LargeRank` (there are no relations for large $`K`$), `MultiTrace` (monomials, and the types of terms), `UniversalBracket`, `UniversalEta` and `UniversalDefect` (the brackets of
  series do not depend on $`K`$).
* **The leading differential.** `ChernSimonsDifferential`, `DiskDifferential`, `UniversalGradings`, `SeriesLevels`, `LinearizedOperator`.
* **The recursion.** `Recursion/Dictionary` (closed fields as forms, and traces as cyclic words), `Recursion/Contractions`, `Recursion/Casimir`, `Recursion/LinearChanges`, `Recursion/Covariance`, `Recursion/Primitive`, `Quantization`.
  The contractions of forms and cyclic words are in [HTProof/Contraction/Algebra](../HTProof/Contraction/Algebra).
* **The theorems.** `Homotopy` (uniqueness), `Towers`, `TheoremA`, `EffectiveAction`, `CubicInteraction` with the files in `CubicTerm/`.

## Who wrote this

As for the rest of the library, see [Who wrote this](../README.md#who-wrote-this). The theorems are those of Costello and Li, see [Sources](Sources.md#bcov-theory). For the formula in the recursion we have found no source. If you know one, please tell us.

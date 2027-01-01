# Using the library for theories with one defect

**Couple a bulk theory to fields and interactions on a defect, and let the couplings of the bulk depend on the position near it, for example jump at an
interface. Then prove perturbative existence from one equation for the bulk and one for the defect.**

"Theory", "existence" and "anomaly" have the weaker sense explained at the beginning of the [README](../README.md): they are about sums over graphs, for given couplings. See also
[what the theorems do not say](#what-the-theorems-do-not-say).

The bulk is $`X=\mathbb C^{h+r}\times\mathbb R^{t+s}`$, and the defect is $`Y=\mathbb C^h\times\mathbb R^t`$, at the origin of the other $`r`$ holomorphic
and $`s`$ topological directions, $`r+s\ge1`$. For example, on $`\mathbb C\times\mathbb R`$ there are the topological lines $`(h,t)=(0,1)`$ with $`(r,s)=(1,0)`$,
the holomorphic surfaces $`(1,0)`$ with $`(0,1)`$, and the points $`(0,0)`$ with $`(1,1)`$. The fields of the bulk are defined and smooth on all of $`X`$. (In Contreras–Elliott–Gwilliam,
arXiv:2208.01730, Definition 1.3, a defect is more general: there the theory of the bulk is given only on the complement of the defect.) The defect
can have fields of its own. A holomorphic direction of the defect can also consist of two topological directions of a given theory. Then this theory is first
rewritten, see [below](#two-topological-directions-as-a-holomorphic-direction).

If the fields are matrices, for example those on a stack of $`N`$ branes, see also [Matrices.md](Matrices.md#defects-surfaces-and-interfaces), where one pair of equations is the condition for all $`N`$.

## Three cases

The bulk is not changed by a defect: its equation $`\eta(g)=0`$ is the one of [HTProof.Bulk](Bulk.md). A defect adds a coupling $`\delta`$ and an equation for
it, $`\eta_Y(g,\delta)=0`$. Here $`\eta_Y`$ is a sum over graphs with vertices in the bulk and on the defect ([SPEC.md](../SPEC.md), section 7). This structure
is due to Gaiotto, Kulp and Wu (arXiv:2403.13049, sections "Further Structures and Defect Brackets" and "Defect Integrals"). For topological theories sums over graphs
with vertices in the bulk and on a boundary or a defect are older, see [Sources](Sources.md). This library has proofs for the sums over graphs, with all signs, and of
the equivalence with the graph form of the master equation.

| | A defect with $`h+t>0`$ | Any defect without fields of its own | An interface at $`u=0`$, $`(r,s)=(0,1)`$ |
| --- | --- | --- | --- |
| Import | [`Defect/Theory.lean`](../HTProof/Defect/Theory.lean) | [`Defect/Point.lean`](../HTProof/Defect/Point.lean), for example a point | [`Defect/Interface.lean`](../HTProof/Defect/Interface.lean) |
| Coupling of the bulk | $`g`$ | $`g`$ | $`g_0`$ for $`u<0`$ and $`g_1`$ for $`u>0`$ |
| Fields of the defect | any free theory `A` | none | any free theory `A` |
| Coefficients of $`\delta`$ | nilpotent in terms with a field of the defect, arbitrary in the other terms | nilpotent | nilpotent in terms with a field of the interface, arbitrary in the other terms |
| Equations | $`\eta(g)=0`$, $`\eta_Y(g,\delta)=0`$ | $`\eta(g)=0`$, $`\eta_Y(g,\delta)=0`$ | $`\eta(g_0)=\eta(g_1)=0`$, $`\eta_Y(g_0,g_1,\delta)=0`$ |
| Solutions | `Defect.Solution` | `Defect.Point.Solution` | `Defect.Interface.Solution` |

[`import HTProof.Defect`](../HTProof/Defect.lean) gives all three. The [downstream client](../scripts/DefectExamples/DefectExamples.lean) has a theory
with a nonzero interaction on the defect for all $`h`$, $`t`$, $`r`$, $`s`$ with $`h+t>0`$ and $`r+s>0`$ (`DefectExamples.coverage`, a gauge theory of a nilpotent Lie algebra), the
jump of a Chern–Simons level, chiral matter in a gauge theory whose Chern–Simons level has a pole, and matter on a line in Chern–Simons theory. Build it with `lake -d scripts/DefectExamples build` from the root of the repository.

The letters in $`\delta`$ are the fields of the defect and the restrictions of the bulk fields
with all their holomorphic derivatives, also those normal to the defect. $`\delta`$ is taken modulo total derivatives along the defect and constants. At a point
there are no total derivatives, so $`\delta`$ is a local operator up to a constant.

## One solution

```lean
import HTProof.Defect

open HTProof HTProof.Pairing Operator
open Defect.Intrinsic (FiniteCoupling)

example {ι κ R : Type} [Ring R] [Algebra ℂ R] {h t r s : ℕ}
    (G : PairingData ι (h+r) (t+s)) (A : PairingData κ h t) (hd : 0 < h+t) (hc : 0 < r+s)
    (hG : G.fields.Compatible) (hA : A.fields.Compatible) (P : Parameters R)
    (g : G.SpaceAt P (h+r+(t+s))) (δ : FiniteCoupling G A P)
    (h₁ : G.eta (by omega) hG (Bulk.signed (h+r) (t+s) P) g = 0)
    (h₂ : Defect.defectEta G A hd hc P g δ = 0) :
    FiniteCoupling.IsTheory g δ ∧ (∀ L > 0, Defect.Master G A P g δ L) ∧
      ∃ d : HomologicalField (Defect.defectTheory G A) P,
        ∀ X, d.differential (d.differential X) = 0 := by
  have S := Defect.solve G A hd hc hG P g δ h₁ h₂
  exact ⟨S.theory hA, S.master hA, S.operations hA, (S.operations hA).differential_square⟩
```

Write the dimensions of the bulk as the sums `h+r` and `t+s`, for example `PairingData ι (1+0) (0+1)` for a surface in $`\mathbb C\times\mathbb R`$, because Lean finds
`h`, `t`, `r` and `s` from them. (In an equation of operators `rw [zero_add]` would also rewrite these dimensions and fail. Use `simp only [zero_add]` or `rw [zero_add (_ : Alg _ _)]`.) Without fields on the defect take `cotangent h t (Empty.elim : Empty → Bool)` for `A`. The hypotheses `hG` and `hA` say that the propagators are graded symmetric. As in the bulk,
`G.eta` is written without the sign $`\chi`$, and `Bulk.signed` restores it. `Defect.defectEta` contains all signs. `Defect.defectEta_eq` is the formula
for it as a sum over graphs.

* Before solving any equation, `Defect.offShell` gives the limits of the regulated sums without counterterms, the limit at small scales, and the Ward
  identity: the left side of the master equation is the derivative of the effective action along the vector field $`(\eta,\eta_Y)`$, which squares to zero.
* `S.theory hA` is the existence theorem and `S.master hA L hL` the master equation on all fields at the scale $`L>0`$. Conversely `Defect.solution_iff` recovers both
  equations from the master equation at one positive scale, and `Defect.solution_iff_theory` from the existence of the theory.
* `S.operations hA` is the vector field on the interactions of the defect at the solution, with the coupling of the bulk fixed. Its differential, bracket and
  triple operation satisfy the [same identities as in the bulk](Bulk.md#interactions-and-local-operators): `differential_square`, `bracket_skew`,
  `differential_bracket` and `bracket_jacobi` in [HomologicalIdentities.lean](../HTProof/Fields/Solutions/HomologicalIdentities.lean).
* `S.perturb_iff hA` says that $`(g,\delta+n)`$ is a solution if and only if this vector field vanishes at $`n`$. `S.pair_iff hA` says that $`\delta+X\xi+Y\zeta`$ is a solution
  for all infinitesimal parameters $`\xi`$, $`\zeta`$, in all changes of the parameter algebra, if and only if $`X`$ and $`Y`$ are closed and their bracket is zero.
* `S.change hA f` is the solution after a change `f` of the parameter algebra, `S.map` its image under a map of the fields which preserves the pairings, for example under new names of the fields, and `S.bulkSolution` is the solution of `HTProof.Bulk` for the bulk alone.
* Every bulk theory has the solution $`\delta=0`$ on every defect (`Defect.trivial`).

For an interface the names are the same in the namespace `Defect.Interface`, with `interfaceEta` in place of `defectEta`. There are no `trivial`, `map`, `bulkSolution`, `fromDensity`
and `defectEta_eq`: the equations of the bulk are `S.below` and `S.above`, for $`g_0=g_1`$ the solutions are those of `Defect.Solution` (`solution_same`), and the formula for the
vector field is `HTProof.Pairing.Defect.Intrinsic.Wall.eta_eq`. In `Defect.Point` the vector field is `pointEta`, there is no `hA`, and there are `offShell`, `solve`,
`solution_iff`, `solution_iff_theory`, `S.theory`, `S.master L hL` and `S.bulkSolution`, but no operations.

## An operator at a point, from scratch

The free theory and the density $`\varphi^3`$ are those of the [example for the bulk](Bulk.md#a-theory-from-scratch), written for a bulk
$`\mathbb C^{0+0}\times\mathbb R^{0+2}`$ with a point in it. The operator at the point is $`\varphi^2`$.

```lean
import HTProof.Defect

open HTProof HTProof.Pairing Operator
open Defect.Oriented (Consistent restrictOp restrictOp_homogeneous consistent_point)
noncomputable section

/-- The free theory on ℝ²: an even letter `false` paired with an odd letter `true`. -/
abbrev LG : PairingData Bool (0+0) (0+2) where
  odd := id
  pair i j := if i ≠ j then 1 else 0
  parity := by intro i j h; cases i <;> cases j <;> simp_all

theorem LG_compatible : LG.fields.Compatible := by
  intro i j; cases i <;> cases j <;> simp [PairingData.fields, exchange]

/-- The density φ³ in the bulk, and the operator φ². -/
def W : Alg LG.odd (0+0) := jet LG.odd false 0 ^ 3
def O : Alg LG.odd (0+0) := jet LG.odd false 0 ^ 2

theorem W_parity : Homogeneous LG.odd (0+0+(0+2)) W := by
  unfold W Homogeneous; simp [reflect_jet, fieldSign, map_pow]
theorem O_parity : Homogeneous LG.odd (0+0) O := by
  unfold O Homogeneous; simp [reflect_jet, fieldSign, map_pow]

theorem W_euler : euler (id : Bool → Bool) true W = 0 := by
  rw [euler_partial _ _ _ (by intro p hp; simp [W, pow_succ, partialJet_mul, partialJet_jet])]
  simp [W, pow_succ, partialJet_mul, partialJet_jet]

theorem W_consistent : LG.Consistent W :=
  LG.consistent_of_classical le_rfl LG_compatible W_parity
    (by simp [PairingData.selfBracket, W_euler])

/-- The BRST variation of φ is zero, because W does not contain the letter with which φ is paired. -/
theorem variation : LG.fieldVariation W false = 0 := by
  simp [PairingData.fieldVariation, W_euler]

/-- So φ² at a point defines a theory. Two topological directions are normal to the point. Hence only
single edges join it to the bulk in the vector field, and the criterion is that φ² is BRST closed. -/
theorem O_consistent : Consistent LG W (restrictOp LG O) :=
  (consistent_point (t := 0) (s := 2) Even.zero (by norm_num) LG_compatible W_parity O_parity
    (.inl le_rfl)).mpr ⟨W_consistent, by
      simp [O, pow_two, PairingData.evolution, derivation_mul, derivation_jet, variation]⟩

/-- Coefficients ℂ[r,ħ]/(r,ħ)⁴, the coupling φ³ ⊗ r in the bulk and φ² ⊗ r at the point. -/
abbrev P := Parameters.truncated 4
abbrev g := LG.coupling P W_parity (Parameters.coupling_mem 4) rfl
abbrev δ := (Defect.labels LG.odd 0 0 0).coupling P (restrictOp_homogeneous LG O_parity)
  (Parameters.coupling_mem 4) rfl

theorem S : Defect.Point.Solution LG (by norm_num) LG_compatible P g δ :=
  Defect.Point.fromDensity O_consistent (by norm_num) LG_compatible W_parity _ P
    (Parameters.coupling_mem 4) rfl (Parameters.coupling_mem 4) rfl

example (L : ℝ) (hL : 0 < L) : Defect.Point.Master LG (by norm_num) LG_compatible P g δ L :=
  S.master L hL
```

## Interfaces and anomaly inflow

The cancellation of an anomaly on a defect by a term in the bulk is called anomaly inflow, after Callan and Harvey, see [Sources](Sources.md). Let the coupling of the bulk be $`g_0`$ for $`u<0`$ and $`g_1`$ for $`u>0`$. The step functions of $`u`$ are not differentiated. The boundary terms of Stokes' theorem at
$`u=0`$ give the contribution of the jump. Choose a set of bulk fields which are not paired with each other, for example the fields in contrast to their momenta. Let
the jump $`g_1-g_0`$ and $`\delta`$ contain only bulk fields from this set, and each term of $`g_0`$ at most one other bulk field. Then

```math
\eta_Y(g_0,g_1,\delta)=(-1)^{h+t}(g_1-g_0)|_Y+\eta_Y(g_0,\delta)
```

(`Defect.Interface.eta_inflow`). So **a jump of the coupling of the bulk cancels the anomaly of the fields on the interface** if and only if its restriction is
$`(-1)^{h+t+1}`$ times this anomaly (`Defect.Interface.solution_iff_inflow`).

**The jump of a Chern–Simons level.** On $`\mathbb C\times\mathbb R`$ let there be a gauge theory with matter in any representation, with the coupling $`x`$, and with a
Chern–Simons term $`\tfrac12K_0(c,\partial c)\,k`$ for $`u<0`$ and $`\tfrac12K_1(c,\partial c)\,k`$ for $`u>0`$, with symmetric invariant forms $`K_0`$ and $`K_1`$. On the interface
$`\mathbb C`$ let there be chiral fields, $`\beta\gamma`$ and $`bc`$ systems, which are coupled to the gauge field by matrices $`\rho`$ which do not mix the two kinds. This is a theory
if and only if

```math
(K_1-K_0)\,k=\mathrm{Str}(\rho\,\rho)\,\hbar x^2
```

and, if $`x^2\ne0`$, $`\rho`$ is a representation. Here $`\mathrm{Str}`$ is the trace over the $`\beta\gamma`$ systems minus the trace over the $`bc`$ systems (`GaugeInterface.gaugeInterface_iff` in
[GaugeInterface.lean](../HTProof/Examples/GaugeInterface.lean)). For $`\mathfrak{gl}_n`$ each $`bc`$ system in $`\mathbb C^n`$ makes the level for $`u>0`$ smaller by one.
That the level jumps by the anomaly of the chiral matter is known (Gadde–Gukov–Putrov, arXiv:1306.4320, section 4.3; Costello, arXiv:1610.04144, sections 11.3 and 11.6; Gaiotto–Rapčák,
arXiv:1703.00982, section 4), see [Sources](Sources.md#defects). The general statement for terms without momenta which jump, for any bulk theory which is linear in the momenta and any $`\delta`$ without
momenta of the bulk, is `Defect.Interface.solution_jump_iff` in [Interface.lean](../HTProof/Defect/Interface.lean). As an example, take $`\mathfrak{gl}_2`$, one $`bc`$ system, and the levels $`1`$ and $`0`$:

```lean
import HTProof.Defect
import HTProof.Examples.GaugeInterface

open HTProof HTProof.Pairing HTProof.Pairing.Examples Operator GaugeInterface ChiralSurface
open ChernSimons (matrixForm)
open ChiralDefect (flavors)
open LevelInterface (flavors_even)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- gl₂ gauge theory on ℂ × ℝ with matter in any representation `V`. One chiral fermion in ℂ² on the
interface `u = 0`, and the levels 1 for `u < 0` and 0 for `u > 0`, in units of ħ x². -/
example {α β V : Type} [Fintype α] [Fintype β] [AddCommGroup V] [Module ℂ V]
    [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V] [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V]
    (b : Module.Basis α ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (e : Module.Basis β ℂ V)
    {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) :
    Defect.Interface.Solution (bulk α β 0 1) (cotangent 1 0 _) one_pos (cotangent_compatible _ _ _) P
      (gaugeCoupling b e (zero_mem _) Homogeneous.zero hx hx' (P.unit_mem hx) (P.unit_even hx')
        (matrixForm 1 0))
      (gaugeCoupling b e (zero_mem _) Homogeneous.zero hx hx' (P.unit_mem hx) (P.unit_even hx')
        (matrixForm 0 0))
      (chiralCoupling β 0 1 b (flavors (Fin 2) 0 1) (flavors_even 0 1) hx hx') := by
  refine (Defect.Interface.solution_iff_theory _ _ _ _ (cotangent_compatible _ _ _) _ _ _ _).mpr ?_
  exact (gaugeInterface_gl_iff b e (zero_mem _) Homogeneous.zero (by simp) 0 1 (fun _ => rfl)).mpr
    (by norm_num) R P x hx hx'
```

## Couplings of the bulk which depend on the position

The anomaly of chiral fields on a defect is an effect of loops. If it is the restriction of a suitable operator of the bulk, it is cancelled by adding this operator to the action of the bulk, with a coefficient which is small compared to the leading term and depends on the position in the directions normal to the defect.
This is anomaly inflow (for defects of any even real dimension Izquierdo–Townsend, hep-th/9307050, section 4, and Green–Harvey–Moore, hep-th/9605033, equations (1.4) to (1.6), after the papers of Callan–Harvey and Naculich cited there). Examples are the jump of a Chern–Simons level at an interface, the term
$`k\,dz/(2\pi iz)`$ which is added to the one-form $`dz/\hbar`$ of four-dimensional Chern–Simons theory at a surface with a chiral algebra of level $`k`$ (Gaiotto–Lee–Wu, arXiv:2003.06694, section "The 4d Chern-Simons construction"), and the field of a 't Hooft operator at a surface with free fermions in five-dimensional
non-commutative Chern–Simons theory (Costello, arXiv:1610.04144, sections 12.1 to 12.5). With two holomorphic normal directions the coefficient is the Bochner–Martinelli kernel (Costello–Paquette, arXiv:2001.02177, section 6.5, for holomorphic Chern–Simons theory, and Bittleston–Costello–Zeng, arXiv:2412.02680, section
3, for holomorphic BF theory).

In this section let $`h+t>0`$. For theories in the bulk which are linear in the momenta the library has one theorem for all codimensions. It covers the first two examples for free chiral fields on the defect, the second one in the form of the [next section](#two-topological-directions-as-a-holomorphic-direction),
and holomorphic BF theory on $`\mathbb C^3`$ with chiral fields on $`\mathbb C`$, if the bulk has no anomaly.
For other theories, like the third one, there is a theorem for the lowest order in which the anomaly occurs. The five-dimensional theory itself is not in the library.

**The free fields.** The coefficient which depends on the position is written as a field. Let $`x`$ be the coupling of the bulk, an even nilpotent parameter. Add to the bulk a field $`f`$ of the parity of $`h+t`$ and its momentum $`e`$, which occur only
in the term $`e\,O\otimes x`$ of the bulk and in the source $`f\otimes k`$ on the defect. Here $`O`$ is an operator of the bulk of the parity of $`h+t+1`$, and $`k`$ is an even parameter, for example $`\hbar x`$ or a complex number. In a graph a letter $`e`$
can only be joined to a letter $`f`$. So $`e`$ stands for the propagator, integrated over the defect:

```math
e\ \longmapsto\ (-1)^{(h+t)(r+s-1)+rt}\,k\,\omega ,
```

where $`\omega`$ is the propagator of the normal directions $`\mathbb C^r\times\mathbb R^s`$, integrated over all times
([NormalPropagator.lean](../HTProof/Universal/NormalPropagator.lean)). Up to a constant factor, and with the real coordinates $`x=\sqrt2\,u`$, it is the generalized Bochner–Martinelli kernel of Wang–Williams
(arXiv:2407.08667v3, Definition 3.3). That this is the limit of the heat kernel propagators is their Proposition 3.6, and for $`s=0`$ Lemma 3.7 of Williams (arXiv:1809.02661). It depends only on the position normal to the defect. In the lowest codimensions

| $`(r,s)`$ | $`\omega`$ | |
| --- | --- | --- |
| $`(0,1)`$ | $`-\tfrac12\mathrm{sign}u`$ | a jump at an interface |
| $`(1,0)`$ | $`-1/z`$ | a pole |
| $`(1,1)`$ | $`\dfrac{\frac12u\,d\bar z-\bar z\,du}{2(\lvert z\rvert^2+u^2)^{3/2}}`$ | $`dz\,\omega`$ is closed outside of the origin, with a nonzero flux, like the field strength of a monopole |

This value of $`e`$ is a theorem for the couplings $`e\,O\otimes x`$ and $`f\otimes k`$ alone, if $`O`$ is a sum of products of fields which are not paired with each other: `Source.regulated_source` in
[SourcedAction.lean](../HTProof/Fields/SourcedAction.lean) computes their regulated effective action on test fields without the components $`e`$ and $`f`$. In place of $`\omega`$ it contains the propagator between the two scales, which tends to $`\omega`$ if the lower scale goes to zero and the upper one
to infinity (`tendsto_slabPropagator`). That $`e`$ has the same value in graphs with other vertices, and that a source $`\partial^nf\otimes k`$ with normal derivatives gives up to a sign $`\partial^n\omega`$, for example a pole of higher order, is an
interpretation. The theorems below are about the theory with the fields $`e`$ and $`f`$ and do not use it. For an interface, one operator $`O`$ and a source without derivatives the criterion is equivalent to the one with step functions in the previous section (`SourcedWall.solution_wall_iff` in
[SourcedWall.lean](../HTProof/Examples/SourcedWall.lean)).

The same two fields are in equation (4.10) of Izquierdo–Townsend (hep-th/9307050), for defects of any even real dimension in ordinary gauge theories: a field strength with a source on the
defect, and a dual potential. If the field strength is eliminated, the variation of the potential cancels the anomaly (equations (4.11) to (4.14)). With the coupling of the potential in
the action of the defect (equation (4.15)) Izquierdo–Townsend call this a version of the Green–Schwarz mechanism, an alternative to the inflow. For chiral fermions on a curve in twistor
space such a mechanism is in Berkovits–Witten (hep-th/0406051, section 7.2), and in Bittleston–Costello–Zeng the closed string fields $`\eta`$ and $`\partial^{-1}\mu`$ have the role of $`e`$
and $`f`$.

**The theorem.** Let the bulk have fields $`X^a`$ and momenta $`b_a`$, and let the density $`F=\sum b_aQ^a+W`$ define a theory, with $`Q^a`$ and $`W`$ without momenta, as in BF theories and gauge theories with matter. Let $`\mathcal Q`$ be the
charge, $`\mathcal QX^a=Q^a`$, and $`d=h+r+t+s`$. Let $`O`$ be an operator without momenta, and $`\delta`$ a coupling on the defect without momenta of the bulk. Write $`[O]_Y`$ for the restriction of $`O`$ to the defect, up to total derivatives along the
defect and constants.

* Let $`h=0`$ and $`\mathcal QO=0`$. Then $`F+e\,O`$ also defines a theory in the bulk.
* Together with the coupling $`\delta+f\otimes k`$ on the defect it is a theory with a defect if and only if

```math
\eta_Y(F\otimes x,\delta)+(-1)^d\,[O]_Y\otimes xk=0 .
```

So **an anomaly on the defect which is the restriction of a closed operator of the bulk is cancelled by a term in the bulk whose coefficient depends on the position**. There can be several operators, and also normal derivatives $`[\partial^nO]_Y`$,
with the sources $`\partial^nf`$. Finitely many other terms $`O'_i\otimes k'_i`$ without momenta, for which every $`\mathcal QO'_i`$ is a total derivative, can be added to the bulk with independent small coefficients $`k'_i`$, for example a superpotential and a Chern–Simons
term with a constant level. The condition does not change.

If $`h\ge1`$, the variation $`\mathcal QO`$ need only be a total derivative along the defect, if operators $`O_I`$ as in the second formula below are given. This is the case for Chern–Simons terms. The condition on the defect
is the same, but the density of the bulk has more terms. There are fields $`e_I`$, $`f_I`$ and operators $`O_I`$ for the sets $`I`$ of holomorphic directions along the defect, with $`O_\emptyset=O`$ and

```math
F+\sum_Ie_I\Big(O_I-\sum_{j\notin I}\pm\partial_jf_{I\cup j}\Big),\qquad \mathcal QO_I=\sum_{j\notin I}\pm\partial_jO_{I\cup j}.
```

If $`\mathcal QO=0`$, take $`O_I=0`$ for $`I\ne\emptyset`$.

In Lean the bulk is a `MomentumData`, and such a family of operators is a `MomentumData.Descent`. It is `MomentumData.Descent.ofClosed` for a closed operator $`O`$, and `MomentumData.Descent.ofPair` for $`h=1`$ and two operators with $`\mathcal QO=\partial O'`$,
$`\mathcal QO'=0`$. For a finite family `X` of descents, `k m n` the coefficient of the source $`\partial^nf_m`$, and a coupling `δ` with `Defect.Background.NoMomenta δ`, [Defect/Background.lean](../HTProof/Defect/Background.lean) has the couplings
`Defect.Background.bulk` and `Defect.Background.defect` and the theorems

* `Defect.Background.solution_iff`, the criterion above, and `Defect.Background.solve`, which makes a `Defect.Solution` from the equation. All statements about solutions in the first part of this guide apply to it.
* `Defect.Background.cancel`, the simplest case: if $`\eta_Y(F\otimes x,\delta)=-(-1)^d\sum_m[O_m]_Y\otimes xk_m`$, the sources $`f_m\otimes k_m`$ (`Defect.Background.plainSources`) give a solution.
* `Defect.Background.solution_iff_density` for densities. Let $`E`$ be linear in the momenta on the defect and contain no momenta of the bulk, with $`t\ge1`$ or a height as [below](#how-to-prove-that-the-vector-field-vanishes). For complex numbers $`c_{m,n}`$ the coupling $`E\otimes x`$ with
  the sources $`c_{m,n}\,\partial^nf_m\otimes x`$ is a solution for all parameters if and only if $`\mathcal QE+\sum_{m,n}c_{m,n}\,\partial^nO_m|_Y`$ is a total derivative along the defect, up to a constant.
* `Defect.Background.solution_add_iff` for the additional terms $`O'_i\otimes k'_i`$.

`Defect.Background.noMomenta_data` proves `NoMomenta` for such a density $`E`$ with a small coefficient, and `Defect.Background.noMomenta_operator` for the restriction of an operator of the bulk without momenta, with any even coefficient, for example a complex number.
A complete example, from the free fields to the solution, is a particle on a line in abelian BF theory with the coupling $`E=\pm p\,c_0+c_1q`$
([ProjectiveLine.lean](../scripts/DefectExamples/DefectExamples/ProjectiveLine.lean)). The symmetries $`q\mapsto q+a`$ and $`p\mapsto p+b`$ commute only up to a constant. So there is the anomaly $`\mathcal QE=c_0c_1`$, and the term $`e\,c_0c_1`$ of the bulk
cancels it. The simplest case in general:

```lean
import HTProof.Defect

open HTProof HTProof.Pairing Operator
open Defect.Intrinsic (FiniteCoupling restrictOp)
open Defect.Background (theory bulk defect plainSources plainSources_even NoMomenta)
open scoped TensorProduct

/-- Let `O` be an operator of the bulk without momenta, with `𝒬 O = 0`. If the anomaly of the
coupling `δ` on the defect is `-(-1)^d [O]_Y ⊗ x k`, it is cancelled by the term `e O` of the bulk
with the source `f ⊗ k`. For `h ≥ 1` the bulk also has the other terms above, with `O_I = 0` for
`I ≠ ∅`. -/
example {κ κ' R : Type} [Fintype κ] [Ring R] [Algebra ℂ R] {h t r s : ℕ} {q : κ → Bool}
    (D : MomentumData (h+r) (t+s) q) (hF : (cotangent (h+r) (t+s) q).Consistent D.density)
    {O : Alg (cotangentOdd (h+r) (t+s) q) (h+r)} (hO : O ∈ baseJets (h+r) (t+s) q)
    (hp : Homogeneous _ (h+t+1) O) (hQ : D.charge O = 0)
    (A : PairingData κ' h t) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s)
    (P : Parameters R) {x k : R} (hx : x ∈ P.ideal) (hx' : P.parity x = x) (hk : P.parity k = k)
    {δ : FiniteCoupling (cotangent (h+r) (t+s) q) A P} (hδ : NoMomenta δ)
    (h0 : (Defect.defectEta (cotangent (h+r) (t+s) q) A hd hc P
        ((cotangent (h+r) (t+s) q).coupling P hF.homogeneous hx hx') δ).val =
      -((-1 : ℂ) ^ (h+r+(t+s)) • (Defect.defectTheory (cotangent (h+r) (t+s) q) A).localClass
        (restrictOp _ A O) ⊗ₜ[ℂ] (x * k))) :
    let X : Unit → D.Descent := fun _ => .ofClosed hO hp hQ
    Defect.Solution (theory X) A hd hc (Defect.Background.consistent X hF).compatible P
      (bulk X hF hx hx') (defect X δ (plainSources fun _ => k) (plainSources_even fun _ => hk)) := by
  intro X
  refine Defect.Background.cancel X hF hx hx' hA hd hc hδ (fun _ => hk) (h0.trans ?_)
  rw [Fintype.sum_unique, MomentumData.Descent.ofClosed_empty]
```

The formula for $`\eta_Y`$ holds for more general theories in the bulk: `FiniteCoupling.eta_sourced` in [SourcedBackground.lean](../HTProof/Fields/SourcedBackground.lean).

**Chiral matter on a surface.** On $`\mathbb C^{1+r}\times\mathbb R^s`$, $`r+s\ge1`$, let the density $`F=\tfrac12b[c,c]+b[c,X]+W`$ of a gauge theory with matter define a theory. For $`W=0`$ this holds if $`s\ge1`$, and for $`s=0`$ if the anomaly at one loop in
the bulk vanishes, for example on $`\mathbb C^2`$ without matter, if the Lie algebra has a nondegenerate invariant form. Let there be chiral fields on the surface $`\mathbb C`$, coupled to the gauge field by matrices $`\rho`$ which do not mix $`\beta\gamma`$ and $`bc`$ systems.
Take the Chern–Simons term $`O=\tfrac12K(c,\partial c)`$ with a symmetric invariant form $`K`$ and the derivative along the defect. This is a theory with a defect if and only if

```math
K\,xk=(-1)^{r+s}\,\mathrm{Str}(\rho\,\rho)\,\hbar x^2
```

and, if $`x^2\ne0`$, $`\rho`$ is a representation (`SourcedLevel.solution_iff` in [SourcedLevel.lean](../HTProof/Examples/SourcedLevel.lean)). With the value of $`e`$ the Chern–Simons term has the level $`-\mathrm{Str}(\rho\,\rho)\,\hbar x^2\,\omega`$ in
every codimension. For $`(r,s)=(0,1)`$ this is the jump of the previous section, and for $`(1,0)`$ a pole. A Chern–Simons term with a constant level can be added without a further condition (`SourcedLevel.solution_add_iff`). For a surface in $`\mathbb C^2`$,
without matter in the bulk and with a nondegenerate constant level, this is the form in which the next section writes four-dimensional Chern–Simons theory (`SourcedLevel.solution_pole`). In this interpretation, if $`\mathrm{Str}(\rho\,\rho)`$ is a multiple of the constant level, its one-form
has a pole at the chiral matter. For $`\mathfrak{gl}_n`$ see `DefectExamples.pole_iff` in the [client project](../scripts/DefectExamples/DefectExamples/Pole.lean). In $`\mathbb C^2\times\mathbb R`$ the level is like the field of a monopole:

```lean
import HTProof.Defect
import HTProof.Examples.SourcedLevel

open HTProof HTProof.Pairing HTProof.Pairing.Examples Operator SourcedLevel ChiralSurface
open HTProof.Pairing.Defect.Intrinsic (sourced)
open ChernSimons (matrixForm)
open ChiralDefect (flavors flavorParity)
open LevelInterface (isLevel_matrixForm flavors_even)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- gl₂ gauge theory on ℂ² × ℝ with matter in any representation `V`. There is one chiral fermion
in ℂ² on the surface `z = u = 0`, and the level is `ω` in units of ħ x², the field of a monopole. -/
example {α β V : Type} [Fintype α] [Fintype β] [AddCommGroup V] [Module ℂ V]
    [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V] [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V]
    (b : Module.Basis α ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (e : Module.Basis β ℂ V)
    {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {x : R} (hx : x ∈ P.ideal)
    (hx' : P.parity x = x) :
    Defect.Solution (sourced Unit (bulk α β 1 1)) (cotangent 1 0 (flavorParity (Fin 2) 0 1))
      one_pos two_pos (compatible α β 1 1) P
      (bulkCoupling b e (zero_mem _) (gauge_matter b e le_rfl) (isLevel_matrixForm (-1) 0) hx hx')
      (defectCoupling β 1 1 b (flavors (Fin 2) 0 1) (flavors_even 0 1) hx hx' (k := P.hbar * x)
        (by rw [map_mul, P.even, hx'])) :=
  (solution_gl b e _ _ two_pos 0 1 (by simp)).mpr (by norm_num) R P x hx hx'
```

**Every bulk, in the lowest order of the anomaly.** If the fields of the bulk are paired with themselves, as in Chern–Simons theories, a term $`e\,O`$ can be joined by several of its
letters, and then there are more terms than the restriction of $`O`$. They have more vertices. So order by order they are corrections of higher order: if the product of the coefficient $`j`$ of $`e\,O`$ with every element of the ideal is zero, then for every
bulk theory, every $`O`$ of the parity of $`h+t+1`$ and every $`\delta`$ with coefficients in the ideal the term $`e\,O\otimes j`$ with the source $`f\otimes k`$ changes $`\eta_Y`$ by exactly $`(-1)^d\,[O]_Y\otimes jk`$ and does not change the equation of the bulk
(`eta_leading`, `bulkEta_leading` in [SourcedLeading.lean](../HTProof/Fields/SourcedLeading.lean)). So an anomaly $`\sum_m[O_m]_Y\otimes j_m`$ is cancelled in the lowest order in which it occurs (`solution_leading`). The next orders have to be treated
in the same way, and they can have new obstructions.

For free fermions on a surface in the five-dimensional non-commutative theory Costello (arXiv:1610.04144, sections 12.1 to 12.5) computes the anomaly, to all orders in the non-commutativity by a cohomological argument, and cancels it by a term
of the bulk made from a form with a source on the surface (equation (12.4.1)), the field strength of a 't Hooft operator. In the lowest order in the non-commutativity the additional term of the bulk is $`e\,O`$ with
$`O=\tfrac12\mathrm{tr}(c\,\partial_wc)`$, the derivative along the surface, and $`(r,s)=(1,1)`$. It arises if the theory is expanded around a background gauge field in the normal directions, and $`dz\,e`$ is proportional to the field strength of this
background. With the value of $`e`$ above it is the field of a monopole. Ishtiaque–Jeong–Zhou (arXiv:2408.15712, section 3.2.1) compute both variations in the lowest order for the gauge algebra $`\mathfrak{gl}_1`$ and a chiral algebra with a current
of any level. For $`N`$ branes on $`\mathbb C`$ in $`\mathbb C^3`$ Costello–Paquette (arXiv:2001.02177, section 6.5) explain this in holomorphic Chern–Simons theory: the term $`A\,\partial A`$ whose coefficient is the field of the branes has a gauge
anomaly on $`\mathbb C`$, which is cancelled by currents of level $`N`$ there. See also Fernández–Paquette–Williams (arXiv:2404.14318, section 6.1).

## Two topological directions as a holomorphic direction

The defect takes its directions from the bulk: a holomorphic direction along the defect is a holomorphic direction of the bulk. But a surface along two topological directions can carry fields which are holomorphic, for example chiral
fermions on a plane in three-dimensional Chern–Simons theory. Then one first writes the bulk as a theory in which these two directions are one holomorphic direction $`w`$. Every topological-holomorphic theory can be seen in this way
(Gwilliam–Rabinovich–Williams, arXiv:2107.06734, section 2.1 and Remark 4), and Gaiotto–Kulp–Wu (arXiv:2403.13049, section "Mismatching Twists and a
Non-Renormalization Theorem") propose this for such defects. For earlier examples, also with holomorphic boundary conditions, see the [Sources](Sources.md). The fields $`\phi=X+b\,dw`$ split into fields $`X^j`$ and momenta $`b_j`$, and the part of the kinetic term with $`\partial_w`$ becomes an interaction:

```math
F\ \longmapsto\ \sum_jb_j\,(\mathcal Q\phi^j)(X)+\frac\kappa2\sum_{i,j}a_{ij}\,X^i\partial_wX^j .
```

Here $`\mathcal Q\phi^j=\{F,\phi^j\}`$ is the classical BRST variation of the old theory, and in $`(\mathcal Q\phi^j)(X)`$ the fields $`\phi`$ are replaced by $`X`$. The pairing of the fields $`\phi^j`$ has to be nondegenerate, and the matrix $`(a_{ij})`$ is its
inverse, up to signs. If $`F`$ solves the classical master equation on $`\mathbb C^H\times\mathbb R^T`$, $`T\ge2`$, the new density defines a theory on
$`\mathbb C^{H+1}\times\mathbb R^{T-2}`$ for every number $`\kappa`$ (`PairingData.Consistent.converted` in [ConvertedLoops.lean](../HTProof/Fields/ConvertedLoops.lean)). For $`T=2`$ no topological direction is left, and a theory without topological
directions can have an anomaly at one loop. Here the two orientations of each loop cancel.
In superfields the reason is that every edge has a factor $`dw_i-dw_j`$, where $`i`$ and $`j`$ are its vertices. Along a closed loop these one-forms add up to zero, so their product is zero. (This explanation is not formalized.)
For two vertices it is the argument of Li (arXiv:1612.01292, Proposition 3.27) for the Poisson sigma model. Existence for $`T=2`$ was known for several theories, by results of Costello, Li, Saberi–Williams, Elliott–Williams,
Gwilliam–Rabinovich–Williams and Elliott–Gwilliam–Williams, see the [Sources](Sources.md). The density is linear in the momenta. So all theorems about defects above apply to it.

```lean
import HTProof.Defect

open HTProof HTProof.Pairing Operator

/-- A theory on `ℂ^(h+r) × ℝ^(t+s+2)` with a nondegenerate pairing, written on `ℂ^(h+1+r) × ℝ^(t+s)`.
The new holomorphic direction `Fin.castAdd r (Fin.last h)` is the last one along the defect
`ℂ^(h+1) × ℝ^t`. The result is a `MomentumData`, as in the theorems on defects above. -/
example {ι : Type} [Fintype ι] {h t r s : ℕ} {G : PairingData ι (h+r) (t+s+2)}
    {F : Alg G.odd (h+r)} (hF : G.Consistent F) (hG : G.Nondegenerate) (κ : ℂ) :
    ∃ D : MomentumData (h+1+r) (t+s) G.odd,
      (cotangent (h+1+r) (t+s) G.odd).Consistent D.density := by
  obtain ⟨K⟩ := G.exists_kinetic hG
  exact ⟨PairingData.converted K (oldDirection h r) (Fin.castAdd r (Fin.last h)) (by omega)
    hF.homogeneous κ, hF.converted K _ _ (by omega) κ⟩
```

In Lean the new theory is `PairingData.converted`. The matrix is a `PairingData.Kinetic`, which exists if the pairing is nondegenerate (`PairingData.exists_kinetic`), and `oldDirection h r` keeps the old holomorphic directions, $`h`$ along the defect and $`r`$ normal to it, such that the new one is the last direction along the defect. The pairing of the new theory is nondegenerate too
(`cotangent_nondegenerate`). So the construction can be repeated with two further topological directions. For Chern–Simons theories one gets the gauge theory $`\tfrac12b[c,c]+\tfrac\kappa2K(c,\partial_wc)`$ of the examples (`ChernSimons.converted_density` in [ConvertedChernSimons.lean](../HTProof/Examples/ConvertedChernSimons.lean)). On $`\mathbb C\times\mathbb R`$ this form of Chern–Simons
theory is in Aganagic–Costello–McNamara–Vafa (arXiv:1706.09977, section 2.3), in Gwilliam–Williams (arXiv:1910.05230, section 1.1), who prove existence (Theorem 5.1), and in Costello–Dimofte–Gaiotto (arXiv:2005.00083, section "Twisted superfields"). On $`\mathbb C^2`$ Costello (arXiv:1303.2632, section 5.1) has four-dimensional Chern–Simons theory in this form and proves existence for
semisimple Lie algebras (Theorem 5.2.1).

That the new theory is the old one, in another gauge, is not a theorem here. For four-dimensional Chern–Simons theory Gwilliam–Rabinovich–Williams (arXiv:2107.06734, section 6.2.1) compare the two gauges at one loop, and conclude from Costello's uniqueness
theorem that the two quantizations are equivalent. In Lean the coefficients of $`F`$ and of the term with $`\partial_w`$ are independent formal parameters $`x`$ and $`k`$ (`PairingData.converted_eta`), while in the old theory they are fixed numbers. This is the
usual expansion in the coupling: the rescaling $`X\mapsto yX`$, $`b\mapsto y^{-1}b`$ preserves the free action. It multiplies the term with $`\partial_w`$ by $`y^2`$ and the cubic terms of $`F`$ by $`y`$.

## How to prove that the vector field vanishes

Let there be finitely many fields in the bulk and on the defect. Let $`F`$ be a density which defines a theory in the bulk, and $`E`$ a density on the defect. `Defect.fromDensity` and `Defect.Point.fromDensity` turn a criterion for
$`F`$ and $`E`$ into solutions over all parameter algebras. All criteria below, except those for interfaces, need the condition **`TreeCoupled`** (without fields on the
defect: `2 ≤ s ∨ ∃ b, Charged …`): there are two topological directions normal to the defect, $`s\ge2`$, or the bulk fields are of two types which are paired only with each other, no term of $`F`$ has two fields of the first type, and $`E`$ has none.
Then in $`\eta_Y`$ only graphs with a single edge join the bulk to the defect (D9), and $`F`$ acts on the operators on the defect as in the classical theory. Let $`\mathcal Q`$
be the charge with this action, also on the fields of the defect.

* **No fields on the defect.** $`F`$ and $`E`$ define a theory if and only if $`\mathcal QE`$ is a total derivative along the defect, up to a constant:
  `Defect.Oriented.consistent_iff`. At a point the condition is $`\mathcal QE=0`$: `Defect.Oriented.consistent_point`.
* **Arbitrary coefficients.** For $`h+t>0`$ and an operator of the bulk restricted to the defect, small coefficients decide about all coefficients:
  `FiniteCoupling.consistent_iff_small` in [FiniteDefect.lean](../HTProof/Examples/FiniteDefect.lean).
* **Densities linear in the momenta of the defect**, $`E=\pm\sum b_iR^i+U`$ with $`\mathcal QY^i=R^i`$, and $`t\ge1`$: if and only if $`\mathcal QR^i=0`$ for all $`i`$, and
  $`\mathcal QU`$ is a total derivative, up to a constant: `DefectData.consistent_iff`. For $`t=0`$ these conditions are necessary (`DefectData.classical`). They
  are sufficient if one can give each $`Y^i`$ a natural number, its height, such that $`R^i`$ contains only bulk fields and fields $`Y^j`$ of smaller height, for example if the $`R^i`$ contain only bulk
  fields.
* **Chiral fields on a surface.** Let the bulk have a gauge field $`c`$ of a Lie algebra $`L`$, with $`\mathcal Qc=\tfrac12[c,c]`$. For $`h=1`$, $`t=0`$ and $`R=\rho(c)Y`$, with matrices
  $`\rho`$ which preserve the parity, there is one more condition from one loop, $`\mathrm{Str}(\rho(x)\rho(y))=0`$ for all $`x,y\in L`$: `chiralDefect_iff`. For $`\mathbb C^h`$ with
  $`h\ge2`$ there is a sufficient condition: `holomorphicDefect`.
* **Interfaces.** The formula above, `Defect.Interface.solution_jump_iff`, and for superpotentials `SuperpotentialWall.isTheory_wall_iff` and
  `SuperpotentialWall.factorization_iff`.

`import HTProof.Defect` contains `Defect.fromDensity`, `Defect.Oriented.consistent_iff`, `Defect.Oriented.consistent_point`, the theorems on `DefectData` and
`Defect.Interface.solution_jump_iff`. For the others import `FiniteDefect`, `ChiralDefect` or `SuperpotentialFactorization` from `HTProof.Examples`, and `GaugeInterface` for the jump of a level. The full names of this guide can be used as written after the following
lines. Those which start with `DefectExamples` are in the client project.

```lean
import HTProof

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Defect.Intrinsic
open HTProof.Pairing.Examples
```

The [list of the examples](DefectExamples.md) has the theories to which the criteria are applied.

## What the theorems do not say

1. As in the bulk, the theorems are about [sums over graphs](Existence.md#what-the-theorem-does-not-say). The left side of the master equation is defined as a sum over
   graphs. That it is $`QW+\hbar\Delta W+\tfrac12\{W,W\}`$ for the effective action $`W`$ is not proved. For a defect with $`h+t>0`$ the regulated sums are sums of Feynman
   integrals with the usual propagators (`Finite.regulated_sum` and `Finite.anomaly_sum` in [DefectFeynmanSums.lean](../HTProof/Fields/DefectFeynmanSums.lean)). For a point
   this is proved only for each graph, and for an interface between two couplings it is not stated.
2. There is one defect, a flat coordinate plane. On curved defects there can be further anomalies, for example the self-linking number of a knot (Altschuler–Freidel, q-alg/9603010, section 5, and
   Costello–Francis–Gwilliam, arXiv:2602.12412, appendix A.2, after Bott and Taubes). The fields of the bulk are smooth across it. Only coefficients in the action of the bulk can jump or be singular
   there. So defects at which the fields themselves jump or are singular, and boundary conditions, are not covered. For classical four-dimensional Chern–Simons theory such boundary conditions at the poles
   of the one-form are in Costello–Yamazaki (arXiv:1908.02289, section 7.2), Delduc–Lacroix–Magro–Vicedo (arXiv:1909.13824, section 4) and Benini–Schenkel–Vicedo (arXiv:2008.01829), who prove gauge
   invariance for poles of any order (Theorem 4.2). An interface with $`g_0=0`$ is an interface with a free theory, not a theory on a half space. An interface which is a point, $`h+t=0`$, is not covered.
3. A point has no fields of its own.
4. A coupling which depends on the position is described by the fields $`e`$ and $`f`$, and the theorems are about this larger theory. That its sums over graphs are those of the original fields with the
   coefficient $`\pm k\omega`$ is proved only for the couplings $`e\,O`$ and $`f\otimes k`$ alone (`Source.regulated_source`). For an interface there are also the theorems on step functions.
5. The couplings of the bulk are formal, also on the two sides of an interface. So a jump or a pole of a level is a perturbative effect, and the levels are complex numbers in
   units of $`\hbar x^2`$. Global anomalies and the quantization of levels are not seen.
6. Constants are dropped. An anomaly at a point which is a constant is not seen, and for fields on a line a BRST charge whose square is a nonzero constant is accepted.
7. The integrals for an interface converge absolutely first over the positions and then over the times. Their joint absolute convergence is not stated.
8. An anomaly is here the left side of the master equation, or the value of $`\eta_Y`$, for the given couplings, not a cohomology class. Whether further terms of higher order in $`\hbar`$ remove it is not considered, except for the
   terms of the bulk above. Solutions are not classified, and different couplings with equivalent theories are not identified. The operations at a solution perturb only the coupling on the
   defect, and are defined for up to three inputs. Products of operators on the defect, and several defects, are not part of this release.

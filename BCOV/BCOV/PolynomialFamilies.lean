module

public import BCOV.UniversalDefect
public import BCOV.OddParameter

/-!
# Families of series that are polynomial in a parameter

A family `G : ℕ → USeries` with `PolyFam G` stands for `∑ t^i G i`: the coefficient of each
`ε^a u^b` is a polynomial in `t`. The first section relates a family to its values at `t ∈ ℂ`, which
determine it.

The other sections prove two statements about the master equation. They follow from the expansion of
`eta` over graded rings of coefficients, applied to polynomial rings.

* `poly_defect`: the defect of a polynomial family of couplings is a polynomial family, and its
  derivative is the linearized master operator applied to the derivative of the family.
* `poly_var`: the linearized master operator at a polynomial family of couplings, applied to a
  polynomial family of ghost number 2, gives a polynomial family.

Let `S` be a ring of parameters. The ring `S[t]`, with `t` central and even, is again a ring of
parameters (`polyParameters`, `polySystem`), so `eta` of a polynomial family of couplings is a
polynomial family (`exists_etaFamily`). Since `eta` is natural in the ring of parameters, we can
evaluate at `t ∈ ℂ` and obtain `eta` of the values of the family. We can also evaluate at `t + σ`,
where `σ = θ₁ θ₂` is the product of two new odd parameters. The coefficient of `σ` is then the
linearization of `eta`, applied to the derivative of the family (`EtaFamily.differential_deriv`).
Over the extension of `S` by one odd parameter `θ`, the coefficient of `θ` in `eta (F + Y θ)` is the
linearization of `eta` at `F`, applied to `Y` (`family_differential`).

For `S = ℂ[ε, u] / (ε^B, u^k)` this gives polynomial families that depend on `B` and `k`. Their
values over common quotients of these rings agree, so they are the truncations of one family.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Families that are polynomial in a parameter -/

section Families

variable {G H : ℕ → USeries}

/-- The value of a family at `t`, as a finite sum. -/
theorem valueAt_eq_sum {a b N : ℕ} (h : ∀ i, N ≤ i → G i a b = 0) (t : ℂ) :
    valueAt G t a b = ∑ i ∈ Finset.range N, t ^ i • G i a b := by
  refine finsum_eq_finsetSum_of_support_subset _ fun i hi => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hN
  refine hi ?_
  change t ^ i • G i a b = 0
  rw [h i (not_lt.mp hN), smul_zero]

/-- A common bound for the degrees of two families. -/
private theorem exists_bound₂ (hG : PolyFam G) (hH : PolyFam H) (a b : ℕ) :
    ∃ N, ∀ i, N ≤ i → G i a b = 0 ∧ H i a b = 0 := by
  obtain ⟨N, hN⟩ := hG a b
  obtain ⟨M, hM⟩ := hH a b
  exact ⟨max N M, fun i hi => ⟨hN i ((le_max_left N M).trans hi),
    hM i ((le_max_right N M).trans hi)⟩⟩

theorem valueAt_add (hG : PolyFam G) (hH : PolyFam H) (t : ℂ) :
    valueAt (G + H) t = valueAt G t + valueAt H t := by
  funext a b
  obtain ⟨N, hN⟩ := exists_bound₂ hG hH a b
  change valueAt (G + H) t a b = valueAt G t a b + valueAt H t a b
  rw [valueAt_eq_sum (fun i hi => (hN i hi).1), valueAt_eq_sum (fun i hi => (hN i hi).2),
    valueAt_eq_sum (N := N) fun i hi => ?_, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun i _ => smul_add _ _ _
  · change G i a b + H i a b = 0
    rw [(hN i hi).1, (hN i hi).2, add_zero]

theorem valueAt_sub (hG : PolyFam G) (hH : PolyFam H) (t : ℂ) :
    valueAt (G - H) t = valueAt G t - valueAt H t := by
  funext a b
  obtain ⟨N, hN⟩ := exists_bound₂ hG hH a b
  change valueAt (G - H) t a b = valueAt G t a b - valueAt H t a b
  rw [valueAt_eq_sum (fun i hi => (hN i hi).1), valueAt_eq_sum (fun i hi => (hN i hi).2),
    valueAt_eq_sum (N := N) fun i hi => ?_, ← Finset.sum_sub_distrib]
  · exact Finset.sum_congr rfl fun i _ => smul_sub _ _ _
  · change G i a b - H i a b = 0
    rw [(hN i hi).1, (hN i hi).2, sub_zero]

/-- If the coefficients of `ε^a u^b` in the members of a family lie in a subspace, then so do those
of its values. -/
private theorem valueAt_apply_mem {a b : ℕ} (W : Submodule ℂ UnivIn) (h : ∀ i, G i a b ∈ W)
    (t : ℂ) : valueAt G t a b ∈ W :=
  finsum_induction (· ∈ W) W.zero_mem (fun _ _ => W.add_mem) fun i => W.smul_mem _ (h i)

/-- A polynomial in `t ∈ ℂ` with values in a vector space that vanishes for all `t` has vanishing
coefficients. -/
private theorem coeff_eq_zero_of_forall {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ}
    {x : ℕ → V} (h : ∀ t : ℂ, ∑ i ∈ Finset.range N, t ^ i • x i = 0) {i : ℕ} (hi : i < N) :
    x i = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have h0 : ∑ i ∈ Finset.range N, Polynomial.monomial i (φ (x i)) = 0 := by
    refine Polynomial.funext fun t => ?_
    have h1 := congrArg φ (h t)
    rw [map_sum, map_zero] at h1
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial, map_smul, smul_eq_mul, mul_comm]
  have h2 := congrArg (fun p => p.coeff i) h0
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, hi] using h2

/-- If the coefficients of `ε^a u^b` in all values of a family lie in a subspace, then so do those
of its members. -/
private theorem mem_of_valueAt_apply_mem {a b : ℕ} (hG : PolyFam G) (W : Submodule ℂ UnivIn)
    (h : ∀ t, valueAt G t a b ∈ W) (i : ℕ) : G i a b ∈ W := by
  obtain ⟨N, hN⟩ := hG a b
  by_cases hi : i < N
  · rw [← W.ker_mkQ, LinearMap.mem_ker]
    refine coeff_eq_zero_of_forall (N := N) (x := fun i => W.mkQ (G i a b)) (fun t => ?_) hi
    have h1 := h t
    rw [← W.ker_mkQ, LinearMap.mem_ker, valueAt_eq_sum hN, map_sum] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  · rw [hN i (not_lt.mp hi)]
    exact W.zero_mem

theorem typed_valueAt {g : ℤ} {M : ℕ} (h : ∀ i, (G i).Typed g M) (t : ℂ) :
    (valueAt G t).Typed g M := fun a b => valueAt_apply_mem _ (fun i => h i a b) t

theorem typed_of_valueAt (hG : PolyFam G) {g : ℤ} {M : ℕ} (h : ∀ t, (valueAt G t).Typed g M)
    (i : ℕ) : (G i).Typed g M := fun a b => mem_of_valueAt_apply_mem hG _ (fun t => h t a b) i

private theorem sl3_iff (N : Matrix (Fin 3) (Fin 3) ℂ) (x : UnivIn) :
    univSl3In N x = x ↔ x ∈ LinearMap.ker (univSl3In N - LinearMap.id) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.id_apply]

private theorem scale_iff (s : ℂˣ) (z : ℂ) (x : UnivIn) :
    univScaleIn s x = z • x ↔ x ∈ LinearMap.ker (univScaleIn s - z • LinearMap.id) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
    LinearMap.id_apply]

theorem inv_valueAt (h : ∀ i, (G i).Inv) (t : ℂ) : (valueAt G t).Inv := by
  constructor
  · intro a b N hN
    rw [sl3_iff]
    exact valueAt_apply_mem _ (fun i => (sl3_iff N _).mp ((h i).1 a b N hN)) t
  · intro a b s
    rw [scale_iff]
    exact valueAt_apply_mem _ (fun i => (scale_iff s _ _).mp ((h i).2 a b s)) t

theorem inv_of_valueAt (hG : PolyFam G) (h : ∀ t, (valueAt G t).Inv) (i : ℕ) : (G i).Inv := by
  constructor
  · intro a b N hN
    rw [sl3_iff]
    exact mem_of_valueAt_apply_mem hG _ (fun t => (sl3_iff N _).mp ((h t).1 a b N hN)) i
  · intro a b s
    rw [scale_iff]
    exact mem_of_valueAt_apply_mem hG _ (fun t => (scale_iff s _ _).mp ((h t).2 a b s)) i

/-- The coefficients of `ε^a u^b` in the members of a family are determined by those of its
values. -/
theorem coeff_eq_of_valueAt {a b : ℕ} (hG : PolyFam G) (hH : PolyFam H)
    (h : ∀ t, valueAt G t a b = valueAt H t a b) (i : ℕ) : G i a b = H i a b := by
  obtain ⟨N, hN⟩ := exists_bound₂ hG hH a b
  by_cases hi : i < N
  · refine sub_eq_zero.mp (coeff_eq_zero_of_forall (N := N) (x := fun i => G i a b - H i a b)
      (fun t => ?_) hi)
    have h1 := h t
    rw [valueAt_eq_sum (fun i hi => (hN i hi).1), valueAt_eq_sum (fun i hi => (hN i hi).2),
      ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => smul_sub _ _ _
  · rw [(hN i (not_lt.mp hi)).1, (hN i (not_lt.mp hi)).2]

theorem PolyFam.add (hG : PolyFam G) (hH : PolyFam H) : PolyFam (G + H) := by
  intro a b
  obtain ⟨N, hN⟩ := exists_bound₂ hG hH a b
  refine ⟨N, fun i hi => ?_⟩
  change G i a b + H i a b = 0
  rw [(hN i hi).1, (hN i hi).2, add_zero]

theorem PolyFam.sub (hG : PolyFam G) (hH : PolyFam H) : PolyFam (G - H) := by
  intro a b
  obtain ⟨N, hN⟩ := exists_bound₂ hG hH a b
  refine ⟨N, fun i hi => ?_⟩
  change G i a b - H i a b = 0
  rw [(hN i hi).1, (hN i hi).2, sub_zero]

theorem PolyFam.derivFam (hG : PolyFam G) : PolyFam (derivFam G) := by
  intro a b
  obtain ⟨N, hN⟩ := hG a b
  refine ⟨N, fun i hi => ?_⟩
  change ((i + 1 : ℕ) : ℂ) • G (i + 1) a b = 0
  rw [hN (i + 1) (Nat.le_succ_of_le hi), smul_zero]

theorem typed_derivFam {g : ℤ} {M : ℕ} (h : ∀ i, (G i).Typed g M) (i : ℕ) :
    (derivFam G i).Typed g M := fun a b => (TL g M a b).smul_mem _ (h (i + 1) a b)

private theorem valueAt_eq_zero {a b : ℕ} (h : ∀ i, G i a b = 0) (t : ℂ) :
    valueAt G t a b = 0 := by
  rw [valueAt_eq_sum (N := 0) fun i _ => h i, Finset.sum_range_zero]

end Families

/-! ### Polynomials over a ring of parameters -/

section PolyRing

variable {S : Type} [Ring S] [Algebra ℂ S]

/-- The polynomials with coefficients in an ideal. -/
def polyIdeal (I : Ideal S) : Ideal (Polynomial S) where
  carrier := {p | ∀ n, p.coeff n ∈ I}
  zero_mem' n := by
    rw [Polynomial.coeff_zero]
    exact I.zero_mem
  add_mem' hp hq n := by
    rw [Polynomial.coeff_add]
    exact I.add_mem (hp n) (hq n)
  smul_mem' c p hp n := by
    rw [smul_eq_mul, Polynomial.coeff_mul]
    exact I.sum_mem fun x _ => I.mul_mem_left _ (hp x.2)

omit [Algebra ℂ S] in
theorem polyIdeal_pow (I : Ideal S) (m : ℕ) : ∀ p ∈ polyIdeal I ^ m, ∀ n, p.coeff n ∈ I ^ m := by
  induction m with
  | zero =>
    intro p _ n
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ m ih =>
    rw [Submodule.pow_succ (polyIdeal I), Submodule.pow_succ I]
    intro p hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro p hp q hq n
      rw [Polynomial.coeff_mul]
      exact Submodule.sum_mem _ fun x _ => Ideal.mul_mem_mul (ih p hp x.1) (hq x.2)
    · intro p q hp hq n
      rw [Polynomial.coeff_add]
      exact Submodule.add_mem _ (hp n) (hq n)

/-- The polynomials in a central even variable over a ring of parameters. -/
def polyParameters (P : Parameters S) : Parameters (Polynomial S) where
  parity := Polynomial.mapAlgHom P.parity
  invol p := by
    ext n
    rw [Polynomial.coeff_mapAlgHom_apply, Polynomial.coeff_mapAlgHom_apply, P.invol]
  graded {p q x y} hx hy := by
    have hc : ∀ {p : ℕ} {x : Polynomial S}, eigen (Polynomial.mapAlgHom P.parity) p x →
        ∀ n, eigen P.parity p (x.coeff n) := by
      intro p x hx n
      have h := congrArg (fun z => z.coeff n) hx
      simp only [Polynomial.coeff_mapAlgHom_apply, AddMonoidAlgebra.coeff_smul_apply] at h
      exact h
    ext n
    rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.smul_sum,
      ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun i _ => P.graded (hc hx _) (hc hy _)
  ideal := polyIdeal P.ideal
  stable p hp n := by
    rw [Polynomial.coeff_mapAlgHom_apply]
    exact P.stable _ (hp n)
  bound := P.bound
  nil := by
    rw [eq_bot_iff]
    intro p hp
    rw [Ideal.mem_bot]
    ext n
    have h := polyIdeal_pow P.ideal P.bound p hp n
    rwa [P.nil, Ideal.mem_bot] at h
  hbar := Polynomial.C P.hbar
  central p := by
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
    exact P.central _
  even := by
    change Polynomial.map _ (Polynomial.C P.hbar) = _
    rw [Polynomial.map_C]
    exact congrArg Polynomial.C P.even

variable {P : Parameters S} {B k : ℕ} {J : Type}

/-- The coefficients `ε^a u^b θ_j t^i`. -/
def polySystem (ρ : CoeffSystem P B k J) : CoeffSystem (polyParameters P) B k (J × ℕ) where
  ρ a b j := Polynomial.monomial j.2 (ρ.ρ a b j.1)
  one := (ρ.one, 0)
  sh j := ρ.sh j.1
  sh_one := ρ.sh_one
  one_mul a b a' b' j := by
    rw [Polynomial.monomial_mul_monomial, ρ.one_mul, zero_add]
  mul_one a b a' b' j := by
    rw [Polynomial.monomial_mul_monomial, ρ.mul_one, add_zero]
  mul i j := by
    rcases ρ.mul i.1 j.1 with h | ⟨c, l, hs, h⟩
    · left
      intro a b a' b'
      rw [Polynomial.monomial_mul_monomial, h, map_zero]
    · right
      refine ⟨c, (l, i.2 + j.2), hs, fun a b a' b' => ?_⟩
      rw [Polynomial.monomial_mul_monomial, h, Polynomial.smul_monomial]
  hbar a b j := by
    change Polynomial.C P.hbar * _ = _
    rw [Polynomial.C_mul_monomial, ρ.hbar]
  parity a b j := by
    change Polynomial.mapAlgHom P.parity _ = _
    rw [Polynomial.mapAlgHom_monomial, ρ.parity, Polynomial.smul_monomial]
  mem a b j h n := by
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact ρ.mem a b j.1 h
    · exact P.ideal.zero_mem
  eps_zero a b j h := by rw [ρ.eps_zero a b j.1 h, map_zero]
  u_zero a b j h := by rw [ρ.u_zero a b j.1 h, map_zero]

variable {S' : Type} [Ring S'] [Algebra ℂ S'] {Q : Parameters S'}

/-- Evaluation of polynomials at a central element, after a change of the coefficients. -/
def polyEval (φ : S →ₐ[ℂ] S') {x : S'} (hx : ∀ r, Commute x r) : Polynomial S →ₐ[ℂ] S' :=
  Polynomial.eval₂AlgHom φ x fun a => (hx (φ a)).symm

theorem polyEval_monomial (φ : S →ₐ[ℂ] S') {x : S'} (hx : ∀ r, Commute x r) (i : ℕ) (r : S) :
    polyEval φ hx (Polynomial.monomial i r) = φ r * x ^ i :=
  Polynomial.eval₂_monomial φ.toRingHom x

theorem polyEval_ideal (φ : S →ₐ[ℂ] S') {x : S'} (hx : ∀ r, Commute x r)
    (hi : ∀ r ∈ P.ideal, φ r ∈ Q.ideal) :
    ∀ p ∈ (polyParameters P).ideal, polyEval φ hx p ∈ Q.ideal := by
  intro p hp
  rw [p.as_sum_range, map_sum]
  refine Q.ideal.sum_mem fun i _ => ?_
  rw [polyEval_monomial, ← ((hx (φ (p.coeff i))).pow_left i).eq]
  exact Q.ideal.mul_mem_left _ (hi _ (hp i))

theorem polyEval_parity (φ : S →ₐ[ℂ] S') {x : S'} (hx : ∀ r, Commute x r)
    (ht : ∀ r, Q.parity (φ r) = φ (P.parity r)) (he : Q.parity x = x) (p : Polynomial S) :
    Q.parity (polyEval φ hx p) = polyEval φ hx ((polyParameters P).parity p) := by
  change _ = polyEval φ hx (Polynomial.mapAlgHom P.parity p)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial i r =>
    rw [Polynomial.mapAlgHom_monomial, polyEval_monomial, polyEval_monomial, map_mul, map_pow, he,
      ht]

theorem polyEval_hbar (φ : S →ₐ[ℂ] S') {x : S'} (hx : ∀ r, Commute x r)
    (hh : φ P.hbar = Q.hbar) : polyEval φ hx (polyParameters P).hbar = Q.hbar := by
  change polyEval φ hx (Polynomial.C P.hbar) = Q.hbar
  rw [← Polynomial.monomial_zero_left, polyEval_monomial, pow_zero, mul_one, hh]

end PolyRing

/-! ### `eta` of a polynomial family -/

section FamilyEta

variable {S S' : Type} [Ring S] [Algebra ℂ S] [Ring S'] [Algebra ℂ S'] {P : Parameters S}
  {B k : ℕ} {J : Type}

private theorem add_pow_of_sq_eq_zero (t : ℂ) {σ : S'} (hσ : σ ^ 2 = 0) (i : ℕ) :
    (algebraMap ℂ S' t + σ) ^ (i + 1) =
      t ^ (i + 1) • (1 : S') + (((i + 1 : ℕ) : ℂ) * t ^ i) • σ := by
  induction i with
  | zero => simp [Algebra.algebraMap_eq_smul_one]
  | succ i ih =>
    rw [pow_succ, ih, Algebra.algebraMap_eq_smul_one]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, ← pow_two, hσ, smul_zero, add_zero]
    rw [add_assoc, ← add_smul]
    congr 2
    · ring
    · push_cast
      ring

/-- The first order Taylor expansion of a family at `t`. -/
private theorem sum_taylor {G : ℕ → USeries} {a b N : ℕ} (h : ∀ i, N ≤ i → G i a b = 0) (t : ℂ)
    {σ : S'} (hσ : σ ^ 2 = 0) (e : S') :
    ∑ i ∈ Finset.range N, G i a b ⊗ₜ[ℂ] (e * (algebraMap ℂ S' t + σ) ^ i) =
      valueAt G t a b ⊗ₜ[ℂ] e + valueAt (derivFam G) t a b ⊗ₜ[ℂ] (e * σ) := by
  have h1 : ∀ i, N + 1 ≤ i → G i a b = 0 := fun i hi => h i (Nat.le_of_succ_le hi)
  have h2 : ∀ i, N ≤ i → derivFam G i a b = 0 := fun i hi => by
    change ((i + 1 : ℕ) : ℂ) • G (i + 1) a b = 0
    rw [h (i + 1) (Nat.le_succ_of_le hi), smul_zero]
  have h3 : ∑ i ∈ Finset.range N, G i a b ⊗ₜ[ℂ] (e * (algebraMap ℂ S' t + σ) ^ i) =
      ∑ i ∈ Finset.range (N + 1), G i a b ⊗ₜ[ℂ] (e * (algebraMap ℂ S' t + σ) ^ i) := by
    rw [Finset.sum_range_succ, h N le_rfl, TensorProduct.zero_tmul, add_zero]
  rw [h3, valueAt_eq_sum h1, valueAt_eq_sum h2, Finset.sum_range_succ', Finset.sum_range_succ',
    TensorProduct.add_tmul, TensorProduct.sum_tmul, TensorProduct.sum_tmul, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (t ^ (i + 1) • G (i + 1) a b) ⊗ₜ[ℂ] e +
      (t ^ i • ((i + 1 : ℕ) : ℂ) • G (i + 1) a b) ⊗ₜ[ℂ] (e * σ)
    rw [add_pow_of_sq_eq_zero t hσ, mul_add, mul_smul_comm, mul_smul_comm, mul_one,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', mul_comm (t ^ i)]
  · rw [pow_zero, pow_zero, mul_one, one_smul]

/-- The value at `t + σ`, where `σ^2 = 0`, of the family `∑ F j i a b ⊗ ε^a u^b θ_j t^i`, after a
change `φ` of the ring of parameters. -/
def familyAt [Fintype J] (ρ : CoeffSystem P B k J) (φ : S →ₐ[ℂ] S') (F : J → ℕ → USeries) (t : ℂ)
    (σ : S') : UnivIn ⊗[ℂ] S' :=
  ∑ j, ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range k,
    (valueAt (F j) t a b ⊗ₜ[ℂ] φ (ρ.ρ a b j) +
      valueAt (derivFam (F j)) t a b ⊗ₜ[ℂ] (φ (ρ.ρ a b j) * σ))

/-- `familyAt` is the value of an element with coefficients in the polynomial ring. -/
private theorem polyEval_family [Fintype J] (ρ : CoeffSystem P B k J) (φ : S →ₐ[ℂ] S')
    (F : J → ℕ → USeries) {s : Finset (J × ℕ)}
    (hs : ∀ j i, (j, i) ∉ s → ∀ a < B, ∀ b < k, F j i a b = 0) (t : ℂ) {σ : S'}
    (hσ : σ ^ 2 = 0) (hx : ∀ r, Commute (algebraMap ℂ S' t + σ) r) :
    (polyEval φ hx).toLinearMap.lTensor UnivIn
      (∑ j ∈ s, (polySystem ρ).trunc j (F j.1 j.2)) = familyAt ρ φ F t σ := by
  have hterm : ∀ j : J × ℕ, (polyEval φ hx).toLinearMap.lTensor UnivIn
      ((polySystem ρ).trunc j (F j.1 j.2)) = ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range k,
        F j.1 j.2 a b ⊗ₜ[ℂ] (φ (ρ.ρ a b j.1) * (algebraMap ℂ S' t + σ) ^ j.2) := by
    intro j
    unfold CoeffSystem.trunc
    simp only [map_sum, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact congrArg _ (polyEval_monomial φ hx j.2 (ρ.ρ a b j.1))
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.univ ×ˢ Finset.range N := by
    refine ⟨s.sup Prod.snd + 1, fun j hj => ?_⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hj))⟩
  rw [map_sum, Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_subset hN, Finset.sum_product]
  · unfold familyAt
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    refine sum_taylor (G := F j) (a := a) (b := b) (N := N) (fun i hi => ?_) t hσ (φ (ρ.ρ a b j))
    refine hs j i (fun h => ?_) a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)
    have h1 := (Finset.mem_product.mp (hN h)).2
    exact absurd (Finset.mem_range.mp h1) (not_lt.mpr hi)
  · rintro ⟨j, i⟩ _ hj
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    rw [hs j i hj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb), TensorProduct.zero_tmul]

/-- `eta` maps the family `F` to the family `O`: this holds for the values at `t + σ`, where `t ∈ ℂ`
and `σ` is even with `σ^2 = 0`, after every change of the ring of parameters. -/
def EtaFamily [Fintype J] (ρ : CoeffSystem P B k J) (F O : J → ℕ → USeries) : Prop :=
  ∀ (S' : Type) [Ring S'] [Algebra ℂ S'] (Q : Parameters S') (φ : S →ₐ[ℂ] S'),
    (∀ r ∈ P.ideal, φ r ∈ Q.ideal) → (∀ r, Q.parity (φ r) = φ (P.parity r)) →
    φ P.hbar = Q.hbar → ∀ (t : ℂ) (σ : S'), Q.parity σ = σ → σ ^ 2 = 0 →
    ∀ (K : ℕ) (g : (doubledPairing (glSuper K)).SpaceAt Q (3 + 0)),
      g.val = phys K S' (familyAt ρ φ F t σ) →
      ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
        Q g).val = phys K S' (familyAt ρ φ O t σ)

/-- **`eta` of a polynomial family.** `eta` maps a typed family that is polynomial in `t` to a typed
family that is polynomial in `t`. -/
theorem exists_etaFamily [Fintype J] (ρ : CoeffSystem P B k J)
    (F : J → ℕ → USeries) (hP : ∀ j, PolyFam (F j))
    (hF : ∀ j i, (F j i).Typed (3 + ρ.sh j) 0) (hF0 : ∀ j i, F j i 0 0 = 0) :
    ∃ O : J → ℕ → USeries, (∀ j, PolyFam (O j)) ∧ (∀ j i, (O j i).Typed (4 + ρ.sh j) 0) ∧
      EtaFamily ρ F O := by
  choose N hN using hP
  let N₀ : ℕ := Finset.univ.sup fun j => (Finset.range B).sup fun a =>
    (Finset.range k).sup fun b => N j a b
  let s : Finset (J × ℕ) := Finset.univ ×ˢ Finset.range N₀
  have hs : ∀ j i, (j, i) ∉ s → ∀ a < B, ∀ b < k, F j i a b = 0 := by
    intro j i hj a ha b hb
    refine hN j a b i ?_
    have h1 : N₀ ≤ i := by
      by_contra h
      exact hj (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (not_le.mp h)⟩)
    refine le_trans ?_ h1
    refine le_trans ?_ (Finset.le_sup (f := fun j => (Finset.range B).sup fun a =>
      (Finset.range k).sup fun b => N j a b) (Finset.mem_univ j))
    refine le_trans ?_ (Finset.le_sup (f := fun a => (Finset.range k).sup fun b => N j a b)
      (Finset.mem_range.mpr ha))
    exact Finset.le_sup (f := fun b => N j a b) (Finset.mem_range.mpr hb)
  obtain ⟨s', O, hO, heta⟩ := eta_family (polyParameters P) B k (J × ℕ) (polySystem ρ) s
    (fun j => F j.1 j.2) (fun j _ => hF j.1 j.2) (fun j _ => hF0 j.1 j.2)
  let O' : J → ℕ → USeries := fun j i => if (j, i) ∈ s' then O (j, i) else 0
  have hO' : ∀ j i, (j, i) ∉ s' → ∀ a b, O' j i a b = 0 := by
    intro j i hj a b
    change (if (j, i) ∈ s' then O (j, i) else 0) a b = 0
    rw [ite_eq_right hj]
    rfl
  refine ⟨O', fun j a b => ⟨s'.sup Prod.snd + 1, fun i hi => hO' j i (fun h => ?_) a b⟩,
    fun j i => ?_, ?_⟩
  · have := Finset.le_sup (f := Prod.snd) h
    exact absurd (Nat.lt_succ_of_le this) (not_lt.mpr hi)
  · change (if (j, i) ∈ s' then O (j, i) else 0 : USeries).Typed _ _
    split_ifs with h
    · exact hO (j, i) h
    · exact fun a b => (TL _ 0 a b).zero_mem
  · intro S' _ _ Q φ hi ht hh t σ hσ hσ2 K g hg
    have he : Q.parity (algebraMap ℂ S' t + σ) = algebraMap ℂ S' t + σ := by
      rw [map_add, AlgHom.commutes, hσ]
    have hx := Q.commute_even he
    let ψ := polyEval φ hx
    let g₀ : (doubledPairing (glSuper K)).SpaceAt (polyParameters P) (3 + 0) :=
      ⟨phys K _ (∑ j ∈ s, (polySystem ρ).trunc j (F j.1 j.2)),
        sum_trunc_mem_couplings (polySystem ρ) s (fun j => F j.1 j.2) (fun j _ => hF j.1 j.2)
          (fun j _ => hF0 j.1 j.2) K⟩
    have hmap : (doubledPairing (glSuper K)).mapCoupling (polyParameters P) Q ψ
        (polyEval_ideal φ hx hi) (polyEval_parity φ hx ht he) g₀ = g := by
      apply Subtype.ext
      change ψ.toLinearMap.lTensor _ (phys K _ _) = _
      rw [phys_lTensor, polyEval_family ρ φ F hs t hσ2 hx, hg]
    have hnat := (doubledPairing (glSuper K)).eta_natural bcov_dim_pos
      (doubledPairing_compatible (glSuper K)) (polyParameters P) Q ψ (polyEval_ideal φ hx hi)
      (polyEval_parity φ hx ht he) (polyEval_hbar φ hx hh) g₀
    rw [hmap] at hnat
    rw [← hnat]
    change ψ.toLinearMap.lTensor _ ((doubledPairing (glSuper K)).eta bcov_dim_pos
      (doubledPairing_compatible (glSuper K)) (polyParameters P) g₀).val = _
    rw [heta K g₀ rfl, phys_lTensor,
      ← polyEval_family ρ φ O' (fun j i h a _ b _ => hO' j i h a b) t hσ2 hx]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    change _ = (polySystem ρ).trunc j (if (j.1, j.2) ∈ s' then O (j.1, j.2) else 0)
    rw [ite_eq_left (show (j.1, j.2) ∈ s' from hj)]

end FamilyEta

/-! ### The derivative of a family -/

section Derivative

open OddExtension

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}

/-- The inclusion of the constants in the extension by two odd parameters. -/
private def constHom (P : Parameters S) : S →ₐ[ℂ] Ext P.extend.parity :=
  (base P.extend.parity).comp (base P.parity)

private theorem constHom_mul_dual (P : Parameters S) (r : S) :
    constHom P r * P.dual = mark P.extend.parity (mark P.parity r) :=
  (P.extend.extend.commute_even P.dual_even _).eq.symm.trans (P.dual_base r)

private theorem constHom_ideal (P : Parameters S) :
    ∀ r ∈ P.ideal, constHom P r ∈ P.extend.extend.ideal := by
  intro r hr
  change body P.parity (body P.extend.parity (base P.extend.parity (base P.parity r))) ∈ P.ideal
  rw [body_base, body_base]
  exact hr

private theorem constHom_parity (P : Parameters S) (r : S) :
    P.extend.extend.parity (constHom P r) = constHom P (P.parity r) := by
  change OddExtension.parity P.extend.parity (base P.extend.parity (base P.parity r)) = _
  rw [parity_base]
  exact congrArg _ (parity_base P.parity r)

/-- The value of a family at `t + σ`, where `σ` is the product of two new odd parameters. -/
private theorem familyAt_dual [Fintype J] (ρ : CoeffSystem P B k J) (G : J → ℕ → USeries) (t : ℂ) :
    familyAt ρ (constHom P) G t P.dual =
      (base P.extend.parity).toLinearMap.lTensor UnivIn
        ((base P.parity).toLinearMap.lTensor UnivIn (∑ j, ρ.trunc j (valueAt (G j) t))) +
      (mark P.extend.parity).lTensor UnivIn
        ((mark P.parity).lTensor UnivIn (∑ j, ρ.trunc j (valueAt (derivFam (G j)) t))) := by
  unfold familyAt CoeffSystem.trunc
  simp only [constHom_mul_dual, Finset.sum_add_distrib, map_sum, LinearMap.lTensor_tmul]
  rfl

/-- **The linearization of `eta` on the derivative of a polynomial family.** If `eta` maps the
family `F` to `O`, then the linearization of `eta` at the values of `F` maps the derivative of `F`
to the derivative of `O`. -/
theorem EtaFamily.differential_deriv [Fintype J] {ρ : CoeffSystem P B k J} {F O : J → ℕ → USeries}
    (h : EtaFamily ρ F O) (t : ℂ) (K : ℕ)
    (g : (doubledPairing (glSuper K)).SpaceAt P (3 + 0))
    (hg : g.val = phys K S (∑ j, ρ.trunc j (valueAt (F j) t)))
    (hy : (doubledPairing (glSuper K)).homogeneous P (3 + 0)
      (phys K S (∑ j, ρ.trunc j (valueAt (derivFam (F j)) t)))) :
    (doubledPairing (glSuper K)).differential bcov_dim_pos (doubledPairing_compatible (glSuper K))
      g (phys K S (∑ j, ρ.trunc j (valueAt (derivFam (F j)) t))) =
        phys K S (∑ j, ρ.trunc j (valueAt (derivFam (O j)) t)) := by
  have h1 := h _ P.extend.extend (constHom P) (constHom_ideal P) (constHom_parity P) rfl t P.dual
    P.dual_even P.dual_square K ((doubledPairing (glSuper K)).dualPerturb P g _ hy)
    (by rw [familyAt_dual]; exact dualPerturb_val_phys g hg hy)
  rw [← coeff_eta_dualPerturb _ _ _ P g _ hy, h1, familyAt_dual, phys_lTensor, phys_lTensor,
    map_add, coeff_base_tensor, coeff_mark_tensor, zero_add, coeff_mark_tensor]

end Derivative

/-! ### The linearization of `eta` on a polynomial family -/

section OddFamily

open OddExtension

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}

/-- The value of a family over the extension by an odd parameter. -/
private theorem familyAt_extend [Fintype J] (ρ : CoeffSystem P B k J) (s : ℤ) (hs : Odd s)
    {S' : Type} [Ring S'] [Algebra ℂ S'] {Q : Parameters S'} (φ : S →ₐ[ℂ] S')
    (ht : ∀ r, Q.parity (φ r) = φ (P.parity r)) (F : J × Bool → ℕ → USeries) (t : ℂ) :
    familyAt (ρ.extend s hs) (extendHom φ ht) F t 0 =
      (base Q.parity).toLinearMap.lTensor UnivIn (familyAt ρ φ (fun j => F (j, false)) t 0) +
        (mark Q.parity).lTensor UnivIn (familyAt ρ φ (fun j => F (j, true)) t 0) := by
  have h₀ : ∀ a b j, extendHom φ ht ((ρ.extend s hs).ρ a b (j, false)) =
      base Q.parity (φ (ρ.ρ a b j)) := fun a b j => extendHom_base φ ht (ρ.ρ a b j)
  have h₁ : ∀ a b j, extendHom φ ht ((ρ.extend s hs).ρ a b (j, true)) =
      mark Q.parity (φ (ρ.ρ a b j)) := fun a b j => extendHom_mark φ ht (ρ.ρ a b j)
  unfold familyAt
  simp only [mul_zero, TensorProduct.tmul_zero, add_zero, Fintype.sum_prod_type, Fintype.sum_bool,
    h₀, h₁, map_sum, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => add_comm _ _

/-- **The linearization of `eta` on a polynomial family.** Let `F` be a typed family of ghost number
3 and `Y` one of ghost number 2, both polynomial in `t`. The linearization of `eta` at the values of
`F` maps the values of `Y` to those of a typed family of ghost number 3 that is polynomial in `t`.
This holds after every change of the ring of parameters. -/
theorem family_differential [Fintype J] (ρ : CoeffSystem P B k J)
    (F Y : J → ℕ → USeries) (hFP : ∀ j, PolyFam (F j)) (hF : ∀ j i, (F j i).Typed (3 + ρ.sh j) 0)
    (hF0 : ∀ j i, F j i 0 0 = 0) (hYP : ∀ j, PolyFam (Y j))
    (hY : ∀ j i, (Y j i).Typed (2 + ρ.sh j) 0) (hY0 : ∀ j i, Y j i 0 0 = 0) :
    ∃ V : J → ℕ → USeries, (∀ j, PolyFam (V j)) ∧ (∀ j i, (V j i).Typed (3 + ρ.sh j) 0) ∧
      ∀ {S' : Type} [Ring S'] [Algebra ℂ S'] (Q : Parameters S') (φ : S →ₐ[ℂ] S'),
        (∀ r ∈ P.ideal, φ r ∈ Q.ideal) → (∀ r, Q.parity (φ r) = φ (P.parity r)) →
        φ P.hbar = Q.hbar → ∀ (t : ℂ) (K : ℕ)
        (g : (doubledPairing (glSuper K)).SpaceAt Q (3 + 0)),
        g.val = phys K S' (familyAt ρ φ F t 0) →
        (doubledPairing (glSuper K)).homogeneous Q (3 + 0 + 1) (phys K S' (familyAt ρ φ Y t 0)) →
        (doubledPairing (glSuper K)).differential bcov_dim_pos
          (doubledPairing_compatible (glSuper K)) g (phys K S' (familyAt ρ φ Y t 0)) =
            phys K S' (familyAt ρ φ V t 0) := by
  obtain ⟨O, hOP, hO, h⟩ := exists_etaFamily (ρ.extend (-1) (by decide))
    (fun j => if j.2 then Y j.1 else F j.1) (fun ⟨j, x⟩ => by cases x; exacts [hFP j, hYP j])
    (fun ⟨j, x⟩ i => by
      cases x with
      | false => exact hF j i
      | true =>
        change (Y j i).Typed (3 + (ρ.sh j + -1)) 0
        rw [show (3 : ℤ) + (ρ.sh j + -1) = 2 + ρ.sh j by ring]
        exact hY j i)
    (fun ⟨j, x⟩ i => by cases x; exacts [hF0 j i, hY0 j i])
  refine ⟨fun j => O (j, true), fun j => hOP (j, true), fun j i => ?_, ?_⟩
  · have h1 : (O (j, true) i).Typed (4 + (ρ.sh j + -1)) 0 := hO (j, true) i
    rwa [show (4 : ℤ) + (ρ.sh j + -1) = 3 + ρ.sh j by ring] at h1
  · intro S' _ _ Q φ hi ht hh t K g hg hy
    have h1 := h _ Q.extend (extendHom φ ht) (extendHom_ideal φ ht hi) (parity_extendHom φ ht)
      ((extendHom_base φ ht P.hbar).trans (congrArg (base Q.parity) hh)) t 0 (map_zero _)
      (by rw [sq, mul_zero]) K ((doubledPairing (glSuper K)).oddPerturb Q g _ hy)
      (by rw [familyAt_extend]; exact oddPerturb_val_phys g hg hy)
    rw [← coeff_eta_oddPerturb _ _ _ Q g _ hy, h1, familyAt_extend, phys_lTensor, map_add,
      coeff_base_tensor, coeff_mark_tensor, zero_add]

end OddFamily

/-! ### The open-closed ring -/

section OpenClosed

/-- The value of a family over a quotient of the open-closed ring. -/
private theorem familyAt_epsuSystem {B B' k k' : ℕ} (hB : B' ≤ B) (hk : k' ≤ k) (t : ℂ)
    (G : Unit → ℕ → USeries) :
    familyAt (epsuSystem B k) (quotFactor (ocIdeal_mono hB hk)) G t 0 =
      (valueAt (G ()) t).trunc B' k' := by
  unfold familyAt
  simp only [mul_zero, TensorProduct.tmul_zero, add_zero, Finset.univ_unique, Finset.sum_singleton]
  exact ((epsuSystem B' k').trunc_eq_sum () (valueAt (G ()) t) hB hk).symm

variable {F Y : ℕ → USeries}

/-- Over the ring `ℂ[ε, u] / (ε^B, u^k)` and its quotients, `eta` maps a polynomial family of
couplings to a polynomial family `O`. The derivative of `O` is the linearization of `eta`, applied
to the derivative of the family. -/
private theorem eta_truncated (hP : PolyFam F) (hF : ∀ i, (F i).Typed 3 0)
    (hF0 : ∀ i, F i 0 0 = 0) (B k : ℕ) :
    ∃ O : ℕ → USeries, PolyFam O ∧ (∀ i, (O i).Typed 4 0) ∧
      (∀ (B' k' : ℕ), B' ≤ B → k' ≤ k → ∀ (t : ℂ) (K : ℕ)
        (g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B' k') (3 + 0)),
        (valueAt F t).Presents g →
        ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
          (openClosedParameters B' k') g).val = phys K _ ((valueAt O t).trunc B' k')) ∧
      ∀ (t : ℂ) (K : ℕ)
        (g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0)),
        (valueAt F t).Presents g →
        (doubledPairing (glSuper K)).differential bcov_dim_pos
          (doubledPairing_compatible (glSuper K)) g
            (phys K _ ((valueAt (derivFam F) t).trunc B k)) =
              phys K _ ((valueAt (derivFam O) t).trunc B k) := by
  obtain ⟨O, hOP, hO, h⟩ := exists_etaFamily (epsuSystem B k) (fun _ => F) (fun _ => hP)
    (fun j i => by rw [epsuSystem_sh, add_zero]; exact hF i) (fun _ => hF0)
  refine ⟨O (), hOP (), fun i => ?_, fun B' k' hB hk t K g hg => ?_, fun t K g hg => ?_⟩
  · have h1 := hO () i
    rwa [epsuSystem_sh, add_zero] at h1
  · have h1 := h _ (openClosedParameters B' k') (quotFactor (ocIdeal_mono hB hk))
      (quotFactor_maps_ideal _ _) (fun _ => rfl) rfl t 0 (map_zero _) (by rw [sq, mul_zero]) K g
      (by rw [familyAt_epsuSystem hB hk]; exact hg)
    rwa [familyAt_epsuSystem hB hk] at h1
  · have hy := (epsuSystem B k).homogeneous_phys (typed_valueAt (typed_derivFam hF) t) K
      (d := 3 + 0) (by rw [ite_eq_right (by decide)]; norm_num)
    have h1 := h.differential_deriv t K g (by rw [CoeffSystem.sum_unit]; exact hg)
      (by rw [CoeffSystem.sum_unit]; exact hy)
    rwa [CoeffSystem.sum_unit, CoeffSystem.sum_unit] at h1

/-- Over the ring `ℂ[ε, u] / (ε^B, u^k)` and its quotients, the linearization of `eta` at a
polynomial family of couplings maps a polynomial family of ghost number 2 to a polynomial family. -/
private theorem differential_truncated (hP : PolyFam F)
    (hF : ∀ i, (F i).Typed 3 0) (hF0 : ∀ i, F i 0 0 = 0) (hYP : PolyFam Y)
    (hY : ∀ i, (Y i).Typed 2 0) (hY0 : ∀ i, Y i 0 0 = 0) (B k : ℕ) :
    ∃ V : ℕ → USeries, PolyFam V ∧ (∀ i, (V i).Typed 3 0) ∧
      ∀ (B' k' : ℕ), B' ≤ B → k' ≤ k → ∀ (t : ℂ) (K : ℕ)
        (g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B' k') (3 + 0)),
        (valueAt F t).Presents g →
        (doubledPairing (glSuper K)).differential bcov_dim_pos
          (doubledPairing_compatible (glSuper K)) g (phys K _ ((valueAt Y t).trunc B' k')) =
            phys K _ ((valueAt V t).trunc B' k') := by
  obtain ⟨V, hVP, hV, h⟩ := family_differential (epsuSystem B k) (fun _ => F) (fun _ => Y)
    (fun _ => hP) (fun j i => by rw [epsuSystem_sh, add_zero]; exact hF i) (fun _ => hF0)
    (fun _ => hYP) (fun j i => by rw [epsuSystem_sh, add_zero]; exact hY i) (fun _ => hY0)
  refine ⟨V (), hVP (), fun i => ?_, fun B' k' hB hk t K g hg => ?_⟩
  · have h1 := hV () i
    rwa [epsuSystem_sh, add_zero] at h1
  · have h1 := h (openClosedParameters B' k') (quotFactor (ocIdeal_mono hB hk))
      (quotFactor_maps_ideal _ _) (fun _ => rfl) rfl t K g
      (by rw [familyAt_epsuSystem hB hk]; exact hg) (by
        rw [familyAt_epsuSystem hB hk]
        refine (epsuSystem B' k').homogeneous_phys (typed_valueAt hY t) K ?_
        rw [ite_eq_left (by decide)]
        norm_num)
    rwa [familyAt_epsuSystem hB hk, familyAt_epsuSystem hB hk] at h1

end OpenClosed

/-! ### The operator `D_{t∂}` on typed series -/

section TDiv

/-- Apply `D_{t∂}` to the members of a family. -/
private def tDivFam (G : ℕ → USeries) : ℕ → USeries := fun i a b => univTDivIn (G i a b)

variable {G : ℕ → USeries}

private theorem PolyFam.tDivFam (hG : PolyFam G) : PolyFam (tDivFam G) := by
  intro a b
  obtain ⟨N, hN⟩ := hG a b
  refine ⟨N, fun i hi => ?_⟩
  change univTDivIn (G i a b) = 0
  rw [hN i hi, map_zero]

private theorem DR_valueAt (K B k : ℕ) (hG : PolyFam G) (t : ℂ) :
    (bcovMCSystem (glSuper K)).DR _ (phys K _ ((valueAt G t).trunc B k)) =
      phys K _ ((valueAt (tDivFam G) t).trunc B k) := by
  have h : valueAt (tDivFam G) t = fun a b => univTDivIn (valueAt G t a b) := by
    funext a b
    obtain ⟨N, hN⟩ := hG a b
    rw [valueAt_eq_sum hN, map_sum, valueAt_eq_sum (N := N) fun i hi => ?_]
    · exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
    · change univTDivIn (G i a b) = 0
      rw [hN i hi, map_zero]
  rw [DR_phys, rTensor_trunc, h]

end TDiv

/-! ### Families over all truncated rings -/

section Global

private theorem trunc_valueAt_congr {G H : ℕ → USeries} {B k : ℕ}
    (h : ∀ a < B, ∀ b < k, ∀ i, G i a b = H i a b) (t : ℂ) :
    (valueAt G t).trunc B k = (valueAt H t).trunc B k :=
  USeries.trunc_congr fun a ha b hb => finsum_congr fun i => by rw [h a ha b hb i]

/-- Suppose that the values of the polynomial families `O B k` modulo `ε^B'` and `u^k'`, where
`B' ≤ B` and `k' ≤ k`, do not depend on `B` and `k`. Then the coefficient of `ε^a u^b` in `O B k` is
the same for all `B > a` and `k > b`. -/
private theorem coeff_eq_of_truncated {O : ℕ → ℕ → ℕ → USeries}
    (hP : ∀ B k, PolyFam (O B k))
    (v : ∀ K B k : ℕ, ℂ → In (doubledPairing (glSuper K)).odd 3 ⊗[ℂ] OpenClosedRing B k)
    (h : ∀ B k B' k', B' ≤ B → k' ≤ k → ∀ (t : ℂ) (K : ℕ),
      v K B' k' t = phys K _ ((valueAt (O B k) t).trunc B' k'))
    {B k a b : ℕ} (ha : a < B) (hb : b < k) (i : ℕ) :
    O (a + 1) (b + 1) i a b = O B k i a b := by
  refine coeff_eq_of_valueAt (hP _ _) (hP _ _) (fun t => coeff_eq_of_phys fun K => ?_) i
  rw [← h B k (a + 1) (b + 1) ha hb t K, ← h (a + 1) (b + 1) (a + 1) (b + 1) le_rfl le_rfl t K]

/-- The defect of a polynomial family of couplings is a polynomial family, and its derivative is the
linearized master operator applied to the derivative of the family. -/
theorem poly_defect :
  ∀ F : ℕ → USeries, PolyFam F → (∀ i, (F i).Typed 3 0) → (∀ i, F i 0 0 = 0) →
    ∃ E : ℕ → USeries, PolyFam E ∧ (∀ i, (E i).Typed 4 0) ∧ ∀ t : ℂ,
      (valueAt F t).Defect (valueAt E t) ∧
      (valueAt F t).Var (valueAt (derivFam F) t) (valueAt (derivFam E) t) := by
  intro F hP hF hF0
  choose O hOP hO hval hder using eta_truncated hP hF hF0
  choose g hg using fun (t : ℂ) (K B k : ℕ) =>
    coupling_exists (valueAt F t) (typed_valueAt hF t) (valueAt_eq_zero hF0 t) K B k
  have hglue : ∀ B k, ∀ a < B, ∀ b < k, ∀ i, O (a + 1) (b + 1) i a b = O B k i a b :=
    fun B k a ha b hb i => coeff_eq_of_truncated hOP
      (fun K B k t => ((doubledPairing (glSuper K)).eta bcov_dim_pos
        (doubledPairing_compatible (glSuper K)) (openClosedParameters B k) (g t K B k)).val)
      (fun B k B' k' hB hk t K => hval B k B' k' hB hk t K _ (hg t K B' k')) ha hb i
  let O₀ : ℕ → USeries := fun i a b => O (a + 1) (b + 1) i a b
  have hO₀ : PolyFam O₀ := fun a b => hOP (a + 1) (b + 1) a b
  have hE : derivFam (tDivFam F + O₀) = tDivFam (derivFam F) + derivFam O₀ := by
    funext i a b
    change ((i + 1 : ℕ) : ℂ) • (univTDivIn (F (i + 1) a b) + O₀ (i + 1) a b) =
      univTDivIn (((i + 1 : ℕ) : ℂ) • F (i + 1) a b) + ((i + 1 : ℕ) : ℂ) • O₀ (i + 1) a b
    rw [smul_add, map_smul]
  refine ⟨tDivFam F + O₀, hP.tDivFam.add hO₀, fun i a b => ?_, fun t => ⟨?_, ?_⟩⟩
  · have h := univTDivIn_mem_TL (hF i a b)
    rw [show (3 : ℤ) + 1 = 4 by norm_num] at h
    exact (TL 4 0 a b).add_mem h (hO (a + 1) (b + 1) i a b)
  · intro K B k g hg
    rw [valueAt_add hP.tDivFam hO₀, USeries.Presents, USeries.trunc_add, map_add,
      ← DR_valueAt K B k hP t, trunc_valueAt_congr (hglue B k) t,
      ← hval B k B k le_rfl le_rfl t K g hg, ← show g.val = _ from hg]
    rfl
  · intro K B k g hg
    rw [hE, valueAt_add hP.derivFam.tDivFam hO₀.derivFam, USeries.trunc_add, map_add,
      ← DR_valueAt K B k hP.derivFam t, trunc_valueAt_congr (G := derivFam O₀)
        (H := derivFam (O B k)) (fun a ha b hb i => congrArg _ (hglue B k a ha b hb (i + 1))) t,
      ← hder B k t K g hg]
    rfl

/-- The linearized master operator at a polynomial family of couplings, applied to a polynomial
family of ghost number 2, gives a polynomial family. -/
theorem poly_var :
  ∀ F Y : ℕ → USeries, PolyFam F → (∀ i, (F i).Typed 3 0) → (∀ i, F i 0 0 = 0) →
    PolyFam Y → (∀ i, (Y i).Typed 2 3) →
    ∃ W : ℕ → USeries, PolyFam W ∧ (∀ i, (W i).Typed 3 0) ∧
      ∀ t : ℂ, (valueAt F t).Var (valueAt Y t) (valueAt W t) := by
  intro F Y hP hF hF0 hYP hY
  have hY2 : ∀ i, (Y i).Typed 2 0 := fun i => (hY i).mono (Nat.zero_le 3)
  choose V hVP hV hval using
    differential_truncated hP hF hF0 hYP hY2 fun i => (hY i).eq_zero (by norm_num)
  choose g hg using fun (t : ℂ) (K B k : ℕ) =>
    coupling_exists (valueAt F t) (typed_valueAt hF t) (valueAt_eq_zero hF0 t) K B k
  have hglue : ∀ B k, ∀ a < B, ∀ b < k, ∀ i, V (a + 1) (b + 1) i a b = V B k i a b :=
    fun B k a ha b hb i => coeff_eq_of_truncated hVP
      (fun K B k t => (doubledPairing (glSuper K)).differential bcov_dim_pos
        (doubledPairing_compatible (glSuper K)) (g t K B k)
          (phys K _ ((valueAt Y t).trunc B k)))
      (fun B k B' k' hB hk t K => hval B k B' k' hB hk t K _ (hg t K B' k')) ha hb i
  let V₀ : ℕ → USeries := fun i a b => V (a + 1) (b + 1) i a b
  have hV₀ : PolyFam V₀ := fun a b => hVP (a + 1) (b + 1) a b
  refine ⟨tDivFam Y + V₀, hYP.tDivFam.add hV₀, fun i a b => ?_, fun t => ?_⟩
  · have h := univTDivIn_mem_TL (hY2 i a b)
    rw [show (2 : ℤ) + 1 = 3 by norm_num] at h
    exact (TL 3 0 a b).add_mem h (hV (a + 1) (b + 1) i a b)
  · intro K B k g hg
    rw [valueAt_add hYP.tDivFam hV₀, USeries.trunc_add, map_add, ← DR_valueAt K B k hYP t,
      trunc_valueAt_congr (hglue B k) t, ← hval B k B k le_rfl le_rfl t K g hg]
    rfl

end Global

end BCOV
end

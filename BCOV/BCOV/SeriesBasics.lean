module

public import BCOV.UniversalSeries

/-!
# Basic facts about formal series and their truncations

* The spaces `TL g M a b` decrease with the level `M`, and vanish for `M > a + 2` (`TL_mono`,
  `TL_eq_bot`). A linear map on such a space is determined by its values on monomials (`TL_ext`).
* `phys` evaluates universal functionals with coefficients at rank `K`. It commutes with linear maps
  of the coefficients (`phys_lTensor`), and the linear part of the master equation acts on its
  values by `univTDivIn` (`DR_phys`).
* The monomials `ε^a u^b` of `ℂ[ε, u] / (ε^B, u^k)` with `a < B` and `b < k` are linearly
  independent: `epsuCoeff` reads off a coefficient. All monomials together form a coefficient system
  (`epsuSystem`).
* Truncations of series are additive. They commute with the quotient maps between these rings
  (`trunc_quot`), and a truncated series determines the coefficients that are left
  (`coeff_trunc`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Typed spaces and typed series -/

/-- A linear map sends a typed space into `S` if it sends its monomials into `S`. -/
theorem TL_map_mem {V : Type*} [AddCommMonoid V] [Module ℂ V] {g : ℤ} {M a b : ℕ}
    {f : UnivIn →ₗ[ℂ] V} {S : Submodule ℂ V}
    (h : ∀ L : Mono DIdx, L.Good → L.nO + L.nC + b = a + 2 →
      (∃ γ : ℕ, b + 2 = 4 * γ + 2 * L.nH + L.nC) → L.gh = g → M ≤ b + L.nC → f (monoIn L) ∈ S)
    {x : UnivIn} (hx : x ∈ TL g M a b) : f x ∈ S := by
  have hle : TL g M a b ≤ S.comap f := by
    rw [TL, Submodule.span_le]
    rintro _ ⟨L, hL, h1, h2, h3, h4, rfl⟩
    exact h L hL h1 h2 h3 h4
  exact hle hx

/-- Two linear maps agree on a typed space if they agree on its monomials. -/
theorem TL_ext {V : Type*} [AddCommMonoid V] [Module ℂ V] {g : ℤ} {M a b : ℕ}
    {f f' : UnivIn →ₗ[ℂ] V}
    (h : ∀ L : Mono DIdx, L.nO + L.nC + b = a + 2 → (∃ γ : ℕ, b + 2 = 4 * γ + 2 * L.nH + L.nC) →
      L.gh = g → M ≤ b + L.nC → f (monoIn L) = f' (monoIn L)) {x : UnivIn} (hx : x ∈ TL g M a b) :
    f x = f' x := by
  refine LinearMap.eqOn_span (s := {x | ∃ L : Mono DIdx, L.Good ∧ L.nO + L.nC + b = a + 2 ∧
    (∃ γ : ℕ, b + 2 = 4 * γ + 2 * L.nH + L.nC) ∧ L.gh = g ∧ M ≤ b + L.nC ∧ x = monoIn L}) ?_ hx
  rintro _ ⟨L, -, h1, h2, h3, h4, rfl⟩
  exact h L h1 h2 h3 h4

theorem TL_mono {g : ℤ} {M M' a b : ℕ} (h : M ≤ M') : TL g M' a b ≤ TL g M a b := by
  refine Submodule.span_mono ?_
  rintro x ⟨L, h1, h2, h3, h4, h5, h6⟩
  exact ⟨L, h1, h2, h3, h4, h.trans h5, h6⟩

/-- The level of a functional that comes with `ε^a` is at most `a + 2`. -/
theorem TL_eq_bot {g : ℤ} {M a b : ℕ} (h : a + 2 < M) : TL g M a b = ⊥ := by
  rw [TL, Submodule.span_eq_bot]
  rintro x ⟨L, -, h2, -, -, h5, -⟩
  omega

theorem USeries.Typed.mono {g : ℤ} {M M' : ℕ} {F : USeries} (hF : F.Typed g M') (h : M ≤ M') :
    F.Typed g M := fun a b => TL_mono h (hF a b)

theorem USeries.Typed.zero (g : ℤ) (M : ℕ) : (0 : USeries).Typed g M :=
  fun a b => (TL g M a b).zero_mem

theorem USeries.Typed.add {g : ℤ} {M : ℕ} {F G : USeries} (hF : F.Typed g M) (hG : G.Typed g M) :
    (F + G).Typed g M := fun a b => (TL g M a b).add_mem (hF a b) (hG a b)

theorem USeries.Typed.neg {g : ℤ} {M : ℕ} {F : USeries} (hF : F.Typed g M) : (-F).Typed g M :=
  fun a b => (TL g M a b).neg_mem (hF a b)

theorem USeries.Typed.sub {g : ℤ} {M : ℕ} {F G : USeries} (hF : F.Typed g M) (hG : G.Typed g M) :
    (F - G).Typed g M := fun a b => (TL g M a b).sub_mem (hF a b) (hG a b)

theorem USeries.Typed.sum {ι : Type} (s : Finset ι) {g : ℤ} {M : ℕ} {F : ι → USeries}
    (h : ∀ i ∈ s, (F i).Typed g M) : (∑ i ∈ s, F i).Typed g M := by
  intro a b
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Submodule.sum_mem _ fun i hi => h i hi a b

theorem USeries.Typed.eq_zero {g : ℤ} {M : ℕ} {F : USeries} (hF : F.Typed g M) {a b : ℕ}
    (h : a + 2 < M) : F a b = 0 := by
  have h0 := hF a b
  rwa [TL_eq_bot h, Submodule.mem_bot] at h0

theorem dSeries_eq (lam : ℂ) (X : USeries) :
    dSeries lam X = (fun a b => univTDivIn (X a b)) + dSeries₀ lam X := rfl

/-! ### Universal functionals with coefficients -/

theorem phys_tmul (K : ℕ) (R : Type) [Ring R] [Algebra ℂ R] (x : UnivIn) (r : R) :
    phys K R (x ⊗ₜ[ℂ] r) = (bcovEmb (glSuper K)).inMap (evalUnivIn K x) ⊗ₜ[ℂ] r := rfl

/-- The values of `phys` lie in the physical subspace. -/
theorem phys_inSub (K : ℕ) (R : Type) [Ring R] [Algebra ℂ R] (x : UnivIn ⊗[ℂ] R) :
    (bcovMCSystem (glSuper K)).InSub R (phys K R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x r => exact inMap_tmul_inSub (glSuper K) (evalUnivIn K x) r
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- A linear map of coefficients commutes with the evaluation of universal functionals. -/
theorem phys_lTensor (K : ℕ) {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    (f : R →ₗ[ℂ] S) (x : UnivIn ⊗[ℂ] R) :
    f.lTensor (In (doubledPairing (glSuper K)).odd 3) (phys K R x) =
      phys K S (f.lTensor UnivIn x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x r => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The linear part of the master equation acts on universal functionals by `univTDivIn`. -/
theorem DR_phys (K : ℕ) (R : Type) [Ring R] [Algebra ℂ R] (x : UnivIn ⊗[ℂ] R) :
    (bcovMCSystem (glSuper K)).DR R (phys K R x) = phys K R (univTDivIn.rTensor R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x r =>
    rw [LinearMap.rTensor_tmul, phys_tmul, phys_tmul, evalUnivIn_univTDivIn]
    exact congrArg (· ⊗ₜ[ℂ] r) (bcovMCSystem_D_inMap (glSuper K) (evalUnivIn K x))
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- At every rank the parity of fields acts on a typed functional by the parity of its ghost
number. -/
theorem reflectIn_eval_of_mem_TL {g : ℤ} {M a b : ℕ} {x : UnivIn} (hx : x ∈ TL g M a b) (K : ℕ) :
    reflectIn (bcovOdd (glSuper K)) 3 (evalUnivIn K x) =
      (if Even g then (1 : ℂ) else -1) • evalUnivIn K x :=
  TL_ext (f := (reflectIn (bcovOdd (glSuper K)) 3).comp (evalUnivIn K))
    (f' := (if Even g then (1 : ℂ) else -1) • evalUnivIn K) (fun L _ _ hg _ => by
      rw [LinearMap.comp_apply, LinearMap.smul_apply, evalUnivIn_monoIn, algToIn_reflect,
        evalMono_reflect, hg, map_smul]) hx

/-- The total parity of the value of a typed functional with a homogeneous coefficient. -/
theorem reflect_phys {S : Type} [Ring S] [Algebra ℂ S] {τ : S →ₐ[ℂ] S} {g : ℤ} {M a b : ℕ}
    {x : UnivIn} (hx : x ∈ TL g M a b) {r : S} {ε : ℂ} (hr : τ r = ε • r) (K : ℕ) :
    TensorProduct.map (reflectIn (doubledPairing (glSuper K)).odd 3) τ.toLinearMap
        (phys K S (x ⊗ₜ[ℂ] r)) =
      ((if Even g then (1 : ℂ) else -1) * ε) • phys K S (x ⊗ₜ[ℂ] r) := by
  rw [phys_tmul, TensorProduct.map_tmul, JetEmbedding.inMap_reflect, reflectIn_eval_of_mem_TL hx,
    AlgHom.toLinearMap_apply, hr, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    smul_smul, mul_comm]

/-! ### The monomials of the open-closed ring -/

theorem epsu_mem {B k a b : ℕ} (h : a ≠ 0 ∨ b ≠ 0) :
    epsu B k a b ∈ (openClosedParameters B k).ideal := by
  refine Ideal.mem_map_of_mem _ ?_
  rcases h with h | h
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (X_mem_augIdeal (Fin 2) 0) _
      (Nat.pos_of_ne_zero h))
  · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (X_mem_augIdeal (Fin 2) 1) _
      (Nat.pos_of_ne_zero h))

theorem epsu_mul (B k a b a' b' : ℕ) :
    epsu B k a b * epsu B k a' b' = epsu B k (a + a') (b + b') := by
  unfold epsu
  rw [← map_mul]
  congr 1
  ring

theorem epsu_zero_left {B k a : ℕ} (h : B ≤ a) (b : ℕ) : epsu B k a b = 0 := by
  rw [epsu, Ideal.Quotient.eq_zero_iff_mem, ← Nat.sub_add_cancel h, pow_add, mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

theorem epsu_zero_right {B k b : ℕ} (h : k ≤ b) (a : ℕ) : epsu B k a b = 0 := by
  rw [epsu, Ideal.Quotient.eq_zero_iff_mem, ← Nat.sub_add_cancel h, pow_add]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

theorem hbar_mul_epsu (B k a b : ℕ) :
    (openClosedParameters B k).hbar * epsu B k a b = epsu B k a (b + 2) := by
  change Ideal.Quotient.mk (openClosedIdeal B k) (MvPolynomial.X 1 ^ 2) *
    Ideal.Quotient.mk (openClosedIdeal B k) (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) = _
  rw [← map_mul, epsu]
  congr 1
  ring

theorem epsu_eq (B k a b : ℕ) :
    epsu B k a b = Ideal.Quotient.mk (openClosedIdeal B k) (MvPolynomial.X 0) ^ a *
      Ideal.Quotient.mk (openClosedIdeal B k) (MvPolynomial.X 1) ^ b := by
  rw [epsu, map_mul, map_pow, map_pow]

/-- The exponent of the monomial `ε^a u^b`. -/
def epsuExp (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

private theorem epsuExp_zero (a b : ℕ) : epsuExp a b 0 = a := by simp [epsuExp]

private theorem epsuExp_one (a b : ℕ) : epsuExp a b 1 = b := by simp [epsuExp]

private theorem epsuExp_inj {a b a' b' : ℕ} (h : epsuExp a b = epsuExp a' b') : a = a' ∧ b = b' :=
  ⟨by rw [← epsuExp_zero a b, h, epsuExp_zero], by rw [← epsuExp_one a b, h, epsuExp_one]⟩

private theorem monomial_eq (a b : ℕ) :
    (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (epsuExp a b) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, epsuExp]

/-- The elements of the ideal `(ε^B, u^k)` have no term `ε^a u^b` with `a < B` and `b < k`. -/
private theorem coeff_eq_zero_of_mem {B k a b : ℕ} (ha : a < B) (hb : b < k)
    {p : MvPolynomial (Fin 2) ℂ} (hp : p ∈ openClosedIdeal B k) : p.coeff (epsuExp a b) = 0 := by
  rw [openClosedIdeal, Ideal.mem_span_pair] at hp
  obtain ⟨x, y, rfl⟩ := hp
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial',
    MvPolynomial.coeff_mul_monomial', ite_eq_right, ite_eq_right, add_zero]
  · intro h
    have h1 := h 1
    rw [epsuExp_one, Finsupp.single_eq_same] at h1
    omega
  · intro h
    have h1 := h 0
    rw [epsuExp_zero, Finsupp.single_eq_same] at h1
    omega

/-- Apply a linear form to the coefficients. -/
def projCoeff {S : Type} [Ring S] [Algebra ℂ S] {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : S →ₗ[ℂ] ℂ) : V ⊗[ℂ] S →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap ∘ₗ π.lTensor V

theorem projCoeff_tmul {S : Type} [Ring S] [Algebra ℂ S] {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : S →ₗ[ℂ] ℂ) (x : V) (r : S) : projCoeff π (x ⊗ₜ[ℂ] r) = π r • x := rfl

/-- The coefficient of `ε^a u^b`, as a linear functional on the ring `ℂ[ε, u] / (ε^B, u^k)`. -/
def epsuCoeff {B k a b : ℕ} (ha : a < B) (hb : b < k) : OpenClosedRing B k →ₗ[ℂ] ℂ :=
  (((openClosedIdeal B k).restrictScalars ℂ).liftQ (MvPolynomial.lcoeff ℂ (epsuExp a b))
    (by exact fun _ hp => coeff_eq_zero_of_mem ha hb hp)).comp
    (Submodule.Quotient.restrictScalarsEquiv ℂ (openClosedIdeal B k)).symm.toLinearMap

theorem epsuCoeff_epsu {B k a b : ℕ} (ha : a < B) (hb : b < k) (a' b' : ℕ) :
    epsuCoeff ha hb (epsu B k a' b') = if a' = a ∧ b' = b then 1 else 0 := by
  change (MvPolynomial.X 0 ^ a' * MvPolynomial.X 1 ^ b' : MvPolynomial (Fin 2) ℂ).coeff
    (epsuExp a b) = _
  rw [monomial_eq, MvPolynomial.coeff_monomial]
  by_cases h : a' = a ∧ b' = b
  · rw [h.1, h.2]; simp
  · rw [ite_eq_right h, ite_eq_right]
    exact fun e => h (epsuExp_inj e)

/-- The monomials `ε^a u^b` of the open-closed ring form a coefficient system. -/
def epsuSystem (B k : ℕ) : CoeffSystem (openClosedParameters B k) B k Unit where
  ρ a b _ := epsu B k a b
  one := ()
  sh _ := 0
  sh_one := rfl
  one_mul a b a' b' _ := epsu_mul B k a b a' b'
  mul_one a b a' b' _ := epsu_mul B k a b a' b'
  mul _ _ := Or.inr ⟨1, (), rfl, fun a b a' b' => by rw [one_smul, epsu_mul]⟩
  hbar a b _ := hbar_mul_epsu B k a b
  parity a b _ := by
    rw [ite_eq_left (Even.zero (α := ℤ)), one_smul]
    rfl
  mem a b _ h := epsu_mem h
  eps_zero a b _ h := epsu_zero_left h b
  u_zero a b _ h := epsu_zero_right h a

theorem epsuSystem_sh (B k : ℕ) (j : Unit) : (epsuSystem B k).sh j = 0 := rfl

theorem epsuSystem_trunc (F : USeries) (B k : ℕ) : (epsuSystem B k).trunc () F = F.trunc B k := rfl

/-! ### Truncations over a coefficient system -/

section Trunc

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J)

theorem CoeffSystem.trunc_add (j : J) (F G : USeries) :
    ρ.trunc j (F + G) = ρ.trunc j F + ρ.trunc j G := by
  unfold CoeffSystem.trunc
  simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]

theorem CoeffSystem.trunc_zero (j : J) : ρ.trunc j 0 = 0 := by
  unfold CoeffSystem.trunc
  simp only [Pi.zero_apply, TensorProduct.zero_tmul, Finset.sum_const_zero]

theorem CoeffSystem.trunc_smul (j : J) (z : ℂ) (F : USeries) :
    ρ.trunc j (z • F) = z • ρ.trunc j F := by
  unfold CoeffSystem.trunc
  simp only [Pi.smul_apply, TensorProduct.smul_tmul', Finset.smul_sum]

theorem CoeffSystem.trunc_sub (j : J) (F G : USeries) :
    ρ.trunc j (F - G) = ρ.trunc j F - ρ.trunc j G := by
  unfold CoeffSystem.trunc
  simp only [Pi.sub_apply, TensorProduct.sub_tmul, Finset.sum_sub_distrib]

theorem CoeffSystem.trunc_sum (j : J) {ι : Type} (s : Finset ι) (F : ι → USeries) :
    ρ.trunc j (∑ i ∈ s, F i) = ∑ i ∈ s, ρ.trunc j (F i) :=
  map_sum (AddMonoidHom.mk' (ρ.trunc j) (ρ.trunc_add j)) F s

/-- The bounds in a truncation can be raised, because the additional coefficients vanish. -/
theorem CoeffSystem.trunc_eq_sum (j : J) (F : USeries) {A K : ℕ} (hA : B ≤ A) (hK : k ≤ K) :
    ρ.trunc j F = ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range K, F a b ⊗ₜ[ℂ] ρ.ρ a b j := by
  unfold CoeffSystem.trunc
  refine (Finset.sum_subset (Finset.range_mono hA) fun a _ ha => ?_).trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_subset (Finset.range_mono hK) fun b _ hb => ?_)
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ρ.eps_zero a b j (not_lt.mp fun h => ha (Finset.mem_range.mpr h)), TensorProduct.tmul_zero]
  · rw [ρ.u_zero a b j (not_lt.mp fun h => hb (Finset.mem_range.mpr h)), TensorProduct.tmul_zero]

end Trunc

/-! ### Truncated series -/

theorem USeries.trunc_zero (B k : ℕ) : (0 : USeries).trunc B k = 0 := (epsuSystem B k).trunc_zero ()

theorem USeries.trunc_add (F G : USeries) (B k : ℕ) :
    (F + G).trunc B k = F.trunc B k + G.trunc B k := (epsuSystem B k).trunc_add () F G

theorem USeries.trunc_sub (F G : USeries) (B k : ℕ) :
    (F - G).trunc B k = F.trunc B k - G.trunc B k := (epsuSystem B k).trunc_sub () F G

/-- A truncation depends only on the coefficients of `ε^a u^b` with `a < B` and `b < k`. -/
theorem USeries.trunc_congr {F G : USeries} {B k : ℕ} (h : ∀ a < B, ∀ b < k, F a b = G a b) :
    F.trunc B k = G.trunc B k := by
  unfold USeries.trunc
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [h a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)]

/-- Apply a linear operator to each coefficient of a series. -/
theorem rTensor_trunc (T : UnivIn →ₗ[ℂ] UnivIn) (F : USeries) (B k : ℕ) :
    T.rTensor _ (F.trunc B k) = USeries.trunc (fun a b => T (F a b)) B k := by
  unfold USeries.trunc
  simp only [map_sum, LinearMap.rTensor_tmul]

/-- The coefficient of `ε^a u^b` in a truncated series. -/
theorem coeff_trunc (F : USeries) {B k a b : ℕ} (ha : a < B) (hb : b < k) :
    TensorProduct.rid ℂ UnivIn ((epsuCoeff ha hb).lTensor UnivIn (F.trunc B k)) = F a b := by
  unfold USeries.trunc
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, epsuCoeff_epsu]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · intro h
    exact (h (Finset.mem_range.mpr hb)).elim
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun b' _ => by simp [ha']
  · intro h
    exact (h (Finset.mem_range.mpr ha)).elim

theorem ocIdeal_mono {B B' k k' : ℕ} (hB : B' ≤ B) (hk : k' ≤ k) :
    openClosedIdeal B k ≤ openClosedIdeal B' k' := by
  refine Ideal.span_le.mpr ?_
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · rw [← Nat.sub_add_cancel hB, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [← Nat.sub_add_cancel hk, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

/-- The quotient map to a smaller truncated ring truncates a series. -/
theorem trunc_quot (F : USeries) {B B' k k' : ℕ} (hB : B' ≤ B) (hk : k' ≤ k) :
    (quotFactor (ocIdeal_mono hB hk)).toLinearMap.lTensor UnivIn (F.trunc B k) =
      F.trunc B' k' := by
  rw [← epsuSystem_trunc F B' k', (epsuSystem B' k').trunc_eq_sum () F hB hk]
  unfold USeries.trunc
  simp only [map_sum, LinearMap.lTensor_tmul]
  rfl

end BCOV
end

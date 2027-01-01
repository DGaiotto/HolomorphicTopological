module

public import BCOV.OpenClosedParameters
public import BCOV.AnnulusFunctionals
public import HTProof.Fields.Embeddings.Symmetries

/-!
# The symmetries of the master operator

The master operator of BCOV theory on `ℂ³` with holomorphic Chern–Simons theory commutes with two symmetries of the flat space, with all
loops. This corresponds to Section 6.2 of Costello and Li, arXiv:1505.06703.

* **Scaling.** The number `s ≠ 0` multiplies the derivatives by `s⁻²`, the closed fields `μ_{I,k}` by `s^{2|I| - 3}`, and the parameter `u` by
  `s³`. So it multiplies `ħ = u²` by `s⁶` (`bcov_etaTot_scale_equivariant`).
* **Linear changes of the coordinates.** A matrix `M` of determinant one acts on the derivatives, and on the components of the closed fields by
  the matrix `sl3PolyMat M` of the polyvector fields (`bcov_etaTot_sl3_equivariant`).

So the value of the master operator on an invariant coupling is invariant (`bcov_etaTot_scale_invariant`, `bcov_etaTot_sl3_invariant`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator MvPolynomial TensorProduct
open scoped Classical

private theorem finset_sum_finsupp_sum {α β γ M : Type*} [AddCommMonoid β] [AddCommMonoid M]
    (s : Finset γ) (f : γ → α →₀ β) (h : α → β → M)
    (h0 : ∀ a, h a 0 = 0) (hadd : ∀ a b₁ b₂, h a (b₁ + b₂) = h a b₁ + h a b₂) :
    (∑ c ∈ s, f c).sum h = ∑ c ∈ s, (f c).sum h := by
  induction s using Finset.induction_on with
  | empty => simp [Finsupp.sum_zero_index]
  | insert c s hc ih =>
    rw [Finset.sum_insert hc, Finsupp.sum_add_index' h0 hadd, ih, Finset.sum_insert hc]

/-! ### The scaling -/

section ScaleSymmetry

variable (A : TracedSuperAlg)

/-- The scaling exponents `2|I| - 3` of the closed fields and `0` of the open field, in the doubled theory. -/
def doubledScaleExp : DoubledField A → ℤ
  | .alphaTilde I => 2 * (I.card : ℤ) - 3
  | .alpha I => 2 * (I.card : ℤ) - 3
  | .higher I _ => 2 * (I.card : ℤ) - 3
  | .openF _ => 0

/-- The same exponents for the fields of BCOV theory. -/
def physScaleExp : BCOVField A → ℤ
  | .closed I _ => 2 * (I.card : ℤ) - 3
  | .openF _ => 0

/-- The matrix `s⁻²` which acts on the derivatives. -/
def scaleMatrix (s : ℂˣ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

theorem scaleMatrix_det (s : ℂˣ) :
    (scaleMatrix s).det = ((s ^ (-6 : ℤ) : ℂˣ) : ℂ) := by
  unfold scaleMatrix
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  norm_cast
  rw [← zpow_natCast, ← zpow_mul]
  rfl

theorem scaleMatrix_det_isUnit (s : ℂˣ) : IsUnit (scaleMatrix s).det := by
  rw [scaleMatrix_det]
  exact (s ^ (-6 : ℤ)).isUnit

private theorem algHom_ext_jet {ι : Type} {odd : ι → Bool} {H : ℕ}
    {B : Type} [Ring B] [Algebra ℂ B]
    {f g : Alg odd H →ₐ[ℂ] B}
    (h : ∀ i p, f (jet odd i p) = g (jet odd i p)) : f = g := by
  ext x
  induction x using Operator.induction odd with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p => exact h i p
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem eq_zero_of_jetOrder_eq_zero {p : Fin 3 → ℕ} (h : jetOrder p = 0) : p = 0 := by
  funext c
  change p c = 0
  have hle : p c ≤ jetOrder p :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  omega

theorem scaleMatrix_det_inv (s : ℂˣ) :
    ((scaleMatrix_det_isUnit s).unit⁻¹ : ℂ) = ((s ^ (6 : ℤ) : ℂˣ) : ℂ) := by
  have hu : (scaleMatrix_det_isUnit s).unit = s ^ (-6 : ℤ) :=
    Units.ext ((IsUnit.unit_spec _).trans (scaleMatrix_det s))
  rw [hu, ← Units.val_inv_eq_inv_val, ← zpow_neg, neg_neg]

/-- The action on the fields of the doubled theory. -/
def scaleLabelMap (s : ℂˣ) (i : DoubledField A) : DoubledField A →₀ ℂ :=
  Finsupp.single i ((s ^ doubledScaleExp A i : ℂˣ) : ℂ)

/-- This action as a linear map of fields. -/
def scaleLabelEmb (s : ℂˣ) : JetEmbedding (doubledOdd A) (doubledOdd A) 3 :=
  labelMixEmbedding (doubledOdd A) 3 (scaleLabelMap A s) (by
    intro i j hne
    by_cases hij : i = j
    · subst hij; rfl
    · exfalso; apply hne; simp [scaleLabelMap, hij])

/-- **The scaling** as a symmetry of the doubled theory. -/
def scaleFieldSymmetry (s : ℂˣ) : FieldSymmetry (doubledPairing A) where
  A := scaleMatrix s
  detUnit := scaleMatrix_det_isUnit s
  E := scaleLabelEmb A s
  pair_pres i j := by
    refine labelMixEmbedding_effPair (doubledPairing A) (scaleLabelMap A s) _ ?_ i j
    intro a b
    simp only [scaleLabelMap, Finsupp.sum_single_index, zero_mul, mul_zero]
    cases a with
    | alphaTilde I =>
      cases b with
      | alpha J =>
        change ((s ^ (2 * (I.card : ℤ) - 3) : ℂˣ) : ℂ) *
            ((s ^ (2 * (J.card : ℤ) - 3) : ℂˣ) : ℂ) * shuffleSign I J = shuffleSign I J
        by_cases hs : shuffleSign I J = 0
        · simp [hs]
        · have hcard := card_add_eq_three_of_shuffleSign_ne_zero hs
          have hexp : (2 * (I.card : ℤ) - 3) + (2 * (J.card : ℤ) - 3) = 0 := by omega
          have hmul : ((s ^ (2 * (I.card : ℤ) - 3) : ℂˣ) : ℂ) *
              ((s ^ (2 * (J.card : ℤ) - 3) : ℂˣ) : ℂ) = 1 := by
            rw [← Units.val_mul, ← zpow_add, hexp, zpow_zero, Units.val_one]
          rw [hmul, one_mul]
      | _ => simp [doubledPairing, doubledPair]
    | alpha J =>
      cases b with
      | alphaTilde I =>
        change ((s ^ (2 * (J.card : ℤ) - 3) : ℂˣ) : ℂ) *
            ((s ^ (2 * (I.card : ℤ) - 3) : ℂˣ) : ℂ) *
            (-exchange (doubledOdd A) (.alphaTilde I) (.alpha J) * shuffleSign I J) =
          -exchange (doubledOdd A) (.alphaTilde I) (.alpha J) * shuffleSign I J
        by_cases hs : shuffleSign I J = 0
        · simp [hs]
        · have hcard := card_add_eq_three_of_shuffleSign_ne_zero hs
          have hexp : (2 * (J.card : ℤ) - 3) + (2 * (I.card : ℤ) - 3) = 0 := by omega
          have hmul : ((s ^ (2 * (J.card : ℤ) - 3) : ℂˣ) : ℂ) *
              ((s ^ (2 * (I.card : ℤ) - 3) : ℂˣ) : ℂ) = 1 := by
            rw [← Units.val_mul, ← zpow_add, hexp, zpow_zero, Units.val_one]
          rw [hmul, one_mul]
      | _ => simp [doubledPairing, doubledPair]
    | higher I k => cases b <;> simp [doubledPairing, doubledPair]
    | openF a =>
      cases b with
      | openF b => simp [doubledScaleExp, doubledPairing, doubledPair]
      | _ => simp [doubledPairing, doubledPair]

/-- The scaling of polynomials in the fields of BCOV theory. -/
def physScaleAlg (s : ℂˣ) : Alg (bcovOdd A) 3 →ₐ[ℂ] Alg (bcovOdd A) 3 :=
  Operator.lift (bcovOdd A)
    (fun i p => ((s ^ (physScaleExp A i - 2 * (jetOrder p : ℤ)) : ℂˣ) : ℂ) •
      jet (bcovOdd A) i p)
    (by
      intro i j p q
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
        commute (bcovOdd A), smul_smul, smul_smul]
      congr 1; ring)

theorem physScaleAlg_jet (s : ℂˣ) (i : BCOVField A) (p : Fin 3 → ℕ) :
    physScaleAlg A s (jet (bcovOdd A) i p) =
      ((s ^ (physScaleExp A i - 2 * (jetOrder p : ℤ)) : ℂˣ) : ℂ) • jet (bcovOdd A) i p :=
  Operator.lift_jet _ _ _ _ _

theorem physScaleAlg_deriv (s : ℂˣ) (a : Fin 3) (x : Alg (bcovOdd A) 3) :
    physScaleAlg A s ((derivatives (bcovOdd A) 3).D a x) =
      ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • (derivatives (bcovOdd A) 3).D a (physScaleAlg A s x) := by
  induction x using Operator.induction (bcovOdd A) with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar, smul_zero]
  | j i p =>
    rw [step, physScaleAlg_jet, physScaleAlg_jet, map_smul, step, smul_smul]
    congr 1
    rw [jetOrder_add, jetOrder_single]
    norm_cast
    rw [← zpow_add]
    congr 1; omega
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, map_mul, Derivatives.leibniz,
      smul_add, smul_mul_assoc, mul_smul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, smul_add]

theorem physScaleAlg_constant (s : ℂˣ) (x : Alg (bcovOdd A) 3) :
    constant (bcovOdd A) 3 (physScaleAlg A s x) = constant (bcovOdd A) 3 x := by
  induction x using Operator.induction (bcovOdd A) with
  | c z => simp [AlgHom.commutes]
  | j i p => rw [physScaleAlg_jet, map_smul, constant_jet, smul_zero]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem physScaleAlg_reflect (s : ℂˣ) (x : Alg (bcovOdd A) 3) :
    reflectFields (bcovOdd A) 3 (physScaleAlg A s x) =
      physScaleAlg A s (reflectFields (bcovOdd A) 3 x) := by
  induction x using Operator.induction (bcovOdd A) with
  | c z => simp [AlgHom.commutes]
  | j i p =>
    rw [physScaleAlg_jet, reflect_jet, map_smul, map_smul, reflect_jet, physScaleAlg_jet, smul_comm]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem physScaleAlg_tDivAlg (s : ℂˣ) (x : Alg (bcovOdd A) 3) :
    physScaleAlg A s (tDivAlg A x) = tDivAlg A (physScaleAlg A s x) := by
  induction x using Operator.induction (bcovOdd A) with
  | c z =>
    rw [AlgHom.commutes]
    change physScaleAlg A s ((tDivDeriv A).toAlg (algebraMap ℂ _ z)) =
      (tDivDeriv A).toAlg (algebraMap ℂ _ z)
    rw [(tDivDeriv A).toAlg_scalar, map_zero]
  | j i p =>
    induction hn : jetOrder p generalizing p with
    | zero =>
      have hp0 : p = 0 := eq_zero_of_jetOrder_eq_zero hn
      subst hp0
      rw [physScaleAlg_jet]
      cases i with
      | openF a => rw [map_smul, tDivAlg_open, map_zero, smul_zero]
      | closed I k =>
        cases k with
        | zero => rw [map_smul, tDivAlg_closed_zero, map_zero, smul_zero]
        | succ k =>
          rw [map_smul, tDivAlg_closed_succ, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a ∈ I
          · simp [insertSign, ha]
          · rw [map_smul, physScaleAlg_deriv, physScaleAlg_jet, map_smul, smul_smul, smul_smul,
              smul_smul]
            congr 1
            simp only [physScaleExp, jetOrder_zero, Nat.cast_zero, mul_zero, sub_zero,
              Finset.card_insert_of_notMem ha]
            have hmul : ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) *
                ((s ^ (2 * ((I.card + 1 : ℕ) : ℤ) - 3) : ℂˣ) : ℂ) =
                ((s ^ (2 * (I.card : ℤ) - 3) : ℂˣ) : ℂ) := by
              rw [← Units.val_mul, ← zpow_add]
              congr 2; push_cast; omega
            rw [mul_assoc, hmul, mul_comm]
    | succ n ih =>
      have hex : ∃ a : Fin 3, 0 < p a := by
        by_contra h
        push Not at h
        have h0 : jetOrder p = 0 := Finset.sum_eq_zero fun c _ => Nat.le_zero.mp (h c)
        omega
      obtain ⟨a, ha⟩ := hex
      let q : Fin 3 → ℕ := Function.update p a (p a - 1)
      have hpq : p = q + Pi.single a 1 := by
        funext c
        simp only [Pi.add_apply, q]
        by_cases hc : c = a
        · subst hc; simp [Pi.single_eq_same]; omega
        · simp [Function.update_of_ne hc, Pi.single_eq_of_ne hc]
      have hqord : jetOrder q = n := by
        have h1 : jetOrder p = jetOrder q + 1 := by rw [hpq, jetOrder_add, jetOrder_single]
        omega
      have hstep : jet (bcovOdd A) i p = (derivatives (bcovOdd A) 3).D a (jet (bcovOdd A) i q) := by
        rw [hpq, ← step]
      rw [hstep, tDivAlg_deriv, physScaleAlg_deriv, ih q hqord, physScaleAlg_deriv, map_smul,
        tDivAlg_deriv]
  | mul x y hx hy =>
    have hleib : ∀ u v : Alg (bcovOdd A) 3,
        tDivAlg A (u * v) = tDivAlg A u * v + reflectFields (bcovOdd A) 3 u * tDivAlg A v :=
      fun u v => (tDivDeriv A).toAlg_mul u v
    rw [hleib, map_add, map_mul, map_mul, hx, hy, ← physScaleAlg_reflect, map_mul, hleib]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The scaling of elements without constant term, and of local functionals. -/
def physScaleOp (s : ℂˣ) : Op (bcovOdd A) 3 →ₗ[ℂ] Op (bcovOdd A) 3 :=
  LinearMap.codRestrict (positive (bcovOdd A) 3)
    ((physScaleAlg A s).toLinearMap.comp (positive (bcovOdd A) 3).subtype)
    (fun x => by
      change constant (bcovOdd A) 3 (physScaleAlg A s x.val) = 0
      rw [physScaleAlg_constant]; exact x.prop)

def physScaleIn (s : ℂˣ) : In (bcovOdd A) 3 →ₗ[ℂ] In (bcovOdd A) 3 :=
  (totalsOp (bcovOdd A) 3).mapQ (totalsOp (bcovOdd A) 3) (physScaleOp A s) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : physScaleOp A s (partialOp (bcovOdd A) a x) =
        ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • partialOp (bcovOdd A) a (physScaleOp A s x) := by
      apply Subtype.ext; exact physScaleAlg_deriv A s a x.val
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem a ⟨physScaleOp A s x, rfl⟩))

theorem physScaleIn_tDivIn (s : ℂˣ) (x : In (bcovOdd A) 3) :
    physScaleIn A s (tDivIn A x) = tDivIn A (physScaleIn A s x) := by
  obtain ⟨y, rfl⟩ := (totalsOp (bcovOdd A) 3).mkQ_surjective x
  change (totalsOp (bcovOdd A) 3).mkQ (physScaleOp A s ((tDivDeriv A).toOp y)) =
    (totalsOp (bcovOdd A) 3).mkQ ((tDivDeriv A).toOp (physScaleOp A s y))
  congr 1; apply Subtype.ext
  exact physScaleAlg_tDivAlg A s y.val

theorem glAlg_scaleMatrix_deriv {ι : Type} (odd : ι → Bool) (s : ℂˣ) (a : Fin 3) (x : Alg odd 3) :
    glAlg odd (scaleMatrix s) ((derivatives odd 3).D a x) =
      ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • (derivatives odd 3).D a (glAlg odd (scaleMatrix s) x) := by
  rw [glAlg_deriv]
  rw [Finset.sum_eq_single a]
  · simp [scaleMatrix]
  · intro d _ hd; simp [scaleMatrix, Matrix.one_apply_ne (Ne.symm hd)]
  · intro h; exact (h (Finset.mem_univ a)).elim

theorem scaleSym_algMap (s : ℂˣ) (x : Alg (bcovOdd A) 3) :
    glAlg (doubledOdd A) (scaleMatrix s) ((scaleLabelEmb A s).algMap ((bcovEmbedding A).algMap x)) =
      (bcovEmbedding A).algMap (physScaleAlg A s x) := by
  have hcomp : ((glAlg (doubledOdd A) (scaleMatrix s)).comp
      ((scaleLabelEmb A s).algMap.comp (bcovEmbedding A).algMap)) =
      (bcovEmbedding A).algMap.comp (physScaleAlg A s) := by
    apply algHom_ext_jet
    intro i p
    simp only [AlgHom.comp_apply]
    induction hn : jetOrder p generalizing p with
    | zero =>
      have hp0 : p = 0 := eq_zero_of_jetOrder_eq_zero hn
      subst hp0
      rw [physScaleAlg_jet, map_smul]
      have hlabel : ∀ α : DoubledField A,
          (scaleLabelEmb A s).algMap (jet (doubledOdd A) α 0) =
            ((s ^ doubledScaleExp A α : ℂˣ) : ℂ) • jet (doubledOdd A) α 0 := fun α => by
        rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
          one_apply_eq_self, JetEmbedding.genImg]
        simp [scaleLabelEmb, labelMixEmbedding, scaleLabelMap, Finsupp.mapRange_single,
          Finsupp.sum_single_index]
      cases i with
      | openF a =>
        have h1 : (bcovEmbedding A).algMap (jet (bcovOdd A) (.openF a) 0) =
            jet (doubledOdd A) (.openF a) 0 := by
          rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
            one_apply_eq_self, JetEmbedding.genImg]
          simp [bcovEmbedding, bcovEmbedCoeff, Finsupp.sum_single_index]
        rw [h1, hlabel, map_smul, glAlg_jet_zero]
        simp [doubledScaleExp, physScaleExp]
      | closed I k =>
        cases k with
        | zero =>
          have h1 : (bcovEmbedding A).algMap (jet (bcovOdd A) (.closed I 0) 0) =
              jet (doubledOdd A) (.alphaTilde I) 0 +
                ∑ a : Fin 3, ((2 : ℂ)⁻¹ * insertSign a I) •
                  (derivatives (doubledOdd A) 3).D a (jet (doubledOdd A) (.alpha (insert a I)) 0) := by
            rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
              one_apply_eq_self, JetEmbedding.genImg]
            dsimp only [bcovEmbedding, bcovEmbedCoeff]
            rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add]),
              Finsupp.sum_single_index (by simp), map_one, one_apply_eq_self,
              finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add])]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finsupp.sum_single_index (by simp), map_mul, mul_apply_eq_comp, polyDeriv_X,
              polyDeriv_C]
          rw [h1, map_add, map_add, map_sum, map_sum, hlabel, map_smul, glAlg_jet_zero,
            smul_add, Finset.smul_sum]
          congr 1
          · simp [doubledScaleExp, physScaleExp]
          · refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a ∈ I
            · simp [insertSign, ha]
            · rw [map_smul, map_smul, JetEmbedding.algMap_deriv, hlabel, map_smul, map_smul,
                glAlg_scaleMatrix_deriv, glAlg_jet_zero, smul_smul, smul_smul, smul_smul]
              congr 1
              simp only [doubledScaleExp, physScaleExp, jetOrder_zero, Nat.cast_zero, mul_zero,
                sub_zero, Finset.card_insert_of_notMem ha]
              have hmul : ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) *
                  ((s ^ (2 * ((I.card + 1 : ℕ) : ℤ) - 3) : ℂˣ) : ℂ) =
                  ((s ^ (2 * (I.card : ℤ) - 3) : ℂˣ) : ℂ) := by
                rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; omega
              linear_combination (2⁻¹ * insertSign a I) * hmul
        | succ k =>
          have h1 : (bcovEmbedding A).algMap (jet (bcovOdd A) (.closed I (k + 1)) 0) =
              jet (doubledOdd A) (.higher I k) 0 := by
            rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
              one_apply_eq_self, JetEmbedding.genImg]
            simp [bcovEmbedding, bcovEmbedCoeff, Finsupp.sum_single_index]
          rw [h1, hlabel, map_smul, glAlg_jet_zero]
          simp [doubledScaleExp, physScaleExp]
    | succ n ih =>
      have hex : ∃ a : Fin 3, 0 < p a := by
        by_contra h
        push Not at h
        have h0 : jetOrder p = 0 := Finset.sum_eq_zero fun c _ => Nat.le_zero.mp (h c)
        omega
      obtain ⟨a, ha⟩ := hex
      let q : Fin 3 → ℕ := Function.update p a (p a - 1)
      have hpq : p = q + Pi.single a 1 := by
        funext c
        simp only [Pi.add_apply, q]
        by_cases hc : c = a
        · subst hc; simp [Pi.single_eq_same]; omega
        · simp [Function.update_of_ne hc, Pi.single_eq_of_ne hc]
      have hqord : jetOrder q = n := by
        have h1 : jetOrder p = jetOrder q + 1 := by rw [hpq, jetOrder_add, jetOrder_single]
        omega
      have hstep : jet (bcovOdd A) i p = (derivatives (bcovOdd A) 3).D a (jet (bcovOdd A) i q) := by
        rw [hpq, ← step]
      rw [hstep, JetEmbedding.algMap_deriv, JetEmbedding.algMap_deriv, glAlg_scaleMatrix_deriv,
        ih q hqord, physScaleAlg_deriv, map_smul, JetEmbedding.algMap_deriv]
  exact DFunLike.congr_fun hcomp x

theorem scaleSym_inMap (s : ℂˣ) (x : In (bcovOdd A) 3) :
    (scaleFieldSymmetry A s).symIn ((bcovEmbedding A).inMap x) =
      (bcovEmbedding A).inMap (physScaleIn A s x) := by
  obtain ⟨y, rfl⟩ := (totalsOp (bcovOdd A) 3).mkQ_surjective x
  change (totalsOp (doubledOdd A) 3).mkQ
      (glOp (doubledOdd A) (scaleMatrix s) ((scaleLabelEmb A s).opMap ((bcovEmbedding A).opMap y))) =
    (totalsOp (doubledOdd A) 3).mkQ ((bcovEmbedding A).opMap (physScaleOp A s y))
  congr 1; apply Subtype.ext
  exact scaleSym_algMap A s y.val

theorem scaleSym_bcovProjIn (s : ℂˣ) (x : In (doubledOdd A) 3) :
    bcovProjIn A ((scaleFieldSymmetry A s).symIn x) = physScaleIn A s (bcovProjIn A x) := by
  obtain ⟨y, rfl⟩ := (totalsOp (doubledOdd A) 3).mkQ_surjective x
  change (totalsOp (bcovOdd A) 3).mkQ
      (bcovProjOp A (glOp (doubledOdd A) (scaleMatrix s) ((scaleLabelEmb A s).opMap y))) =
    (totalsOp (bcovOdd A) 3).mkQ (physScaleOp A s (bcovProjOp A y))
  congr 1; apply Subtype.ext
  change bcovProjAlg A (glAlg (doubledOdd A) (scaleMatrix s) ((scaleLabelEmb A s).algMap y.val)) =
    physScaleAlg A s (bcovProjAlg A y.val)
  have hcomp : (bcovProjAlg A).comp
      ((glAlg (doubledOdd A) (scaleMatrix s)).comp (scaleLabelEmb A s).algMap) =
      (physScaleAlg A s).comp (bcovProjAlg A) := by
    apply algHom_ext_jet
    intro i p
    simp only [AlgHom.comp_apply]
    induction hn : jetOrder p generalizing p with
    | zero =>
      have hp0 : p = 0 := eq_zero_of_jetOrder_eq_zero hn
      subst hp0
      have hlabel : (scaleLabelEmb A s).algMap (jet (doubledOdd A) i 0) =
          ((s ^ doubledScaleExp A i : ℂˣ) : ℂ) • jet (doubledOdd A) i 0 := by
        rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
          one_apply_eq_self, JetEmbedding.genImg]
        simp [scaleLabelEmb, labelMixEmbedding, scaleLabelMap, Finsupp.mapRange_single,
          Finsupp.sum_single_index]
      rw [hlabel, map_smul, glAlg_jet_zero, map_smul]
      cases i <;> simp [bcovProjAlg, lift_jet, physScaleAlg_jet, doubledScaleExp, physScaleExp]
    | succ n ih =>
      have hex : ∃ a : Fin 3, 0 < p a := by
        by_contra h
        push Not at h
        have h0 : jetOrder p = 0 := Finset.sum_eq_zero fun c _ => Nat.le_zero.mp (h c)
        omega
      obtain ⟨a, ha⟩ := hex
      let q : Fin 3 → ℕ := Function.update p a (p a - 1)
      have hpq : p = q + Pi.single a 1 := by
        funext c
        simp only [Pi.add_apply, q]
        by_cases hc : c = a
        · subst hc; simp [Pi.single_eq_same]; omega
        · simp [Function.update_of_ne hc, Pi.single_eq_of_ne hc]
      have hqord : jetOrder q = n := by
        have h1 : jetOrder p = jetOrder q + 1 := by rw [hpq, jetOrder_add, jetOrder_single]
        omega
      have hstep : jet (doubledOdd A) i p =
          (derivatives (doubledOdd A) 3).D a (jet (doubledOdd A) i q) := by
        rw [hpq, ← step]
      rw [hstep, JetEmbedding.algMap_deriv, glAlg_scaleMatrix_deriv, map_smul, bcovProjAlg_deriv,
        ih q hqord, bcovProjAlg_deriv, physScaleAlg_deriv]
  exact DFunLike.congr_fun hcomp y.val

theorem scaleSym_D (s : ℂˣ) (x : In (doubledOdd A) 3) :
    (scaleFieldSymmetry A s).symIn ((bcovMCSystem A).D x) =
      (bcovMCSystem A).D ((scaleFieldSymmetry A s).symIn x) := by
  change (scaleFieldSymmetry A s).symIn
      ((bcovEmbedding A).inMap (tDivIn A (bcovProjIn A x))) =
    (bcovEmbedding A).inMap (tDivIn A (bcovProjIn A ((scaleFieldSymmetry A s).symIn x)))
  rw [scaleSym_inMap, physScaleIn_tDivIn, scaleSym_bcovProjIn]

/-- The action on the parameters: `ε ↦ ε` and `u ↦ s³ u`. -/
def openClosedScaleHom (B_eps B_u : ℕ) (s : ℂˣ) :
    OpenClosedRing B_eps B_u →ₐ[ℂ] OpenClosedRing B_eps B_u :=
  Ideal.Quotient.liftₐ (openClosedIdeal B_eps B_u)
    ((Ideal.Quotient.mkₐ ℂ (openClosedIdeal B_eps B_u)).comp
      (MvPolynomial.aeval ![MvPolynomial.X 0, ((s ^ (3 : ℤ) : ℂˣ) : ℂ) • MvPolynomial.X 1]))
    (by
      intro p hp
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r _ _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hp
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · simp only [AlgHom.comp_apply, map_pow, aeval_X, Matrix.cons_val_zero,
          Ideal.Quotient.mkₐ_eq_mk]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))
      · simp only [AlgHom.comp_apply, map_pow, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          smul_pow, map_smul, Ideal.Quotient.mkₐ_eq_mk]
        have h0 : Ideal.Quotient.mk (openClosedIdeal B_eps B_u)
            ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ B_u) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))
        rw [← map_pow, h0, smul_zero])

theorem openClosedScaleHom_eps (B_eps B_u : ℕ) (s : ℂˣ) :
    openClosedScaleHom B_eps B_u s (Ideal.Quotient.mk (openClosedIdeal B_eps B_u) (MvPolynomial.X 0)) =
      Ideal.Quotient.mk (openClosedIdeal B_eps B_u) (MvPolynomial.X 0) := by
  change ((Ideal.Quotient.mkₐ ℂ (openClosedIdeal B_eps B_u)).comp
      (MvPolynomial.aeval ![MvPolynomial.X 0, ((s ^ (3 : ℤ) : ℂˣ) : ℂ) • MvPolynomial.X 1]))
      (MvPolynomial.X 0) = _
  simp

theorem openClosedScaleHom_u (B_eps B_u : ℕ) (s : ℂˣ) :
    openClosedScaleHom B_eps B_u s (Ideal.Quotient.mk (openClosedIdeal B_eps B_u) (MvPolynomial.X 1)) =
      ((s ^ (3 : ℤ) : ℂˣ) : ℂ) • Ideal.Quotient.mk (openClosedIdeal B_eps B_u) (MvPolynomial.X 1) := by
  change (Ideal.Quotient.mkₐ ℂ (openClosedIdeal B_eps B_u))
      ((MvPolynomial.aeval ![MvPolynomial.X 0, ((s ^ (3 : ℤ) : ℂˣ) : ℂ) • MvPolynomial.X 1])
        (MvPolynomial.X 1)) = _
  rw [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_smul]
  rfl

theorem openClosedScaleHom_ideal (B_eps B_u : ℕ) (s : ℂˣ) :
    ∀ r ∈ (openClosedParameters B_eps B_u).ideal,
      openClosedScaleHom B_eps B_u s r ∈ (openClosedParameters B_eps B_u).ideal := by
  intro r hr
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c _ _ ha => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha) hr
  rintro _ ⟨p, hp, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add, map_add]; exact add_mem ha hb)
    (fun c _ _ ha => by
      rw [smul_eq_mul, map_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha) hp
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · change openClosedScaleHom B_eps B_u s
      (Ideal.Quotient.mk (openClosedIdeal B_eps B_u) (MvPolynomial.X 0)) ∈ _
    rw [openClosedScaleHom_eps]
    exact Ideal.mem_map_of_mem _ (X_mem_augIdeal (Fin 2) 0)
  · change openClosedScaleHom B_eps B_u s
      (Ideal.Quotient.mk (openClosedIdeal B_eps B_u) (MvPolynomial.X 1)) ∈ _
    rw [openClosedScaleHom_u, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (X_mem_augIdeal (Fin 2) 1))

theorem openClosedScaleHom_hbar (B_eps B_u : ℕ) (s : ℂˣ) :
    openClosedScaleHom B_eps B_u s (openClosedParameters B_eps B_u).hbar =
      ((scaleMatrix_det_isUnit s).unit⁻¹ : ℂ) • (openClosedParameters B_eps B_u).hbar := by
  have hmk : Ideal.Quotient.mk (openClosedIdeal B_eps B_u)
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ 2) =
      Ideal.Quotient.mk (openClosedIdeal B_eps B_u) (MvPolynomial.X 1) ^ 2 :=
    RingHom.map_pow (Ideal.Quotient.mk (openClosedIdeal B_eps B_u)) (MvPolynomial.X 1) 2
  change openClosedScaleHom B_eps B_u s
      (Ideal.Quotient.mk (openClosedIdeal B_eps B_u) ((MvPolynomial.X 1) ^ 2)) = _
  rw [hmk, map_pow, openClosedScaleHom_u, smul_pow, scaleMatrix_det_inv]
  change (((s ^ (3 : ℤ) : ℂˣ) : ℂ) ^ 2) •
      Ideal.Quotient.mk (openClosedIdeal B_eps B_u) (MvPolynomial.X 1) ^ 2 =
    ((s ^ (6 : ℤ) : ℂˣ) : ℂ) •
      Ideal.Quotient.mk (openClosedIdeal B_eps B_u) ((MvPolynomial.X 1) ^ 2)
  rw [hmk]
  congr 1
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  rfl

/-- The scaling of couplings. -/
def scaleActSpace (B_eps B_u : ℕ) (s : ℂˣ) {d : ℕ}
    (g : (doubledPairing A).SpaceAt (openClosedParameters B_eps B_u) d) :
    (doubledPairing A).SpaceAt (openClosedParameters B_eps B_u) d :=
  (scaleFieldSymmetry A s).actSpace (openClosedParameters B_eps B_u)
    (openClosedScaleHom B_eps B_u s) (openClosedScaleHom_ideal B_eps B_u s) (fun _ => rfl) g

/-- **The master operator commutes with the scaling.** -/
theorem bcov_etaTot_scale_equivariant (B_eps B_u : ℕ) (s : ℂˣ)
    (g : (doubledPairing A).SpaceAt (openClosedParameters B_eps B_u) (3 + 0)) :
    ((bcovMCSystem A).etaTot (openClosedParameters B_eps B_u) (scaleActSpace A B_eps B_u s g)).val =
      TensorProduct.map (scaleFieldSymmetry A s).symIn (openClosedScaleHom B_eps B_u s).toLinearMap
        ((bcovMCSystem A).etaTot (openClosedParameters B_eps B_u) g).val := by
  change (bcovMCSystem A).DR _ (scaleActSpace A B_eps B_u s g).val +
      ((doubledPairing A).eta bcov_dim_pos (doubledPairing_compatible A)
        (openClosedParameters B_eps B_u) (scaleActSpace A B_eps B_u s g)).val =
    TensorProduct.map (scaleFieldSymmetry A s).symIn (openClosedScaleHom B_eps B_u s).toLinearMap
      ((bcovMCSystem A).DR _ g.val +
        ((doubledPairing A).eta bcov_dim_pos (doubledPairing_compatible A)
          (openClosedParameters B_eps B_u) g).val)
  unfold scaleActSpace
  rw [map_add, (scaleFieldSymmetry A s).eta_sym bcov_dim_pos (doubledPairing_compatible A)
    (openClosedParameters B_eps B_u) (openClosedScaleHom B_eps B_u s)
    (openClosedScaleHom_ideal B_eps B_u s) (fun _ => rfl) (openClosedScaleHom_hbar B_eps B_u s) g]
  congr 1
  have hval := (scaleFieldSymmetry A s).actSpace_val (openClosedParameters B_eps B_u)
    (openClosedScaleHom B_eps B_u s) (openClosedScaleHom_ideal B_eps B_u s) (fun _ => rfl) g
  rw [hval]
  have hDR : ((bcovMCSystem A).DR (OpenClosedRing B_eps B_u)).comp
        (TensorProduct.map (scaleFieldSymmetry A s).symIn
          (openClosedScaleHom B_eps B_u s).toLinearMap) =
      (TensorProduct.map (scaleFieldSymmetry A s).symIn
        (openClosedScaleHom B_eps B_u s).toLinearMap).comp
        ((bcovMCSystem A).DR (OpenClosedRing B_eps B_u)) := by
    refine TensorProduct.ext' fun a r => ?_
    change (bcovMCSystem A).D ((scaleFieldSymmetry A s).symIn a) ⊗ₜ[ℂ]
        (openClosedScaleHom B_eps B_u s r) =
      (scaleFieldSymmetry A s).symIn ((bcovMCSystem A).D a) ⊗ₜ[ℂ]
        (openClosedScaleHom B_eps B_u s r)
    exact congrArg (· ⊗ₜ[ℂ] _) (scaleSym_D A s a).symm
  exact LinearMap.congr_fun hDR g.val

/-- The value of the master operator on an invariant coupling is invariant. -/
theorem bcov_etaTot_scale_invariant (B_eps B_u : ℕ) (s : ℂˣ)
    (g : (doubledPairing A).SpaceAt (openClosedParameters B_eps B_u) (3 + 0))
    (hinv : scaleActSpace A B_eps B_u s g = g) :
    TensorProduct.map (scaleFieldSymmetry A s).symIn (openClosedScaleHom B_eps B_u s).toLinearMap
        ((bcovMCSystem A).etaTot (openClosedParameters B_eps B_u) g).val =
      ((bcovMCSystem A).etaTot (openClosedParameters B_eps B_u) g).val := by
  rw [← bcov_etaTot_scale_equivariant A B_eps B_u s g, hinv]

end ScaleSymmetry

/-! ### Linear changes of the coordinates -/

section SL3Symmetry

/-- **The action of** `SL(3)` **on the components of polyvector fields.** -/
def sl3PolyMat (M : Matrix (Fin 3) (Fin 3) ℂ) (I J : Finset (Fin 3)) : ℂ :=
  if I.card = 0 ∧ J.card = 0 then 1
  else if I.card = 1 ∧ J.card = 1 then
    ∑ i : Fin 3, ∑ j : Fin 3, if I = {i} ∧ J = {j} then M.adjugate j i else 0
  else if I.card = 2 ∧ J.card = 2 then
    ∑ i : Fin 3, ∑ j : Fin 3,
      if I = ({i}ᶜ : Finset (Fin 3)) ∧ J = ({j}ᶜ : Finset (Fin 3)) then
        shuffleSign {i} I * shuffleSign {j} J * M i j
      else 0
  else if I.card = 3 ∧ J.card = 3 then 1
  else 0

theorem sl3PolyMat_card_eq {M : Matrix (Fin 3) (Fin 3) ℂ} {I J : Finset (Fin 3)}
    (h : sl3PolyMat M I J ≠ 0) : I.card = J.card := by
  unfold sl3PolyMat at h
  split_ifs at h with h0 h1 h2 h3
  · omega
  · omega
  · omega
  · omega
  · exact (h rfl).elim

theorem sl3PolyMat_empty (M : Matrix (Fin 3) (Fin 3) ℂ) (J : Finset (Fin 3)) :
    sl3PolyMat M ∅ J = if J = ∅ then 1 else 0 := by
  unfold sl3PolyMat
  by_cases hJ : J = ∅
  · subst hJ; simp
  · have hc : J.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hJ)
    simp [hJ, hc]

theorem sl3PolyMat_univ (M : Matrix (Fin 3) (Fin 3) ℂ) (J : Finset (Fin 3)) :
    sl3PolyMat M Finset.univ J = if J = Finset.univ then 1 else 0 := by
  unfold sl3PolyMat
  by_cases hJ : J = Finset.univ
  · subst hJ; simp
  · have hc : J.card ≠ 3 := by
      intro h3
      exact hJ (Finset.eq_univ_of_card J (by simpa using h3))
    simp [hJ, hc]

theorem sl3PolyMat_singleton (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) (J : Finset (Fin 3)) :
    sl3PolyMat M {i} J = ∑ j : Fin 3, if J = {j} then M.adjugate j i else 0 := by
  unfold sl3PolyMat
  simp only [Finset.card_singleton, one_ne_zero, false_and, ↓reduceIte, true_and,
    show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide]
  by_cases h1 : J.card = 1
  · rw [ite_eq_left h1, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ => by simp
    · intro k _ hki
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : ({i} : Finset (Fin 3)) ≠ {k} := by
        intro h; exact hki (Finset.singleton_injective h).symm
      simp [hne]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · rw [ite_eq_right h1]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : J ≠ {j} := fun h => h1 (by rw [h, Finset.card_singleton])
    simp [hne]

theorem sl3PolyMat_compl_singleton (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) (J : Finset (Fin 3)) :
    sl3PolyMat M ({i}ᶜ : Finset (Fin 3)) J =
      ∑ j : Fin 3, if J = ({j}ᶜ : Finset (Fin 3)) then
        shuffleSign {i} ({i}ᶜ) * shuffleSign {j} ({j}ᶜ) * M i j else 0 := by
  have hc2 : ({i}ᶜ : Finset (Fin 3)).card = 2 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  unfold sl3PolyMat
  simp only [hc2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    show (2 : ℕ) ≠ 3 by decide, false_and, ↓reduceIte, true_and]
  by_cases h2 : J.card = 2
  · rw [ite_eq_left h2, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [true_and]
      split_ifs with h
      · rw [h]
      · rfl
    · intro k _ hki
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : ({i}ᶜ : Finset (Fin 3)) ≠ ({k}ᶜ : Finset (Fin 3)) := by
        intro h; exact hki (Finset.singleton_injective (compl_injective h)).symm
      simp [hne]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · rw [ite_eq_right h2]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : J ≠ ({j}ᶜ : Finset (Fin 3)) := by
      intro h; apply h2; rw [h, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    simp [hne]

private theorem shuffleSign_singleton_compl_sq (i : Fin 3) :
    shuffleSign {i} ({i}ᶜ : Finset (Fin 3)) * shuffleSign {i} ({i}ᶜ : Finset (Fin 3)) = 1 := by
  have hd : Disjoint ({i} : Finset (Fin 3)) ({i}ᶜ : Finset (Fin 3)) := disjoint_compl_right
  have hu : ({i} : Finset (Fin 3)) ∪ ({i}ᶜ : Finset (Fin 3)) = Finset.univ := Finset.union_compl _
  simp only [shuffleSign, hd, hu, and_self, ↓reduceIte, ← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem shuffleSign_singleton_eq_ite (i : Fin 3) (J : Finset (Fin 3)) :
    shuffleSign {i} J = if J = ({i}ᶜ : Finset (Fin 3)) then shuffleSign {i} ({i}ᶜ) else 0 := by
  by_cases h : J = ({i}ᶜ : Finset (Fin 3))
  · subst h; simp
  · rw [ite_eq_right h]
    by_contra hne
    obtain ⟨hd, hu⟩ := (shuffleSign_ne_zero_iff {i} J).mp hne
    apply h
    ext x
    simp only [Finset.mem_compl, Finset.mem_singleton]
    constructor
    · intro hx hxi; subst hxi
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self x) hx
    · intro hne_i
      have hmem : x ∈ ({i} : Finset (Fin 3)) ∪ J := hu.symm ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hmem with hx | hx
      · exact (hne_i (Finset.mem_singleton.mp hx)).elim
      · exact hx

private theorem finset_card_one_exists {I : Finset (Fin 3)} (h : I.card = 1) :
    ∃ i : Fin 3, I = {i} :=
  Finset.card_eq_one.mp h

private theorem finset_card_two_exists {I : Finset (Fin 3)} (h : I.card = 2) :
    ∃ i : Fin 3, I = ({i}ᶜ : Finset (Fin 3)) := by
  have hc : Iᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, h]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  exact ⟨i, by rw [← hi, compl_compl]⟩

private theorem insertSign_compl_singleton (a i : Fin 3) :
    insertSign a ({i}ᶜ : Finset (Fin 3)) =
      if a = i then shuffleSign {i} ({i}ᶜ : Finset (Fin 3)) else 0 := by
  by_cases h : a = i
  · subst h
    have hnot : a ∉ ({a}ᶜ : Finset (Fin 3)) := by simp
    have hd : Disjoint ({a} : Finset (Fin 3)) ({a}ᶜ : Finset (Fin 3)) := disjoint_compl_right
    have hu : ({a} : Finset (Fin 3)) ∪ ({a}ᶜ : Finset (Fin 3)) = Finset.univ := Finset.union_compl _
    simp only [insertSign, hnot, ↓reduceIte, shuffleSign, hd, hu, and_self]
    congr 1
    unfold inversions
    refine Finset.card_bij (fun x _ => (a, x)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx ⊢
      exact ⟨⟨trivial, hx.1⟩, hx.2⟩
    · intro x _ y _ hxy; exact congrArg Prod.snd hxy
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp
      exact ⟨p.2, Finset.mem_filter.mpr ⟨hp.1.2, hp.1.1 ▸ hp.2⟩, Prod.ext hp.1.1.symm rfl⟩
  · have hmem : a ∈ ({i}ᶜ : Finset (Fin 3)) := by simp [h]
    simp [insertSign, hmem, h]

private theorem insertSign_mul_shuffleSign_11 (k a i : Fin 3) :
    insertSign a {i} * shuffleSign {k} (insert a {i}) = leviCivita k a i := by
  fin_cases k <;> fin_cases a <;> fin_cases i <;>
    simp [insertSign, shuffleSign, leviCivita]
  · rw [show ({1, 0, 2} : Finset (Fin 3)) = Finset.univ by decide,
      show (({2} : Finset (Fin 3)).filter (· = 0)).card = 0 by decide,
      show inversions ({0} : Finset (Fin 3)) {1, 2} = 0 by decide]; simp
  · rw [show ({2, 0, 1} : Finset (Fin 3)) = Finset.univ by decide,
      show (({1} : Finset (Fin 3)).filter (· < 2)).card = 1 by decide,
      show inversions ({0} : Finset (Fin 3)) {2, 1} = 0 by decide]; simp
  · rw [show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide,
      show inversions ({1} : Finset (Fin 3)) {0, 2} = 1 by decide]; simp
  · rw [show ({2, 1, 0} : Finset (Fin 3)) = Finset.univ by decide,
      show (({0} : Finset (Fin 3)).filter (· < 2)).card = 1 by decide,
      show inversions ({1} : Finset (Fin 3)) {2, 0} = 1 by decide]; simp
  · rw [show ({0, 2, 1} : Finset (Fin 3)) = Finset.univ by decide,
      show inversions ({2} : Finset (Fin 3)) {0, 1} = 2 by decide]; simp
  · rw [show ({1, 2, 0} : Finset (Fin 3)) = Finset.univ by decide,
      show (({0} : Finset (Fin 3)).filter (· = 0)).card = 1 by decide,
      show inversions ({2} : Finset (Fin 3)) {1, 0} = 2 by decide]; simp

private theorem leviCivita_mul_M_adj (M : Matrix (Fin 3) (Fin 3) ℂ) (i j b : Fin 3) :
    ∑ a : Fin 3, ∑ k : Fin 3, leviCivita k a i * M k j * M a b =
      ∑ c : Fin 3, leviCivita j b c * M.adjugate c i := by
  fin_cases i <;> fin_cases j <;> fin_cases b <;>
    simp [Fin.sum_univ_three, leviCivita, Matrix.adjugate_apply, Matrix.det_fin_three,
      Matrix.updateRow_apply, Pi.single_apply] <;>
    ring

/-- This action preserves the pairing by the sign of a shuffle. -/
theorem sl3PolyMat_shuffleSign (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1)
    (I J : Finset (Fin 3)) :
    ∑ I' : Finset (Fin 3), ∑ J' : Finset (Fin 3),
        sl3PolyMat M I I' * sl3PolyMat M J J' * shuffleSign I' J' =
      shuffleSign I J := by
  have hMN : M * M.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  have hNM : M.adjugate * M = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
  by_cases hsum3 : I.card + J.card = 3
  · have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · have hI : I = ∅ := Finset.card_eq_zero.mp h0
      have hJ : J = Finset.univ := Finset.eq_univ_of_card J (by rw [Fintype.card_fin]; omega)
      subst hI; subst hJ
      simp_rw [sl3PolyMat_empty, sl3PolyMat_univ]
      rw [Finset.sum_eq_single (∅ : Finset (Fin 3))]
      · rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 3))]
        · simp
        · intro J' _ hJ'; simp [hJ']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro I' _ hI'; simp [hI']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · obtain ⟨i, rfl⟩ := finset_card_one_exists h1
      obtain ⟨j, rfl⟩ := finset_card_two_exists (by omega : J.card = 2)
      simp_rw [sl3PolyMat_singleton, sl3PolyMat_compl_singleton]
      have hLHS : ∑ I' : Finset (Fin 3), ∑ J' : Finset (Fin 3),
            (∑ a : Fin 3, if I' = {a} then M.adjugate a i else 0) *
              (∑ b : Fin 3, if J' = ({b}ᶜ : Finset (Fin 3)) then
                shuffleSign {j} ({j}ᶜ) * shuffleSign {b} ({b}ᶜ) * M j b else 0) *
              shuffleSign I' J' =
          shuffleSign {j} ({j}ᶜ) * ∑ a : Fin 3, M j a * M.adjugate a i := by
        have hstep1 : ∀ I' : Finset (Fin 3),
            ∑ J' : Finset (Fin 3),
              (∑ a : Fin 3, if I' = {a} then M.adjugate a i else 0) *
                (∑ b : Fin 3, if J' = ({b}ᶜ : Finset (Fin 3)) then
                  shuffleSign {j} ({j}ᶜ) * shuffleSign {b} ({b}ᶜ) * M j b else 0) *
                shuffleSign I' J' =
            ∑ b : Fin 3, (∑ a : Fin 3, if I' = {a} then M.adjugate a i else 0) *
              (shuffleSign {j} ({j}ᶜ) * shuffleSign {b} ({b}ᶜ) * M j b) *
              shuffleSign I' ({b}ᶜ) := fun I' => by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single ({b}ᶜ : Finset (Fin 3))]
          · simp
          · intro J' _ hJ'; simp [hJ']
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        have hstep2 : ∀ b : Fin 3,
            ∑ I' : Finset (Fin 3),
              (∑ a : Fin 3, if I' = {a} then M.adjugate a i else 0) *
                (shuffleSign {j} ({j}ᶜ) * shuffleSign {b} ({b}ᶜ) * M j b) *
                shuffleSign I' ({b}ᶜ) =
            shuffleSign {j} ({j}ᶜ) * (M j b * M.adjugate b i) := fun b => by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single ({b} : Finset (Fin 3))]
            · simp only [↓reduceIte]
              have hsq := shuffleSign_singleton_compl_sq b
              linear_combination (M.adjugate b i * shuffleSign {j} ({j}ᶜ) * M j b) * hsq
            · intro I' _ hI'; simp [hI']
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro a _ hab
            rw [Finset.sum_eq_single ({a} : Finset (Fin 3))]
            · simp only [↓reduceIte]
              rw [shuffleSign_singleton_eq_ite a ({b}ᶜ)]
              have hne : ({b}ᶜ : Finset (Fin 3)) ≠ ({a}ᶜ : Finset (Fin 3)) :=
                fun h => hab (Finset.singleton_injective (compl_injective h)).symm
              simp [hne]
            · intro I' _ hI'; simp [hI']
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ b)).elim
        simp_rw [hstep2, ← Finset.mul_sum]
      rw [hLHS]
      have hmul : (∑ a : Fin 3, M j a * M.adjugate a i) = (1 : Matrix (Fin 3) (Fin 3) ℂ) j i := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hMN j) i
      rw [hmul, shuffleSign_singleton_eq_ite i ({j}ᶜ)]
      by_cases hij : j = i
      · subst hij; simp
      · have hne : ({j}ᶜ : Finset (Fin 3)) ≠ ({i}ᶜ : Finset (Fin 3)) :=
          fun h => hij (Finset.singleton_injective (compl_injective h))
        simp [Matrix.one_apply_ne hij, hne]
    · obtain ⟨i, rfl⟩ := finset_card_two_exists h2
      obtain ⟨j, rfl⟩ := finset_card_one_exists (by omega : J.card = 1)
      have hsym : ∑ I' : Finset (Fin 3), ∑ J' : Finset (Fin 3),
            sl3PolyMat M ({i}ᶜ : Finset (Fin 3)) I' * sl3PolyMat M {j} J' * shuffleSign I' J' =
          ∑ J' : Finset (Fin 3), ∑ I' : Finset (Fin 3),
            sl3PolyMat M {j} J' * sl3PolyMat M ({i}ᶜ : Finset (Fin 3)) I' * shuffleSign J' I' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J' _ => Finset.sum_congr rfl fun I' _ => by
          rw [shuffleSign_symm I' J']; ring
      rw [hsym, shuffleSign_symm]
      -- Reuse the `(1, 2)` computation.
      simp_rw [sl3PolyMat_singleton, sl3PolyMat_compl_singleton]
      have hstep1 : ∀ I' : Finset (Fin 3),
          ∑ J' : Finset (Fin 3),
            (∑ a : Fin 3, if I' = {a} then M.adjugate a j else 0) *
              (∑ b : Fin 3, if J' = ({b}ᶜ : Finset (Fin 3)) then
                shuffleSign {i} ({i}ᶜ) * shuffleSign {b} ({b}ᶜ) * M i b else 0) *
              shuffleSign I' J' =
          ∑ b : Fin 3, (∑ a : Fin 3, if I' = {a} then M.adjugate a j else 0) *
            (shuffleSign {i} ({i}ᶜ) * shuffleSign {b} ({b}ᶜ) * M i b) *
            shuffleSign I' ({b}ᶜ) := fun I' => by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single ({b}ᶜ : Finset (Fin 3))]
        · simp
        · intro J' _ hJ'; simp [hJ']
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hstep1]
      rw [Finset.sum_comm]
      have hstep2 : ∀ b : Fin 3,
          ∑ I' : Finset (Fin 3),
            (∑ a : Fin 3, if I' = {a} then M.adjugate a j else 0) *
              (shuffleSign {i} ({i}ᶜ) * shuffleSign {b} ({b}ᶜ) * M i b) *
              shuffleSign I' ({b}ᶜ) =
          shuffleSign {i} ({i}ᶜ) * (M i b * M.adjugate b j) := fun b => by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single ({b} : Finset (Fin 3))]
          · simp only [↓reduceIte]
            have hsq := shuffleSign_singleton_compl_sq b
            linear_combination (M.adjugate b j * shuffleSign {i} ({i}ᶜ) * M i b) * hsq
          · intro I' _ hI'; simp [hI']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a _ hab
          rw [Finset.sum_eq_single ({a} : Finset (Fin 3))]
          · simp only [↓reduceIte]
            rw [shuffleSign_singleton_eq_ite a ({b}ᶜ)]
            have hne : ({b}ᶜ : Finset (Fin 3)) ≠ ({a}ᶜ : Finset (Fin 3)) :=
              fun h => hab (Finset.singleton_injective (compl_injective h)).symm
            simp [hne]
          · intro I' _ hI'; simp [hI']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ b)).elim
      simp_rw [hstep2, ← Finset.mul_sum]
      have hmul : (∑ a : Fin 3, M i a * M.adjugate a j) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hMN i) j
      rw [hmul, shuffleSign_singleton_eq_ite j ({i}ᶜ)]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : ({i}ᶜ : Finset (Fin 3)) ≠ ({j}ᶜ : Finset (Fin 3)) :=
          fun h => hij (Finset.singleton_injective (compl_injective h))
        simp [Matrix.one_apply_ne hij, hne]
    · have hI : I = Finset.univ := Finset.eq_univ_of_card I (by rw [Fintype.card_fin]; omega)
      have hJ : J = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hI; subst hJ
      simp_rw [sl3PolyMat_univ, sl3PolyMat_empty]
      rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 3))]
      · rw [Finset.sum_eq_single (∅ : Finset (Fin 3))]
        · simp
        · intro J' _ hJ'; simp [hJ']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro I' _ hI'; simp [hI']
      · intro h; exact (h (Finset.mem_univ _)).elim
  · have hR : shuffleSign I J = 0 := by
      by_contra hne; exact hsum3 (card_add_eq_three_of_shuffleSign_ne_zero hne)
    rw [hR]
    refine Finset.sum_eq_zero fun I' _ => Finset.sum_eq_zero fun J' _ => ?_
    by_cases h1 : sl3PolyMat M I I' = 0
    · simp [h1]
    · by_cases h2 : sl3PolyMat M J J' = 0
      · simp [h2]
      · have h3 : shuffleSign I' J' = 0 := by
          by_contra hs
          have hcard := card_add_eq_three_of_shuffleSign_ne_zero hs
          rw [← sl3PolyMat_card_eq h1, ← sl3PolyMat_card_eq h2] at hcard
          exact hsum3 hcard
        simp [h3]

/-- This action is compatible with the divergence. -/
theorem sl3PolyMat_div_intertwine (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1)
    (I J : Finset (Fin 3)) (b : Fin 3) :
    ∑ a : Fin 3, insertSign a I * M a b * sl3PolyMat M (insert a I) J =
      ∑ K : Finset (Fin 3),
        sl3PolyMat M I K * insertSign b K * (if insert b K = J then 1 else 0) := by
  have hNM : M.adjugate * M = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
  have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by
    have : I.card ≤ 3 := by simpa using Finset.card_le_univ I
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hI : I = ∅ := Finset.card_eq_zero.mp h0
    subst hI
    have h_ins : ∀ a : Fin 3, insert a (∅ : Finset (Fin 3)) = {a} := fun a => by ext x; simp
    simp_rw [h_ins]
    have hL : ∑ a : Fin 3, insertSign a ∅ * M a b * sl3PolyMat M {a} J =
        ∑ j : Fin 3, if J = {j} then (∑ a : Fin 3, M.adjugate j a * M a b) else 0 := by
      simp_rw [sl3PolyMat_singleton, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hJ : J = {j}
      · simp only [hJ, ↓reduceIte, insertSign, Finset.notMem_empty, Finset.filter_empty,
          Finset.card_empty, pow_zero, one_mul]
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      · simp [hJ]
    rw [hL]
    have hR : ∑ K : Finset (Fin 3),
          sl3PolyMat M ∅ K * insertSign b K * (if insert b K = J then 1 else 0) =
        if J = {b} then 1 else 0 := by
      simp_rw [sl3PolyMat_empty]
      rw [Finset.sum_eq_single (∅ : Finset (Fin 3))]
      · simp [insertSign, eq_comm]
      · intro K _ hK; simp [hK]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hR]
    rw [Finset.sum_eq_single b]
    · have h11 : ∑ a : Fin 3, M.adjugate b a * M a b = (1 : Matrix (Fin 3) (Fin 3) ℂ) b b := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hNM b) b
      rw [h11, Matrix.one_apply_eq]
    · intro j _ hjb
      have h00 : ∑ a : Fin 3, M.adjugate j a * M a b = (1 : Matrix (Fin 3) (Fin 3) ℂ) j b := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hNM j) b
      rw [h00, Matrix.one_apply_ne hjb, ite_self]
    · intro h; exact (h (Finset.mem_univ b)).elim
  · obtain ⟨i, rfl⟩ := finset_card_one_exists h1
    by_cases hJ2 : J.card = 2
    · obtain ⟨j, rfl⟩ := finset_card_two_exists hJ2
      have hL : ∑ a : Fin 3, insertSign a {i} * M a b * sl3PolyMat M (insert a {i}) ({j}ᶜ) =
          shuffleSign {j} ({j}ᶜ) * ∑ a : Fin 3, ∑ k : Fin 3, leviCivita k a i * M k j * M a b := by
        have hpt : ∀ a : Fin 3,
            insertSign a {i} * M a b * sl3PolyMat M (insert a {i}) ({j}ᶜ) =
            shuffleSign {j} ({j}ᶜ) * ∑ k : Fin 3, leviCivita k a i * M k j * M a b := fun a => by
          by_cases hai : a = i
          · subst hai
            have h0 : insertSign a {a} = 0 := by simp [insertSign]
            rw [h0, zero_mul, zero_mul]
            symm
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
            have hlc : leviCivita k a a = 0 := by fin_cases k <;> fin_cases a <;> simp [leviCivita]
            rw [hlc, zero_mul, zero_mul]
          · have hc2 : (insert a ({i} : Finset (Fin 3))).card = 2 := by
              rw [Finset.card_insert_of_notMem (by simp [hai]), Finset.card_singleton]
            obtain ⟨k₀, hk₀⟩ := finset_card_two_exists hc2
            rw [hk₀, sl3PolyMat_compl_singleton, Finset.sum_eq_single j]
            · simp only [↓reduceIte]
              have hk_sum : ∑ k : Fin 3, leviCivita k a i * M k j * M a b =
                  leviCivita k₀ a i * M k₀ j * M a b := by
                refine Finset.sum_eq_single k₀ (fun k _ hk => ?_) (fun h => (h (Finset.mem_univ _)).elim)
                rw [← insertSign_mul_shuffleSign_11, hk₀, shuffleSign_singleton_eq_ite k ({k₀}ᶜ)]
                have hne : ({k₀}ᶜ : Finset (Fin 3)) ≠ ({k}ᶜ : Finset (Fin 3)) :=
                  fun h => hk (Finset.singleton_injective (compl_injective h)).symm
                simp [hne]
              rw [hk_sum, ← insertSign_mul_shuffleSign_11, hk₀]
              ring
            · intro j' _ hj'
              have hne : ({j}ᶜ : Finset (Fin 3)) ≠ ({j'}ᶜ : Finset (Fin 3)) :=
                fun h => hj' (Finset.singleton_injective (compl_injective h)).symm
              simp [hne]
            · intro h; exact (h (Finset.mem_univ j)).elim
        simp_rw [hpt, ← Finset.mul_sum]
      have hR : ∑ K : Finset (Fin 3),
            sl3PolyMat M {i} K * insertSign b K * (if insert b K = ({j}ᶜ : Finset (Fin 3)) then 1 else 0) =
          shuffleSign {j} ({j}ᶜ) * ∑ c : Fin 3, leviCivita j b c * M.adjugate c i := by
        simp_rw [sl3PolyMat_singleton, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single ({c} : Finset (Fin 3))]
        · simp only [↓reduceIte]
          by_cases hbc : insert b ({c} : Finset (Fin 3)) = ({j}ᶜ : Finset (Fin 3))
          · rw [ite_eq_left hbc, mul_one, ← insertSign_mul_shuffleSign_11, hbc]
            have hsq := shuffleSign_singleton_compl_sq j
            linear_combination -(M.adjugate c i * insertSign b {c}) * hsq
          · rw [ite_eq_right hbc, mul_zero, ← insertSign_mul_shuffleSign_11,
              shuffleSign_singleton_eq_ite j (insert b {c}), ite_eq_right hbc]
            ring
        · intro K _ hK; simp [hK]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hL, hR, leviCivita_mul_M_adj]
    · have hL0 : ∑ a : Fin 3, insertSign a {i} * M a b * sl3PolyMat M (insert a {i}) J = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hai : a = i
        · subst hai; simp [insertSign]
        · have h0 : sl3PolyMat M (insert a {i}) J = 0 := by
            by_contra hne
            have hc := sl3PolyMat_card_eq hne
            rw [Finset.card_insert_of_notMem (by simp [hai]), Finset.card_singleton] at hc
            exact hJ2 hc.symm
          simp [h0]
      have hR0 : ∑ K : Finset (Fin 3),
            sl3PolyMat M {i} K * insertSign b K * (if insert b K = J then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun K _ => ?_
        by_cases hK : sl3PolyMat M {i} K = 0
        · simp [hK]
        · have hcK : K.card = 1 := (sl3PolyMat_card_eq hK).symm
          by_cases hbK : b ∈ K
          · simp [insertSign, hbK]
          · have hne : insert b K ≠ J := by
              intro h; apply hJ2; rw [← h, Finset.card_insert_of_notMem hbK, hcK]
            simp [hne]
      rw [hL0, hR0]
  · obtain ⟨i, rfl⟩ := finset_card_two_exists h2
    by_cases hJu : J = Finset.univ
    · subst hJu
      have hL : ∑ a : Fin 3, insertSign a ({i}ᶜ) * M a b * sl3PolyMat M (insert a ({i}ᶜ)) Finset.univ =
          shuffleSign {i} ({i}ᶜ) * M i b := by
        rw [Finset.sum_eq_single i]
        · have hu : insert i ({i}ᶜ : Finset (Fin 3)) = Finset.univ := by
            ext x; simp
          rw [insertSign_compl_singleton, ite_eq_left rfl, hu, sl3PolyMat_univ, ite_eq_left rfl,
            mul_one]
        · intro a _ hai; rw [insertSign_compl_singleton, ite_eq_right hai]; simp
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hR : ∑ K : Finset (Fin 3),
            sl3PolyMat M ({i}ᶜ) K * insertSign b K * (if insert b K = Finset.univ then 1 else 0) =
          shuffleSign {i} ({i}ᶜ) * M i b := by
        rw [Finset.sum_eq_single ({b}ᶜ : Finset (Fin 3))]
        · have hu : insert b ({b}ᶜ : Finset (Fin 3)) = Finset.univ := by
            ext x; simp
          rw [sl3PolyMat_compl_singleton, Finset.sum_eq_single b, ite_eq_left rfl,
            insertSign_compl_singleton, ite_eq_left rfl, ite_eq_left hu, mul_one]
          · have hsq := shuffleSign_singleton_compl_sq b
            linear_combination (shuffleSign {i} ({i}ᶜ) * M i b) * hsq
          · intro j _ hjb
            have hne : ({b}ᶜ : Finset (Fin 3)) ≠ ({j}ᶜ : Finset (Fin 3)) :=
              fun h => hjb (Finset.singleton_injective (compl_injective h)).symm
            simp [hne]
          · intro h; exact (h (Finset.mem_univ b)).elim
        · intro K _ hKb
          by_cases h1 : sl3PolyMat M ({i}ᶜ) K = 0
          · simp [h1]
          · have hcK : K.card = 2 := by
              have := sl3PolyMat_card_eq h1
              rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin] at this
              omega
            obtain ⟨j, rfl⟩ := finset_card_two_exists hcK
            have hbj : b ≠ j := fun h => hKb (by subst h; rfl)
            rw [insertSign_compl_singleton, ite_eq_right hbj]; simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hL, hR]
    · have hL0 : ∑ a : Fin 3, insertSign a ({i}ᶜ) * M a b * sl3PolyMat M (insert a ({i}ᶜ)) J = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hai : a = i
        · subst hai
          have hu : insert a ({a}ᶜ : Finset (Fin 3)) = Finset.univ := by
            ext x; simp
          rw [hu, sl3PolyMat_univ, ite_eq_right hJu, mul_zero]
        · rw [insertSign_compl_singleton, ite_eq_right hai]; simp
      have hR0 : ∑ K : Finset (Fin 3),
            sl3PolyMat M ({i}ᶜ) K * insertSign b K * (if insert b K = J then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun K _ => ?_
        by_cases h1 : sl3PolyMat M ({i}ᶜ) K = 0
        · simp [h1]
        · have hcK : K.card = 2 := by
            have := sl3PolyMat_card_eq h1
            rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin] at this
            omega
          obtain ⟨j, rfl⟩ := finset_card_two_exists hcK
          by_cases hbj : b = j
          · subst hbj
            have hu : insert b ({b}ᶜ : Finset (Fin 3)) = Finset.univ := by
              ext x; simp
            rw [hu, ite_eq_right (Ne.symm hJu), mul_zero]
          · rw [insertSign_compl_singleton, ite_eq_right hbj]; simp
      rw [hL0, hR0]
  · have hI : I = Finset.univ := Finset.eq_univ_of_card I (by rw [Fintype.card_fin]; omega)
    subst hI
    have hL0 : ∑ a : Fin 3, insertSign a Finset.univ * M a b * sl3PolyMat M (insert a Finset.univ) J = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [insertSign]
    have hR0 : ∑ K : Finset (Fin 3),
          sl3PolyMat M Finset.univ K * insertSign b K * (if insert b K = J then 1 else 0) = 0 := by
      simp_rw [sl3PolyMat_univ]
      rw [Finset.sum_eq_single Finset.univ]
      · simp [insertSign]
      · intro K _ hK; simp [hK]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL0, hR0]

variable (A : TracedSuperAlg)

/-- The action on the fields of the doubled theory. -/
def sl3LabelMap (M : Matrix (Fin 3) (Fin 3) ℂ) : DoubledField A → DoubledField A →₀ ℂ
  | .alphaTilde I => ∑ J : Finset (Fin 3), Finsupp.single (.alphaTilde J) (sl3PolyMat M I J)
  | .alpha I => ∑ J : Finset (Fin 3), Finsupp.single (.alpha J) (sl3PolyMat M I J)
  | .higher I k => ∑ J : Finset (Fin 3), Finsupp.single (.higher J k) (sl3PolyMat M I J)
  | .openF a => Finsupp.single (.openF a) 1

/-- This action as a linear map of fields. -/
def sl3LabelEmb (M : Matrix (Fin 3) (Fin 3) ℂ) :
    JetEmbedding (doubledOdd A) (doubledOdd A) 3 :=
  labelMixEmbedding (doubledOdd A) 3 (sl3LabelMap A M) (by
    intro i j hne
    cases i with
    | alphaTilde I =>
      cases j with
      | alphaTilde J =>
        have hnz : sl3PolyMat M I J ≠ 0 := by
          intro h0; apply hne
          simp only [sl3LabelMap, Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun K _ => by
            by_cases hKJ : K = J
            · subst hKJ; simp [h0]
            · simp [hKJ]
        simp [doubledOdd, sl3PolyMat_card_eq hnz]
      | _ =>
        exfalso; apply hne; simp [sl3LabelMap, Finsupp.finsetSum_apply]
    | alpha I =>
      cases j with
      | alpha J =>
        have hnz : sl3PolyMat M I J ≠ 0 := by
          intro h0; apply hne
          simp only [sl3LabelMap, Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun K _ => by
            by_cases hKJ : K = J
            · subst hKJ; simp [h0]
            · simp [hKJ]
        simp [doubledOdd, sl3PolyMat_card_eq hnz]
      | _ =>
        exfalso; apply hne; simp [sl3LabelMap, Finsupp.finsetSum_apply]
    | higher I k =>
      cases j with
      | higher J l =>
        have hkl : k = l := by
          by_contra hne_kl; apply hne
          simp only [sl3LabelMap, Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun K _ => by simp [hne_kl]
        subst hkl
        have hnz : sl3PolyMat M I J ≠ 0 := by
          intro h0; apply hne
          simp only [sl3LabelMap, Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun K _ => by
            by_cases hKJ : K = J
            · subst hKJ; simp [h0]
            · simp [hKJ]
        simp [doubledOdd, sl3PolyMat_card_eq hnz]
      | _ =>
        exfalso; apply hne; simp [sl3LabelMap, Finsupp.finsetSum_apply]
    | openF a =>
      cases j with
      | openF b =>
        have hab : a = b := by
          by_contra hne_ab; apply hne; simp [sl3LabelMap, hne_ab]
        subst hab; rfl
      | _ => exfalso; apply hne; simp [sl3LabelMap])

/-- **A matrix of determinant one** as a symmetry of the doubled theory. -/
def sl3FieldSymmetry (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1) :
    FieldSymmetry (doubledPairing A) where
  A := M
  detUnit := by rw [hdet]; exact isUnit_one
  E := sl3LabelEmb A M
  pair_pres i j := by
    refine labelMixEmbedding_effPair (doubledPairing A) (sl3LabelMap A M) _ ?_ i j
    intro a b
    have hsum_single : ∀ {α : Type} [DecidableEq α] {N : Type} [AddCommMonoid N]
        (s : Finset (Finset (Fin 3))) (f : Finset (Fin 3) → α) (c : Finset (Fin 3) → ℂ)
        (g : α → ℂ → N) (hg0 : ∀ x, g x 0 = 0)
        (hgadd : ∀ x u v, g x (u + v) = g x u + g x v),
        (∑ K ∈ s, Finsupp.single (f K) (c K)).sum g = ∑ K ∈ s, g (f K) (c K) := by
      intro α _ N _ s f c g hg0 hgadd
      rw [finset_sum_finsupp_sum _ _ _ hg0 hgadd]
      refine Finset.sum_congr rfl fun K _ => Finsupp.sum_single_index (hg0 _)
    cases a with
    | alphaTilde I =>
      cases b with
      | alpha J =>
        dsimp only [sl3LabelMap]
        rw [hsum_single _ _ _ _ (fun _ => by simp)
          (fun _ _ _ => by simp [add_mul, Finsupp.sum, Finset.sum_add_distrib])]
        have hinner : ∀ I' : Finset (Fin 3),
            (∑ J' : Finset (Fin 3), Finsupp.single (DoubledField.alpha J') (sl3PolyMat M J J')).sum
              (fun b₁ v => sl3PolyMat M I I' * v * (doubledPairing A).pair (.alphaTilde I') b₁) =
            ∑ J' : Finset (Fin 3), sl3PolyMat M I I' * sl3PolyMat M J J' *
              (doubledPairing A).pair (.alphaTilde I') (.alpha J') := fun I' =>
          hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])
        simp_rw [hinner]
        exact sl3PolyMat_shuffleSign M hdet I J
      | alphaTilde J =>
        dsimp only [sl3LabelMap]
        rw [hsum_single _ _ _ _ (fun _ => by simp)
          (fun _ _ _ => by simp [add_mul, Finsupp.sum, Finset.sum_add_distrib])]
        refine Finset.sum_eq_zero fun I' _ => ?_
        rw [hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
        exact Finset.sum_eq_zero fun J' _ => by simp [doubledPairing, doubledPair]
      | higher J k =>
        dsimp only [sl3LabelMap]
        rw [hsum_single _ _ _ _ (fun _ => by simp)
          (fun _ _ _ => by simp [add_mul, Finsupp.sum, Finset.sum_add_distrib])]
        refine Finset.sum_eq_zero fun I' _ => ?_
        rw [hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
        exact Finset.sum_eq_zero fun J' _ => by simp [doubledPairing, doubledPair]
      | openF b =>
        dsimp only [sl3LabelMap]
        rw [hsum_single _ _ _ _ (fun _ => by simp)
          (fun _ _ _ => by simp [add_mul, Finsupp.sum, Finset.sum_add_distrib])]
        exact Finset.sum_eq_zero fun I' _ => by
          rw [Finsupp.sum_single_index (by simp)]; simp [doubledPairing, doubledPair]
    | alpha J =>
      cases b with
      | alphaTilde I =>
        dsimp only [sl3LabelMap]
        rw [hsum_single _ _ _ _ (fun _ => by simp)
          (fun _ _ _ => by simp [add_mul, Finsupp.sum, Finset.sum_add_distrib])]
        have hinner : ∀ J' : Finset (Fin 3),
            (∑ I' : Finset (Fin 3), Finsupp.single (DoubledField.alphaTilde I') (sl3PolyMat M I I')).sum
              (fun b₁ v => sl3PolyMat M J J' * v * (doubledPairing A).pair (.alpha J') b₁) =
            ∑ I' : Finset (Fin 3), sl3PolyMat M J J' * sl3PolyMat M I I' *
              (doubledPairing A).pair (.alpha J') (.alphaTilde I') := fun J' =>
          hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])
        simp_rw [hinner]
        change ∑ J' : Finset (Fin 3), ∑ I' : Finset (Fin 3),
            sl3PolyMat M J J' * sl3PolyMat M I I' *
              (-exchange (doubledOdd A) (.alphaTilde I') (.alpha J') * shuffleSign I' J') =
          -exchange (doubledOdd A) (.alphaTilde I) (.alpha J) * shuffleSign I J
        have hconst : ∀ I' J' : Finset (Fin 3),
            sl3PolyMat M J J' * sl3PolyMat M I I' *
              (-exchange (doubledOdd A) (.alphaTilde I') (.alpha J') * shuffleSign I' J') =
            (-exchange (doubledOdd A) (.alphaTilde I) (.alpha J)) *
              (sl3PolyMat M I I' * sl3PolyMat M J J' * shuffleSign I' J') := fun I' J' => by
          by_cases h1 : sl3PolyMat M J J' = 0
          · simp [h1]
          · by_cases h2 : sl3PolyMat M I I' = 0
            · simp [h2]
            · have hc1 := sl3PolyMat_card_eq h1
              have hc2 := sl3PolyMat_card_eq h2
              have hex : exchange (doubledOdd A) (.alphaTilde I') (.alpha J') =
                  exchange (doubledOdd A) (.alphaTilde I) (.alpha J) := by
                simp [exchange, doubledOdd, hc1, hc2]
              rw [hex]; ring
        simp_rw [hconst, ← Finset.mul_sum]
        rw [Finset.sum_comm, sl3PolyMat_shuffleSign M hdet I J]
      | alpha I =>
        dsimp only [sl3LabelMap]
        rw [hsum_single _ _ _ _ (fun _ => by simp)
          (fun _ _ _ => by simp [add_mul, Finsupp.sum, Finset.sum_add_distrib])]
        refine Finset.sum_eq_zero fun J' _ => ?_
        rw [hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
        exact Finset.sum_eq_zero fun I' _ => by simp [doubledPairing, doubledPair]
      | higher I k =>
        dsimp only [sl3LabelMap]
        rw [hsum_single _ _ _ _ (fun _ => by simp)
          (fun _ _ _ => by simp [add_mul, Finsupp.sum, Finset.sum_add_distrib])]
        refine Finset.sum_eq_zero fun J' _ => ?_
        rw [hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
        exact Finset.sum_eq_zero fun I' _ => by simp [doubledPairing, doubledPair]
      | openF b =>
        dsimp only [sl3LabelMap]
        rw [hsum_single _ _ _ _ (fun _ => by simp)
          (fun _ _ _ => by simp [add_mul, Finsupp.sum, Finset.sum_add_distrib])]
        exact Finset.sum_eq_zero fun J' _ => by
          rw [Finsupp.sum_single_index (by simp)]; simp [doubledPairing, doubledPair]
    | higher I k =>
      dsimp only [sl3LabelMap]
      rw [hsum_single _ _ _ _ (fun _ => by simp)
        (fun _ _ _ => by simp [add_mul, Finsupp.sum, Finset.sum_add_distrib])]
      refine Finset.sum_eq_zero fun I' _ => ?_
      cases b with
      | openF b =>
        rw [Finsupp.sum_single_index (by simp)]; simp [doubledPairing, doubledPair]
      | alphaTilde J =>
        rw [hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
        exact Finset.sum_eq_zero fun J' _ => by simp [doubledPairing, doubledPair]
      | alpha J =>
        rw [hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
        exact Finset.sum_eq_zero fun J' _ => by simp [doubledPairing, doubledPair]
      | higher J l =>
        rw [hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
        exact Finset.sum_eq_zero fun J' _ => by simp [doubledPairing, doubledPair]
    | openF a =>
      dsimp only [sl3LabelMap]
      rw [Finsupp.sum_single_index (by simp)]
      cases b with
      | openF b =>
        rw [Finsupp.sum_single_index (by simp)]; simp [doubledPairing, doubledPair]
      | alphaTilde J =>
        rw [hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
        exact Finset.sum_eq_zero fun J' _ => by simp [doubledPairing, doubledPair]
      | alpha J =>
        rw [hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
        exact Finset.sum_eq_zero fun J' _ => by simp [doubledPairing, doubledPair]
      | higher J l =>
        rw [hsum_single _ _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
        exact Finset.sum_eq_zero fun J' _ => by simp [doubledPairing, doubledPair]

/-- The action on the fields of BCOV theory. -/
def sl3PhysLabelMap (M : Matrix (Fin 3) (Fin 3) ℂ) : BCOVField A → BCOVField A →₀ ℂ
  | .closed I k => ∑ J : Finset (Fin 3), Finsupp.single (.closed J k) (sl3PolyMat M I J)
  | .openF a => Finsupp.single (.openF a) 1

def sl3PhysLabelEmb (M : Matrix (Fin 3) (Fin 3) ℂ) :
    JetEmbedding (bcovOdd A) (bcovOdd A) 3 :=
  labelMixEmbedding (bcovOdd A) 3 (sl3PhysLabelMap A M) (by
    intro i j hne
    cases i with
    | closed I k =>
      cases j with
      | closed J l =>
        have hkl : k = l := by
          by_contra hne_kl; apply hne
          simp only [sl3PhysLabelMap, Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun K _ => by simp [hne_kl]
        subst hkl
        have hnz : sl3PolyMat M I J ≠ 0 := by
          intro h0; apply hne
          simp only [sl3PhysLabelMap, Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun K _ => by
            by_cases hKJ : K = J
            · subst hKJ; simp [h0]
            · simp [hKJ]
        simp [bcovOdd, sl3PolyMat_card_eq hnz]
      | openF b => exfalso; apply hne; simp [sl3PhysLabelMap, Finsupp.finsetSum_apply]
    | openF a =>
      cases j with
      | openF b =>
        have hab : a = b := by by_contra h; apply hne; simp [sl3PhysLabelMap, h]
        subst hab; rfl
      | closed J l => exfalso; apply hne; simp [sl3PhysLabelMap])

/-- The action on polynomials and on local functionals. -/
def sl3PhysAlg (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Alg (bcovOdd A) 3 →ₐ[ℂ] Alg (bcovOdd A) 3 :=
  (glAlg (bcovOdd A) M).comp (sl3PhysLabelEmb A M).algMap

def sl3PhysIn (M : Matrix (Fin 3) (Fin 3) ℂ) :
    In (bcovOdd A) 3 →ₗ[ℂ] In (bcovOdd A) 3 :=
  (glIn (bcovOdd A) M).comp (sl3PhysLabelEmb A M).inMap

private theorem sl3LabelEmb_alphaTilde (M : Matrix (Fin 3) (Fin 3) ℂ) (I : Finset (Fin 3)) :
    (sl3LabelEmb A M).algMap (jet (doubledOdd A) (.alphaTilde I) 0) =
      ∑ J : Finset (Fin 3), sl3PolyMat M I J • jet (doubledOdd A) (.alphaTilde J) 0 := by
  rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
    one_apply_eq_self, JetEmbedding.genImg]
  change ((sl3LabelMap A M (.alphaTilde I)).mapRange MvPolynomial.C (map_zero _)).sum
    (fun k P => polyDeriv (doubledOdd A) P (jet (doubledOdd A) k 0)) = _
  rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
  dsimp only [sl3LabelMap]
  rw [finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add])]
  refine Finset.sum_congr rfl fun J _ => by rw [Finsupp.sum_single_index (by simp), polyDeriv_C]

private theorem sl3LabelEmb_alpha (M : Matrix (Fin 3) (Fin 3) ℂ) (I : Finset (Fin 3)) :
    (sl3LabelEmb A M).algMap (jet (doubledOdd A) (.alpha I) 0) =
      ∑ J : Finset (Fin 3), sl3PolyMat M I J • jet (doubledOdd A) (.alpha J) 0 := by
  rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
    one_apply_eq_self, JetEmbedding.genImg]
  change ((sl3LabelMap A M (.alpha I)).mapRange MvPolynomial.C (map_zero _)).sum
    (fun k P => polyDeriv (doubledOdd A) P (jet (doubledOdd A) k 0)) = _
  rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
  dsimp only [sl3LabelMap]
  rw [finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add])]
  refine Finset.sum_congr rfl fun J _ => by rw [Finsupp.sum_single_index (by simp), polyDeriv_C]

private theorem sl3LabelEmb_higher (M : Matrix (Fin 3) (Fin 3) ℂ) (I : Finset (Fin 3)) (k : ℕ) :
    (sl3LabelEmb A M).algMap (jet (doubledOdd A) (.higher I k) 0) =
      ∑ J : Finset (Fin 3), sl3PolyMat M I J • jet (doubledOdd A) (.higher J k) 0 := by
  rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
    one_apply_eq_self, JetEmbedding.genImg]
  change ((sl3LabelMap A M (.higher I k)).mapRange MvPolynomial.C (map_zero _)).sum
    (fun k P => polyDeriv (doubledOdd A) P (jet (doubledOdd A) k 0)) = _
  rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
  dsimp only [sl3LabelMap]
  rw [finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add])]
  refine Finset.sum_congr rfl fun J _ => by rw [Finsupp.sum_single_index (by simp), polyDeriv_C]

private theorem sl3LabelEmb_openF (M : Matrix (Fin 3) (Fin 3) ℂ) (a : A.Index) :
    (sl3LabelEmb A M).algMap (jet (doubledOdd A) (.openF a) 0) =
      jet (doubledOdd A) (.openF a) 0 := by
  rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
    one_apply_eq_self, JetEmbedding.genImg]
  change ((sl3LabelMap A M (.openF a)).mapRange MvPolynomial.C (map_zero _)).sum
    (fun k P => polyDeriv (doubledOdd A) P (jet (doubledOdd A) k 0)) = _
  rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
  simp [sl3LabelMap, Finsupp.sum_single_index]

private theorem sl3PhysLabelEmb_closed (M : Matrix (Fin 3) (Fin 3) ℂ) (I : Finset (Fin 3)) (k : ℕ) :
    (sl3PhysLabelEmb A M).algMap (jet (bcovOdd A) (.closed I k) 0) =
      ∑ J : Finset (Fin 3), sl3PolyMat M I J • jet (bcovOdd A) (.closed J k) 0 := by
  rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
    one_apply_eq_self, JetEmbedding.genImg]
  change ((sl3PhysLabelMap A M (.closed I k)).mapRange MvPolynomial.C (map_zero _)).sum
    (fun k P => polyDeriv (bcovOdd A) P (jet (bcovOdd A) k 0)) = _
  rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
  dsimp only [sl3PhysLabelMap]
  rw [finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add])]
  refine Finset.sum_congr rfl fun J _ => by rw [Finsupp.sum_single_index (by simp), polyDeriv_C]

private theorem sl3PhysLabelEmb_openF (M : Matrix (Fin 3) (Fin 3) ℂ) (a : A.Index) :
    (sl3PhysLabelEmb A M).algMap (jet (bcovOdd A) (.openF a) 0) =
      jet (bcovOdd A) (.openF a) 0 := by
  rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
    one_apply_eq_self, JetEmbedding.genImg]
  change ((sl3PhysLabelMap A M (.openF a)).mapRange MvPolynomial.C (map_zero _)).sum
    (fun k P => polyDeriv (bcovOdd A) P (jet (bcovOdd A) k 0)) = _
  rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
  simp [sl3PhysLabelMap, Finsupp.sum_single_index]

theorem sl3PhysAlg_deriv (M : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 3) (x : Alg (bcovOdd A) 3) :
    sl3PhysAlg A M ((derivatives (bcovOdd A) 3).D a x) =
      ∑ b : Fin 3, M a b • (derivatives (bcovOdd A) 3).D b (sl3PhysAlg A M x) := by
  simp only [sl3PhysAlg, AlgHom.comp_apply, JetEmbedding.algMap_deriv, glAlg_deriv]

theorem sl3PhysAlg_tDivAlg (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1)
    (x : Alg (bcovOdd A) 3) :
    sl3PhysAlg A M (tDivAlg A x) = tDivAlg A (sl3PhysAlg A M x) := by
  induction x using Operator.induction (bcovOdd A) with
  | c z =>
    rw [AlgHom.commutes]
    change sl3PhysAlg A M ((tDivDeriv A).toAlg (algebraMap ℂ _ z)) =
      (tDivDeriv A).toAlg (algebraMap ℂ _ z)
    rw [(tDivDeriv A).toAlg_scalar, map_zero]
  | j i p =>
    induction hn : jetOrder p generalizing p with
    | zero =>
      have hp0 : p = 0 := eq_zero_of_jetOrder_eq_zero hn
      subst hp0
      cases i with
      | openF a =>
        simp only [sl3PhysAlg, AlgHom.comp_apply, sl3PhysLabelEmb_openF, glAlg_jet_zero,
          tDivAlg_open, map_zero]
      | closed I k =>
        cases k with
        | zero =>
          simp only [sl3PhysAlg, AlgHom.comp_apply, sl3PhysLabelEmb_closed, map_sum, map_smul,
            glAlg_jet_zero, tDivAlg_closed_zero, smul_zero, Finset.sum_const_zero, map_zero]
        | succ k =>
          rw [tDivAlg_closed_succ, map_sum]
          have hL : ∑ a : Fin 3, sl3PhysAlg A M (insertSign a I •
                (derivatives (bcovOdd A) 3).D a (jet (bcovOdd A) (.closed (insert a I) k) 0)) =
              ∑ b : Fin 3, ∑ J : Finset (Fin 3),
                (∑ a : Fin 3, insertSign a I * M a b * sl3PolyMat M (insert a I) J) •
                  (derivatives (bcovOdd A) 3).D b (jet (bcovOdd A) (.closed J k) 0) := by
            have hpt : ∀ a : Fin 3,
                sl3PhysAlg A M (insertSign a I •
                  (derivatives (bcovOdd A) 3).D a (jet (bcovOdd A) (.closed (insert a I) k) 0)) =
                ∑ b : Fin 3, ∑ J : Finset (Fin 3),
                  (insertSign a I * M a b * sl3PolyMat M (insert a I) J) •
                    (derivatives (bcovOdd A) 3).D b (jet (bcovOdd A) (.closed J k) 0) := fun a => by
              rw [map_smul, sl3PhysAlg_deriv, Finset.smul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp only [sl3PhysAlg, AlgHom.comp_apply, sl3PhysLabelEmb_closed, map_sum, map_smul,
                glAlg_jet_zero, Finset.smul_sum, smul_smul]
              refine Finset.sum_congr rfl fun J _ => by congr 1; ring
            simp_rw [hpt]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun J _ => by rw [Finset.sum_smul]
          have hR : tDivAlg A (sl3PhysAlg A M (jet (bcovOdd A) (.closed I (k + 1)) 0)) =
              ∑ b : Fin 3, ∑ J : Finset (Fin 3),
                (∑ K : Finset (Fin 3),
                  sl3PolyMat M I K * insertSign b K * (if insert b K = J then 1 else 0)) •
                  (derivatives (bcovOdd A) 3).D b (jet (bcovOdd A) (.closed J k) 0) := by
            simp only [sl3PhysAlg, AlgHom.comp_apply, sl3PhysLabelEmb_closed, map_sum, map_smul,
              glAlg_jet_zero, tDivAlg_closed_succ, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp_rw [Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun K _ => ?_
            rw [Finset.sum_eq_single (insert b K)]
            · simp
            · intro J _ hJ; simp [Ne.symm hJ]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hL, hR]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun J _ => ?_
          rw [sl3PolyMat_div_intertwine M hdet I J b]
    | succ n ih =>
      have hex : ∃ a : Fin 3, 0 < p a := by
        by_contra h
        push Not at h
        have h0 : jetOrder p = 0 := Finset.sum_eq_zero fun c _ => Nat.le_zero.mp (h c)
        omega
      obtain ⟨a, ha⟩ := hex
      let q : Fin 3 → ℕ := Function.update p a (p a - 1)
      have hpq : p = q + Pi.single a 1 := by
        funext c
        simp only [Pi.add_apply, q]
        by_cases hc : c = a
        · subst hc; simp [Pi.single_eq_same]; omega
        · simp [Function.update_of_ne hc, Pi.single_eq_of_ne hc]
      have hqord : jetOrder q = n := by
        have h1 : jetOrder p = jetOrder q + 1 := by rw [hpq, jetOrder_add, jetOrder_single]
        omega
      have hstep : jet (bcovOdd A) i p = (derivatives (bcovOdd A) 3).D a (jet (bcovOdd A) i q) := by
        rw [hpq, ← step]
      rw [hstep, tDivAlg_deriv, sl3PhysAlg_deriv, sl3PhysAlg_deriv, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, tDivAlg_deriv, ih q hqord]
  | mul x y hx hy =>
    have hleib : ∀ u v : Alg (bcovOdd A) 3,
        tDivAlg A (u * v) = tDivAlg A u * v + reflectFields (bcovOdd A) 3 u * tDivAlg A v :=
      fun u v => (tDivDeriv A).toAlg_mul u v
    have href : reflectFields (bcovOdd A) 3 (sl3PhysAlg A M x) =
        sl3PhysAlg A M (reflectFields (bcovOdd A) 3 x) := by
      simp only [sl3PhysAlg, AlgHom.comp_apply, glAlg_reflect, JetEmbedding.algMap_reflect]
    rw [hleib, map_add, map_mul, map_mul, hx, hy, ← href, map_mul, hleib]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem sl3PhysIn_tDivIn (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1)
    (x : In (bcovOdd A) 3) :
    sl3PhysIn A M (tDivIn A x) = tDivIn A (sl3PhysIn A M x) := by
  obtain ⟨y, rfl⟩ := (totalsOp (bcovOdd A) 3).mkQ_surjective x
  change (totalsOp (bcovOdd A) 3).mkQ
      (glOp (bcovOdd A) M ((sl3PhysLabelEmb A M).opMap ((tDivDeriv A).toOp y))) =
    (totalsOp (bcovOdd A) 3).mkQ
      ((tDivDeriv A).toOp (glOp (bcovOdd A) M ((sl3PhysLabelEmb A M).opMap y)))
  congr 1; apply Subtype.ext
  exact sl3PhysAlg_tDivAlg A M hdet y.val

theorem sl3Sym_algMap (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1) (x : Alg (bcovOdd A) 3) :
    glAlg (doubledOdd A) M ((sl3LabelEmb A M).algMap ((bcovEmbedding A).algMap x)) =
      (bcovEmbedding A).algMap (sl3PhysAlg A M x) := by
  have hcomp : ((glAlg (doubledOdd A) M).comp
      ((sl3LabelEmb A M).algMap.comp (bcovEmbedding A).algMap)) =
      (bcovEmbedding A).algMap.comp (sl3PhysAlg A M) := by
    apply algHom_ext_jet
    intro i p
    simp only [AlgHom.comp_apply]
    induction hn : jetOrder p generalizing p with
    | zero =>
      have hp0 : p = 0 := eq_zero_of_jetOrder_eq_zero hn
      subst hp0
      cases i with
      | openF a =>
        have h1 : (bcovEmbedding A).algMap (jet (bcovOdd A) (.openF a) 0) =
            jet (doubledOdd A) (.openF a) 0 := by
          rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
            one_apply_eq_self, JetEmbedding.genImg]
          simp [bcovEmbedding, bcovEmbedCoeff, Finsupp.sum_single_index]
        simp only [sl3PhysAlg, AlgHom.comp_apply, sl3PhysLabelEmb_openF, glAlg_jet_zero,
          h1, sl3LabelEmb_openF]
      | closed I k =>
        cases k with
        | zero =>
          have hbe : ∀ K : Finset (Fin 3),
              (bcovEmbedding A).algMap (jet (bcovOdd A) (.closed K 0) 0) =
                jet (doubledOdd A) (.alphaTilde K) 0 +
                  ∑ a : Fin 3, ((2 : ℂ)⁻¹ * insertSign a K) •
                    (derivatives (doubledOdd A) 3).D a
                      (jet (doubledOdd A) (.alpha (insert a K)) 0) := fun K => by
            rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
              one_apply_eq_self, JetEmbedding.genImg]
            dsimp only [bcovEmbedding, bcovEmbedCoeff]
            rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add]),
              Finsupp.sum_single_index (by simp), map_one, one_apply_eq_self,
              finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add])]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finsupp.sum_single_index (by simp), map_mul, mul_apply_eq_comp, polyDeriv_X,
              polyDeriv_C]
          rw [hbe I]
          simp only [sl3PhysAlg, AlgHom.comp_apply, sl3PhysLabelEmb_closed, map_add, map_sum,
            map_smul, glAlg_jet_zero, sl3LabelEmb_alphaTilde, hbe, smul_add,
            Finset.sum_add_distrib]
          congr 1
          have hL : ∑ a : Fin 3, ((2 : ℂ)⁻¹ * insertSign a I) •
                glAlg (doubledOdd A) M ((sl3LabelEmb A M).algMap
                  ((derivatives (doubledOdd A) 3).D a
                    (jet (doubledOdd A) (.alpha (insert a I)) 0))) =
              ∑ b : Fin 3, ∑ J : Finset (Fin 3),
                ((2 : ℂ)⁻¹ * ∑ a : Fin 3, insertSign a I * M a b * sl3PolyMat M (insert a I) J) •
                  (derivatives (doubledOdd A) 3).D b (jet (doubledOdd A) (.alpha J) 0) := by
            have hpt : ∀ a : Fin 3,
                ((2 : ℂ)⁻¹ * insertSign a I) •
                  glAlg (doubledOdd A) M ((sl3LabelEmb A M).algMap
                    ((derivatives (doubledOdd A) 3).D a
                      (jet (doubledOdd A) (.alpha (insert a I)) 0))) =
                ∑ b : Fin 3, ∑ J : Finset (Fin 3),
                  ((2 : ℂ)⁻¹ * (insertSign a I * M a b * sl3PolyMat M (insert a I) J)) •
                    (derivatives (doubledOdd A) 3).D b (jet (doubledOdd A) (.alpha J) 0) := fun a => by
              rw [JetEmbedding.algMap_deriv, glAlg_deriv, Finset.smul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [sl3LabelEmb_alpha, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun J _ => ?_
              rw [map_smul, glAlg_jet_zero, map_smul, smul_smul, smul_smul]
              congr 1; ring
            simp_rw [hpt]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun J _ => by rw [Finset.mul_sum, Finset.sum_smul]
          have hR : ∑ K : Finset (Fin 3), sl3PolyMat M I K •
                ∑ b : Fin 3, ((2 : ℂ)⁻¹ * insertSign b K) •
                  (derivatives (doubledOdd A) 3).D b
                    (jet (doubledOdd A) (.alpha (insert b K)) 0) =
              ∑ b : Fin 3, ∑ J : Finset (Fin 3),
                ((2 : ℂ)⁻¹ * ∑ K : Finset (Fin 3),
                  sl3PolyMat M I K * insertSign b K * (if insert b K = J then 1 else 0)) •
                  (derivatives (doubledOdd A) 3).D b (jet (doubledOdd A) (.alpha J) 0) := by
            simp_rw [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun K _ => ?_
            rw [Finset.sum_eq_single (insert b K)]
            · simp only [↓reduceIte, mul_one]; congr 1; ring
            · intro J _ hJ; simp [Ne.symm hJ]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hL, hR]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun J _ => ?_
          rw [sl3PolyMat_div_intertwine M hdet I J b]
        | succ k =>
          have h1 : ∀ K : Finset (Fin 3),
              (bcovEmbedding A).algMap (jet (bcovOdd A) (.closed K (k + 1)) 0) =
                jet (doubledOdd A) (.higher K k) 0 := fun K => by
            rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
              one_apply_eq_self, JetEmbedding.genImg]
            simp [bcovEmbedding, bcovEmbedCoeff, Finsupp.sum_single_index]
          simp only [sl3PhysAlg, AlgHom.comp_apply, sl3PhysLabelEmb_closed, map_sum, map_smul,
            glAlg_jet_zero, h1, sl3LabelEmb_higher]
    | succ n ih =>
      have hex : ∃ a : Fin 3, 0 < p a := by
        by_contra h
        push Not at h
        have h0 : jetOrder p = 0 := Finset.sum_eq_zero fun c _ => Nat.le_zero.mp (h c)
        omega
      obtain ⟨a, ha⟩ := hex
      let q : Fin 3 → ℕ := Function.update p a (p a - 1)
      have hpq : p = q + Pi.single a 1 := by
        funext c
        simp only [Pi.add_apply, q]
        by_cases hc : c = a
        · subst hc; simp [Pi.single_eq_same]; omega
        · simp [Function.update_of_ne hc, Pi.single_eq_of_ne hc]
      have hqord : jetOrder q = n := by
        have h1 : jetOrder p = jetOrder q + 1 := by rw [hpq, jetOrder_add, jetOrder_single]
        omega
      have hstep : jet (bcovOdd A) i p = (derivatives (bcovOdd A) 3).D a (jet (bcovOdd A) i q) := by
        rw [hpq, ← step]
      rw [hstep, JetEmbedding.algMap_deriv, JetEmbedding.algMap_deriv, glAlg_deriv,
        sl3PhysAlg_deriv, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, JetEmbedding.algMap_deriv, ih q hqord]
  exact DFunLike.congr_fun hcomp x

theorem sl3Sym_inMap (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1) (x : In (bcovOdd A) 3) :
    (sl3FieldSymmetry A M hdet).symIn ((bcovEmbedding A).inMap x) =
      (bcovEmbedding A).inMap (sl3PhysIn A M x) := by
  obtain ⟨y, rfl⟩ := (totalsOp (bcovOdd A) 3).mkQ_surjective x
  change (totalsOp (doubledOdd A) 3).mkQ
      (glOp (doubledOdd A) M ((sl3LabelEmb A M).opMap ((bcovEmbedding A).opMap y))) =
    (totalsOp (doubledOdd A) 3).mkQ
      ((bcovEmbedding A).opMap (glOp (bcovOdd A) M ((sl3PhysLabelEmb A M).opMap y)))
  congr 1; apply Subtype.ext
  exact sl3Sym_algMap A M hdet y.val

theorem sl3Sym_bcovProjIn (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1)
    (x : In (doubledOdd A) 3) :
    bcovProjIn A ((sl3FieldSymmetry A M hdet).symIn x) = sl3PhysIn A M (bcovProjIn A x) := by
  obtain ⟨y, rfl⟩ := (totalsOp (doubledOdd A) 3).mkQ_surjective x
  change (totalsOp (bcovOdd A) 3).mkQ
      (bcovProjOp A (glOp (doubledOdd A) M ((sl3LabelEmb A M).opMap y))) =
    (totalsOp (bcovOdd A) 3).mkQ
      (glOp (bcovOdd A) M ((sl3PhysLabelEmb A M).opMap (bcovProjOp A y)))
  congr 1; apply Subtype.ext
  change bcovProjAlg A (glAlg (doubledOdd A) M ((sl3LabelEmb A M).algMap y.val)) =
    sl3PhysAlg A M (bcovProjAlg A y.val)
  have hcomp : (bcovProjAlg A).comp ((glAlg (doubledOdd A) M).comp (sl3LabelEmb A M).algMap) =
      (sl3PhysAlg A M).comp (bcovProjAlg A) := by
    apply algHom_ext_jet
    intro i p
    simp only [AlgHom.comp_apply]
    induction hn : jetOrder p generalizing p with
    | zero =>
      have hp0 : p = 0 := eq_zero_of_jetOrder_eq_zero hn
      subst hp0
      cases i with
      | alphaTilde I =>
        rw [sl3LabelEmb_alphaTilde]
        simp [sl3PhysAlg, bcovProjAlg, lift_jet, sl3PhysLabelEmb_closed, glAlg_jet_zero]
      | alpha I =>
        rw [sl3LabelEmb_alpha]
        simp [bcovProjAlg, lift_jet, glAlg_jet_zero]
      | higher I k =>
        rw [sl3LabelEmb_higher]
        simp [sl3PhysAlg, bcovProjAlg, lift_jet, sl3PhysLabelEmb_closed, glAlg_jet_zero]
      | openF a =>
        rw [sl3LabelEmb_openF]
        simp [sl3PhysAlg, bcovProjAlg, lift_jet, sl3PhysLabelEmb_openF, glAlg_jet_zero]
    | succ n ih =>
      have hex : ∃ a : Fin 3, 0 < p a := by
        by_contra h
        push Not at h
        have h0 : jetOrder p = 0 := Finset.sum_eq_zero fun c _ => Nat.le_zero.mp (h c)
        omega
      obtain ⟨a, ha⟩ := hex
      let q : Fin 3 → ℕ := Function.update p a (p a - 1)
      have hpq : p = q + Pi.single a 1 := by
        funext c
        simp only [Pi.add_apply, q]
        by_cases hc : c = a
        · subst hc; simp [Pi.single_eq_same]; omega
        · simp [Function.update_of_ne hc, Pi.single_eq_of_ne hc]
      have hqord : jetOrder q = n := by
        have h1 : jetOrder p = jetOrder q + 1 := by rw [hpq, jetOrder_add, jetOrder_single]
        omega
      have hstep : jet (doubledOdd A) i p =
          (derivatives (doubledOdd A) 3).D a (jet (doubledOdd A) i q) := by
        rw [hpq, ← step]
      rw [hstep, JetEmbedding.algMap_deriv, glAlg_deriv, map_sum, bcovProjAlg_deriv,
        sl3PhysAlg_deriv]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, bcovProjAlg_deriv, ih q hqord]
  exact DFunLike.congr_fun hcomp y.val

theorem sl3Sym_D (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1) (x : In (doubledOdd A) 3) :
    (sl3FieldSymmetry A M hdet).symIn ((bcovMCSystem A).D x) =
      (bcovMCSystem A).D ((sl3FieldSymmetry A M hdet).symIn x) := by
  change (sl3FieldSymmetry A M hdet).symIn
      ((bcovEmbedding A).inMap (tDivIn A (bcovProjIn A x))) =
    (bcovEmbedding A).inMap (tDivIn A (bcovProjIn A ((sl3FieldSymmetry A M hdet).symIn x)))
  rw [sl3Sym_inMap, sl3PhysIn_tDivIn A M hdet, sl3Sym_bcovProjIn]

/-- The action on couplings. -/
def sl3ActSpace {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1) {d : ℕ}
    (g : (doubledPairing A).SpaceAt P d) : (doubledPairing A).SpaceAt P d :=
  (sl3FieldSymmetry A M hdet).actSpace P (AlgHom.id ℂ R) (fun _ h => h) (fun _ => rfl) g

/-- **The master operator commutes with** `SL(3)`. -/
theorem bcov_etaTot_sl3_equivariant {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1)
    (g : (doubledPairing A).SpaceAt P (3 + 0)) :
    ((bcovMCSystem A).etaTot P (sl3ActSpace A P M hdet g)).val =
      ((sl3FieldSymmetry A M hdet).symIn.rTensor R) ((bcovMCSystem A).etaTot P g).val := by
  have hunit_inv : ((sl3FieldSymmetry A M hdet).detUnit.unit⁻¹ : ℂ) = 1 := by
    have h1 : (sl3FieldSymmetry A M hdet).detUnit.unit = 1 :=
      Units.ext (by change M.det = 1; exact hdet)
    rw [h1]; simp
  have hh : (AlgHom.id ℂ R) P.hbar =
      ((sl3FieldSymmetry A M hdet).detUnit.unit⁻¹ : ℂ) • P.hbar := by
    rw [hunit_inv, one_smul]; rfl
  change (bcovMCSystem A).DR R (sl3ActSpace A P M hdet g).val +
      ((doubledPairing A).eta bcov_dim_pos (doubledPairing_compatible A) P
        (sl3ActSpace A P M hdet g)).val =
    ((sl3FieldSymmetry A M hdet).symIn.rTensor R)
      ((bcovMCSystem A).DR R g.val +
        ((doubledPairing A).eta bcov_dim_pos (doubledPairing_compatible A) P g).val)
  unfold sl3ActSpace
  rw [map_add, (sl3FieldSymmetry A M hdet).eta_sym bcov_dim_pos (doubledPairing_compatible A)
    P (AlgHom.id ℂ R) (fun _ h => h) (fun _ => rfl) hh g]
  congr 1
  have hval := (sl3FieldSymmetry A M hdet).actSpace_val P (AlgHom.id ℂ R)
    (fun _ h => h) (fun _ => rfl) g
  rw [hval]
  have hDR : ((bcovMCSystem A).DR R).comp
        (TensorProduct.map (sl3FieldSymmetry A M hdet).symIn (AlgHom.id ℂ R).toLinearMap) =
      ((sl3FieldSymmetry A M hdet).symIn.rTensor R).comp ((bcovMCSystem A).DR R) := by
    refine TensorProduct.ext' fun a r => ?_
    change (bcovMCSystem A).D ((sl3FieldSymmetry A M hdet).symIn a) ⊗ₜ[ℂ] r =
      (sl3FieldSymmetry A M hdet).symIn ((bcovMCSystem A).D a) ⊗ₜ[ℂ] r
    exact congrArg (· ⊗ₜ[ℂ] r) (sl3Sym_D A M hdet a).symm
  exact LinearMap.congr_fun hDR g.val

/-- The value of the master operator on an invariant coupling is invariant. -/
theorem bcov_etaTot_sl3_invariant {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1)
    (g : (doubledPairing A).SpaceAt P (3 + 0))
    (hinv : sl3ActSpace A P M hdet g = g) :
    ((sl3FieldSymmetry A M hdet).symIn.rTensor R) ((bcovMCSystem A).etaTot P g).val =
      ((bcovMCSystem A).etaTot P g).val := by
  rw [← bcov_etaTot_sl3_equivariant A P M hdet g, hinv]

end SL3Symmetry

end BCOV
end

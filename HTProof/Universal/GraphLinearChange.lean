module

public import HTProof.Universal.GraphHolomorphic
public import HTProof.Universal.GraphSeries
public import HTProof.Universal.GraphContract
public import HTProof.Analysis.TopAlternatingMaps
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Linear changes of the holomorphic coordinates in the integrals of graphs

Layer U. For a Laman graph without topological directions let `I(λ; P)` be the integral at the
momenta `λ_v`, with a polynomial `P` in the derivatives along the shifts of the edges. A matrix `A`
which acts on the momenta and on the shifts multiplies the integral by a power of its determinant, one
power for each loop (`Iz_matrix`). The proof is on the level of the integrands: they contain the
one-forms `dy_e^a` in the top degree, on which `A` acts by its determinant.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graph

open MeasureTheory

variable {n m H k : ℕ}

/-! ### The differentials of the positions -/

/-- The differentials: a holomorphic coordinate of a vertex, or a time. -/
def dirEquiv (n m H : ℕ) : (Fin H × Fin n) ⊕ Fin m ≃ GraphDir n m H 0 where
  toFun := Sum.elim (fun p => GraphDir.pos p.2 (Sum.inlₗ p.1)) GraphDir.time
  invFun j := match ofLex j with
    | .inl p => match ofLex (ofLex p).2 with
      | .inl c => .inl (c, (ofLex p).1)
      | .inr b => b.elim0
    | .inr e => .inr e
  left_inv := by rintro (⟨c, v⟩ | e) <;> rfl
  right_inv := by
    refine Lex.rec ?_
    rintro (p | e)
    · refine Lex.rec ?_ p
      rintro ⟨v, c⟩
      refine Lex.rec ?_ c
      rintro (c | b)
      · rfl
      · exact b.elim0
    · rfl

/-- The matrix `A` acts on the holomorphic coordinates of the differentials of all positions, and
the differentials of the times are fixed. -/
def turnDirections (n m : ℕ) (A : Matrix (Fin H) (Fin H) ℂ) :
    (GraphDir n m H 0 → ℂ) →ₗ[ℂ] (GraphDir n m H 0 → ℂ) :=
  let e := LinearEquiv.funCongrLeft ℂ ℂ (dirEquiv n m H)
  e.symm.toLinearMap ∘ₗ Matrix.toLin' (Matrix.fromBlocks
    (Matrix.blockDiagonal fun _ : Fin n => A.transpose) 0 0 (1 : Matrix (Fin m) (Fin m) ℂ)) ∘ₗ
      e.toLinearMap

/-- Its determinant. -/
theorem det_turnDirections (A : Matrix (Fin H) (Fin H) ℂ) :
    LinearMap.det (turnDirections n m A) = A.det ^ n := by
  rw [turnDirections]
  refine (LinearMap.det_conj _ (LinearEquiv.funCongrLeft ℂ ℂ (dirEquiv n m H)).symm).trans ?_
  rw [LinearMap.det_toLin', Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    Matrix.det_blockDiagonal]
  simp

/-- The coordinates of the value. -/
theorem turnDirections_apply (A : Matrix (Fin H) (Fin H) ℂ) (x : GraphDir n m H 0 → ℂ) :
    (∀ v c, turnDirections n m A x (GraphDir.pos v (Sum.inlₗ c)) =
      ∑ d, A d c * x (GraphDir.pos v (Sum.inlₗ d))) ∧
      ∀ e, turnDirections n m A x (GraphDir.time e) = x (GraphDir.time e) := by
  let e := LinearEquiv.funCongrLeft ℂ ℂ (dirEquiv n m H)
  have h (i) : turnDirections n m A x (dirEquiv n m H i) = Matrix.toLin' (Matrix.fromBlocks
      (Matrix.blockDiagonal fun _ : Fin n => A.transpose) 0 0 (1 : Matrix (Fin m) (Fin m) ℂ))
        (e x) i := congrFun (e.apply_symm_apply _) i
  refine ⟨fun v c => ?_, fun j => ?_⟩
  · refine (h (.inl (c, v))).trans ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.blockDiagonal_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Matrix.transpose_apply]
    rfl
  · refine (h (.inr j)).trans ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rfl

/-- The differential of a time is fixed. -/
theorem turnDirections_timeVec (A : Matrix (Fin H) (Fin H) ℂ) (e : Fin m) :
    turnDirections n m A (timeVec e) = timeVec e := by
  obtain ⟨h1, h2⟩ := turnDirections_apply A (timeVec e : GraphDir n m H 0 → ℂ)
  refine (LinearEquiv.funCongrLeft ℂ ℂ (dirEquiv n m H)).injective (funext fun i => ?_)
  rcases i with ⟨c, v⟩ | j
  · refine (h1 v c).trans ?_
    change _ = (timeVec e : GraphDir n m H 0 → ℂ) (GraphDir.pos v (Sum.inlₗ c))
    simp only [timeVec_pos, mul_zero, Finset.sum_const_zero]
  · exact h2 j

/-- **The one-forms `dy_e^a` and a linear change of the currents.** -/
theorem turnDirections_flowForm (G : Graph (n + 1) m) (A : Matrix (Fin H) (Fin H) ℂ)
    (J : Fin m → Fin H → ℂ) (e : Fin m) (c : Fin H) :
    turnDirections n m A (G.flowForm (fun e c => ∑ d, A c d * J e d) (e, c)) =
      ∑ d, A c d • G.flowForm J (e, d) := by
  have h1 : turnDirections n m A (G.posE e (Sum.inl c)) = ∑ d, A c d • G.posE e (Sum.inl d) := by
    obtain ⟨h1, h2⟩ := turnDirections_apply A (G.posE e (Sum.inl c) : GraphDir n m H 0 → ℂ)
    refine (LinearEquiv.funCongrLeft ℂ ℂ (dirEquiv n m H)).injective (funext fun i => ?_)
    rcases i with ⟨a, v⟩ | j
    · refine (h1 v a).trans ?_
      change _ = (∑ d, A c d • G.posE e (Sum.inl d)) (GraphDir.pos v (Sum.inlₗ a))
      simp only [Finset.sum_apply, Pi.smul_apply, posE_pos, smul_eq_mul]
      rw [Finset.sum_eq_single c, Finset.sum_eq_single a]
      · simp
      · intro d _ hd
        rw [ite_eq_right, mul_zero]
        exact fun h => hd (Sum.inl_injective h)
      · simp
      · intro d _ hd
        rw [ite_eq_right, mul_zero]
        exact fun h => hd (Sum.inl_injective h).symm
      · simp
    · refine (h2 j).trans ?_
      change _ = (∑ d, A c d • G.posE e (Sum.inl d)) (GraphDir.time j)
      have h3 (d : Fin H) : (G.posE e (Sum.inl d) : GraphDir n m H 0 → ℂ) (GraphDir.time j) = 0 := by
        simp [posE, posVec, GraphDir.pos, GraphDir.time]
      simp only [Finset.sum_apply, Pi.smul_apply, h3, smul_zero, Finset.sum_const_zero]
  rw [flowForm, map_sub, map_smul, h1, turnDirections_timeVec, Finset.sum_smul]
  simp only [flowForm, smul_sub, Finset.sum_sub_distrib, smul_smul]

/-! ### The product of the one-forms -/

/-- The coefficient of all `dt_e` in `dt_(e₀)` times the product of the one-forms `dy_e^a`,
integrated over the differentials of the positions. -/
def flowCoefficient (G : Graph (n + 1) m) (e₀ : Fin m) (J : Fin m → Fin H → ℂ) : ℂ :=
  Grassmann.coeff Finset.univ (Grassmann.θ e₀ * fibreMap n m H 0 ((holSlots m H).map fun p =>
    ExteriorAlgebra.ι ℂ (G.flowForm J p)).prod)

/-- **A linear change of the currents** multiplies the coefficient by a power of the determinant, if
the number of the one-forms is that of the differentials without `dt_(e₀)`. -/
theorem flowCoefficient_matrix (G : Graph (n + 1) m) (hN : H * n + m = H * m + 1) (e₀ : Fin m)
    (A : Matrix (Fin H) (Fin H) ℂ) (J : Fin m → Fin H → ℂ) :
    A.det ^ n * G.flowCoefficient e₀ (fun e c => ∑ d, A c d * J e d) =
      A.det ^ m * G.flowCoefficient e₀ J := by
  classical
  have hn : (holSlots m H).Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  -- the one-forms and `dt_(e₀)` as arguments of an alternating map of the top degree
  let l : List (Option (Fin m × Fin H)) := none :: (holSlots m H).map some
  have hl : l.Nodup := List.nodup_cons.mpr ⟨by simp, hn.map (Option.some_injective _)⟩
  have hm (i) : i ∈ l := by
    cases i with
    | none => exact List.mem_cons_self
    | some p => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_holSlots p))
  let F := listProduct (V := GraphDir n m H 0 → ℂ) l hl hm
    (Grassmann.coeff Finset.univ ∘ₗ fibreMap n m H 0)
  let v (J : Fin m → Fin H → ℂ) (i : Option (Fin m × Fin H)) : GraphDir n m H 0 → ℂ :=
    i.elim (timeVec e₀) (G.flowForm J)
  have hF (J) : F (v J) = (-1 : ℂ) ^ ((H + 0) * n) * G.flowCoefficient e₀ J := by
    have h1 (η : Grassmann (GraphDir n m H 0)) :
        fibreMap n m H 0 (Grassmann.θ (GraphDir.time e₀) * η) =
          (-1 : ℂ) ^ ((H + 0) * n) • (Grassmann.θ e₀ * fibreMap n m H 0 η) := by
      rw [fibreMap_apply, fibreMap_apply, Grassmann.berezin_θ_mul _ _ (time_notMem_posList e₀),
        posList_length, map_smul, map_mul, timePart_θ_time, mul_smul_comm, smul_comm]
    have h2 : (l.map fun i => ExteriorAlgebra.ι ℂ (v J i)).prod =
        Grassmann.θ (GraphDir.time e₀) * ((holSlots m H).map fun p =>
          ExteriorAlgebra.ι ℂ (G.flowForm J p)).prod := by
      rw [List.map_cons, List.prod_cons, List.map_map]
      rfl
    rw [listProduct_apply, h2, LinearMap.comp_apply, h1, map_smul, smul_eq_mul]
    rfl
  have hb : Fintype.card (Option (Fin m × Fin H)) = Fintype.card (GraphDir n m H 0) := by
    rw [Fintype.card_option, ← Fintype.card_congr (dirEquiv n m H)]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
    rw [hN, mul_comm]
  let b := (Pi.basisFun ℂ (GraphDir n m H 0)).reindex (Fintype.equivOfCardEq hb).symm
  -- the matrix which acts on the one-forms
  let B : Matrix (Option (Fin m × Fin H)) (Option (Fin m × Fin H)) ℂ := fun i j =>
    i.elim (j.elim 1 fun _ => 0) fun p => j.elim 0 fun q => if p.1 = q.1 then A p.2 q.2 else 0
  have h1 : turnDirections n m A ∘ v (fun e c => ∑ d, A c d * J e d) =
      fun i => ∑ j, B i j • v J j := by
    funext i
    cases i with
    | none =>
      rw [Function.comp_apply, Fintype.sum_option]
      simp only [v, B, Option.elim_none, Option.elim_some, one_smul, zero_smul,
        Finset.sum_const_zero, add_zero, turnDirections_timeVec]
    | some p =>
      obtain ⟨e, c⟩ := p
      rw [Function.comp_apply, Fintype.sum_option, Fintype.sum_prod_type]
      simp only [v, B, Option.elim_none, Option.elim_some, zero_smul, zero_add, ite_smul]
      rw [turnDirections_flowForm, Finset.sum_eq_single e (fun e' _ he => ?_) (by simp)]
      · simp
      · simp [Ne.symm he]
  have h2 : B.det = A.det ^ m := by
    let φ : (Fin H × Fin m) ⊕ Unit ≃ Option (Fin m × Fin H) :=
      ((Equiv.prodComm _ _).sumCongr (Equiv.refl Unit)).trans (Equiv.optionEquivSumPUnit _).symm
    have h3 : B.submatrix φ φ = Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin m => A) 0 0
        (1 : Matrix Unit Unit ℂ) := by
      ext (⟨c, e⟩ | u) (⟨d, e'⟩ | u')
      · rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal_apply]
        rfl
      · rfl
      · rfl
      · exact (Matrix.one_apply_eq (α := ℂ) u).symm
    rw [← Matrix.det_submatrix_equiv_self φ, h3, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      mul_one, Matrix.det_blockDiagonal]
    simp
  have h3 := F.map_comp_det b (turnDirections n m A) (v fun e c => ∑ d, A c d * J e d)
  rw [h1, F.map_matrix, h2, det_turnDirections, hF, hF] at h3
  have h4 : ((-1 : ℂ) ^ ((H + 0) * n)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine mul_left_cancel₀ h4 ?_
  linear_combination -h3

/-! ### The integral `I_Γ` -/

section Integral

variable {G : Graph (n + 1) (m + 1)} (hG : G.Connected) (hL : G.Laman H 0)
include hG hL

omit hG in
/-- The number of the one-forms `dy_e^a` of a Laman graph. -/
theorem laman_forms : H * n + (m + 1) = H * (m + 1) + 1 := by
  classical
  have he : G.edgeSet Finset.univ = Finset.univ := by
    ext i
    rw [G.mem_edgeSet]
    simp
  have h := hL.1
  rw [tau, ← edgeSet_card, he] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  zify
  push_cast at h
  linarith

omit hL in
/-- The density of the integral on a face, for a polynomial `P` in the derivatives along the shifts:
the value of `P` at minus the currents, times the coefficient of the one-forms `dy_e^a` and a factor
which does not depend on the momenta. -/
theorem faceDensityP_flow (e₀ : Fin (m + 1)) {t' : Fin m → ℝ} (ht : t' ∈ timeCube m) :
    ∃ (B : Fin (m + 1) → Fin n → ℂ) (c : ℂ), ∀ (lam : Fin n → Fin H → ℂ)
      (P : MvPolynomial (Fin (m + 1) × Fin H) ℂ), G.faceDensityP 0 lam 0 P e₀ t' =
        MvPolynomial.eval (fun i => -edgeCurrent B lam i.1 i.2) P * c *
          G.flowCoefficient e₀ (edgeCurrent B lam) := by
  have hp := faceTimes_pos e₀ ht
  obtain ⟨B, hB⟩ := G.exists_response hG hp
  refine ⟨B, G.sMoment H (∅ : Finset (Fin (m + 1) × Fin 0)) (faceTimes e₀ t') *
    (∏ e, (faceTimes e₀ t' e : ℂ)⁻¹) ^ H, fun lam P => ?_⟩
  have h1 {k : ℕ} (q : Fin k → Fin (m + 1) × Fin H) :
      G.faceDensityP 0 lam 0 (∏ i, MvPolynomial.X (q i)) e₀ t' =
        MvPolynomial.eval (fun i => -edgeCurrent B lam i.1 i.2) (∏ i, MvPolynomial.X (q i)) *
          (G.sMoment H (∅ : Finset (Fin (m + 1) × Fin 0)) (faceTimes e₀ t') *
            (∏ e, (faceTimes e₀ t' e : ℂ)⁻¹) ^ H) *
              G.flowCoefficient e₀ (edgeCurrent B lam) := by
    have h2 : shiftWeight (0 : Fin (m + 1) → Fin H → ℂ) q (edgeCurrent B lam) =
        ∏ i, -edgeCurrent B lam (q i).1 (q i).2 := by simp [shiftWeight]
    rw [congrFun (G.faceDensityP_prod_X 0 lam 0 q e₀) t', faceDensity,
      omegaD_flow hG lam 0 q hp hB, mul_smul_comm, map_smul, smul_eq_mul, h2, map_prod]
    simp only [MvPolynomial.eval_X, flowCoefficient]
    ring
  -- the statement for `P` times the variables of any word
  have key (P : MvPolynomial (Fin (m + 1) × Fin H) ℂ) :
      ∀ (k : ℕ) (q : Fin k → Fin (m + 1) × Fin H),
        G.faceDensityP 0 lam 0 (P * ∏ i, MvPolynomial.X (q i)) e₀ t' =
          MvPolynomial.eval (fun i => -edgeCurrent B lam i.1 i.2) (P * ∏ i, MvPolynomial.X (q i)) *
            (G.sMoment H (∅ : Finset (Fin (m + 1) × Fin 0)) (faceTimes e₀ t') *
              (∏ e, (faceTimes e₀ t' e : ℂ)⁻¹) ^ H) *
                G.flowCoefficient e₀ (edgeCurrent B lam) := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      intro k q
      rw [G.faceDensityP_C_mul, h1, map_mul, MvPolynomial.eval_C]
      ring
    | add P Q hP hQ =>
      intro k q
      rw [add_mul, G.faceDensityP_add 0 hG lam 0 _ _ e₀ ht, hP, hQ, map_add]
      ring
    | mul_X P j hP =>
      intro k q
      have h2 := hP (k + 1) (Fin.cons j q)
      rwa [Fin.prod_univ_succ, Fin.cons_zero, ← mul_assoc] at h2
  simpa only [Fin.prod_univ_zero, mul_one] using key P 0 Fin.elim0

/-- **The integral of a graph without topological directions and a linear change of the momenta**,
at the shifts zero. A polynomial `P` in the derivatives along the shifts is changed in the same
way. -/
theorem Iz_matrix (A : Matrix (Fin H) (Fin H) ℂ) (lam : Fin n → Fin H → ℂ)
    (P : MvPolynomial (Fin (m + 1) × Fin H) ℂ) :
    A.det ^ n * G.Iz hG hL (fun v c => ∑ d, A c d * lam v d) 0 P =
      A.det ^ (m + 1) * G.Iz hG hL lam 0
        (MvPolynomial.aeval (fun i => ∑ d, A i.2 d • MvPolynomial.X (i.1, d)) P) := by
  change _ * ∑ e₀ : Fin (m + 1), ∫ t' in timeCube m, _ = _ * ∑ e₀ : Fin (m + 1), ∫ t' in timeCube m, _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_timeCube fun t' ht => ?_
  obtain ⟨B, c, h⟩ := faceDensityP_flow (G := G) (H := H) hG e₀ ht
  have h1 : edgeCurrent B (fun v c => ∑ d, A c d * lam v d) =
      fun e c => ∑ d, A c d * edgeCurrent B lam e d := by
    funext e c
    simp only [edgeCurrent, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun v _ => by ring
  have h2 : MvPolynomial.eval (fun i => -edgeCurrent B lam i.1 i.2)
      (MvPolynomial.aeval (fun i => ∑ d, A i.2 d • MvPolynomial.X (i.1, d)) P) =
        MvPolynomial.eval (fun i : Fin (m + 1) × Fin H =>
          -∑ d, A i.2 d * edgeCurrent B lam i.1 d) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
    | mul_X P i hP =>
      rw [map_mul, map_mul, map_mul, hP, MvPolynomial.aeval_X, MvPolynomial.eval_X, map_sum]
      simp [MvPolynomial.smul_eval]
  have h3 := flowCoefficient_matrix G (laman_forms hL) e₀ A (edgeCurrent B lam)
  change A.det ^ n * G.faceDensityP 0 _ 0 P e₀ t' = A.det ^ (m + 1) * G.faceDensityP 0 lam 0 _ e₀ t'
  rw [h, h, h1, h2]
  linear_combination (MvPolynomial.eval (fun i : Fin (m + 1) × Fin H =>
    -∑ d, A i.2 d * edgeCurrent B lam i.1 d) P * c) * h3

end Integral

end HTProof.Graph
end

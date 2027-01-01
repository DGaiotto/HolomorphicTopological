module

public import BCOV.TheoremA
public import HTProof.Bulk.Heat
public import HTProof.Fields.Embeddings.EffectiveAction

/-!
# The effective actions of a quantization

A quantization is defined by the equation `D_{t∂} g + η(g) = 0` for the local interaction `g`. Here we show that this is the master equation for
its effective actions.

The fields of the doubled theory are `α̃_I`, `α_I`, the fields `μ_{I,k}` with `k ≥ 1` and `A_a`. For `α = 0` they are the fields of BCOV theory with
holomorphic Chern–Simons theory, where `α̃_I` is `μ_{I,0}`, and the propagator of two fields `μ_{I,0} = α̃_I + ½ (∂α)_I` contains one derivative. The
differential `t∂` acts on them by (`tDivField`)

  `(t∂ φ)_{I,k+1} = ∑_a ε(a, I) ∂_a φ_{I ∪ {a}, k}`,

and it is zero on the other fields. The effective action `W^L` of a coupling `g` is the sum over the connected graphs with the vertices `g` and
with propagators between the scales `0` and `L` (`PairingData.wickAction`). **The master equation with `t∂`** at the scale `L` (`MasterEquation`)
says for all test fields `φ`, that the left side of the master equation without `t∂`, which is a sum over graphs, plus the coefficient of `θ` in
`W^L(φ + θ t∂φ)` is zero.

* `etaTot_eq_zero_iff`: the equation `D_{t∂} g + η(g) = 0` holds if and only if `W^L` satisfies the master equation with `t∂` at one scale.
* `IsQuantization.masterEquation`: for every rank `K` and to all orders the effective action of a quantization satisfies it at every scale.
* `isQuantization_iff_masterEquation`: a series with all other properties of a quantization is a quantization if and only if its effective actions
  satisfy the master equation with `t∂`, for every rank and to all orders.
* `IsQuantization.effectiveActions`: the same with the existence of the effective actions. The regulated sums converge without counterterms, and
  for `L → 0` the effective action tends to the integral of the interaction.

*Proof.* The differential annihilates the propagator, because `∂ ∂ = 0` (`tDivField_annihilates`). So `master_differential_iff` applies.

The sign of `t∂` is a convention. If one replaces `φ_{I,k}` by `(-1)^k φ_{I,k}`, it changes.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator MvPolynomial TracedSuperAlg
open scoped Classical

variable (A : TracedSuperAlg)

/-- The set `I` with `a` added, or removed if it is in `I`. -/
def toggle (a : Fin 3) (I : Finset (Fin 3)) : Finset (Fin 3) := if a ∈ I then I.erase a else insert a I

/-- The parity of the number of elements changes. -/
theorem toggle_card (a : Fin 3) (I : Finset (Fin 3)) : decide ((toggle a I).card % 2 = 1) = !decide (I.card % 2 = 1) := by
  revert a I
  decide

/-- The same for the number of elements plus one. -/
theorem toggle_card_succ (a : Fin 3) (I : Finset (Fin 3)) :
    decide (((toggle a I).card + 1) % 2 = 1) = !decide ((I.card + 1) % 2 = 1) := by
  revert a I
  decide

/-- For a term with the sign `ε(a, I)` one can replace `toggle a I` by `I ∪ {a}`. -/
theorem insertSign_toggle {M : Type*} [Zero M] (f : Finset (Fin 3) → ℂ → M) (hf : ∀ X, f X 0 = 0) (a : Fin 3) (I : Finset (Fin 3)) :
    f (toggle a I) (insertSign a I) = f (insert a I) (insertSign a I) := by
  by_cases h : a ∈ I
  · rw [show insertSign a I = 0 by simp [insertSign, h], hf, hf]
  · rw [toggle, ite_eq_right h]

/-- **The differential `t∂` on the fields** of the doubled theory: `(t∂ φ)_{I,1} = ∑_a ε(a, I) ∂_a α̃_{I ∪ {a}}`,
`(t∂ φ)_{I,k+1} = ∑_a ε(a, I) ∂_a φ_{I ∪ {a},k}` for `k ≥ 1`, and zero for the other fields. In Lean `higher I k` is the field with `k + 1`
descendants. If `a` is in `I`, the sign `ε(a, I)` is zero, and the field in this term does not matter. -/
def tDivField : OddFieldMap (doubledOdd A) 3 (Fin 3) where
  target
    | .alphaTilde I, a => .alphaTilde (toggle a I)
    | .alpha I, a => .alpha (toggle a I)
    | .higher I 0, a => .alphaTilde (toggle a I)
    | .higher I (k + 1), a => .higher (toggle a I) k
    | .openF b, _ => .alphaTilde (if A.isOdd b then {0} else ∅)
  word _ a := [a]
  coeff
    | .higher I _, a => insertSign a I
    | _, _ => 0
  flip i a := by
    cases i with
    | alphaTilde I => exact toggle_card a I
    | alpha I => exact toggle_card_succ a I
    | higher I k => cases k <;> exact toggle_card a I
    | openF b => cases h : A.isOdd b <;> simp [doubledOdd, h]

/-- The polynomial in the derivatives of the term `a` is `ε(a, I) ∂_a`. -/
theorem tDivField_poly_higher (I : Finset (Fin 3)) (k : ℕ) (a : Fin 3) :
    (tDivField A).poly (.higher I k) a = C (insertSign a I) * X a := by
  simp [OddFieldMap.poly, tDivField]

/-- On the other fields `t∂` is zero. -/
theorem tDivField_poly_zero {i : DoubledField A} (h : ∀ I k, i ≠ .higher I k) (a : Fin 3) : (tDivField A).poly i a = 0 := by
  cases i with
  | higher I k => exact (h I k rfl).elim
  | _ => simp [OddFieldMap.poly, tDivField]

/-- A sum over the terms of the image of a field. -/
theorem sum_support {M : Type} [AddCommMonoid M] (c : DoubledField A →₀ MvPolynomial (Fin 3) ℂ) (f : DoubledField A → MvPolynomial (Fin 3) ℂ → M) :
    ∑ β : c.support, f β.val (c β.val) = c.sum f := by
  rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]

/-- The products of two derivatives `∂_a ∂_b` with these signs add up to zero. -/
theorem sum_anticomm {M : Type} [AddCommGroup M] [Module ℂ M] (c : Fin 3 → Fin 3 → ℂ) (m : Fin 3 → Fin 3 → M)
    (hc : ∀ a b, c a b + c b a = 0) (hm : ∀ a b, m a b = m b a) : ∑ a, ∑ b, c a b • m a b = 0 := by
  have h1 : ∑ a, ∑ b, c a b • m a b = ∑ a, ∑ b, c b a • m a b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hm]
  have h2 : (2 : ℂ) • ∑ a, ∑ b, c a b • m a b = 0 := by
    rw [two_smul]
    nth_rw 2 [h1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun b _ => by rw [← add_smul, hc, zero_smul]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **The differential `t∂` annihilates the propagator**, because `∂ ∂ = 0`. -/
theorem tDivField_annihilates : (tDivField A).Annihilates (G := doubledPairing A) (bcovEmbedding A) := by
  refine OddFieldMap.annihilates_of_left (doubledPairing_compatible A) _ _ fun γ j => ?_
  change ∑ a, ∑ β : (bcovEmbedCoeff A j).support, doubledPair A ((tDivField A).target γ a) β.val •
    ((tDivField A).poly γ a * substNeg 3 (bcovEmbedCoeff A j β.val)) = 0
  have h0 (a : Fin 3) := sum_support A (bcovEmbedCoeff A j) fun β P => doubledPair A ((tDivField A).target γ a) β •
    ((tDivField A).poly γ a * substNeg 3 P)
  rw [Finset.sum_congr rfl fun a _ => h0 a]
  -- the other fields `(t∂ φ)_γ` are zero or have no propagator
  have h1 (h : ∀ a β P, doubledPair A ((tDivField A).target γ a) β • ((tDivField A).poly γ a * substNeg 3 P) = 0) :
      ∑ a, (bcovEmbedCoeff A j).sum (fun β P => doubledPair A ((tDivField A).target γ a) β •
        ((tDivField A).poly γ a * substNeg 3 P)) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun β _ => h a β _
  have h2 (h : ∀ I k, γ ≠ .higher I k) := h1 fun a β P => by rw [tDivField_poly_zero A h, zero_mul, smul_zero]
  cases γ with
  | alphaTilde I => exact h2 (by simp)
  | alpha I => exact h2 (by simp)
  | openF b => exact h2 (by simp)
  | higher I k =>
    cases k with
    | succ k =>
      refine h1 fun a β P => ?_
      have h3 : doubledPair A ((tDivField A).target (.higher I (k + 1)) a) β = 0 := by
        change doubledPair A (.higher _ _) β = 0
        cases β <;> rfl
      rw [h3, zero_smul]
    | zero =>
      have h3 (a : Fin 3) : (tDivField A).target (.higher I 0) a = .alphaTilde (toggle a I) := rfl
      simp only [h3, tDivField_poly_higher]
      have hz (X : Finset (Fin 3)) (P : MvPolynomial (Fin 3) ℂ) (β : DoubledField A) :
          doubledPair A (.alphaTilde X) β • (P * substNeg 3 0) = 0 := by rw [map_zero, mul_zero, smul_zero]
      have ha (X : Finset (Fin 3)) (P : MvPolynomial (Fin 3) ℂ) (β : DoubledField A) (R S : MvPolynomial (Fin 3) ℂ) :
          doubledPair A (.alphaTilde X) β • (P * substNeg 3 (R + S)) =
            doubledPair A (.alphaTilde X) β • (P * substNeg 3 R) + doubledPair A (.alphaTilde X) β • (P * substNeg 3 S) := by
        rw [map_add, mul_add, smul_add]
      cases j with
      | openF b =>
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [bcovEmbedCoeff, Finsupp.sum_single_index (hz _ _ _)]
        exact zero_smul _ _
      | closed J m =>
        cases m with
        | succ m =>
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [bcovEmbedCoeff, Finsupp.sum_single_index (hz _ _ _)]
          exact zero_smul _ _
        | zero =>
          -- the propagator of `∂ μ_0` and `μ_0`
          have h4 (a : Fin 3) : (bcovEmbedCoeff A (.closed J 0)).sum (fun β P => doubledPair A (.alphaTilde (toggle a I)) β •
              (C (insertSign a I) * X a * substNeg 3 P)) =
              ∑ b, (-(2 : ℂ)⁻¹ * (insertSign a I * insertSign b J * shuffleSign (insert a I) (insert b J))) •
                (X a * X b : MvPolynomial (Fin 3) ℂ) := by
            rw [bcovEmbedCoeff, Finsupp.sum_add_index' (fun β => hz _ _ β) (fun β => ha _ _ β),
              Finsupp.sum_single_index (hz _ _ _), ← Finsupp.sum_finsetSum_index (fun β => hz _ _ β) (fun β => ha _ _ β)]
            rw [show doubledPair A (.alphaTilde (toggle a I)) (.alphaTilde J) = 0 from rfl, zero_smul, zero_add]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finsupp.sum_single_index (hz _ _ _),
              show doubledPair A (.alphaTilde (toggle a I)) (.alpha (insert b J)) = shuffleSign (toggle a I) (insert b J) from rfl,
              map_mul, substNeg_X, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
            have h5 := insertSign_toggle (fun X c => shuffleSign X (insert b J) * c) (fun _ => mul_zero _) a I
            rw [show -(2 : ℂ)⁻¹ * (insertSign a I * insertSign b J * shuffleSign (insert a I) (insert b J)) =
              -(2 : ℂ)⁻¹ * insertSign b J * (shuffleSign (insert a I) (insert b J) * insertSign a I) by ring, ← h5]
            simp only [smul_eq_C_mul, map_mul, map_neg]
            ring
          rw [Finset.sum_congr rfl fun a _ => h4 a]
          refine sum_anticomm _ (fun a b => X a * X b) (fun a b => ?_) fun a b => mul_comm _ _
          have h6 := insertSign_shuffleSign_add I J a b
          linear_combination (-(2 : ℂ)⁻¹) * h6

/-- **The derivation on functionals of the doubled theory** which is given by `t∂` is `D_{t∂}` on the functionals of BCOV theory. -/
theorem tDivField_deriv (x : In (bcovOdd A) 3) :
    (tDivField A).deriv.toIn ((bcovEmbedding A).inMap x) = (bcovEmbedding A).inMap (tDivIn A x) := by
  refine (bcovEmbedding A).toIn_inMap (tDivDeriv A) (tDivField A).deriv (fun i => ?_) x
  have hjet (i : DoubledField A) : (tDivField A).deriv.toAlg (jet (doubledOdd A) i 0) =
      ∑ a, polyDeriv (doubledOdd A) ((tDivField A).poly i a) (jet (doubledOdd A) ((tDivField A).target i a) 0) := by
    rw [OddJetDeriv.toAlg_jet_zero, OddFieldMap.deriv_gen]
  have hzero (i : DoubledField A) (h : ∀ I k, i ≠ .higher I k) : (tDivField A).deriv.toAlg (jet (doubledOdd A) i 0) = 0 := by
    rw [hjet]
    exact Finset.sum_eq_zero fun a _ => by rw [tDivField_poly_zero A h, map_zero, LinearMap.zero_apply]
  have hgen : (tDivDeriv A).gen i = tDivAlg A (jet (bcovOdd A) i 0) := ((tDivDeriv A).toAlg_jet_zero i).symm
  have himg (i : BCOVField A) : (bcovEmbedding A).genImg i = (bcovEmbedding A).algMap (jet (bcovOdd A) i 0) :=
    ((bcovEmbedding A).algMap_jet_zero i).symm
  have hsucc (I : Finset (Fin 3)) (k : ℕ) : (bcovEmbedding A).genImg (.closed I (k + 1)) = jet (doubledOdd A) (.higher I k) 0 := by
    change (Finsupp.single (DoubledField.higher I k) (1 : MvPolynomial (Fin 3) ℂ)).sum _ = _
    rw [Finsupp.sum_single_index (by simp), map_one, one_apply_eq_self]
  have hclosed (X : Finset (Fin 3)) : (bcovEmbedding A).genImg (.closed X 0) = jet (doubledOdd A) (.alphaTilde X) 0 +
      ∑ b, ((2 : ℂ)⁻¹ * insertSign b X) • (derivatives (doubledOdd A) 3).D b (jet (doubledOdd A) (.alpha (insert b X)) 0) := by
    change (bcovEmbedCoeff A (.closed X 0)).sum (fun α P => polyDeriv (doubledOdd A) P (jet (doubledOdd A) α 0)) = _
    rw [bcovEmbedCoeff, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add]), Finsupp.sum_single_index (by simp),
      map_one, one_apply_eq_self, ← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by simp [map_add])]
    refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
    rw [Finsupp.sum_single_index (by simp), map_mul, mul_apply_eq_comp, polyDeriv_X, polyDeriv_C]
  rw [hgen]
  cases i with
  | openF b =>
    rw [tDivAlg_open, map_zero]
    change (tDivField A).deriv.toAlg ((Finsupp.single (DoubledField.openF b) (1 : MvPolynomial (Fin 3) ℂ)).sum _) = 0
    rw [Finsupp.sum_single_index (by simp), map_one, one_apply_eq_self, hzero _ (by simp)]
  | closed I k =>
    cases k with
    | zero =>
      rw [tDivAlg_closed_zero, map_zero, hclosed, map_add, map_sum, hzero _ (by simp), zero_add]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [map_smul, OddJetDeriv.toAlg_deriv, hzero _ (by simp), map_zero, smul_zero]
    | succ k =>
      rw [tDivAlg_closed_succ, hsucc, hjet, map_sum]
      have hterm (a : Fin 3) (y : Alg (doubledOdd A) 3) : polyDeriv (doubledOdd A) ((tDivField A).poly (.higher I k) a) y =
          insertSign a I • (derivatives (doubledOdd A) 3).D a y := by
        rw [tDivField_poly_higher, map_mul, mul_apply_eq_comp, polyDeriv_X, polyDeriv_C]
      simp only [hterm, map_smul, JetEmbedding.algMap_deriv, ← himg]
      cases k with
      | succ k =>
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hsucc]
        exact insertSign_toggle (fun X c => c • (derivatives (doubledOdd A) 3).D a (jet (doubledOdd A) (.higher X k) 0))
          (fun _ => zero_smul _ _) a I
      | zero =>
        have h1 (a : Fin 3) : insertSign a I • (derivatives (doubledOdd A) 3).D a (jet (doubledOdd A)
            ((tDivField A).target (.higher I 0) a) 0) =
            insertSign a I • (derivatives (doubledOdd A) 3).D a (jet (doubledOdd A) (.alphaTilde (insert a I)) 0) :=
          insertSign_toggle (fun X c => c • (derivatives (doubledOdd A) 3).D a (jet (doubledOdd A) (.alphaTilde X) 0))
            (fun _ => zero_smul _ _) a I
        simp only [h1, hclosed, map_add, map_sum, map_smul, smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
        refine (add_eq_left.mpr (sum_anticomm _ (fun a b => (derivatives (doubledOdd A) 3).D a ((derivatives (doubledOdd A) 3).D b
          (jet (doubledOdd A) (.alpha (insert b (insert a I))) 0))) (fun a b => ?_) fun a b => ?_)).symm
        · have h2 := insertSign_anticomm a b I
          linear_combination (2 : ℂ)⁻¹ * h2
        · rw [derivatives_commute (doubledOdd A) a b, Finset.insert_comm a b I]

section MasterEquation
open TensorProduct

variable {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (g : (doubledPairing A).SpaceAt P (3 + 0))

/-- Two linear maps which agree on the image of `f` agree on the image of `f` with coefficients. -/
private theorem rTensor_agree {V W X : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [Module ℂ V] [Module ℂ W] [Module ℂ X]
    (f : V →ₗ[ℂ] W) (a b : W →ₗ[ℂ] X) (h : ∀ x, a (f x) = b (f x)) {z : W ⊗[ℂ] R} (hz : z ∈ LinearMap.range (f.rTensor R)) :
    (a.rTensor R) z = (b.rTensor R) z := by
  obtain ⟨y, rfl⟩ := hz
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, show a.comp f = b.comp f from
    LinearMap.ext h]

/-- **The master equation with `t∂` at the scale `L`**, for the effective action `W^L` of the coupling `g`. The left side of the master
equation without `t∂` is a sum over graphs (`wickDefect`). To it one adds the coefficient of `θ` in `W^L` for the test field `φ + θ t∂φ`. The
sum has to be zero for all test fields `φ`. -/
def MasterEquation (L : ℝ) : Prop :=
  ∀ ⦃σ J : Type⦄ [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField (doubledOdd A) 3 0 σ J),
    (doubledPairing A).wickDefect φ P g (doubledPairing_compatible A) bcov_dim_pos L +
      firstPart σ R ((doubledPairing A).wickAction (φ.varyBy (tDivField A)) P g (doubledPairing_compatible A) bcov_dim_pos L) = 0

/-- **The equation for the local interaction and the master equation**: `D_{t∂} g + η(g) = 0` if and only if the effective action of `g`
satisfies the master equation with `t∂` at one scale. -/
theorem etaTot_eq_zero_iff (hg : g.val ∈ LinearMap.range ((bcovEmbedding A).inMap.rTensor R)) {L : ℝ} (hL : 0 < L) :
    (bcovMCSystem A).etaTot P g = 0 ↔ MasterEquation A P g L := by
  have h1 : (bcovMCSystem A).DR R g.val = ((tDivField A).deriv.toIn.rTensor R) g.val :=
    rTensor_agree (bcovEmbedding A).inMap (bcovMCSystem A).D (tDivField A).deriv.toIn
      (fun x => (bcovMCSystem_D_inMap A x).trans (tDivField_deriv A x).symm) hg
  have h3 : ((doubledPairing A).eta bcov_dim_pos (doubledPairing_compatible A)
      (P.withLoop (PairingData.loopSign (3 + 0))) g).val =
      ((doubledPairing A).eta bcov_dim_pos (doubledPairing_compatible A) P g).val :=
    (doubledPairing A).eta_withLoop_odd P g _ _ (by decide)
  have h4 := master_differential_iff (G := doubledPairing A) (tDivField A) (bcovEmbedding A) (bcovProjIn A) (bcovProjIn_comp_inMap A)
    (bcovProjIn_reflect A) (tDivField_annihilates A) bcov_dim_pos (doubledPairing_compatible A) P g hg hL
  rw [h3] at h4
  exact Iff.trans ⟨fun h => (congrArg (· + _) h1).symm.trans (congrArg Subtype.val h),
    fun h => Subtype.ext ((congrArg (· + _) h1).trans h)⟩ h4

variable {lam : ℂ} {F : USeries} {K B k : ℕ} {h : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0)}

/-- A coupling which is presented by a universal series is a functional of the fields of BCOV theory. -/
theorem USeries.Presents.mem_range (hg : F.Presents h) :
    h.val ∈ LinearMap.range ((bcovEmbedding (glSuper K)).inMap.rTensor (OpenClosedRing B k)) := by
  refine ⟨((evalUnivIn K).rTensor _) (F.trunc B k), ?_⟩
  rw [hg, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  rfl

/-- **The effective actions of a quantization.** For every rank `K` and to all orders the effective action of a quantization satisfies the
master equation with `t∂` at every scale `L > 0`. -/
theorem IsQuantization.masterEquation (hF : IsQuantization lam F) (hg : F.Presents h) {L : ℝ} (hL : 0 < L) :
    MasterEquation (glSuper K) (openClosedParameters B k) h L :=
  (etaTot_eq_zero_iff _ _ h hg.mem_range hL).mp (hF.etaTot_eq_zero hg)

/-- **Quantizations in terms of effective actions.** A series with all other properties of a quantization, that is, with the right surfaces and
ghost numbers, classical terms and symmetries, is a quantization if and only if its effective actions satisfy the master equation with `t∂`,
for every rank and to all orders. It is enough to know this for one scale. -/
theorem isQuantization_iff_masterEquation : IsQuantization lam F ↔
    (∀ a b, (F - baseSeries lam) a b ∈ TL 3 (if b = 2 then 2 else 3) a b) ∧ F.Inv ∧
      ∀ (K B k : ℕ) (g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0)), F.Presents g →
        ∃ L > 0, MasterEquation (glSuper K) (openClosedParameters B k) g L := by
  constructor
  · exact fun hF => ⟨hF.classical, hF.inv, fun K B k g hg => ⟨1, one_pos, hF.masterEquation hg one_pos⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun K B k g hg => ?_⟩
    obtain ⟨L, hL, h4⟩ := h3 K B k g hg
    have h5 := (etaTot_eq_zero_iff _ _ g hg.mem_range hL).mpr h4
    change ((glKKBCOVMCSystem K).etaTot (openClosedParameters B k) g).val = _
    rw [show (glKKBCOVMCSystem K).etaTot (openClosedParameters B k) g = 0 from h5, USeries.trunc_zero, map_zero]
    rfl

/-- **The effective theory of a quantization.** For every rank `K` and modulo `ε^B` and `u^k` let `g` be the coupling of the quantization. Its
regulated sums over graphs converge without counterterms to effective actions, which tend to the integral of `g` for `L → 0`
(`Bulk.OffShell`), and these satisfy the master equation with `t∂` at every scale. -/
theorem IsQuantization.effectiveActions (hF : IsQuantization lam F) (K B k : ℕ) :
    ∃ g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0), F.Presents g ∧
      Bulk.OffShell (doubledPairing (glSuper K)) bcov_dim_pos (doubledPairing_compatible (glSuper K)) (openClosedParameters B k) g ∧
      ∀ L : ℝ, 0 < L → MasterEquation (glSuper K) (openClosedParameters B k) g L := by
  obtain ⟨g, hg⟩ := hF.exists_coupling K B k
  exact ⟨g, hg, Bulk.offShell _ _ _ _ g, fun L hL => hF.masterEquation hg hL⟩

end MasterEquation

end BCOV
end

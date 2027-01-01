module

public import BCOV.CubicTerm.VolumeDisc

/-!
# The coefficient of `μ_∅ μ_∅ μ_{012}`

**The coefficient of** `μ_∅ μ_∅ μ_{012}` in a quantization with disk coupling `lam` is `lam / 2`
(`cubic_top`).
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

/-! ## The coefficient of `μ_∅ μ_∅ μ_{012}`: the cubic interaction -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### The cubic interaction -/

/-- The evaluation of the closed derivation of `BCOV`. -/
def clVar : Alg (bcovOdd (glSuper 1)) 3 →ₗ[ℂ] Module.End ℂ (Occ 5 → ℂ) :=
  topWaves.eval.toLinearMap ∘ₗ disk1ClosedDerivAlg (glSuper 1)

theorem clVar_mul (x y : Alg (bcovOdd (glSuper 1)) 3) : clVar (x * y) = clVar x * topWaves.eval y +
    topWaves.eval (reflectFields (bcovOdd (glSuper 1)) 3 x) * clVar y := by
  change topWaves.eval ((disk1ClosedOddDeriv (glSuper 1)).toAlg (x * y)) = _
  rw [OddJetDeriv.toAlg_mul, map_add, map_mul, map_mul]
  rfl

theorem commutator_three {R : Type*} [Ring R] {P X Y Z X' Y' Z' : R} (hX : P * X - X * P = X')
    (hY : P * Y - Y * P = Y') (hZ : P * Z - Z * P = Z') :
    P * (X * Y * Z) - X * Y * Z * P = X' * (Y * Z) + X * (Y' * Z) + X * (Y * Z') := by
  rw [← hX, ← hY, ← hZ]
  noncomm_ring

theorem isEntry_H : topWaves.IsEntry (fieldA (glSuper 1)) (topWaves.comb topOne) := by
  have h := TestWaves.isEntry_fieldA topWaves_abelian
  rwa [show topWaves.op entry = topOne from topOp_entry] at h

theorem isEntry_D (a : Fin 3) : topWaves.IsEntry (derivA (glSuper 1) a) (topWaves.comb (topD a)) := by
  have h := TestWaves.isEntry_derivA topWaves_abelian a
  rwa [show (fun r => topWaves.op entry r * topWaves.mom r a) = topD a from top_opDeriv a] at h

/-- The derivative of a trace with three letters. -/
theorem eval_deriv_trace (a b c : Fin 3) :
    topWaves.eval ((derivatives (bcovOdd (glSuper 1)) 3).D a (matStr (glSuper 1) (matMul (glSuper 1)
      (matMul (glSuper 1) (fieldA (glSuper 1)) (derivA (glSuper 1) b)) (derivA (glSuper 1) c)))) =
    topWaves.comb (topD a) * (topWaves.comb (topD b) * topWaves.comb (topD c)) +
      topWaves.comb topOne * (topWaves.comb (topDD b a) * topWaves.comb (topD c)) +
        topWaves.comb topOne * (topWaves.comb (topD b) * topWaves.comb (topDD c a)) := by
  rw [topWaves.eval_deriv, ((isEntry_H.mul (isEntry_D b)).mul (isEntry_D c)).str]
  exact commutator_three (topWaves.momentum_comb a topOne) (topWaves.momentum_comb a (topD b))
    (topWaves.momentum_comb a (topD c))

theorem topCl_single : ∀ a : Fin 3, topCl {a} = 0 := by decide

theorem topCl_compl : ∀ a : Fin 3, topCl {a}ᶜ = 0 := by decide

/-- The variation of `μ_∅` under the closed bracket with the discs. -/
def topV : Module.End ℂ (Occ 5 → ℂ) := (6 : ℂ)⁻¹ • ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
  leviCivita a b c • (topWaves.comb (topD a) * (topWaves.comb (topD b) * topWaves.comb (topD c)) +
    topWaves.comb topOne * (topWaves.comb (topDD b a) * topWaves.comb (topD c)) +
      topWaves.comb topOne * (topWaves.comb (topD b) * topWaves.comb (topDD c a)))

theorem clVar_empty : clVar (closedJet (glSuper 1) ∅ 0) = topV := by
  change topWaves.eval ((disk1ClosedOddDeriv (glSuper 1)).toAlg (jet _ (.closed ∅ 0) 0)) = _
  rw [OddJetDeriv.toAlg_jet_zero]
  change topWaves.eval ((6 : ℂ)⁻¹ • ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c •
    (derivatives (bcovOdd (glSuper 1)) 3).D a (matStr (glSuper 1) (matMul (glSuper 1)
      (matMul (glSuper 1) (fieldA (glSuper 1)) (derivA (glSuper 1) b)) (derivA (glSuper 1) c)))) = _
  simp only [map_smul, map_sum, eval_deriv_trace]
  rfl

theorem clVar_univ : clVar (closedJet (glSuper 1) Finset.univ 0) = 0 := by
  change topWaves.eval ((disk1ClosedOddDeriv (glSuper 1)).toAlg (jet _ (.closed Finset.univ 0) 0)) = _
  rw [OddJetDeriv.toAlg_jet_zero]
  exact map_zero _

theorem eval_single (a : Fin 3) : topWaves.eval (closedJet (glSuper 1) {a} 0) = 0 :=
  (topWaves.eval_closed {a}).trans ((congrArg topWaves.comb (topCl_single a)).trans topWaves.comb_zero)

theorem eval_compl (a : Fin 3) : topWaves.eval (closedJet (glSuper 1) {a}ᶜ 0) = 0 :=
  (topWaves.eval_closed {a}ᶜ).trans
    ((congrArg topWaves.comb (topCl_compl a)).trans topWaves.comb_zero)

/-- Only the first monomial of the cubic interaction contributes. -/
theorem clVar_cubic (c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) : clVar (evalUnivAlg 1 (cubicAlg c)) =
    c.1 • (topV * (topWaves.comb (topCl ∅) * topWaves.comb (topCl Finset.univ)) +
      topWaves.comb (topCl ∅) * (topV * topWaves.comb (topCl Finset.univ))) := by
  have e : evalUnivAlg 1 (cubicAlg c) =
      c.1 • (closedJet (glSuper 1) ∅ 0 * (closedJet (glSuper 1) ∅ 0 *
        closedJet (glSuper 1) Finset.univ 0)) +
      ∑ a, ∑ b, c.2.1 a b • (closedJet (glSuper 1) ∅ 0 * (closedJet (glSuper 1) {a} 0 *
        closedJet (glSuper 1) {b}ᶜ 0)) +
      c.2.2 • (closedJet (glSuper 1) {0} 0 * (closedJet (glSuper 1) {1} 0 *
        closedJet (glSuper 1) {2} 0)) := by
    simp only [cubicAlg, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_sum, map_mul,
      evalUnivAlg_letterC]
  have hz : clVar (closedJet (glSuper 1) {0} 0 * (closedJet (glSuper 1) {1} 0 *
      closedJet (glSuper 1) {2} 0)) = 0 := by
    simp only [clVar_mul, map_mul, reflect_closed, map_smul, eval_single, zero_mul, mul_zero,
      add_zero, smul_zero]
  have hy (a b : Fin 3) : clVar (closedJet (glSuper 1) ∅ 0 * (closedJet (glSuper 1) {a} 0 *
      closedJet (glSuper 1) {b}ᶜ 0)) = 0 := by
    simp only [clVar_mul, map_mul, reflect_closed, map_smul, eval_single, eval_compl, zero_mul,
      mul_zero, add_zero, smul_zero]
  have hx : clVar (closedJet (glSuper 1) ∅ 0 * (closedJet (glSuper 1) ∅ 0 *
      closedJet (glSuper 1) Finset.univ 0)) =
        topV * (topWaves.comb (topCl ∅) * topWaves.comb (topCl Finset.univ)) +
          topWaves.comb (topCl ∅) * (topV * topWaves.comb (topCl Finset.univ)) := by
    rw [clVar_mul, clVar_mul, clVar_empty, clVar_univ, map_mul, reflect_closed, ite_eq_right (by simp),
      map_smul, one_smul, topWaves.eval_closed, topWaves.eval_closed, mul_zero, add_zero,
      show topWaves.cl = topCl from rfl]
  simp only [e, map_add, map_smul, map_sum, hx, hy, hz, smul_zero, Finset.sum_const_zero, add_zero]

end

/-! ## The coefficient of `μ_∅ μ_∅ μ_{012}` -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-- One term of the variation of `μ_∅`. -/
def topT (a b c : Fin 3) : Module.End ℂ (Occ 5 → ℂ) :=
  topWaves.comb (topD a) * (topWaves.comb (topD b) * topWaves.comb (topD c)) +
    topWaves.comb topOne * (topWaves.comb (topDD b a) * topWaves.comb (topD c)) +
      topWaves.comb topOne * (topWaves.comb (topD b) * topWaves.comb (topDD c a))

theorem topV_eq : topV = (6 : ℂ)⁻¹ • ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    leviCivita a b c • topT a b c := rfl

theorem top_left (a b c : Fin 3) :
    WaveModes.top (topT a b c * (topWaves.comb (topCl ∅) * topWaves.comb (topCl Finset.univ))) =
      ((topC [topD a, topD b, topD c, topCl ∅, topCl Finset.univ] +
        topC [topOne, topDD b a, topD c, topCl ∅, topCl Finset.univ] +
          topC [topOne, topD b, topDD c a, topCl ∅, topCl Finset.univ] : ℤ) : ℂ) := by
  rw [topT, add_mul, add_mul, map_add, map_add, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    mul_assoc, TestWaves.top_five, TestWaves.top_five, TestWaves.top_five, Int.cast_add, Int.cast_add]
  rfl

theorem top_right (a b c : Fin 3) :
    WaveModes.top (topWaves.comb (topCl ∅) * (topT a b c * topWaves.comb (topCl Finset.univ))) =
      ((topC [topCl ∅, topD a, topD b, topD c, topCl Finset.univ] +
        topC [topCl ∅, topOne, topDD b a, topD c, topCl Finset.univ] +
          topC [topCl ∅, topOne, topD b, topDD c a, topCl Finset.univ] : ℤ) : ℂ) := by
  rw [topT, add_mul, add_mul, mul_add, mul_add, map_add, map_add, mul_assoc, mul_assoc, mul_assoc,
    mul_assoc, mul_assoc, mul_assoc, TestWaves.top_five, TestWaves.top_five, TestWaves.top_five,
    Int.cast_add, Int.cast_add]
  rfl

theorem top_variation : WaveModes.top (topV * (topWaves.comb (topCl ∅) * topWaves.comb (topCl Finset.univ)) +
    topWaves.comb (topCl ∅) * (topV * topWaves.comb (topCl Finset.univ))) = -2 := by
  have h1 : WaveModes.top (topV * (topWaves.comb (topCl ∅) * topWaves.comb (topCl Finset.univ))) =
      (6 : ℂ)⁻¹ * ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (leviZ a b c : ℂ) *
        WaveModes.top (topT a b c * (topWaves.comb (topCl ∅) * topWaves.comb (topCl Finset.univ))) := by
    simp only [topV_eq, smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, smul_eq_mul, leviCivita_eq]
  have h2 : WaveModes.top (topWaves.comb (topCl ∅) * (topV * topWaves.comb (topCl Finset.univ))) =
      (6 : ℂ)⁻¹ * ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (leviZ a b c : ℂ) *
        WaveModes.top (topWaves.comb (topCl ∅) * (topT a b c * topWaves.comb (topCl Finset.univ))) := by
    simp only [topV_eq, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum, map_smul,
      map_sum, smul_eq_mul, leviCivita_eq]
  have h3 := congrArg (Int.cast : ℤ → ℂ) top_cubic_value
  rw [map_add, h1, h2, ← mul_add]
  simp only [← Finset.sum_add_distrib, ← mul_add, top_left, top_right]
  have h4 : ∀ x : ℂ, x = ((-12 : ℤ) : ℂ) → (6 : ℂ)⁻¹ * x = -2 := by
    rintro x rfl
    push_cast
    norm_num
  refine h4 _ (Eq.trans ?_ h3)
  push_cast
  rfl

/-- **The bracket of the third disc and the cubic interaction.** -/
theorem form_cubic_closed (c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) : topWaves.form (disk1ClosedDerivIn
    (glSuper 1) (evalUnivIn 1 (algToUnivIn (cubicAlg c)))) = -2 * c.1 := by
  have h1 : topWaves.form (disk1ClosedDerivIn (glSuper 1) (evalUnivIn 1 (algToUnivIn (cubicAlg c)))) =
      WaveModes.top (clVar (evalUnivAlg 1 (cubicAlg c))) := by
    rw [evalUnivIn_algToUnivIn, disk1ClosedDerivIn, oddJetDeriv_toIn_algToIn,
      topWaves.form_algToIn (by norm_num)]
    rfl
  rw [h1, clVar_cubic, map_smul, top_variation, smul_eq_mul, mul_comm]

/-! ### The coefficient -/

theorem IsOddComb.add {A : TracedSuperAlg} {x y : CombOf A} (hx : IsOddComb A x)
    (hy : IsOddComb A y) : IsOddComb A (x + y) :=
  fun w hw => (Finset.mem_union.mp (Finsupp.support_add hw)).elim (hx w) (hy w)

theorem IsOddComb.smul {A : TracedSuperAlg} {x : CombOf A} (z : ℂ) (hx : IsOddComb A x) :
    IsOddComb A (z • x) := fun w hw => hx w (Finsupp.support_smul hw)

/-- The words of the coefficient of `ε² u`. -/
def wordsTwo (lam : ℂ) (c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) : CombOf (glSuper 1) :=
  lam • (-(2 : ℂ)⁻¹ • disc10Words (glSuper 1)) + cubicWords (glSuper 1) c

/-- The words of the coefficient of `ε³ u`. -/
def wordsThree (lam : ℂ) : CombOf (glSuper 1) :=
  lam • (-(6 : ℂ)⁻¹ • disc20Words (glSuper 1) + -(2 : ℂ)⁻¹ • disc11Words (glSuper 1))

theorem wordsTwo_odd (lam : ℂ) (c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) :
    IsOddComb (glSuper 1) (wordsTwo lam c) :=
  (((disc10Words_odd _).smul _).smul _).add (cubicWords_odd _ c)

theorem wordsThree_odd (lam : ℂ) : IsOddComb (glSuper 1) (wordsThree lam) :=
  (((disc20Words_odd _).smul _).add ((disc11Words_odd _).smul _)).smul _

theorem wordsTwo_sum {lam : ℂ} {F : USeries} {c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ}
    (hc : (F - baseSeries lam) 2 1 = algToUnivIn (cubicAlg c)) :
    wordSumOf (glSuper 1) (wordsTwo lam c) = evalUnivIn 1 (F 2 1) := by
  rw [eval_disc_two 1, hc, wordsTwo, map_add, map_smul, map_smul, disc10Words_sum, cubicWords_sum]

theorem wordsThree_sum {lam : ℂ} {F : USeries} (h : (F - baseSeries lam).Typed 3 3) :
    wordSumOf (glSuper 1) (wordsThree lam) = evalUnivIn 1 (F 3 1) := by
  rw [eval_disc_three h 1, wordsThree, map_smul, map_add, map_smul, map_smul, disc20Words_sum,
    disc11Words_sum, disk1R2_zero, disk1R0_one]

/-- The bracket of the coefficients of `ε³ u` and `ε² u`. -/
theorem form_wordsThree (lam : ℂ) (c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) :
    topWaves.form (bracketOf (glSuper 1) (wordsThree lam) (wordsTwo lam c)) = lam * (-2 * c.1) := by
  have h6 : topWaves.form (bracketOf (glSuper 1) (disc11Words (glSuper 1)) (wordsTwo lam c)) = 0 :=
    form_bracket_zero (Q := fun _ => True) (disc11Words_mem _) (fun _ _ => trivial)
      fun y y' hy _ => form_disc11 y y' hy
  have h7 : topWaves.form (bracketOf (glSuper 1) (disc20Words (glSuper 1)) (disc10Words (glSuper 1))) =
      0 := form_bracket_zero (disc20Words_mem _) (disc10Words_mem _) form_disc20_disc10
  have h8 := form_disc20_cubic c
  rw [form_cubic_closed] at h8
  have h10 : topWaves.form (bracketOf (glSuper 1) (disc20Words (glSuper 1)) (wordsTwo lam c)) =
      topWaves.form (bracketOf (glSuper 1) (disc20Words (glSuper 1)) (cubicWords (glSuper 1) c)) := by
    rw [wordsTwo, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h7, smul_zero, smul_zero,
      zero_add]
  rw [wordsThree, map_smul, LinearMap.smul_apply, map_smul, map_add, LinearMap.add_apply, map_add,
    map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, map_smul, h6, h10,
    smul_zero, add_zero, smul_eq_mul, smul_eq_mul, h8]

/-- The bracket of the coefficients of `ε u` and `ε⁴ u`. -/
theorem form_wordsFour {lam : ℂ} {F : USeries} (h : (F - baseSeries lam).Typed 3 3)
    {w : CombOf (glSuper 1)} (hw : wordSumOf (glSuper 1) w = evalUnivIn 1 (F 4 1)) :
    topWaves.form (bracketOf (glSuper 1) (lam • discWords (glSuper 1)) w) = lam * lam := by
  rw [map_smul, LinearMap.smul_apply, map_smul, bracketOf_disc, hw, eval_disc_four h 1, map_smul,
    map_smul, form_disc_four, smul_eq_mul, smul_eq_mul, mul_one]

/-- **The coefficient of** `μ_∅ μ_∅ μ_{012}`. -/
theorem cubic_top {lam : ℂ} {F : USeries} (h : IsQuantization lam F)
    {c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ} (hc : (F - baseSeries lam) 2 1 = algToUnivIn (cubicAlg c)) :
    c.1 = lam / 2 := by
  obtain ⟨hF, hF0⟩ := typed_of_sub h.ext
  obtain ⟨e, he, hz, hcs, h11, h21, h31⟩ := exists_wordsAt h.ext 1 (wordsTwo_odd lam c)
    (wordsTwo_sum hc) (wordsThree_odd lam) (wordsThree_sum h.ext)
  have h1 := TestWaves.sum_brackets topWaves_abelian hF hF0 h.defect he hz hcs (a₀ := 5) (by norm_num)
  have h3 : Finset.antidiagonal 5 = {(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0)} := by decide
  rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h1
  dsimp only at h1
  rw [hz 0 1 (.inl rfl), map_zero, map_zero, LinearMap.zero_apply, map_zero,
    bracketOf_symm _ (he.odd 1 1) (he.odd 4 1), bracketOf_symm _ (he.odd 3 1) (he.odd 2 1), h11, h21,
    h31, form_wordsFour h.ext (he.sum 4 1), form_wordsThree] at h1
  have h6 : lam * (2 * (lam - 2 * c.1)) = 0 := by linear_combination h1
  have h7 := (mul_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left h.lam_ne_zero)).resolve_left two_ne_zero
  linear_combination -(1 / 2 : ℂ) * h7

end

end BCOV.CubicTerm
end

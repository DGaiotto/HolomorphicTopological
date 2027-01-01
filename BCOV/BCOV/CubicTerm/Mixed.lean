module

public import BCOV.CubicTerm.Coefficients
public import BCOV.TheoremA

/-!
# The coefficients of `μ_∅ μ_a μ_{bᶜ}`

**The coefficients of** `μ_∅ μ_a μ_{bᶜ}` in a quantization with disk coupling `lam` are `± lam` for
`a = b` and zero otherwise (`cubic_mixed`). This is the equation of `Coefficients.lean` for one open
field, with a constant field `μ_b` and a field `μ_∅` with the momentum `e_a`.
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

/-! ## The coefficients of `μ_∅ μ_a μ_{bᶜ}` -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Signs -/

/-- The sign of the insertion of `b` into its complement. -/
def complSign : Fin 3 → ℤ := ![1, -1, 1]

theorem complSign_sq (b : Fin 3) : (complSign b : ℂ) * complSign b = 1 := by
  fin_cases b <;> norm_num [complSign]

theorem shuffleSign_empty_univ : BCOV.shuffleSign ∅ Finset.univ = 1 := by
  unfold BCOV.shuffleSign
  rw [ite_eq_left ⟨Finset.disjoint_empty_left _, Finset.empty_union _⟩]
  have h : inversions ∅ Finset.univ = 0 := by decide
  rw [h, pow_zero]

theorem insertSign_compl (b : Fin 3) : insertSign b {b}ᶜ = (complSign b : ℂ) := by
  unfold insertSign
  rw [ite_eq_right (by simp)]
  have h : ∀ b : Fin 3, (({b}ᶜ : Finset (Fin 3)).filter fun x => x < b).card = b.val := by decide
  rw [h b]
  fin_cases b <;> norm_num [complSign]

theorem sign_compl (c b : Fin 3) : insertSign c {b}ᶜ * BCOV.shuffleSign ∅ (insert c {b}ᶜ) =
    if c = b then (complSign b : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have h1 : insert c ({c}ᶜ : Finset (Fin 3)) = Finset.univ := by
      ext x
      by_cases hx : x = c <;> simp [hx]
    rw [h1, insertSign_compl, shuffleSign_empty_univ, mul_one]
  · have h1 : insertSign c {b}ᶜ = 0 := by
      unfold insertSign
      exact ite_eq_left (by simp [h])
    rw [h1, zero_mul]

theorem evalUnivAlg_letterC (K : ℕ) (I : Finset (Fin 3)) :
    evalUnivAlg K (letterC I) = closedJet (glSuper K) I 0 := evalUnivAlg_closed K I 0 0

theorem reflect_closed (A : TracedSuperAlg) (I : Finset (Fin 3)) :
    reflectFields (bcovOdd A) 3 (closedJet A I 0) =
      (if I.card % 2 = 1 then (-1 : ℂ) else 1) • closedJet A I 0 := by
  rw [closedJet, reflect_jet, fieldSign, bcovOdd]
  refine congrArg (· • _) ?_
  by_cases h : I.card % 2 = 1 <;> simp [h]

/-! ### The variation under the first disc -/

namespace TestWaves

variable {n : ℕ} {W : TestWaves (glSuper 1) n}

/-- The amplitudes of the derivative of the open field. -/
def opDeriv (W : TestWaves (glSuper 1) n) (a : Fin 3) (r : Fin n) : ℤ := W.op entry r * W.mom r a

/-- The amplitudes of the derivative of `μ_∅`. -/
def clDeriv (W : TestWaves (glSuper 1) n) (a : Fin 3) (r : Fin n) : ℤ := W.cl ∅ r * W.mom r a

/-- The variation under the bracket with the first disc, on the plane waves. -/
def var (W : TestWaves (glSuper 1) n) : Alg (bcovOdd (glSuper 1)) 3 →ₗ[ℂ] Module.End ℂ (Occ n → ℂ) :=
  W.eval.toLinearMap ∘ₗ (disk0Deriv (glSuper 1)).toAlg

theorem var_mul (x y : Alg (bcovOdd (glSuper 1)) 3) : W.var (x * y) = W.var x * W.eval y +
    W.eval (reflectFields (bcovOdd (glSuper 1)) 3 x) * W.var y := by
  change W.eval ((disk0Deriv (glSuper 1)).toAlg (x * y)) = _
  rw [OddJetDeriv.toAlg_mul, map_add, map_mul, map_mul]
  rfl

theorem var_closed {I : Finset (Fin 3)} (hI : I.card ≠ 2) : W.var (closedJet (glSuper 1) I 0) = 0 := by
  change W.eval ((disk0Deriv (glSuper 1)).toAlg (jet _ (.closed I 0) 0)) = 0
  rw [OddJetDeriv.toAlg_jet_zero]
  change W.eval (if I.card = 2 then _ else 0) = 0
  rw [ite_eq_right hI, map_zero]

theorem eval_strA (hW : W.Abelian) : W.eval (matStr (glSuper 1) (fieldA (glSuper 1))) =
    W.comb (W.op entry) := (isEntry_fieldA hW).str

theorem var_compl (hW : W.Abelian) (b : Fin 3) : W.var (closedJet (glSuper 1) {b}ᶜ 0) =
    (-(complSign b : ℂ)) • W.comb (W.opDeriv b) := by
  change W.eval ((disk0Deriv (glSuper 1)).toAlg (jet _ (.closed {b}ᶜ 0) 0)) = _
  rw [OddJetDeriv.toAlg_jet_zero]
  have hcard : ({b}ᶜ : Finset (Fin 3)).card = 2 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  change W.eval (if ({b}ᶜ : Finset (Fin 3)).card = 2 then _ else 0) = _
  rw [ite_eq_left hcard, map_neg, map_sum, Finset.sum_eq_single b]
  · rw [map_smul, sign_compl, ite_eq_left rfl, W.eval_deriv_comb b (eval_strA hW)]
    exact (neg_smul_end _ _).symm
  · intro c _ hc
    rw [map_smul, sign_compl, ite_eq_right hc, zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem form_var (hn : n ≠ 0) (x : Alg (bcovOdd (glSuper 1)) 3) :
    W.form ((disk0Deriv (glSuper 1)).toIn (algToIn (bcovOdd (glSuper 1)) 3 x)) = WaveModes.top (W.var x) := by
  rw [oddJetDeriv_toIn_algToIn, W.form_algToIn hn]
  rfl

theorem reflect_fieldA_entry : reflectFields (bcovOdd (glSuper 1)) 3 (fieldA (glSuper 1) entry) =
    -fieldA (glSuper 1) entry := by
  refine (reflect_jet (bcovOdd (glSuper 1)) (.openF entry) 0).trans ?_
  rw [show fieldSign (bcovOdd (glSuper 1)) (.openF entry) = -1 from rfl, neg_one_smul]
  rfl

theorem reflect_derivA_entry (a : Fin 3) :
    reflectFields (bcovOdd (glSuper 1)) 3 (derivA (glSuper 1) a entry) =
      -derivA (glSuper 1) a entry := by
  rw [derivA, openDerivJet, reflect_derivative]
  exact (congrArg _ reflect_fieldA_entry).trans (map_neg _ _)

end TestWaves

end

/-! ## The coefficients of `μ_∅ μ_a μ_{bᶜ}`: the values -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct

/-! ### The plane waves -/

/-- The amplitude of one mode. -/
def one {n : ℕ} (r : Fin n) : Fin n → ℤ := fun s => if s = r then 1 else 0

/-- The momenta of the waves `μ_∅`, `μ_b` and `A`. -/
def mixedMom (a : Fin 3) (r c : Fin 3) : ℤ :=
  if c = a then (if r = 0 then 1 else if r = 2 then -1 else 0) else 0

/-- The amplitudes of the closed fields. -/
def mixedCl (b : Fin 3) (I : Finset (Fin 3)) : Fin 3 → ℤ :=
  if I = ∅ then one 0 else if I = {b} then one 1 else 0

/-- The amplitudes of the open field. -/
def mixedOp (c : (glSuper 1).Index) : Fin 3 → ℤ :=
  letI := Classical.propDecidable (c = entry)
  if c = entry then one 2 else 0

theorem mixedOp_entry : mixedOp entry = one 2 := by
  unfold mixedOp
  exact ite_eq_left rfl

theorem mixedOp_ne {c : (glSuper 1).Index} (hc : c ≠ entry) : mixedOp c = 0 := by
  unfold mixedOp
  exact ite_eq_right hc

/-- **A constant field** `μ_b`, a field `μ_∅` with the momentum `e_a`, and one open field. -/
def mixedWaves (a b : Fin 3) : TestWaves (glSuper 1) 3 where
  odd := ![false, true, true]
  mom := mixedMom a
  cl := mixedCl b
  op := mixedOp
  cl_odd := by decide +revert
  op_odd c r hr := by
    by_cases hc : c = entry
    · subst hc
      rw [mixedOp_entry] at hr
      revert hr
      revert r
      decide
    · rw [mixedOp_ne hc] at hr
      exact (hr rfl).elim
  balanced := by
    change ∀ c, ∑ r, mixedMom a r c = 0
    decide +revert
  shell := by
    change ∀ I r c, c ∈ I → mixedCl b I r ≠ 0 → mixedMom a r c = 0
    decide +revert

theorem mixedWaves_abelian (a b : Fin 3) : (mixedWaves a b).Abelian := fun _ hc => mixedOp_ne hc

/-- The modes of the plane waves. -/
def mixedModes (a : Fin 3) : WaveModes 3 3 := ⟨![false, true, true], mixedMom a⟩

theorem mixed_values : ∀ a b : Fin 3, ∑ k : Fin 3,
    ((mixedModes a).coeffs [mixedCl b {k}, mixedCl b ∅, fun r => one 2 r * mixedMom a r k]
        (fun _ => true) -
      (mixedModes a).coeffs [mixedCl b {k}, one 2, fun r => mixedCl b ∅ r * mixedMom a r k]
        (fun _ => true)) = if a = b then -2 else 0 := by
  decide

theorem mixed_values' : ∀ a b a' b' : Fin 3, (mixedModes a).coeffs
    [mixedCl b ∅, mixedCl b {a'}, fun r => one 2 r * mixedMom a r b'] (fun _ => true) =
      if a' = b ∧ b' = a then -1 else 0 := by
  decide

/-! ### The variation of the cubic interaction -/

namespace TestWaves

variable {n : ℕ} {W : TestWaves (glSuper 1) n}

/-- The variation of the cubic interaction under the first disc. -/
theorem var_cubic (hW : W.Abelian) (c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) :
    W.var (evalUnivAlg 1 (cubicAlg c)) = ∑ a, ∑ b, (c.2.1 a b * complSign b) •
      (W.comb (W.cl ∅) * (W.comb (W.cl {a}) * W.comb (W.opDeriv b))) := by
  have h0 : W.var (closedJet (glSuper 1) ∅ 0) = 0 := var_closed (by simp)
  have h1 (a : Fin 3) : W.var (closedJet (glSuper 1) {a} 0) = 0 := var_closed (by simp)
  have h3 : W.var (closedJet (glSuper 1) Finset.univ 0) = 0 := var_closed (by simp)
  have e : evalUnivAlg 1 (cubicAlg c) =
      c.1 • (closedJet (glSuper 1) ∅ 0 * (closedJet (glSuper 1) ∅ 0 *
        closedJet (glSuper 1) Finset.univ 0)) +
      ∑ a, ∑ b, c.2.1 a b • (closedJet (glSuper 1) ∅ 0 * (closedJet (glSuper 1) {a} 0 *
        closedJet (glSuper 1) {b}ᶜ 0)) +
      c.2.2 • (closedJet (glSuper 1) {0} 0 * (closedJet (glSuper 1) {1} 0 *
        closedJet (glSuper 1) {2} 0)) := by
    simp only [cubicAlg, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_sum, map_mul,
      evalUnivAlg_letterC]
  have hx : W.var (closedJet (glSuper 1) ∅ 0 * (closedJet (glSuper 1) ∅ 0 *
      closedJet (glSuper 1) Finset.univ 0)) = 0 := by
    rw [var_mul, var_mul, h0, h3]
    simp only [zero_mul, mul_zero, add_zero]
  have hz : W.var (closedJet (glSuper 1) {0} 0 * (closedJet (glSuper 1) {1} 0 *
      closedJet (glSuper 1) {2} 0)) = 0 := by
    rw [var_mul, var_mul, h1, h1, h1]
    simp only [zero_mul, mul_zero, add_zero]
  have hy (a b : Fin 3) : W.var (closedJet (glSuper 1) ∅ 0 * (closedJet (glSuper 1) {a} 0 *
      closedJet (glSuper 1) {b}ᶜ 0)) = (complSign b : ℂ) •
        (W.comb (W.cl ∅) * (W.comb (W.cl {a}) * W.comb (W.opDeriv b))) := by
    rw [var_mul, var_mul, h0, h1, var_compl hW, reflect_closed, reflect_closed,
      ite_eq_right (by simp), ite_eq_left (by simp), map_smul, map_smul, W.eval_closed ∅,
      W.eval_closed {a}, zero_mul, zero_mul, zero_add, zero_add, one_smul, smul_mul_smul_comm, neg_one_mul, neg_neg,
      mul_smul_comm]
  rw [e, map_add, map_add, map_smul, map_smul, hx, hz, smul_zero, smul_zero, add_zero, zero_add,
    map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, hy, smul_smul]

theorem disc_identity {R : Type*} [Ring R] (x z h o z' : R) :
    -x * (-z * h - o * -z') = x * (z * h) - x * (o * z') := by noncomm_ring

/-- The variation of the disc with one index. -/
theorem var_disc (hW : W.Abelian) (k : Fin 3) : W.var (closedJet (glSuper 1) {k} 0 *
    matStr (glSuper 1) (matMul (glSuper 1) (fieldA (glSuper 1)) (derivA (glSuper 1) k))) =
      W.comb (W.cl {k}) * (W.comb (W.cl ∅) * W.comb (W.opDeriv k)) -
        W.comb (W.cl {k}) * (W.comb (W.op entry) * W.comb (W.clDeriv k)) := by
  have h1 : W.var (closedJet (glSuper 1) {k} 0) = 0 := var_closed (by simp)
  have h2 : W.var (matStr (glSuper 1) (matMul (glSuper 1) (fieldA (glSuper 1))
      (derivA (glSuper 1) k))) = -W.comb (W.cl ∅) * W.comb (W.opDeriv k) -
        W.comb (W.op entry) * -W.comb (W.clDeriv k) :=
    ((isEntry_fieldA hW).varMul isVar_fieldA reflect_fieldA_entry (isEntry_derivA hW k)
      (isVar_derivA k)).str
  rw [var_mul, h1, h2, reflect_closed, ite_eq_left (by simp), map_smul, W.eval_closed, zero_mul,
    zero_add, neg_one_smul_end]
  exact disc_identity _ _ _ _ _

theorem top_three (M : WaveModes n 3) (u v w : Fin n → ℤ) :
    WaveModes.top (M.comb u * (M.comb v * M.comb w)) = (M.coeffs [u, v, w] fun _ => true : ℂ) := by
  rw [← M.top_prod]
  simp

end TestWaves

/-! ### The values -/

theorem mixed_opDeriv (a b k : Fin 3) :
    (mixedWaves a b).opDeriv k = fun r => one 2 r * mixedMom a r k :=
  funext fun r => congrArg (fun v : Fin 3 → ℤ => v r * mixedMom a r k) mixedOp_entry

theorem mixed_disc (a b k : Fin 3) : WaveModes.top ((mixedWaves a b).var (closedJet (glSuper 1) {k} 0 *
    matStr (glSuper 1) (matMul (glSuper 1) (fieldA (glSuper 1)) (derivA (glSuper 1) k)))) =
      (((mixedModes a).coeffs [mixedCl b {k}, mixedCl b ∅, fun r => one 2 r * mixedMom a r k]
        (fun _ => true) - (mixedModes a).coeffs [mixedCl b {k}, one 2,
          fun r => mixedCl b ∅ r * mixedMom a r k] (fun _ => true) : ℤ) : ℂ) := by
  rw [TestWaves.var_disc (mixedWaves_abelian a b), map_sub, TestWaves.top_three,
    TestWaves.top_three, mixed_opDeriv, show (mixedWaves a b).op entry = one 2 from mixedOp_entry,
    Int.cast_sub]
  rfl

theorem mixed_cubic (a b a' b' : Fin 3) : WaveModes.top ((mixedWaves a b).comb ((mixedWaves a b).cl ∅) *
    ((mixedWaves a b).comb ((mixedWaves a b).cl {a'}) *
      (mixedWaves a b).comb ((mixedWaves a b).opDeriv b'))) =
        ((if a' = b ∧ b' = a then -1 else 0 : ℤ) : ℂ) := by
  rw [TestWaves.top_three, mixed_opDeriv, ← mixed_values' a b a' b']
  rfl

/-! ### The coefficients -/

theorem exists_oddWords_coeff {lam : ℂ} {F : USeries} (h : (F - baseSeries lam).Typed 3 3) (K a b : ℕ) :
    ∃ c : CombOf (glSuper K), IsOddComb (glSuper K) c ∧
      wordSumOf (glSuper K) c = evalUnivIn K (F a b) := by
  refine exists_oddWords ?_
  have h3 := reflectIn_eval_of_mem_TL ((typed_of_sub h).1 a b) K
  rwa [ite_eq_right (by decide), neg_one_smul] at h3

/-- **The coefficients of** `μ_∅ μ_a μ_{bᶜ}`. -/
theorem cubic_mixed {lam : ℂ} {F : USeries} (h : IsQuantization lam F)
    {c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ} (hc : (F - baseSeries lam) 2 1 = algToUnivIn (cubicAlg c))
    (a b : Fin 3) : c.2.1 b a = if a = b then complSign a * lam else 0 := by
  let W := mixedWaves a b
  have hW : W.Abelian := mixedWaves_abelian a b
  obtain ⟨hF, hF0⟩ := typed_of_sub h.ext
  obtain ⟨w₂, hw₂, hs₂⟩ := exists_oddWords_coeff h.ext 1 2 1
  obtain ⟨w₃, hw₃, hs₃⟩ := exists_oddWords_coeff h.ext 1 3 1
  obtain ⟨e, he, hz, hcs, h11, h21, -⟩ := exists_wordsAt h.ext 1 hw₂ hs₂ hw₃ hs₃
  have h1 := TestWaves.sum_brackets hW hF hF0 h.defect he hz hcs (a₀ := 3) (by norm_num)
  have h3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h1
  dsimp only at h1
  rw [hz 0 1 (.inl rfl), map_zero, map_zero, LinearMap.zero_apply, map_zero, zero_add, add_zero,
    bracketOf_symm _ (he.odd 1 1) (he.odd 2 1), ← two_mul, h11, h21, map_smul, LinearMap.smul_apply,
    map_smul, bracketOf_disc, hs₂] at h1
  have h4 := (smul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left two_ne_zero)).resolve_left h.lam_ne_zero
  rw [eval_disc_two 1, hc, evalUnivIn_algToUnivIn] at h4
  simp only [map_add, map_smul] at h4
  rw [TestWaves.form_var (by norm_num), TestWaves.var_cubic hW] at h4
  have h5 : W.form ((disk0Deriv (glSuper 1)).toIn (disk10In (glSuper 1))) =
      ((if a = b then -2 else 0 : ℤ) : ℂ) := by
    rw [disk10In, map_sum, map_sum, ← mixed_values a b, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TestWaves.form_var (by norm_num)]
    exact mixed_disc a b k
  have h6 : WaveModes.top (∑ a', ∑ b', (c.2.1 a' b' * complSign b') •
      (W.comb (W.cl ∅) * (W.comb (W.cl {a'}) * W.comb (W.opDeriv b')))) =
        -(c.2.1 b a * complSign a) := by
    have h7 (a' b' : Fin 3) := mixed_cubic a b a' b'
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
    · rw [h7, ite_eq_left ⟨rfl, rfl⟩]
      push_cast
      ring
    · intro b' _ hb
      rw [h7, ite_eq_right fun h => hb h.2, Int.cast_zero, mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
    · intro a' _ ha
      exact Finset.sum_eq_zero fun b' _ => by
        rw [h7, ite_eq_right fun h => ha h.1, Int.cast_zero, mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [h5, h6] at h4
  have h7 := complSign_sq a
  split_ifs at h4 ⊢ with hab <;> push_cast [smul_eq_mul] at h4
  · linear_combination (-(complSign a : ℂ)) * h4 + (-c.2.1 b a) * h7
  · linear_combination (-(complSign a : ℂ)) * h4 + (-c.2.1 b a) * h7

end

end BCOV.CubicTerm
end

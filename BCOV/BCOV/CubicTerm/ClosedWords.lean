module

public import BCOV.CubicTerm.Words

/-!
# Brackets of words in closed letters

The value of plane waves on the bracket of two words `μ_I μ_J μ_K` is an integer which can be computed
(`TestWaves.form_closedWords`). For the coefficient of `μ_0 μ_1 μ_2` the plane waves are a field `μ_0`
with the momentum `e_1`, a constant field `μ_1`, a field `μ_{12}` with the momentum `e_0`, and a field
`μ_∅` (`prodWaves`).
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

/-! ## Brackets of words in closed letters -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct

/-! ### Integral signs -/

/-- `insertSign` as an integer. -/
def insertZ (a : Fin 3) (I : Finset (Fin 3)) : ℤ :=
  if a ∈ I then 0 else (-1) ^ (I.filter fun x => x < a).card

/-- `shuffleSign` as an integer. -/
def shuffleZ (I J : Finset (Fin 3)) : ℤ :=
  if Disjoint I J ∧ I ∪ J = Finset.univ then (-1) ^ inversions I J else 0

/-- The coefficient of `∂_a` in the propagator of `μ_I` and `μ_J`. -/
def pairZ (I J : Finset (Fin 3)) (a : Fin 3) : ℤ := insertZ a J * shuffleZ I (insert a J)

theorem pairZ_cast (I J : Finset (Fin 3)) (a : Fin 3) :
    insertSign a J * BCOV.shuffleSign I (insert a J) = (pairZ I J a : ℂ) := by
  unfold pairZ insertZ shuffleZ insertSign BCOV.shuffleSign
  push_cast
  congr

/-- The propagator joins only fields with two indices in all. -/
theorem pairZ_zero : ∀ I J : Finset (Fin 3), ∀ a, I.card + J.card ≠ 2 → pairZ I J a = 0 := by
  decide

/-- The sign of the letters before the letter `i`. -/
def prefixZ (I : Fin 3 → Finset (Fin 3)) (i : Fin 3) : ℤ :=
  ∏ r : Fin 3, if r < i ∧ (I r).card % 2 = 1 then -1 else 1

/-- The other two letters. -/
def others : Fin 3 → Fin 3 × Fin 3 := ![(1, 2), (0, 2), (0, 1)]

/-- The word with the letters `μ_{I r}`. -/
abbrev word3 (A : TracedSuperAlg) (I : Fin 3 → Finset (Fin 3)) : JetWord (BCOVField A) 3 :=
  closedWord A (I 0) (I 1) (I 2)

theorem word3_label (A : TracedSuperAlg) (I : Fin 3 → Finset (Fin 3)) (i : Fin 3) :
    (word3 A I).label i = .closed (I i) 0 := by
  fin_cases i <;> rfl

theorem word3_rest (A : TracedSuperAlg) (I : Fin 3 → Finset (Fin 3)) (i : Fin 3) :
    wordRest (bcovOdd A) (word3 A I) i =
      closedJet A (I (others i).1) 0 * closedJet A (I (others i).2) 0 := by
  have h0 : (List.finRange 3).filter (· ≠ (0 : Fin 3)) = [1, 2] := by decide
  have h1 : (List.finRange 3).filter (· ≠ (1 : Fin 3)) = [0, 2] := by decide
  have h2 : (List.finRange 3).filter (· ≠ (2 : Fin 3)) = [0, 1] := by decide
  have hl (r : Fin 3) : polyDeriv (bcovOdd A) ((word3 A I).jet r)
      (jet (bcovOdd A) ((word3 A I).label r) 0) = closedJet A (I r) 0 := by
    rw [word3_label]
    change polyDeriv (bcovOdd A) 1 _ = _
    rw [map_one]
    rfl
  have hp (r s : Fin 3) : (List.map (fun r : Fin 3 => polyDeriv (bcovOdd A) ((word3 A I).jet r)
      (jet (bcovOdd A) ((word3 A I).label r) 0)) [r, s]).prod =
        closedJet A (I r) 0 * closedJet A (I s) 0 := by
    rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
      mul_one, hl, hl]
  unfold wordRest
  fin_cases i
  · change (List.map _ ((List.finRange 3).filter (· ≠ (0 : Fin 3)))).prod = _
    rw [h0]
    exact hp 1 2
  · change (List.map _ ((List.finRange 3).filter (· ≠ (1 : Fin 3)))).prod = _
    rw [h1]
    exact hp 0 2
  · change (List.map _ ((List.finRange 3).filter (· ≠ (2 : Fin 3)))).prod = _
    rw [h2]
    exact hp 0 1

theorem word3_prefix (A : TracedSuperAlg) (I : Fin 3 → Finset (Fin 3)) (i : Fin 3) :
    wordPrefixSign (bcovOdd A) (word3 A I).label i = (prefixZ I i : ℂ) := by
  unfold wordPrefixSign prefixZ oddPlaces
  rw [← Finset.prod_const, Finset.prod_filter, Finset.prod_filter]
  push_cast
  change ∏ r : Fin 3, _ = _
  refine Finset.prod_congr rfl fun r _ => ?_
  have h : bcovOdd A ((word3 A I).label r) = decide ((I r).card % 2 = 1) := by
    rw [word3_label]
    rfl
  change (if bcovOdd A ((word3 A I).label r) = true then if r < i then (-1 : ℂ) else 1 else 1) = _
  rw [h]
  by_cases h1 : r < i <;> by_cases h2 : (I r).card % 2 = 1 <;> simp [h1, h2]

theorem word3_sign (A : TracedSuperAlg) {I : Fin 3 → Finset (Fin 3)}
    (hI : ((I 0).card + (I 1).card + (I 2).card) % 2 = 1) (J : Fin 3 → Finset (Fin 3)) (i j : Fin 3)
    (hij : (I i).card + (J j).card = 2) : binarySign (bcovOdd A) (word3 A I) (word3 A J) i j =
      ((if (I i).card % 2 = 1 then prefixZ I i * prefixZ J j else 1 : ℤ) : ℂ) := by
  have h (K : Fin 3 → Finset (Fin 3)) (r : Fin 3) :
      bcovOdd A ((word3 A K).label r) = decide ((K r).card % 2 = 1) := by
    rw [word3_label]
    rfl
  have h1 := binarySign_odd_same (bcovOdd A) (word3 A I) (word3 A J) i j (closedWord_odd A hI) (by
    rw [h, h]
    refine decide_eq_decide.mpr ?_
    omega)
  rw [h1, word3_prefix, word3_prefix, h]
  by_cases h2 : (I i).card % 2 = 1 <;> simp [h2]

/-! ### The values -/

/-- The value of two contracted words, an integer. -/
def valZ {n : ℕ} (M : WaveModes n 3) (cl : Finset (Fin 3) → Fin n → ℤ) (I J : Fin 3 → Finset (Fin 3)) : ℤ :=
  ∑ i, ∑ j, if (I i).card + (J j).card = 2 then
    -(if (I i).card % 2 = 1 then prefixZ I i * prefixZ J j else 1) * ∑ a, pairZ (I i) (J j) a *
      (M.coeffs [fun r => cl (I (others i).1) r * M.mom r a, cl (I (others i).2),
          cl (J (others j).1), cl (J (others j).2)] (fun _ => true) +
        M.coeffs [cl (I (others i).1), fun r => cl (I (others i).2) r * M.mom r a,
          cl (J (others j).1), cl (J (others j).2)] (fun _ => true)) else 0

namespace TestWaves

variable {A : TracedSuperAlg} {n : ℕ} (W : TestWaves A n)

theorem top_four (M : WaveModes n 3) (u v w x : Fin n → ℤ) :
    WaveModes.top (M.comb u * M.comb v * (M.comb w * M.comb x)) =
      (M.coeffs [u, v, w, x] fun _ => true : ℂ) := by
  rw [← M.top_prod]
  simp [mul_assoc]

/-- The contraction of two letters. -/
theorem top_pair (I J : Finset (Fin 3)) (x y : Alg (bcovOdd A) 3) (Y : Module.End ℂ (Occ n → ℂ)) :
    WaveModes.top (W.eval (polyDeriv (bcovOdd A) (substNeg 3 ((bcovEmb A).effPair (doubledPairing A) rfl
      (.closed I 0) (.closed J 0) * 1) * 1) (x * y)) * Y) = ∑ a, (pairZ I J a : ℂ) *
        WaveModes.top ((W.eval ((derivatives (bcovOdd A) 3).D a x) * W.eval y +
          W.eval x * W.eval ((derivatives (bcovOdd A) 3).D a y)) * Y) := by
  have h1 : substNeg 3 ((bcovEmb A).effPair (doubledPairing A) rfl (.closed I 0) (.closed J 0) * 1) * 1 =
      ∑ a : Fin 3, MvPolynomial.C (pairZ I J a : ℂ) * MvPolynomial.X a := by
    have h2 : (bcovEmb A).effPair (doubledPairing A) rfl (.closed I 0) (.closed J 0) = _ :=
      bcov_effPair_closed_zero A I J
    rw [mul_one, mul_one, h2, map_neg, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, substNeg_X, pairZ_cast]
    have h3 : substNeg 3 (MvPolynomial.C (pairZ I J a : ℂ)) = MvPolynomial.C (pairZ I J a : ℂ) := by
      unfold substNeg
      rw [MvPolynomial.aeval_C]
      rfl
    rw [h3]
    ring
  rw [h1, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, polyDeriv_C, polyDeriv_X, map_smul,
    W.eval_deriv_mul, smul_mul_assoc, map_smul, smul_eq_mul]

/-- **The value of the bracket of two words in closed letters.** -/
theorem form_closedWords (hn : n ≠ 0) {I : Fin 3 → Finset (Fin 3)}
    (hI : ((I 0).card + (I 1).card + (I 2).card) % 2 = 1) (J : Fin 3 → Finset (Fin 3)) :
    W.form ((bcovEmb A).effBinaryContraction (doubledPairing A) (word3 A I) (word3 A J)) =
      (valZ W.toWaveModes W.cl I J : ℂ) := by
  unfold JetEmbedding.effBinaryContraction valZ
  rw [ite_eq_left (by change 2 < 3 + 3; norm_num), map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Fin 3 at i j
  have hd : diagonal (3 + 0) 2 = -1 := by unfold diagonal; norm_num
  rw [map_smul, W.form_algToIn hn, map_mul W.eval, word3_rest, word3_rest, word3_label, word3_label]
  change _ • WaveModes.top (W.eval (polyDeriv (bcovOdd A) (substNeg 3 ((bcovEmb A).effPair
    (doubledPairing A) rfl (.closed (I i) 0) (.closed (J j) 0) * 1) * 1) _) * _) = _
  rw [top_pair, hd]
  by_cases hij : (I i).card + (J j).card = 2
  · rw [ite_eq_left hij, word3_sign A hI J i j hij, smul_eq_mul]
    push_cast
    rw [neg_mul, one_mul]
    refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun a _ => ?_)
    refine congrArg (_ * ·) ?_
    rw [W.eval_deriv_comb a (W.eval_closed _), W.eval_deriv_comb a (W.eval_closed _), map_mul W.eval,
      W.eval_closed, W.eval_closed, W.eval_closed, W.eval_closed, add_mul, map_add, top_four, top_four]
  · rw [ite_eq_right hij, Int.cast_zero, Finset.sum_eq_zero fun a _ => ?_, smul_zero]
    rw [pairZ_zero _ _ a hij, Int.cast_zero, zero_mul]

end TestWaves

end

/-! ## The coefficient of `μ_0 μ_1 μ_2`: the plane waves -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct

/-- The momenta of the waves `μ_∅`, `μ_0`, `μ_1`, `μ_{12}`. -/
def prodMom : Fin 4 → Fin 3 → ℤ := ![![-1, -1, 0], ![0, 1, 0], ![0, 0, 0], ![1, 0, 0]]

/-- The amplitudes of the closed fields. -/
def prodCl (I : Finset (Fin 3)) : Fin 4 → ℤ :=
  if I = ∅ then one 0 else if I = {0} then one 1 else if I = {1} then one 2 else
    if I = {0}ᶜ then one 3 else 0

/-- The modes. -/
def prodModes : WaveModes 4 3 := ⟨![false, true, true, false], prodMom⟩

/-- **Four closed waves.** -/
def prodWaves : TestWaves (glSuper 0) 4 where
  toWaveModes := prodModes
  cl := prodCl
  op b := (b.1.elim Fin.elim0 Fin.elim0 : False).elim
  cl_odd := by
    change ∀ I r, prodCl I r ≠ 0 → (![false, true, true, false] : Fin 4 → Bool) r =
      decide (I.card % 2 = 1)
    decide
  op_odd b := (b.1.elim Fin.elim0 Fin.elim0 : False).elim
  balanced := by
    change ∀ c, ∑ r, prodMom r c = 0
    decide
  shell := by
    change ∀ I r c, c ∈ I → prodCl I r ≠ 0 → prodMom r c = 0
    decide

/-- The five words of the cubic interaction. -/
def fiveWords : Fin 5 → Fin 3 → Finset (Fin 3) :=
  ![![∅, ∅, Finset.univ], ![∅, {0}, {0}ᶜ], ![∅, {1}, {1}ᶜ], ![∅, {2}, {2}ᶜ], ![{0}, {1}, {2}]]

/-- The values of the brackets. -/
theorem five_values : ∀ p q : Fin 5, valZ prodModes prodCl (fiveWords p) (fiveWords q) =
    if (p = 1 ∧ q = 4) ∨ (p = 4 ∧ q = 1) then valZ prodModes prodCl (fiveWords 1) (fiveWords 4) else
      if (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) then valZ prodModes prodCl (fiveWords 1) (fiveWords 2)
        else 0 := by
  decide

theorem five_values' : valZ prodModes prodCl (fiveWords 1) (fiveWords 4) = 1 ∧
    valZ prodModes prodCl (fiveWords 1) (fiveWords 2) = 1 := by
  decide

end

end BCOV.CubicTerm
end

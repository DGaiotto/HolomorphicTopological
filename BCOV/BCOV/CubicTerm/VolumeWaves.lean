module

public import BCOV.CubicTerm.Words

/-!
# The coefficient of `μ_∅ μ_∅ μ_{012}`: the plane waves

The equation of `Coefficients.lean` for three open fields with the momenta `e_0`, `e_1`, `e_2`, a
constant field `μ_{012}` and a field `μ_∅`. On these plane waves the bracket of the disc with three
open letters and the cubic interaction is given by the closed derivation of `BCOV`
(`form_disc20_cubic`). The other brackets of discs vanish.
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

/-! ## The coefficient of `μ_∅ μ_∅ μ_{012}`: the plane waves -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct

/-- The momenta of the waves `μ_∅`, `μ_{012}` and of the three open waves. -/
def topMom (r : Fin 5) (c : Fin 3) : ℤ :=
  if r = 0 then -1 else if r.val = c.val + 2 then 1 else 0

/-- The amplitudes of the closed fields. -/
def topCl (I : Finset (Fin 3)) : Fin 5 → ℤ :=
  if I = ∅ then one 0 else if I = Finset.univ then one 1 else 0

/-- The amplitudes of the first diagonal entry of the open field. -/
def topOne (r : Fin 5) : ℤ := if 2 ≤ r.val then 1 else 0

/-- The amplitudes of the open field. -/
def topOp (c : (glSuper 1).Index) : Fin 5 → ℤ :=
  letI := Classical.propDecidable (c = entry)
  if c = entry then topOne else 0

theorem topOp_entry : topOp entry = topOne := by
  unfold topOp
  exact ite_eq_left rfl

theorem topOp_ne {c : (glSuper 1).Index} (hc : c ≠ entry) : topOp c = 0 := by
  unfold topOp
  exact ite_eq_right hc

/-- The modes. -/
def topModes : WaveModes 5 3 := ⟨fun r => decide (r ≠ 0), topMom⟩

/-- **A constant field** `μ_{012}`, a field `μ_∅`, and three open fields. -/
def topWaves : TestWaves (glSuper 1) 5 where
  toWaveModes := topModes
  cl := topCl
  op := topOp
  cl_odd := by
    change ∀ I r, topCl I r ≠ 0 → decide (r ≠ 0) = decide (I.card % 2 = 1)
    decide
  op_odd c r hr := by
    by_cases hc : c = entry
    · subst hc
      rw [topOp_entry] at hr
      revert hr
      revert r
      change ∀ r, topOne r ≠ 0 → decide (r ≠ 0) = true
      decide
    · rw [topOp_ne hc] at hr
      exact (hr rfl).elim
  balanced := by
    change ∀ c, ∑ r, topMom r c = 0
    decide
  shell := by
    change ∀ I r c, c ∈ I → topCl I r ≠ 0 → topMom r c = 0
    decide

theorem topWaves_abelian : topWaves.Abelian := fun _ hc => topOp_ne hc

/-- The sign of a permutation of three indices. -/
def leviZ (i j k : Fin 3) : ℤ :=
  if i = j ∨ j = k ∨ i = k then 0 else if (i.val + 1) % 3 = j.val then 1 else -1

theorem leviCivita_eq : ∀ i j k : Fin 3, leviCivita i j k = (leviZ i j k : ℂ) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita, leviZ]

theorem leviZ_mul (a b c : Fin 3) (x : ℤ) :
    leviZ a b c * x = if a = b ∨ b = c ∨ a = c then 0 else leviZ a b c * x := by
  unfold leviZ
  split_ifs <;> simp

/-- The amplitudes of the derivatives of the open field. -/
def topD (a : Fin 3) (r : Fin 5) : ℤ := topOne r * topMom r a

/-- The amplitudes of the derivatives of the field `μ_∅`. -/
def topZ (a : Fin 3) (r : Fin 5) : ℤ := topCl ∅ r * topMom r a

/-- The second derivatives of the open field. -/
def topDD (a b : Fin 3) (r : Fin 5) : ℤ := topOne r * topMom r a * topMom r b

/-- The coefficient of the product of all parameters. -/
def topC (L : List (Fin 5 → ℤ)) : ℤ := topModes.coeffs L fun _ => true

theorem top_disc_value : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviZ a b c *
    (topC [topCl Finset.univ, topZ a, topD b, topOne, topD c] -
      topC [topCl Finset.univ, topD a, topZ b, topOne, topD c] +
        topC [topCl Finset.univ, topD a, topD b, topCl ∅, topD c] -
          topC [topCl Finset.univ, topD a, topD b, topOne, topZ c]) = 24 := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    leviZ_mul a b c _]
  decide

theorem top_cubic_value : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviZ a b c *
    (topC [topD a, topD b, topD c, topCl ∅, topCl Finset.univ] +
      topC [topOne, topDD b a, topD c, topCl ∅, topCl Finset.univ] +
        topC [topOne, topD b, topDD c a, topCl ∅, topCl Finset.univ] +
      (topC [topCl ∅, topD a, topD b, topD c, topCl Finset.univ] +
        topC [topCl ∅, topOne, topDD b a, topD c, topCl Finset.univ] +
          topC [topCl ∅, topOne, topD b, topDD c a, topCl Finset.univ])) = -12 := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    leviZ_mul a b c _]
  decide

end

/-! ## The coefficient of `μ_∅ μ_∅ μ_{012}`: the brackets of the discs -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Counting letters -/

/-- The number of open letters. -/
def openLetters {A : TracedSuperAlg} : BCOVField A → ℕ
  | .closed _ _ => 0
  | .openF _ => 1

/-- The number of closed letters. -/
def closedLetters {A : TracedSuperAlg} : BCOVField A → ℕ
  | .closed _ _ => 1
  | .openF _ => 0

theorem topOp_ne_zero {b : (glSuper 1).Index} {r : Fin 5} (h : topOp b r ≠ 0) : topOne r ≠ 0 := by
  by_cases hb : b = entry
  · rwa [hb, topOp_entry] at h
  · rw [topOp_ne hb] at h
    exact (h rfl).elim

theorem letterDeg_open : topWaves.LetterDeg (fun r => decide (2 ≤ r.val)) openLetters := by
  intro i r h
  cases i with
  | openF b =>
    have h1 : ∀ r, topOne r ≠ 0 → (if decide (2 ≤ r.val) = true then 1 else 0) = 1 := by decide
    exact h1 r (topOp_ne_zero h)
  | closed I k =>
    cases k with
    | succ k => exact (h rfl).elim
    | zero =>
      have h1 : ∀ I r, topCl I r ≠ 0 → (if decide (2 ≤ r.val) = true then 1 else 0) = 0 := by decide
      exact h1 I r h

theorem letterDeg_closed : topWaves.LetterDeg (fun r => decide (r.val < 2)) closedLetters := by
  intro i r h
  cases i with
  | openF b =>
    have h1 : ∀ r, topOne r ≠ 0 → (if decide (r.val < 2) = true then 1 else 0) = 0 := by decide
    exact h1 r (topOp_ne_zero h)
  | closed I k =>
    cases k with
    | succ k => exact (h rfl).elim
    | zero =>
      have h1 : ∀ I r, topCl I r ≠ 0 → (if decide (r.val < 2) = true then 1 else 0) = 1 := by decide
      exact h1 I r h

theorem count_open : WaveModes.count (n := 5) (fun r => decide (2 ≤ r.val)) (fun _ => true) = 3 := by
  decide

theorem count_closed : WaveModes.count (n := 5) (fun r => decide (r.val < 2)) (fun _ => true) = 2 := by
  decide

/-- The closed fields `μ_{jk}` vanish on the plane waves. -/
theorem topCl_pair : ∀ j k : Fin 3, topCl {j, k} = 0 := by decide

/-! ### Brackets which vanish -/

/-- The propagator does not join the fields `μ_{∅,1}`. -/
theorem form_disc11 (y₀ y₁ : JetWord (BCOVField (glSuper 1)) 3) (h : ∃ p, y₀ = disk11Word (glSuper 1) p) :
    topWaves.form ((bcovEmb (glSuper 1)).effBinaryContraction (doubledPairing (glSuper 1)) y₀ y₁) =
      0 := by
  obtain ⟨p, rfl⟩ := h
  refine TestWaves.form_contraction_zero (by norm_num) _ _ fun i j P hP => ?_
  by_cases hi : i = 0
  · subst hi
    exact (hP (bcov_effPair_higher_left (glSuper 1) ∅ 0 _)).elim
  · rw [TestWaves.eval_polyDeriv_zero (TestWaves.eval_wordRest_zero (s := 0) (Ne.symm hi)
      (topWaves.eval_closed_succ ∅ 0)), zero_mul, map_zero]

theorem form_disc20_disc10 (y₀ y₁ : JetWord (BCOVField (glSuper 1)) 3)
    (h : ∃ p, y₀ = disk20Word (glSuper 1) p) (h' : ∃ p, y₁ = disk10Word (glSuper 1) p) :
    topWaves.form ((bcovEmb (glSuper 1)).effBinaryContraction (doubledPairing (glSuper 1)) y₀ y₁) =
      0 := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := h'
  refine TestWaves.form_contraction_zero (by norm_num) _ _ fun i j P hP => ?_
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      refine TestWaves.top_term_zero letterDeg_closed _ _ _ _ _ ?_
      rw [count_closed]
      have h1 : (List.finRange 4).filter (· ≠ (0 : Fin 4)) = [1, 2, 3] := by decide
      have h2 : (List.finRange 3).filter (· ≠ (0 : Fin 3)) = [1, 2] := by decide
      change (List.map _ ((List.finRange 4).filter (· ≠ (0 : Fin 4)))).sum +
        (List.map _ ((List.finRange 3).filter (· ≠ (0 : Fin 3)))).sum ≠ 2
      rw [h1, h2]
      simp [closedLetters]
    · refine (hP ?_).elim
      have h1 : ∃ b, (disk10Word (glSuper 1) q).label j = .openF b := by
        change Fin 3 at j
        fin_cases j
        · exact (hj rfl).elim
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := h1
      rw [hb]
      exact bcov_effPair_closed_open (glSuper 1) _ _ b
  · have h1 : topWaves.eval (jet _ ((disk20Word (glSuper 1) p).label 0) 0) = 0 := by
      refine (topWaves.eval_closed {p.1, p.2.1}).trans ?_
      rw [show topWaves.cl {p.1, p.2.1} = 0 from topCl_pair _ _, topWaves.comb_zero]
    rw [TestWaves.eval_polyDeriv_zero (TestWaves.eval_wordRest_zero (s := 0) (Ne.symm hi) h1),
      zero_mul, map_zero]

/-- The contraction of a word with at most two open letters and a word in closed letters. -/
theorem form_few_open (y₀ : JetWord (BCOVField (glSuper 1)) 3) (I J K : Finset (Fin 3))
    (h : ∀ i, (((List.finRange y₀.len).filter (· ≠ i)).map fun r => openLetters (y₀.label r)).sum < 3) :
    topWaves.form ((bcovEmb (glSuper 1)).effBinaryContraction (doubledPairing (glSuper 1)) y₀
      (closedWord (glSuper 1) I J K)) = 0 := by
  refine TestWaves.form_contraction_zero (by norm_num) _ _ fun i j P _ => ?_
  refine TestWaves.top_term_zero letterDeg_open _ _ _ _ _ ?_
  rw [count_open]
  have h1 : (((List.finRange (closedWord (glSuper 1) I J K).len).filter (· ≠ j)).map
      fun r => openLetters ((closedWord (glSuper 1) I J K).label r)).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    change Fin 3 at r
    fin_cases r <;> rfl
  rw [h1, add_zero]
  exact (h i).ne

/-- With a word in closed letters there is only the closed channel. -/
theorem closedChannel_closedWord (A : TracedSuperAlg) (y₀ : JetWord (BCOVField A) 3)
    (I J K : Finset (Fin 3)) : closedChannelContraction A y₀ (closedWord A I J K) =
      (bcovEmb A).effBinaryContraction (doubledPairing A) y₀ (closedWord A I J K) := by
  have h : openChannelContraction A y₀ (closedWord A I J K) = 0 := by
    unfold openChannelContraction
    split_ifs
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right fun h => ?_
      have h1 : isClosedField A ((closedWord A I J K).label j) = true := by
        change Fin 3 at j
        fin_cases j <;> rfl
      rw [h1] at h
      exact Bool.noConfusion h.2
    · rfl
  rw [effBinaryContraction_eq_closed_add_open, h, add_zero]

/-- The bracket of the words of a disc and a word. -/
theorem form_bracket_single {A : TracedSuperAlg} {n : ℕ} (W : TestWaves A n) {ι : Type} [Fintype ι]
    (w : ι → JetWord (BCOVField A) 3) (e : ι → ℂ) (y : JetWord (BCOVField A) 3) (z : ℂ) :
    W.form (bracketOf A (∑ p, Finsupp.single (w p) (e p)) (Finsupp.single y z)) =
      z * ∑ p, e p * W.form ((bcovEmb A).effBinaryContraction (doubledPairing A) (w p) y) := by
  rw [map_sum, LinearMap.sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bracketOf, Finsupp.linearCombination_single, LinearMap.smul_apply,
    Finsupp.linearCombination_single, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **The bracket of the disc with three open letters** and a word in closed letters. -/
theorem form_disc20_closed (I J K : Finset (Fin 3)) (z : ℂ) :
    -(6 : ℂ)⁻¹ * topWaves.form (bracketOf (glSuper 1) (disc20Words (glSuper 1))
      (Finsupp.single (closedWord (glSuper 1) I J K) z)) =
        z * topWaves.form (disk1ClosedDerivIn (glSuper 1) ((trivialPairing (bcovOdd (glSuper 1)) 3
          0).wordClass (closedWord (glSuper 1) I J K))) := by
  have h := congrArg topWaves.form
    (disk1Closed_binary_eq_disk1ClosedDerivIn (glSuper 1) (closedWord (glSuper 1) I J K))
  rw [← wordClass_eq_algToIn (T := 0)] at h
  have h0 (a : (glSuper 1).Index) : topWaves.form ((bcovEmb (glSuper 1)).effBinaryContraction
      (doubledPairing (glSuper 1)) (disk0Word (glSuper 1) a) (closedWord (glSuper 1) I J K)) = 0 := by
    refine form_few_open _ I J K fun i => ?_
    change Fin 2 at i
    have h1 : (List.finRange 2).filter (· ≠ (0 : Fin 2)) = [1] := by decide
    have h2 : (List.finRange 2).filter (· ≠ (1 : Fin 2)) = [0] := by decide
    fin_cases i
    · change (List.map _ ((List.finRange 2).filter (· ≠ (0 : Fin 2)))).sum < 3
      rw [h1]
      simp [openLetters]
    · change (List.map _ ((List.finRange 2).filter (· ≠ (1 : Fin 2)))).sum < 3
      rw [h2]
      simp [openLetters]
  have h1 (p : Fin 3 × (glSuper 1).Index × (glSuper 1).Index) : topWaves.form ((bcovEmb
      (glSuper 1)).effBinaryContraction (doubledPairing (glSuper 1)) (disk10Word (glSuper 1) p)
        (closedWord (glSuper 1) I J K)) = 0 := by
    refine form_few_open _ I J K fun i => ?_
    change Fin 3 at i
    have h1 : (List.finRange 3).filter (· ≠ (0 : Fin 3)) = [1, 2] := by decide
    have h2 : (List.finRange 3).filter (· ≠ (1 : Fin 3)) = [0, 2] := by decide
    have h3 : (List.finRange 3).filter (· ≠ (2 : Fin 3)) = [0, 1] := by decide
    fin_cases i
    · change (List.map _ ((List.finRange 3).filter (· ≠ (0 : Fin 3)))).sum < 3
      rw [h1]
      simp [openLetters]
    · change (List.map _ ((List.finRange 3).filter (· ≠ (1 : Fin 3)))).sum < 3
      rw [h2]
      simp [openLetters]
    · change (List.map _ ((List.finRange 3).filter (· ≠ (2 : Fin 3)))).sum < 3
      rw [h3]
      simp [openLetters]
  rw [disc20Words, form_bracket_single]
  simp only [closedChannel_closedWord, map_add, map_sum, map_smul, h0, h1, mul_zero,
    Finset.sum_const_zero, zero_add, smul_eq_mul] at h
  rw [← h, mul_left_comm]
  refine congrArg (fun x => z * (-(6 : ℂ)⁻¹ * x)) ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => mul_assoc _ _ _

/-- **The bracket of the disc with three open letters and the cubic interaction.** -/
theorem form_disc20_cubic (c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) :
    -(6 : ℂ)⁻¹ * topWaves.form (bracketOf (glSuper 1) (disc20Words (glSuper 1))
      (cubicWords (glSuper 1) c)) = topWaves.form (disk1ClosedDerivIn (glSuper 1)
        (evalUnivIn 1 (algToUnivIn (cubicAlg c)))) := by
  have h (I J K : Finset (Fin 3)) (z : ℂ) : z * topWaves.form (disk1ClosedDerivIn (glSuper 1)
      ((trivialPairing (bcovOdd (glSuper 1)) 3 0).wordClass (closedWord (glSuper 1) I J K))) =
        topWaves.form (disk1ClosedDerivIn (glSuper 1)
          (wordSumOf (glSuper 1) (Finsupp.single (closedWord (glSuper 1) I J K) z))) := by
    rw [wordSumOf, Finsupp.linearCombination_single, map_smul, map_smul, smul_eq_mul]
  rw [← cubicWords_sum, cubicWords]
  simp only [map_add, map_sum, mul_add, Finset.mul_sum, form_disc20_closed, h]

end

end BCOV.CubicTerm
end

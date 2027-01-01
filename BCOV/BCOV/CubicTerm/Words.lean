module

public import BCOV.CubicTerm.Mixed

/-!
# Contractions of words on plane waves

* `TestWaves.form_contraction_zero`: a contraction of two words vanishes on the plane waves if all its
  terms do. The number of letters which carry given modes is counted by `TestWaves.hasDeg_wordRest`.
* `cubicWords`, `disc10Words`, `disc20Words`, `disc11Words`: words for the cubic interaction of the
  closed fields and for the discs with two and three open letters.
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

/-! ## Contractions of words on plane waves -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

namespace TestWaves

variable {A : TracedSuperAlg} {n : ℕ} (W : TestWaves A n)

/-- The number of modes of `S` in the letters. -/
def LetterDeg (S : Fin n → Bool) (d : BCOVField A → ℕ) : Prop :=
  ∀ i r, W.amp i r ≠ 0 → (if S r then 1 else 0) = d i

variable {W}

theorem hasDeg_polyDeriv {S : Fin n → Bool} {k : ℕ} {x : Alg (bcovOdd A) 3}
    (hx : WaveModes.HasDeg S k (W.eval x)) (P : MvPolynomial (Fin 3) ℂ) :
    WaveModes.HasDeg S k (W.eval (polyDeriv (bcovOdd A) P x)) := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C c =>
    rw [polyDeriv_C, map_smul]
    exact hx.smul c
  | add P Q hP hQ =>
    rw [map_add, LinearMap.add_apply, map_add]
    exact (hP hx).add (hQ hx)
  | mul_X P b hP =>
    rw [map_mul, mul_apply_eq_comp, polyDeriv_X]
    refine hP ?_
    rw [W.eval_deriv]
    exact WaveModes.HasDeg.commutator W.toWaveModes hx b

theorem hasDeg_letter {S : Fin n → Bool} {d : BCOVField A → ℕ} (hd : W.LetterDeg S d)
    (i : BCOVField A) (P : MvPolynomial (Fin 3) ℂ) :
    WaveModes.HasDeg S (d i) (W.eval (polyDeriv (bcovOdd A) P (jet (bcovOdd A) i 0))) := by
  refine hasDeg_polyDeriv ?_ P
  rw [W.eval_jet]
  exact W.hasDeg_comb (hd i)

/-- **The number of modes of** `S` in a word without one letter. -/
theorem hasDeg_wordRest {S : Fin n → Bool} {d : BCOVField A → ℕ} (hd : W.LetterDeg S d)
    (y : JetWord (BCOVField A) 3) (i : Fin y.len) : WaveModes.HasDeg S
      (((List.finRange y.len).filter (· ≠ i)).map fun r => d (y.label r)).sum
        (W.eval (wordRest (bcovOdd A) y i)) := by
  unfold wordRest
  generalize (List.finRange y.len).filter (· ≠ i) = L
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one]
    exact .one'
  | cons r L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
    exact (hasDeg_letter hd _ _).mul ih

/-- **A contraction of two words** vanishes on the plane waves if all its terms do. -/
theorem form_contraction_zero (hn : n ≠ 0) (y₀ y₁ : JetWord (BCOVField A) 3)
    (H : ∀ i j P, (bcovEmb A).effPair (doubledPairing A) rfl (y₀.label i) (y₁.label j) ≠ 0 →
      WaveModes.top (W.eval (polyDeriv (bcovOdd A) P (wordRest (bcovOdd A) y₀ i)) *
        W.eval (wordRest (bcovOdd A) y₁ j)) = 0) :
    W.form ((bcovEmb A).effBinaryContraction (doubledPairing A) y₀ y₁) = 0 := by
  unfold JetEmbedding.effBinaryContraction
  split_ifs with hlen
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, W.form_algToIn hn, map_mul]
    by_cases h : (bcovEmb A).effPair (doubledPairing A) rfl (y₀.label i) (y₁.label j) = 0
    · rw [h, zero_mul, map_zero, zero_mul, map_zero, LinearMap.zero_apply, map_zero, zero_mul,
        map_zero, smul_zero]
    · rw [H i j _ h, smul_zero]
  · exact map_zero _

/-- The terms with the wrong number of modes vanish. -/
theorem top_term_zero {S : Fin n → Bool} {d : BCOVField A → ℕ} (hd : W.LetterDeg S d)
    (y₀ y₁ : JetWord (BCOVField A) 3) (i : Fin y₀.len) (j : Fin y₁.len)
    (P : MvPolynomial (Fin 3) ℂ)
    (h : (((List.finRange y₀.len).filter (· ≠ i)).map fun r => d (y₀.label r)).sum +
      (((List.finRange y₁.len).filter (· ≠ j)).map fun r => d (y₁.label r)).sum ≠
        WaveModes.count S fun _ => true) :
    WaveModes.top (W.eval (polyDeriv (bcovOdd A) P (wordRest (bcovOdd A) y₀ i)) *
      W.eval (wordRest (bcovOdd A) y₁ j)) = 0 :=
  ((hasDeg_polyDeriv (hasDeg_wordRest hd y₀ i) P).mul (hasDeg_wordRest hd y₁ j)).top_eq_zero h

/-- The terms with a letter which vanishes on the plane waves. -/
theorem eval_wordRest_zero {y : JetWord (BCOVField A) 3} {i s : Fin y.len} (hs : s ≠ i)
    (h : W.eval (jet (bcovOdd A) (y.label s) 0) = 0) : W.eval (wordRest (bcovOdd A) y i) = 0 := by
  unfold wordRest
  rw [map_list_prod]
  refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨s, ?_, rfl⟩, ?_⟩)
  · simpa using hs
  · exact W.wave_polyDeriv W.amp W.compatible h _

theorem eval_polyDeriv_zero {x : Alg (bcovOdd A) 3} (h : W.eval x = 0) (P : MvPolynomial (Fin 3) ℂ) :
    W.eval (polyDeriv (bcovOdd A) P x) = 0 := W.wave_polyDeriv W.amp W.compatible h P

end TestWaves

end

/-! ## Words for the cubic interaction of the closed fields -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

section Words

variable (A : TracedSuperAlg)

/-- The word `μ_I μ_J μ_K`. -/
def closedWord (I J K : Finset (Fin 3)) : JetWord (BCOVField A) 3 where
  len := 3
  pos := by decide
  label := ![.closed I 0, .closed J 0, .closed K 0]
  jet := fun _ => 1

theorem closedWord_class (I J K : Finset (Fin 3)) :
    (trivialPairing (bcovOdd A) 3 0).wordClass (closedWord A I J K) =
      algToIn (bcovOdd A) 3 (closedJet A I 0 * (closedJet A J 0 * closedJet A K 0)) := by
  rw [wordClass_eq_algToIn]
  congr 1
  simp [closedWord, orderedProduct, closedJet]

/-- The word is odd if the number of the indices is odd. -/
theorem closedWord_odd {I J K : Finset (Fin 3)} (h : (I.card + J.card + K.card) % 2 = 1) :
    (-1 : ℂ) ^ degree (bcovOdd A) (closedWord A I J K) = -1 := by
  have hcard : degree (bcovOdd A) (closedWord A I J K) =
      (if I.card % 2 = 1 then 1 else 0) + (if J.card % 2 = 1 then 1 else 0) +
        (if K.card % 2 = 1 then 1 else 0) := by
    unfold degree oddPlaces
    rw [Finset.card_filter]
    change ∑ r : Fin 3, _ = _
    rw [Fin.sum_univ_three]
    simp [closedWord, bcovOdd]
  rw [hcard]
  have h1 : Odd ((if I.card % 2 = 1 then 1 else 0) + (if J.card % 2 = 1 then 1 else 0) +
      (if K.card % 2 = 1 then 1 else 0)) := by
    rw [Nat.odd_iff]
    split_ifs <;> omega
  exact h1.neg_one_pow

/-- **The words of the cubic interaction.** -/
def cubicWords (c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) : CombOf A :=
  Finsupp.single (closedWord A ∅ ∅ Finset.univ) c.1 +
    ∑ a, ∑ b, Finsupp.single (closedWord A ∅ {a} {b}ᶜ) (c.2.1 a b) +
      Finsupp.single (closedWord A {0} {1} {2}) c.2.2

/-- All words of the cubic interaction have three closed letters and are odd. -/
theorem cubicWords_mem (c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) : ∀ y ∈ (cubicWords A c).support,
    ∃ I J K, y = closedWord A I J K ∧ (I.card + J.card + K.card) % 2 = 1 := by
  intro y hy
  have h2 (b : Fin 3) : ({b}ᶜ : Finset (Fin 3)).card = 2 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  rcases Finset.mem_union.mp (Finsupp.support_add hy) with hy | hy
  · rcases Finset.mem_union.mp (Finsupp.support_add hy) with hy | hy
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hy)
      exact ⟨_, _, _, rfl, by simp⟩
    · obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hy)
      obtain ⟨b, -, hb⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ha)
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
      exact ⟨_, _, _, rfl, by rw [h2]; simp⟩
  · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hy)
    exact ⟨_, _, _, rfl, by simp⟩

theorem cubicWords_odd (c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) : IsOddComb A (cubicWords A c) := by
  intro y hy
  obtain ⟨I, J, K, rfl, h⟩ := cubicWords_mem A c y hy
  exact closedWord_odd A h

theorem cubicWords_sum (K : ℕ) (c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) :
    wordSumOf (glSuper K) (cubicWords (glSuper K) c) = evalUnivIn K (algToUnivIn (cubicAlg c)) := by
  have h (I J L : Finset (Fin 3)) (z : ℂ) :
      wordSumOf (glSuper K) (Finsupp.single (closedWord (glSuper K) I J L) z) =
        z • algToIn (bcovOdd (glSuper K)) 3 (closedJet (glSuper K) I 0 *
          (closedJet (glSuper K) J 0 * closedJet (glSuper K) L 0)) := by
    rw [wordSumOf, Finsupp.linearCombination_single, closedWord_class]
  rw [evalUnivIn_algToUnivIn]
  simp only [cubicWords, map_add, map_sum, h, cubicAlg, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
    map_mul, evalUnivAlg_letterC]

end Words

end

/-! ## Words for the discs with two and three open letters -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

variable (A : TracedSuperAlg)

theorem disc20_odd (p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index)
    (hp : pairSign p.1 p.2.1 ≠ 0) (hc : A.cubic p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≠ 0) :
    (-1 : ℂ) ^ degree (bcovOdd A) (disk20Word A p) = -1 := by
  have hcard : ({p.1, p.2.1} : Finset (Fin 3)).card = 2 := by
    refine Finset.card_pair fun h => hp ?_
    rw [h, pairSign_self]
  have heven : bcovOdd A (.closed {p.1, p.2.1} 0) = false := by
    simp [bcovOdd, hcard]
  have hdeg : degree (bcovOdd A) (disk20Word A p) =
      degree (bcovOdd A) (hcsWord A (p.2.2.1, p.2.2.2.1, p.2.2.2.2)) := by
    unfold degree oddPlaces
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_three]
    change (if bcovOdd A (.closed {p.1, p.2.1} 0) = true then 1 else 0) +
        (if bcovOdd A (.openF p.2.2.1) = true then 1 else 0) +
        (if bcovOdd A (.openF p.2.2.2.1) = true then 1 else 0) +
        (if bcovOdd A (.openF p.2.2.2.2) = true then 1 else 0) =
      (if bcovOdd A (.openF p.2.2.1) = true then 1 else 0) +
        (if bcovOdd A (.openF p.2.2.2.1) = true then 1 else 0) +
        (if bcovOdd A (.openF p.2.2.2.2) = true then 1 else 0)
    simp [heven]
  rw [hdeg]
  exact hcsWord_degree_odd A hc

/-- The words of `∑ ∫ μ_{k,0} STr(A ∂_k A)`. -/
def disc10Words : CombOf A := ∑ p : Fin 3 × A.Index × A.Index,
  Finsupp.single (disk10Word A p) (A.metric p.2.1 p.2.2)

/-- The words of `∑ ∫ μ_{jk,0} STr(A ∂_j A ∂_k A)`. -/
def disc20Words : CombOf A := ∑ p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index,
  Finsupp.single (disk20Word A p) (pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2)

/-- The words of `∫ μ_{∅,1} STr(A A A)`. -/
def disc11Words : CombOf A := ∑ p : A.Index × A.Index × A.Index,
  Finsupp.single (disk11Word A p) (-(3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2)

theorem disc10Words_odd : IsOddComb A (disc10Words A) :=
  mem_support_sum fun _ hp => disk10Word_degree_odd A hp

theorem disc20Words_odd : IsOddComb A (disc20Words A) :=
  mem_support_sum fun p hp => disc20_odd A p (fun h0 => hp (by rw [h0, zero_mul]))
    fun h0 => hp (by rw [superCubic, h0]; ring)

theorem disc11Words_odd : IsOddComb A (disc11Words A) :=
  mem_support_sum fun p hp => disk11Word_degree_odd A fun h0 => hp (by rw [superCubic, h0]; ring)

theorem disc10Words_sum : wordSumOf A (disc10Words A) = disk10In A := by
  rw [disc10Words, map_sum, disk10In, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matStr_fieldA_derivA, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [wordSumOf, Finsupp.linearCombination_single, disk10Word_wordClass, mul_smul_comm, map_smul,
    mul_assoc]

theorem disc20Words_sum : wordSumOf A (disc20Words A) = disk20In A := by
  rw [disc20Words, map_sum, disk20In, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matStr_fieldA_derivA_derivA, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [wordSumOf, Finsupp.linearCombination_single, disk20Word_wordClass, mul_smul_comm, map_smul,
    smul_smul]
  simp only [mul_assoc]

theorem disc11Words_sum : wordSumOf A (disc11Words A) = disk11In A := by
  rw [disc11Words, map_sum, disk11In, matStr_fieldA_cube, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [wordSumOf, Finsupp.linearCombination_single, disk11Word_wordClass, mul_smul_comm, map_smul,
    smul_smul]
  simp only [mul_assoc]

/-! ### Kinds of words -/

/-- All words of a combination have the property `P`. -/
def AllWords {A : TracedSuperAlg} (P : JetWord (BCOVField A) 3 → Prop) (c : CombOf A) : Prop :=
  ∀ y ∈ c.support, P y

theorem disc10Words_mem : AllWords (fun y => ∃ p, y = disk10Word A p) (disc10Words A) :=
  mem_support_sum fun p _ => ⟨p, rfl⟩

theorem disc20Words_mem : AllWords (fun y => ∃ p, y = disk20Word A p) (disc20Words A) :=
  mem_support_sum fun p _ => ⟨p, rfl⟩

theorem disc11Words_mem : AllWords (fun y => ∃ p, y = disk11Word A p) (disc11Words A) :=
  mem_support_sum fun p _ => ⟨p, rfl⟩

/-- A bracket vanishes in a linear form if the contractions of all words do. -/
theorem form_bracket_zero {A : TracedSuperAlg} {n : ℕ} {W : TestWaves A n}
    {P Q : JetWord (BCOVField A) 3 → Prop} {c c' : CombOf A} (hc : AllWords P c) (hc' : AllWords Q c')
    (h : ∀ y y', P y → Q y' →
      W.form ((bcovEmb A).effBinaryContraction (doubledPairing A) y y') = 0) :
    W.form (bracketOf A c c') = 0 := by
  rw [bracketOf_eq, map_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [map_sum]
  exact Finset.sum_eq_zero fun y' _ => by
    rw [map_smul, h _ _ (hc _ y.prop) (hc' _ y'.prop), smul_zero]

end

end BCOV.CubicTerm
end

module

public import HTProof.Fields.Regroup
public import BCOV.TracedSuperAlg

/-!
# The fields and their propagators

The fields of BCOV theory on `ℂ³` with holomorphic Chern–Simons theory are the closed fields `μ_{I,k}` for `I ⊆ {0, 1, 2}` and `k ≥ 0`, and the
components `A_a` of the open field (`BCOVField`).

* The propagator of the closed fields without descendants is the derivative `∂` of a propagator for which the components `I` and `J` are
  paired by the sign of a shuffle. In `PairingData` the propagators contain no derivatives. So there are two fields `alphaTilde I`
  and `alpha I` in place of `μ_{I,0}` (`DoubledField`), and `BCOV.Embedding` expresses `μ_{I,0}` by them.
* The closed fields with `k ≥ 1` have no propagator.
* The open field has the inverse of the trace pairing as its propagator.

The result is a theory with three holomorphic directions whose propagators contain no derivatives (`doubledPairing`, `doubledPairing_compatible`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing HTProof.Pairing.Operator

section PolyvectorSigns

/-- The pairs `(i, j)` in `I × J` with `j < i`. -/
def inversions (I J : Finset (Fin 3)) : ℕ :=
  ((I ×ˢ J).filter fun p => p.2 < p.1).card

/-- The sign of the shuffle of `I` and `J` if these sets are complementary, and zero otherwise. -/
def shuffleSign (I J : Finset (Fin 3)) : ℂ :=
  if Disjoint I J ∧ I ∪ J = Finset.univ then (-1 : ℂ) ^ inversions I J else 0

/-- The sign for inserting `a` into `I` in the right place, and zero if `a ∈ I`. -/
def insertSign (a : Fin 3) (I : Finset (Fin 3)) : ℂ :=
  if a ∈ I then 0 else (-1 : ℂ) ^ (I.filter fun x => x < a).card

theorem shuffleSign_ne_zero_iff (I J : Finset (Fin 3)) :
    shuffleSign I J ≠ 0 ↔ Disjoint I J ∧ I ∪ J = Finset.univ := by
  unfold shuffleSign
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => pow_ne_zero _ (by norm_num)⟩
  · exact ⟨fun h0 => (h0 rfl).elim, fun h' => (h h').elim⟩

theorem card_add_eq_three_of_shuffleSign_ne_zero {I J : Finset (Fin 3)}
    (h : shuffleSign I J ≠ 0) : I.card + J.card = 3 := by
  obtain ⟨hd, hu⟩ := (shuffleSign_ne_zero_iff I J).mp h
  rw [← Finset.card_union_of_disjoint hd, hu]
  decide

/-- The sign of a shuffle is symmetric, because `|I| |J|` is even for complementary sets. -/
theorem shuffleSign_symm (I J : Finset (Fin 3)) :
    shuffleSign J I = shuffleSign I J := by
  unfold shuffleSign
  have hcond : (Disjoint J I ∧ J ∪ I = Finset.univ) ↔ (Disjoint I J ∧ I ∪ J = Finset.univ) := by
    rw [disjoint_comm, Finset.union_comm]
  by_cases h : Disjoint I J ∧ I ∪ J = Finset.univ
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
    have hcard : I.card + J.card = 3 := by
      rw [← Finset.card_union_of_disjoint h.1, h.2]; decide
    have hsum : inversions I J + inversions J I = I.card * J.card := by
      unfold inversions
      have hbij : ((J ×ˢ I).filter fun p => p.2 < p.1).card =
          ((I ×ˢ J).filter fun p => p.1 < p.2).card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p _ q _ hpq
          exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
      rw [hbij, ← Finset.card_union_of_disjoint]
      · have hunion : ((I ×ˢ J).filter fun p => p.2 < p.1) ∪
            ((I ×ˢ J).filter fun p => p.1 < p.2) = I ×ˢ J := by
          ext ⟨x, y⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro (⟨hxy, _⟩ | ⟨hxy, _⟩) <;> exact hxy
          · intro hxy
            have hne : x ≠ y := fun heq => Finset.disjoint_left.mp h.1 hxy.1 (heq ▸ hxy.2)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inr ⟨hxy, hlt⟩
            · exact Or.inl ⟨hxy, hgt⟩
        rw [hunion, Finset.card_product]
      · refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        simp only [Finset.mem_filter] at hp1 hp2
        exact lt_asymm hp1.2 hp2.2
    have heven : Even (I.card * J.card) := by
      have hle : I.card ≤ 3 := by omega
      have hmod : I.card * J.card % 2 = 0 := by
        have hJ : J.card = 3 - I.card := by omega
        rw [hJ]
        rcases (show I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 by omega) with
          h | h | h | h <;> rw [h]
      exact Nat.even_iff.mpr hmod
    obtain ⟨m, hm⟩ := heven
    have hpow : (-1 : ℂ) ^ (inversions I J + inversions J I) = 1 := by
      rw [hsum, hm, ← two_mul, pow_mul]
      norm_num
    rw [pow_add] at hpow
    have hinv : (-1 : ℂ) ^ inversions I J * (-1 : ℂ) ^ inversions I J = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-1 : ℂ) ^ inversions I J * hpow - (-1 : ℂ) ^ inversions J I * hinv
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]

/-- The signs for inserting two elements in different orders are opposite. -/
theorem insertSign_anticomm (a b : Fin 3) (I : Finset (Fin 3)) :
    insertSign a (insert b I) * insertSign b I +
      insertSign b (insert a I) * insertSign a I = 0 := by
  by_cases hab : a = b
  · subst hab
    simp [insertSign]
  by_cases ha : a ∈ I
  · have ha' : a ∈ insert b I := Finset.mem_insert_of_mem ha
    simp [insertSign, ha, ha']
  by_cases hb : b ∈ I
  · have hb' : b ∈ insert a I := Finset.mem_insert_of_mem hb
    simp [insertSign, hb, hb']
  have ha' : a ∉ insert b I := by simp [hab, ha]
  have hb' : b ∉ insert a I := by simp [Ne.symm hab, hb]
  simp only [insertSign, ha, hb, ha', hb', ↓reduceIte]
  rw [Finset.filter_insert, Finset.filter_insert]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h1 : ¬ b < a := not_lt_of_gt hlt
    rw [ite_eq_right h1, ite_eq_left hlt, Finset.card_insert_of_notMem (by simp [ha]), pow_succ]
    ring
  · have h1 : ¬ a < b := not_lt_of_gt hgt
    rw [ite_eq_left hgt, ite_eq_right h1, Finset.card_insert_of_notMem (by simp [hb]), pow_succ]
    ring

/-- An element can be moved from one set to the other in the sign of a shuffle. -/
theorem insertSign_shuffleSign_add (I J : Finset (Fin 3)) (a b : Fin 3) :
    insertSign a I * insertSign b J * shuffleSign (insert a I) (insert b J) +
      insertSign b I * insertSign a J * shuffleSign (insert b I) (insert a J) = 0 := by
  by_cases hab : a = b
  · subst hab
    have hnot : ¬ Disjoint (insert a I) (insert a J) := by
      intro hd
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self a I) (Finset.mem_insert_self a J)
    have h0 : shuffleSign (insert a I) (insert a J) = 0 := by
      unfold shuffleSign
      rw [ite_eq_right (fun h => hnot h.1)]
    simp [h0]
  · let sInt (X Y : Finset (Fin 3)) : ℤ :=
      if Disjoint X Y ∧ X ∪ Y = Finset.univ then (-1 : ℤ) ^ inversions X Y else 0
    let iInt (x : Fin 3) (X : Finset (Fin 3)) : ℤ :=
      if x ∈ X then 0 else (-1 : ℤ) ^ (X.filter fun y => y < x).card
    have hcast_s : ∀ X Y, shuffleSign X Y = (sInt X Y : ℂ) := fun X Y => by
      unfold shuffleSign sInt
      split_ifs <;> push_cast <;> rfl
    have hcast_i : ∀ x X, insertSign x X = (iInt x X : ℂ) := fun x X => by
      unfold insertSign iInt
      split_ifs <;> push_cast <;> rfl
    rw [hcast_i, hcast_i, hcast_s, hcast_i, hcast_i, hcast_s]
    norm_cast
    revert I J a b
    decide

/-- The signs of the two contractions of `α̃` with `∂α` are related by the exchange of the two fields, so the contractions add up. -/
theorem bcov_cross_sign (I J : Finset (Fin 3)) (a : Fin 3) :
    insertSign a J * shuffleSign I (insert a J) =
      (if (J.card % 2 == 1) ∧ (((insert a I).card + 1) % 2 == 1) then (-1 : ℂ) else 1) *
        (insertSign a I * shuffleSign J (insert a I)) := by
  let sInt (X Y : Finset (Fin 3)) : ℤ :=
    if Disjoint X Y ∧ X ∪ Y = Finset.univ then (-1 : ℤ) ^ inversions X Y else 0
  let iInt (x : Fin 3) (X : Finset (Fin 3)) : ℤ :=
    if x ∈ X then 0 else (-1 : ℤ) ^ (X.filter fun y => y < x).card
  let eInt (X Y : Finset (Fin 3)) : ℤ :=
    if (X.card % 2 == 1) ∧ ((Y.card + 1) % 2 == 1) then -1 else 1
  have hcast_s : ∀ X Y, shuffleSign X Y = (sInt X Y : ℂ) := fun X Y => by
    unfold shuffleSign sInt; split_ifs <;> push_cast <;> rfl
  have hcast_i : ∀ x X, insertSign x X = (iInt x X : ℂ) := fun x X => by
    unfold insertSign iInt; split_ifs <;> push_cast <;> rfl
  have hcast_e : ∀ X Y,
      (if (X.card % 2 == 1) ∧ ((Y.card + 1) % 2 == 1) then (-1 : ℂ) else 1) = (eInt X Y : ℂ) :=
    fun X Y => by unfold eInt; split_ifs <;> push_cast <;> rfl
  rw [hcast_i, hcast_s, hcast_e, hcast_i, hcast_s]
  norm_cast
  revert I J a
  decide

end PolyvectorSigns

section FieldTypes

/-- **The fields**: the components `μ_{I,k}` of the closed fields, and the components `A_a` of the open field. -/
inductive BCOVField (A : TracedSuperAlg) : Type
  | closed (I : Finset (Fin 3)) (k : ℕ)
  | openF (a : A.Index)
  deriving DecidableEq

/-- The parity of the fields: `|I|` for `μ_{I,k}`, and the opposite of the parity of `e_a` for `A_a`. -/
def bcovOdd (A : TracedSuperAlg) : BCOVField A → Bool
  | .closed I _ => decide (I.card % 2 = 1)
  | .openF a => !A.isOdd a

/-- The fields of the doubled theory. -/
inductive DoubledField (A : TracedSuperAlg) : Type
  | alphaTilde (I : Finset (Fin 3))
  | alpha (I : Finset (Fin 3))
  | higher (I : Finset (Fin 3)) (k : ℕ)
  | openF (a : A.Index)
  deriving DecidableEq

/-- The parity of the fields of the doubled theory. -/
def doubledOdd (A : TracedSuperAlg) : DoubledField A → Bool
  | .alphaTilde I => decide (I.card % 2 = 1)
  | .alpha I => decide ((I.card + 1) % 2 = 1)
  | .higher I _ => decide (I.card % 2 = 1)
  | .openF a => !A.isOdd a

/-- The propagator of the doubled theory, without its dependence on the position. -/
def doubledPair (A : TracedSuperAlg) : DoubledField A → DoubledField A → ℂ
  | .alphaTilde I, .alpha J => shuffleSign I J
  | .alpha J, .alphaTilde I =>
      -exchange (doubledOdd A) (.alphaTilde I) (.alpha J) * shuffleSign I J
  | .openF a, .openF b => A.invMetric a b
  | _, _ => 0

private theorem parity_add_three {a b : ℕ} (h : a + b = 3) :
    (-1 : ℂ) ^ ((decide (a % 2 = 1)).toNat + (decide ((b + 1) % 2 = 1)).toNat) =
      (-1 : ℂ) ^ (3 + 0 - 1) := by
  have hb : b = 3 - a := by omega
  subst hb
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha with rfl | rfl | rfl | rfl <;> norm_num

/-- **The doubled theory**, with three holomorphic directions. -/
def doubledPairing (A : TracedSuperAlg) : PairingData (DoubledField A) 3 0 where
  odd := doubledOdd A
  pair := doubledPair A
  parity i j hne := by
    cases i with
    | alphaTilde I =>
      cases j with
      | alpha J =>
        exact parity_add_three (card_add_eq_three_of_shuffleSign_ne_zero hne)
      | _ => exact (hne rfl).elim
    | alpha J =>
      cases j with
      | alphaTilde I =>
        have hsne : shuffleSign I J ≠ 0 := by
          intro hs
          apply hne
          simp [doubledPair, hs]
        have h := parity_add_three (card_add_eq_three_of_shuffleSign_ne_zero hsne)
        simpa only [doubledOdd, add_comm] using h
      | _ => exact (hne rfl).elim
    | higher I k => cases j <;> exact (hne rfl).elim
    | openF a =>
      cases j with
      | openF b =>
        have hpar : A.isOdd a = A.isOdd b := by
          by_contra hne'
          exact hne (A.invMetric_eq_zero_of_ne_parity hne')
        simp only [doubledOdd, hpar]
        cases A.isOdd b <;> norm_num
      | _ => exact (hne rfl).elim

/-- The propagator has the symmetry which the brackets need. -/
theorem doubledPairing_compatible (A : TracedSuperAlg) :
    (doubledPairing A).fields.Compatible := by
  intro i j
  change doubledPair A j i =
    (-1 : ℂ) ^ (3 + 0) * exchange (doubledOdd A) i j * doubledPair A i j
  have hneg : (-1 : ℂ) ^ (3 + 0) = -1 := by norm_num
  rw [hneg]
  cases i with
  | alphaTilde I =>
    cases j with
    | alpha J =>
      simp only [doubledPair]
      ring
    | _ => simp [doubledPair]
  | alpha J =>
    cases j with
    | alphaTilde I =>
      simp only [doubledPair]
      have hex_symm : exchange (doubledOdd A) (.alpha J) (.alphaTilde I) =
          exchange (doubledOdd A) (.alphaTilde I) (.alpha J) := by
        by_cases h1 : doubledOdd A (.alphaTilde I) = true <;>
          by_cases h2 : doubledOdd A (.alpha J) = true <;>
          simp [exchange, h1, h2]
      have hex_sq : exchange (doubledOdd A) (.alphaTilde I) (.alpha J) *
          exchange (doubledOdd A) (.alphaTilde I) (.alpha J) = 1 := by
        unfold exchange
        split_ifs <;> norm_num
      rw [hex_symm]
      linear_combination -(shuffleSign I J) * hex_sq
    | _ => simp [doubledPair]
  | higher I k => cases j <;> simp [doubledPair]
  | openF a =>
    cases j with
    | openF b =>
      simp only [doubledPair]
      rw [A.invMetric_swap a b]
      by_cases hp : A.isOdd a = A.isOdd b
      · simp only [exchange, doubledOdd, ← hp, gradeSign]
        cases A.isOdd a <;> simp
      · rw [A.invMetric_eq_zero_of_ne_parity hp, mul_zero, mul_zero]
    | _ => simp [doubledPair]

end FieldTypes

end BCOV
end

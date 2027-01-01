module

public import HTProof.Fields.WordSpan
public import Mathlib.Order.WellFoundedSet

/-!
# A basis of the polynomials in the fields

Layer F. The algebra `Alg odd H` of the polynomials in the fields and their derivatives has the basis of the ordered monomials, in which each odd
letter occurs at most once. The algebra `SuperSym odd H` is defined by this basis, and `algEquivSuperSym` is the isomorphism.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator

open scoped Classical

section SuperSymAlgebra

variable {ι : Type} (odd : ι → Bool) (H : ℕ)

/-- The even letters. -/
abbrev EvenJet := { j : Jet ι H // odd j.1 = false }

/-- The odd letters. -/
abbrev OddJet := { j : Jet ι H // odd j.1 = true }

/-- A monomial: a multiset of even letters and a set of odd letters. -/
abbrev SuperMono := (EvenJet odd H →₀ ℕ) × Finset (OddJet odd H)

/-- A linear order of the odd letters. -/
abbrev oddJetLinearOrder : LinearOrder (OddJet odd H) :=
  WellOrderingRel.isWellOrder.linearOrder

/-- A linear order of the even letters. -/
abbrev evenJetLinearOrder : LinearOrder (EvenJet odd H) :=
  WellOrderingRel.isWellOrder.linearOrder

/-- The number of pairs in the wrong order in two sets of odd letters. -/
def oddInvCount (A B : Finset (OddJet odd H)) : ℕ :=
  letI := oddJetLinearOrder odd H
  ((A ×ˢ B).filter fun p => p.2 < p.1).card

/-- The sign for the union of two disjoint sets of odd letters. -/
def oddInvSign (A B : Finset (OddJet odd H)) : ℂ :=
  if oddInvCount odd H A B % 2 = 1 then -1 else 1

theorem oddInvCount_empty_left (B : Finset (OddJet odd H)) :
    oddInvCount odd H ∅ B = 0 := by
  simp [oddInvCount]

theorem oddInvCount_empty_right (A : Finset (OddJet odd H)) :
    oddInvCount odd H A ∅ = 0 := by
  simp [oddInvCount]

theorem oddInvSign_empty_left (B : Finset (OddJet odd H)) :
    oddInvSign odd H ∅ B = 1 := by
  simp [oddInvSign, oddInvCount_empty_left]

theorem oddInvSign_empty_right (A : Finset (OddJet odd H)) :
    oddInvSign odd H A ∅ = 1 := by
  simp [oddInvSign, oddInvCount_empty_right]

theorem oddInvCount_union_left {A B C : Finset (OddJet odd H)} (hAB : Disjoint A B) :
    oddInvCount odd H (A ∪ B) C = oddInvCount odd H A C + oddInvCount odd H B C := by
  let _ := oddJetLinearOrder odd H
  unfold oddInvCount
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_filter_filter ?_
  rw [Finset.disjoint_left]
  intro p hpA hpB
  exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp hpA).1 (Finset.mem_product.mp hpB).1

theorem oddInvCount_union_right {A B C : Finset (OddJet odd H)} (hBC : Disjoint B C) :
    oddInvCount odd H A (B ∪ C) = oddInvCount odd H A B + oddInvCount odd H A C := by
  let _ := oddJetLinearOrder odd H
  unfold oddInvCount
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_filter_filter ?_
  rw [Finset.disjoint_left]
  intro p hpB hpC
  exact Finset.disjoint_left.mp hBC (Finset.mem_product.mp hpB).2 (Finset.mem_product.mp hpC).2

theorem oddInvSign_add (m n : ℕ) :
    (if (m + n) % 2 = 1 then (-1 : ℂ) else 1) =
      (if m % 2 = 1 then (-1 : ℂ) else 1) * (if n % 2 = 1 then (-1 : ℂ) else 1) := by
  have hm : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  have hn : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rcases hm with hm | hm <;> rcases hn with hn | hn <;> simp [Nat.add_mod, hm, hn]

theorem oddInvSign_assoc {A B C : Finset (OddJet odd H)}
    (hAB : Disjoint A B) (hBC : Disjoint B C) :
    oddInvSign odd H A B * oddInvSign odd H (A ∪ B) C =
      oddInvSign odd H B C * oddInvSign odd H A (B ∪ C) := by
  unfold oddInvSign
  rw [← oddInvSign_add, ← oddInvSign_add, oddInvCount_union_left odd H hAB,
    oddInvCount_union_right odd H hBC]
  congr 2; omega

theorem oddInvCount_singleton_singleton (x y : OddJet odd H) :
    oddInvCount odd H {x} {y} =
      let _ := oddJetLinearOrder odd H
      if y < x then 1 else 0 := by
  let _ := oddJetLinearOrder odd H
  unfold oddInvCount
  rw [Finset.singleton_product_singleton]
  by_cases h : y < x
  · simp only [Finset.filter_singleton, h, ↓reduceIte, Finset.card_singleton]
  · simp only [Finset.filter_singleton, h, ↓reduceIte, Finset.card_empty]

theorem oddInvSign_singleton_swap {x y : OddJet odd H} (hne : x ≠ y) :
    oddInvSign odd H {x} {y} = -oddInvSign odd H {y} {x} := by
  let _ := oddJetLinearOrder odd H
  unfold oddInvSign
  rw [oddInvCount_singleton_singleton, oddInvCount_singleton_singleton]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hnot : ¬(y < x) := not_lt_of_gt hlt
    simp [hlt, hnot]
  · exact (hne rfl).elim
  · have hnot : ¬(x < y) := not_lt_of_gt hgt
    simp [hgt, hnot]

/-- The algebra with the basis of the monomials. -/
@[ext]
structure SuperSym (odd : ι → Bool) (H : ℕ) where
  toFinsupp : SuperMono odd H →₀ ℂ

namespace SuperSym

instance : Zero (SuperSym odd H) := ⟨⟨0⟩⟩

instance : Add (SuperSym odd H) := ⟨fun x y => ⟨x.toFinsupp + y.toFinsupp⟩⟩

instance : Neg (SuperSym odd H) := ⟨fun x => ⟨-x.toFinsupp⟩⟩

instance : Sub (SuperSym odd H) := ⟨fun x y => ⟨x.toFinsupp - y.toFinsupp⟩⟩

instance : SMul ℂ (SuperSym odd H) := ⟨fun c x => ⟨c • x.toFinsupp⟩⟩

@[simp] theorem toFinsupp_zero : (0 : SuperSym odd H).toFinsupp = 0 := rfl

@[simp] theorem toFinsupp_add (x y : SuperSym odd H) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp] theorem toFinsupp_neg (x : SuperSym odd H) :
    (-x).toFinsupp = -x.toFinsupp := rfl

@[simp] theorem toFinsupp_sub (x y : SuperSym odd H) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

@[simp] theorem toFinsupp_smul (c : ℂ) (x : SuperSym odd H) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl

instance : AddCommGroup (SuperSym odd H) where
  add_assoc a b c := by ext m; simp [add_assoc]
  zero_add a := by ext m; simp
  add_zero a := by ext m; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext m; simp
  add_comm a b := by ext m; simp [add_comm]
  sub_eq_add_neg a b := by ext m; simp [sub_eq_add_neg]

instance : Module ℂ (SuperSym odd H) where
  one_smul a := by ext m; simp
  mul_smul r s a := by ext m; simp [mul_smul]
  smul_zero r := by ext m; simp
  smul_add r a b := by ext m; simp
  add_smul r s a := by ext m; simp [add_smul]
  zero_smul a := by ext m; simp

/-- A multiple of a monomial. -/
def single (m : SuperMono odd H) (c : ℂ) : SuperSym odd H :=
  ⟨Finsupp.single m c⟩

@[simp] theorem toFinsupp_single (m : SuperMono odd H) (c : ℂ) :
    (single odd H m c).toFinsupp = Finsupp.single m c := rfl

theorem single_zero (m : SuperMono odd H) : single odd H m 0 = 0 := by
  ext m'; simp

theorem single_add (m : SuperMono odd H) (c₁ c₂ : ℂ) :
    single odd H m (c₁ + c₂) = single odd H m c₁ + single odd H m c₂ := by
  ext m'; simp [Finsupp.single_add]

theorem smul_single (r c : ℂ) (m : SuperMono odd H) :
    r • single odd H m c = single odd H m (r * c) := by
  ext m'; simp [Finsupp.smul_single]

theorem induction_linear {P : SuperSym odd H → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsingle : ∀ m c, P (single odd H m c)) (x : SuperSym odd H) : P x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add a b ha hb => exact hadd ⟨a⟩ ⟨b⟩ ha hb
  | single m c => exact hsingle m c

/-- The product of two monomials. -/
def monoMul (m₁ m₂ : SuperMono odd H) : SuperSym odd H :=
  if Disjoint m₁.2 m₂.2 then
    single odd H (m₁.1 + m₂.1, m₁.2 ∪ m₂.2) (oddInvSign odd H m₁.2 m₂.2)
  else 0

/-- The product of the algebra. -/
def mul (x y : SuperSym odd H) : SuperSym odd H :=
  x.toFinsupp.sum fun m₁ c₁ => y.toFinsupp.sum fun m₂ c₂ => (c₁ * c₂) • monoMul odd H m₁ m₂

/-- The unit. -/
def one : SuperSym odd H :=
  single odd H (0, ∅) 1

theorem mul_zero_left (y : SuperSym odd H) : mul odd H 0 y = 0 := by
  simp [mul]

theorem mul_zero_right (x : SuperSym odd H) : mul odd H x 0 = 0 := by
  simp [mul]

theorem mul_add_left (x₁ x₂ y : SuperSym odd H) :
    mul odd H (x₁ + x₂) y = mul odd H x₁ y + mul odd H x₂ y := by
  unfold mul
  rw [toFinsupp_add, Finsupp.sum_add_index']
  · intro m; simp
  · intro m c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun m₂ _ => by rw [add_mul, add_smul]

theorem mul_add_right (x y₁ y₂ : SuperSym odd H) :
    mul odd H x (y₁ + y₂) = mul odd H x y₁ + mul odd H x y₂ := by
  unfold mul
  rw [toFinsupp_add, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m₁ _ => ?_
  rw [Finsupp.sum_add_index']
  · intro m; simp
  · intro m c₁ c₂; rw [mul_add, add_smul]

theorem smul_mul_left (r : ℂ) (x y : SuperSym odd H) :
    mul odd H (r • x) y = r • mul odd H x y := by
  unfold mul
  rw [toFinsupp_smul, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m₁ _ => ?_
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m₂ _ => by simp only [smul_eq_mul, mul_assoc, ← smul_smul]

theorem smul_mul_right (r : ℂ) (x y : SuperSym odd H) :
    mul odd H x (r • y) = r • mul odd H x y := by
  unfold mul
  rw [toFinsupp_smul, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m₁ _ => ?_
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m₂ _ => by
    rw [smul_eq_mul, smul_smul]; congr 1; ring

theorem mul_single_single (m₁ m₂ : SuperMono odd H) (c₁ c₂ : ℂ) :
    mul odd H (single odd H m₁ c₁) (single odd H m₂ c₂) =
      (c₁ * c₂) • monoMul odd H m₁ m₂ := by
  unfold mul
  rw [toFinsupp_single, toFinsupp_single, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]

theorem mul_one_left (x : SuperSym odd H) : mul odd H (one odd H) x = x := by
  induction x using induction_linear odd H with
  | h0 => exact mul_zero_right odd H _
  | hadd a b ha hb => rw [mul_add_right, ha, hb]
  | hsingle m c =>
    unfold one
    rw [mul_single_single, one_mul]
    simp [monoMul, oddInvSign_empty_left, smul_single]

theorem mul_one_right (x : SuperSym odd H) : mul odd H x (one odd H) = x := by
  induction x using induction_linear odd H with
  | h0 => exact mul_zero_left odd H _
  | hadd a b ha hb => rw [mul_add_left, ha, hb]
  | hsingle m c =>
    unfold one
    rw [mul_single_single, mul_one]
    simp [monoMul, oddInvSign_empty_right, smul_single]

theorem mul_assoc_single (m₁ m₂ m₃ : SuperMono odd H) :
    mul odd H (mul odd H (single odd H m₁ 1) (single odd H m₂ 1)) (single odd H m₃ 1) =
      mul odd H (single odd H m₁ 1) (mul odd H (single odd H m₂ 1) (single odd H m₃ 1)) := by
  rw [mul_single_single, mul_single_single, one_mul, one_smul, one_smul]
  unfold monoMul
  by_cases h12 : Disjoint m₁.2 m₂.2
  · by_cases h23 : Disjoint m₂.2 m₃.2
    · by_cases h13 : Disjoint m₁.2 m₃.2
      · have h12_3 : Disjoint (m₁.2 ∪ m₂.2) m₃.2 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
        have h1_23 : Disjoint m₁.2 (m₂.2 ∪ m₃.2) := Finset.disjoint_union_right.mpr ⟨h12, h13⟩
        simp only [h12, h23, ↓reduceIte]
        rw [mul_single_single, mul_single_single, one_mul, mul_one]
        unfold monoMul
        simp only [h12_3, h1_23, ↓reduceIte]
        rw [smul_single, smul_single, add_assoc, Finset.union_assoc,
          oddInvSign_assoc odd H h12 h23]
      · have h12_3 : ¬Disjoint (m₁.2 ∪ m₂.2) m₃.2 := fun h => h13 (Finset.disjoint_union_left.mp h).1
        have h1_23 : ¬Disjoint m₁.2 (m₂.2 ∪ m₃.2) := fun h => h13 (Finset.disjoint_union_right.mp h).2
        simp only [h12, h23, ↓reduceIte]
        rw [mul_single_single, mul_single_single]
        unfold monoMul
        simp only [h12_3, h1_23, ↓reduceIte, smul_zero]
    · have h12_3 : ¬Disjoint (m₁.2 ∪ m₂.2) m₃.2 := fun h => h23 (Finset.disjoint_union_left.mp h).2
      simp only [h12, h23, ↓reduceIte]
      rw [mul_single_single, mul_zero_right]
      unfold monoMul
      simp only [h12_3, ↓reduceIte, smul_zero]
  · simp only [h12, ↓reduceIte, mul_zero_left]
    by_cases h23 : Disjoint m₂.2 m₃.2
    · have h1_23 : ¬Disjoint m₁.2 (m₂.2 ∪ m₃.2) := fun h => h12 (Finset.disjoint_union_right.mp h).1
      simp only [h23, ↓reduceIte]
      rw [mul_single_single]
      unfold monoMul
      simp only [h1_23, ↓reduceIte, smul_zero]
    · simp only [h23, ↓reduceIte, mul_zero_right]

theorem mul_assoc_all (x y z : SuperSym odd H) :
    mul odd H (mul odd H x y) z = mul odd H x (mul odd H y z) := by
  induction x using induction_linear odd H with
  | h0 => simp [mul_zero_left]
  | hadd a b ha hb => rw [mul_add_left, mul_add_left, mul_add_left, ha, hb]
  | hsingle m₁ c₁ =>
    induction y using induction_linear odd H with
    | h0 => simp [mul_zero_left, mul_zero_right]
    | hadd a b ha hb => rw [mul_add_right, mul_add_left, mul_add_left, mul_add_right, ha, hb]
    | hsingle m₂ c₂ =>
      induction z using induction_linear odd H with
      | h0 => simp [mul_zero_right]
      | hadd a b ha hb => rw [mul_add_right, mul_add_right, mul_add_right, ha, hb]
      | hsingle m₃ c₃ =>
        have h1 : single odd H m₁ c₁ = c₁ • single odd H m₁ 1 := by rw [smul_single, mul_one]
        have h2 : single odd H m₂ c₂ = c₂ • single odd H m₂ 1 := by rw [smul_single, mul_one]
        have h3 : single odd H m₃ c₃ = c₃ • single odd H m₃ 1 := by rw [smul_single, mul_one]
        rw [h1, h2, h3]
        simp only [smul_mul_left, smul_mul_right, mul_assoc_single]

instance : Ring (SuperSym odd H) where
  mul := mul odd H
  one := one odd H
  mul_assoc := mul_assoc_all odd H
  one_mul := mul_one_left odd H
  mul_one := mul_one_right odd H
  left_distrib := mul_add_right odd H
  right_distrib := mul_add_left odd H
  zero_mul := mul_zero_left odd H
  mul_zero := mul_zero_right odd H

instance : Algebra ℂ (SuperSym odd H) :=
  Algebra.ofModule (smul_mul_left odd H) (smul_mul_right odd H)

/-- A letter as an element of this algebra. -/
def genJet (i : ι) (p : Fin H → ℕ) : SuperSym odd H :=
  if h : odd i = true then
    single odd H (0, {⟨(i, p), h⟩}) 1
  else
    single odd H (Finsupp.single ⟨(i, p), Bool.eq_false_iff.mpr h⟩ 1, ∅) 1

theorem genJet_commute (i j : ι) (p q : Fin H → ℕ) :
    genJet odd H i p * genJet odd H j q =
      exchange odd i j • (genJet odd H j q * genJet odd H i p) := by
  unfold genJet exchange
  change mul odd H _ _ = _ • mul odd H _ _
  by_cases hi : odd i = true <;> by_cases hj : odd j = true
  · simp only [hi, hj, and_self, ↓reduceDIte, ↓reduceIte]
    rw [mul_single_single, mul_single_single, one_mul, one_smul, one_smul]
    unfold monoMul
    by_cases heq : (⟨(i, p), hi⟩ : OddJet odd H) = ⟨(j, q), hj⟩
    · simp [heq]
    · have hd1 : Disjoint ({⟨(i, p), hi⟩} : Finset (OddJet odd H)) {⟨(j, q), hj⟩} :=
        Finset.disjoint_singleton.mpr heq
      have hd2 : Disjoint ({⟨(j, q), hj⟩} : Finset (OddJet odd H)) {⟨(i, p), hi⟩} :=
        hd1.symm
      simp only [hd1, hd2, ↓reduceIte]
      rw [Finset.union_comm, oddInvSign_singleton_swap odd H heq, smul_single]
      simp
  · simp only [hi, hj, ↓reduceDIte, Bool.false_eq_true, and_false, ↓reduceIte, one_smul]
    rw [mul_single_single, mul_single_single, one_mul, one_smul, one_smul]
    simp [monoMul, oddInvSign_empty_left, oddInvSign_empty_right, add_comm]
  · simp only [hi, hj, ↓reduceDIte, Bool.false_eq_true, false_and, ↓reduceIte, one_smul]
    rw [mul_single_single, mul_single_single, one_mul, one_smul, one_smul]
    simp [monoMul, oddInvSign_empty_left, oddInvSign_empty_right, add_comm]
  · simp only [hi, hj, ↓reduceDIte, Bool.false_eq_true, and_self, ↓reduceIte, one_smul]
    rw [mul_single_single, mul_single_single, one_mul, one_smul, one_smul]
    simp [monoMul, oddInvSign_empty_left, add_comm]

theorem single_even_mul (e₁ e₂ : EvenJet odd H →₀ ℕ) (s : Finset (OddJet odd H)) :
    single odd H (e₁, ∅) 1 * single odd H (e₂, s) 1 = single odd H (e₁ + e₂, s) 1 := by
  change mul odd H _ _ = _
  rw [mul_single_single, one_mul, one_smul]
  simp [monoMul, oddInvSign_empty_left]

theorem single_even_pow (j : EvenJet odd H) (k : ℕ) :
    (single odd H (Finsupp.single j 1, ∅) 1) ^ k =
      single odd H (Finsupp.single j k, ∅) 1 := by
  induction k with
  | zero =>
    rw [pow_zero, Finsupp.single_zero]; rfl
  | succ k ih =>
    rw [pow_succ', ih, single_even_mul, ← Finsupp.single_add, add_comm 1 k]

theorem sort_toFinset_eq {α : Type} [LinearOrder α] {inst : DecidableEq α} (s : Finset α) :
    @List.toFinset α inst (s.sort (· ≤ ·)) = s := by
  ext x; simp

theorem sort_pairwise_lt {α : Type} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort s (· ≤ ·)
  have hnd := Finset.sort_nodup s (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have h1 : (s.sort (· ≤ ·))[i] ≤ (s.sort (· ≤ ·))[j] := hle i j hi hj hij
  have h2 : (s.sort (· ≤ ·))[i] ≠ (s.sort (· ≤ ·))[j] := by
    intro heq
    have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    have : i = j := congrArg Fin.val hinj
    omega
  exact lt_of_le_of_ne h1 h2

theorem single_even_sorted_prod (e : EvenJet odd H →₀ ℕ) :
    let _ := evenJetLinearOrder odd H
    ((e.support.sort (· ≤ ·)).map fun j =>
      (single odd H (Finsupp.single j 1, ∅) 1) ^ (e j)).prod =
      single odd H (e, ∅) 1 := by
  let _ := evenJetLinearOrder odd H
  dsimp only
  have haux : ∀ (L : List (EvenJet odd H)), L.Nodup →
      (L.map fun j => (single odd H (Finsupp.single j 1, ∅) 1) ^ (e j)).prod =
        single odd H (∑ j ∈ L.toFinset, Finsupp.single j (e j), ∅) 1 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨ha, hl⟩
      rw [List.map_cons, List.prod_cons, single_even_pow, ih hl, single_even_mul,
        List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using ha)]
  rw [haux _ (Finset.sort_nodup _ _), sort_toFinset_eq]
  congr 2
  exact Finsupp.sum_single e

theorem single_odd_sorted_prod (s : Finset (OddJet odd H)) :
    let _ := oddJetLinearOrder odd H
    ((s.sort (· ≤ ·)).map fun j => single odd H (0, {j}) 1).prod =
      single odd H (0, s) 1 := by
  let _ := oddJetLinearOrder odd H
  dsimp only
  have haux : ∀ (L : List (OddJet odd H)), L.Pairwise (· < ·) →
      (L.map fun j => single odd H (0, {j}) 1).prod =
        single odd H (0, L.toFinset) 1 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hp
      rcases List.pairwise_cons.mp hp with ⟨ha_lt, hl_pw⟩
      rw [List.map_cons, List.prod_cons, ih hl_pw]
      have hnot : a ∉ l.toFinset := by
        rw [List.mem_toFinset]
        intro hmem; exact lt_irrefl a (ha_lt a hmem)
      have hdisj : Disjoint ({a} : Finset (OddJet odd H)) l.toFinset :=
        Finset.disjoint_singleton_left.mpr hnot
      have hinv : oddInvCount odd H {a} l.toFinset = 0 := by
        unfold oddInvCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_singleton] at hp1
        rw [List.mem_toFinset] at hp2
        subst hp1
        exact not_lt_of_gt (ha_lt p.2 hp2)
      change mul odd H _ _ = _
      rw [mul_single_single, one_mul, one_smul]
      unfold monoMul
      simp only [hdisj, ↓reduceIte, zero_add]
      have hsign : oddInvSign odd H {a} l.toFinset = 1 := by
        rw [oddInvSign, hinv]; norm_num
      rw [hsign, List.toFinset_cons, Finset.singleton_union]
  rw [haux _ (sort_pairwise_lt s), sort_toFinset_eq]

end SuperSym

/-! ### The isomorphism -/

/-- The homomorphism from the algebra of polynomials in the letters. -/
def algToSuperSym : Alg odd H →ₐ[ℂ] SuperSym odd H :=
  Operator.lift odd (SuperSym.genJet odd H) (SuperSym.genJet_commute odd H)

theorem algToSuperSym_jet (i : ι) (p : Fin H → ℕ) :
    algToSuperSym odd H (jet odd i p) = SuperSym.genJet odd H i p :=
  Operator.lift_jet odd _ _ i p

/-- The product of even letters. -/
def evenAlgProd (e : EvenJet odd H →₀ ℕ) : Alg odd H :=
  let _ := evenJetLinearOrder odd H
  ((e.support.sort (· ≤ ·)).map fun j => jet odd j.1.1 j.1.2 ^ (e j)).prod

/-- The ordered product of the letters of a monomial. -/
def monoToAlg (m : SuperMono odd H) : Alg odd H :=
  let _ := oddJetLinearOrder odd H
  evenAlgProd odd H m.1 * ((m.2.sort (· ≤ ·)).map fun j => jet odd j.1.1 j.1.2).prod

/-- The linear map to the algebra of polynomials. -/
def superSymToAlg : SuperSym odd H →ₗ[ℂ] Alg odd H where
  toFun x := x.toFinsupp.sum fun m c => c • monoToAlg odd H m
  map_add' x y := by
    simp only [SuperSym.toFinsupp_add]
    exact Finsupp.sum_add_index' (fun m => zero_smul ℂ (monoToAlg odd H m))
      (fun m c₁ c₂ => add_smul c₁ c₂ (monoToAlg odd H m))
  map_smul' r x := by
    simp only [SuperSym.toFinsupp_smul, RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (h := fun m c => c • monoToAlg odd H m)
      (fun m => zero_smul ℂ (monoToAlg odd H m)), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun m _ => ?_
    rw [smul_eq_mul, mul_smul]

theorem superSymToAlg_single (m : SuperMono odd H) (c : ℂ) :
    superSymToAlg odd H (SuperSym.single odd H m c) = c • monoToAlg odd H m := by
  change (Finsupp.single m c).sum (fun m' c' => c' • monoToAlg odd H m') = _
  exact Finsupp.sum_single_index (zero_smul ℂ _)

theorem superSymToAlg_one : superSymToAlg odd H 1 = 1 := by
  change superSymToAlg odd H (SuperSym.single odd H (0, ∅) 1) = 1
  rw [superSymToAlg_single, one_smul]
  simp [monoToAlg, evenAlgProd]

private theorem evenJet_comm_alg (j : EvenJet odd H) (x : Alg odd H) :
    jet odd j.1.1 j.1.2 * x = x * jet odd j.1.1 j.1.2 := by
  induction x using Operator.induction odd with
  | c z => rw [Algebra.commutes]
  | j i p =>
    rw [commute odd]
    simp [exchange, j.prop]
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

private theorem evenJet_pow_comm_alg (j : EvenJet odd H) (k : ℕ) (x : Alg odd H) :
    jet odd j.1.1 j.1.2 ^ k * x = x * jet odd j.1.1 j.1.2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, evenJet_comm_alg, mul_assoc]

private theorem evenList_prod_comm_alg (L : List (EvenJet odd H)) (f : EvenJet odd H → ℕ)
    (x : Alg odd H) :
    (L.map fun j => jet odd j.1.1 j.1.2 ^ (f j)).prod * x =
      x * (L.map fun j => jet odd j.1.1 j.1.2 ^ (f j)).prod := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc, evenJet_pow_comm_alg, mul_assoc]

private theorem evenAlgProd_comm_alg (e : EvenJet odd H →₀ ℕ) (x : Alg odd H) :
    evenAlgProd odd H e * x = x * evenAlgProd odd H e :=
  evenList_prod_comm_alg odd H _ _ x

private theorem evenList_prod_perm {L₁ L₂ : List (EvenJet odd H)} (h : L₁.Perm L₂)
    (f : EvenJet odd H → ℕ) :
    (L₁.map fun j => jet odd j.1.1 j.1.2 ^ (f j)).prod =
      (L₂.map fun j => jet odd j.1.1 j.1.2 ^ (f j)).prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih]
  | swap a b l =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [evenJet_pow_comm_alg]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem evenAlgProd_single_add (a : EvenJet odd H) (e : EvenJet odd H →₀ ℕ) :
    jet odd a.1.1 a.1.2 * evenAlgProd odd H e = evenAlgProd odd H (Finsupp.single a 1 + e) := by
  let _ := evenJetLinearOrder odd H
  let e' : EvenJet odd H →₀ ℕ := Finsupp.single a 1 + e
  change jet odd a.1.1 a.1.2 * evenAlgProd odd H e = evenAlgProd odd H e'
  unfold evenAlgProd
  have hsup : e'.support = insert a e.support := by
    ext x
    simp only [e', Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa, Ne.symm hxa]
  have hrest : ∀ b ∈ e.support.erase a, e' b = e b := by
    intro b hb
    have hne : b ≠ a := (Finset.mem_erase.mp hb).1
    simp [e', Ne.symm hne]
  have hperm1 : (e'.support.sort (· ≤ ·)).Perm (a :: (e.support.erase a).sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
    · intro x
      simp only [Finset.mem_sort, hsup, Finset.mem_insert, List.mem_cons, Finset.mem_erase]
      tauto
    · rw [List.nodup_cons]
      exact ⟨by simp [Finset.mem_sort], Finset.sort_nodup _ _⟩
  rw [evenList_prod_perm odd H hperm1, List.map_cons, List.prod_cons]
  have ha_val : e' a = 1 + e a := by simp [e']
  rw [ha_val, pow_add, pow_one, mul_assoc]
  congr 1
  have hmap_eq : ((e.support.erase a).sort (· ≤ ·)).map
        (fun j => jet odd j.1.1 j.1.2 ^ (e' j)) =
      ((e.support.erase a).sort (· ≤ ·)).map (fun j => jet odd j.1.1 j.1.2 ^ (e j)) := by
    refine List.map_congr_left fun j hj => ?_
    rw [hrest j ((Finset.mem_sort _).mp hj)]
  rw [hmap_eq]
  by_cases hae : a ∈ e.support
  · have hperm2 : (e.support.sort (· ≤ ·)).Perm (a :: (e.support.erase a).sort (· ≤ ·)) := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
      · intro x
        simp only [Finset.mem_sort, List.mem_cons, Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [hae]
        · simp [hxa]
      · rw [List.nodup_cons]
        exact ⟨by simp [Finset.mem_sort], Finset.sort_nodup _ _⟩
    rw [evenList_prod_perm odd H hperm2, List.map_cons, List.prod_cons]
  · have ha0 : e a = 0 := Finsupp.notMem_support_iff.mp hae
    have her : e.support.erase a = e.support := Finset.erase_eq_of_notMem hae
    rw [ha0, pow_zero, one_mul, her]

private theorem oddJet_mul_self (a : OddJet odd H) :
    jet odd a.1.1 a.1.2 * jet odd a.1.1 a.1.2 = 0 := by
  have hc := commute odd a.1.1 a.1.1 a.1.2 a.1.2
  simp only [exchange, a.prop, and_self, ↓reduceIte, neg_one_smul] at hc
  have h2 : (2 : ℂ) • (jet odd a.1.1 a.1.2 * jet odd a.1.1 a.1.2) = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel (jet odd a.1.1 a.1.2 * jet odd a.1.1 a.1.2)]
    conv_lhs => rhs; rw [hc]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem oddJet_mul_sorted_list (a : OddJet odd H) (L : List (OddJet odd H))
    (hL : let _ := oddJetLinearOrder odd H; L.Pairwise (· < ·)) :
    let _ := oddJetLinearOrder odd H
    jet odd a.1.1 a.1.2 * (L.map fun j => jet odd j.1.1 j.1.2).prod =
      if a ∈ L.toFinset then 0
      else oddInvSign odd H {a} L.toFinset •
        (((insert a L.toFinset).sort (· ≤ ·)).map fun j => jet odd j.1.1 j.1.2).prod := by
  let _ := oddJetLinearOrder odd H
  induction L with
  | nil =>
    simp [oddInvSign_empty_right]
  | cons b l ih =>
    rcases List.pairwise_cons.mp hL with ⟨hb_lt, hl_pw⟩
    have hb_not_l : b ∉ l.toFinset := by
      rw [List.mem_toFinset]
      intro hmem; exact lt_irrefl b (hb_lt b hmem)
    rw [List.map_cons, List.prod_cons]
    rcases lt_trichotomy a b with hab | rfl | hba
    · have ha_not : a ∉ (b :: l).toFinset := by
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, not_or]
        exact ⟨ne_of_lt hab, fun hmem => lt_irrefl a (lt_trans hab (hb_lt a hmem))⟩
      simp only [ha_not, ↓reduceIte]
      have hinv : oddInvCount odd H {a} (b :: l).toFinset = 0 := by
        unfold oddInvCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_singleton] at hp1
        subst hp1
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hp2
        rcases hp2 with rfl | hmem
        · exact not_lt_of_gt hab
        · exact not_lt_of_gt (lt_trans hab (hb_lt p.2 hmem))
      have hsign : oddInvSign odd H {a} (b :: l).toFinset = 1 := by
        rw [oddInvSign, hinv]; norm_num
      have hsort : (insert a (b :: l).toFinset).sort (· ≤ ·) = a :: b :: l := by
        apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        · exact Finset.pairwise_sort _ _
        · rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨fun x hx => le_of_lt (hb_lt x hx),
            hl_pw.imp fun h => le_of_lt h⟩⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_of_lt hab
          · exact le_of_lt (lt_trans hab (hb_lt x hx'))
        · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
          · intro x; simp [Finset.mem_sort]
          · rw [List.nodup_cons, List.nodup_cons]
            refine ⟨by simpa [List.toFinset_cons] using ha_not,
              by simpa [List.mem_toFinset] using hb_not_l,
              hl_pw.imp ne_of_lt⟩
      rw [hsign, one_smul, hsort, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    · simp only [List.toFinset_cons, Finset.mem_insert, true_or, ↓reduceIte]
      rw [← mul_assoc, oddJet_mul_self, zero_mul]
    · have hswap : jet odd a.1.1 a.1.2 * jet odd b.1.1 b.1.2 =
          -(jet odd b.1.1 b.1.2 * jet odd a.1.1 a.1.2) := by
        rw [commute odd]; simp [exchange, a.prop, b.prop]
      rw [← mul_assoc, hswap, neg_mul, mul_assoc, ih hl_pw]
      by_cases hal : a ∈ l.toFinset
      · have hab_mem : a ∈ (b :: l).toFinset := by simp [hal]
        simp only [hal, hab_mem, ↓reduceIte, mul_zero, neg_zero]
      · have hab_not : a ∉ (b :: l).toFinset := by simp [ne_of_gt hba, hal]
        simp only [hal, hab_not, ↓reduceIte]
        rw [mul_smul_comm, ← neg_smul]
        have hdisj : Disjoint ({b} : Finset (OddJet odd H)) l.toFinset :=
          Finset.disjoint_singleton_left.mpr hb_not_l
        have hinv : oddInvCount odd H {a} (b :: l).toFinset =
            1 + oddInvCount odd H {a} l.toFinset := by
          rw [List.toFinset_cons, ← Finset.singleton_union,
            oddInvCount_union_right odd H hdisj, oddInvCount_singleton_singleton]
          simp [hba]
        have hsign : oddInvSign odd H {a} (b :: l).toFinset =
            -oddInvSign odd H {a} l.toFinset := by
          unfold oddInvSign
          rw [hinv, oddInvSign_add]
          by_cases hmod : oddInvCount odd H {a} l.toFinset % 2 = 1 <;> simp [hmod]
        have hsort : (insert a (b :: l).toFinset).sort (· ≤ ·) =
            b :: (insert a l.toFinset).sort (· ≤ ·) := by
          apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          · exact Finset.pairwise_sort _ _
          · rw [List.pairwise_cons]
            refine ⟨fun x hx => ?_, Finset.pairwise_sort _ _⟩
            rw [Finset.mem_sort, Finset.mem_insert, List.mem_toFinset] at hx
            rcases hx with rfl | hx'
            · exact le_of_lt hba
            · exact le_of_lt (hb_lt x hx')
          · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
            · intro x
              simp only [Finset.mem_sort, Finset.mem_insert, List.toFinset_cons, List.mem_cons]
              tauto
            · rw [List.nodup_cons]
              refine ⟨?_, Finset.sort_nodup _ _⟩
              rw [Finset.mem_sort, Finset.mem_insert]
              push Not
              exact ⟨ne_of_lt hba, hb_not_l⟩
        rw [hsign, hsort, List.map_cons, List.prod_cons]

theorem superSymToAlg_genJet_mul (i : ι) (p : Fin H → ℕ) (y : SuperSym odd H) :
    superSymToAlg odd H (SuperSym.genJet odd H i p * y) =
      jet odd i p * superSymToAlg odd H y := by
  induction y using SuperSym.induction_linear odd H with
  | h0 => simp
  | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | hsingle m c =>
    have hsc : SuperSym.single odd H m c = c • SuperSym.single odd H m 1 := by
      rw [SuperSym.smul_single, mul_one]
    rw [hsc, mul_smul_comm, map_smul, map_smul, mul_smul_comm]
    congr 1
    rw [superSymToAlg_single, one_smul]
    unfold SuperSym.genJet
    split_ifs with hi
    · let a : OddJet odd H := ⟨(i, p), hi⟩
      change superSymToAlg odd H (SuperSym.mul odd H (SuperSym.single odd H (0, {a}) 1)
          (SuperSym.single odd H m 1)) = jet odd i p * monoToAlg odd H m
      rw [SuperSym.mul_single_single, one_mul, one_smul]
      unfold SuperSym.monoMul monoToAlg
      rw [← mul_assoc, ← evenAlgProd_comm_alg, mul_assoc]
      let _ := oddJetLinearOrder odd H
      have hsort_eq := oddJet_mul_sorted_list odd H a (m.2.sort (· ≤ ·))
        (SuperSym.sort_pairwise_lt m.2)
      rw [SuperSym.sort_toFinset_eq] at hsort_eq
      change _ = evenAlgProd odd H m.1 * (jet odd a.1.1 a.1.2 * _)
      rw [hsort_eq]
      by_cases ham : a ∈ m.2
      · have hnd : ¬Disjoint ({a} : Finset (OddJet odd H)) m.2 := by
          rw [Finset.disjoint_singleton_left]; exact not_not.mpr ham
        simp only [hnd, ham, ↓reduceIte, map_zero, mul_zero]
      · have hd : Disjoint ({a} : Finset (OddJet odd H)) m.2 :=
          Finset.disjoint_singleton_left.mpr ham
        simp only [hd, ham, ↓reduceIte, zero_add, Finset.singleton_union]
        rw [superSymToAlg_single, mul_smul_comm]
        rfl
    · let a : EvenJet odd H := ⟨(i, p), Bool.eq_false_iff.mpr hi⟩
      change superSymToAlg odd H (SuperSym.mul odd H
          (SuperSym.single odd H (Finsupp.single a 1, ∅) 1) (SuperSym.single odd H m 1)) =
        jet odd i p * monoToAlg odd H m
      rw [SuperSym.mul_single_single, one_mul, one_smul]
      simp only [SuperSym.monoMul, Finset.disjoint_empty_left, ↓reduceIte, Finset.empty_union,
        oddInvSign_empty_left, superSymToAlg_single, one_smul]
      unfold monoToAlg
      rw [← mul_assoc]
      change evenAlgProd odd H (Finsupp.single a 1 + m.1) * _ =
        (jet odd a.1.1 a.1.2 * evenAlgProd odd H m.1) * _
      rw [evenAlgProd_single_add]

/-- The two maps are inverse to each other. -/
theorem algToSuperSym_superSymToAlg (x : SuperSym odd H) :
    algToSuperSym odd H (superSymToAlg odd H x) = x := by
  induction x using SuperSym.induction_linear odd H with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsingle m c =>
    rw [superSymToAlg_single, map_smul]
    have h1 : algToSuperSym odd H (monoToAlg odd H m) = SuperSym.single odd H m 1 := by
      let _ := oddJetLinearOrder odd H
      let _ := evenJetLinearOrder odd H
      unfold monoToAlg evenAlgProd
      rw [map_mul]
      have heven : algToSuperSym odd H
            (((m.1.support.sort (· ≤ ·)).map fun j => jet odd j.1.1 j.1.2 ^ (m.1 j)).prod) =
          SuperSym.single odd H (m.1, ∅) 1 := by
        rw [map_list_prod, List.map_map]
        have hfn : (fun j : EvenJet odd H => algToSuperSym odd H (jet odd j.1.1 j.1.2 ^ (m.1 j))) =
            (fun j : EvenJet odd H => (SuperSym.single odd H (Finsupp.single j 1, ∅) 1) ^ (m.1 j)) := by
          funext j
          rw [map_pow, algToSuperSym_jet]
          simp [SuperSym.genJet, j.prop]
        change (List.map (fun j : EvenJet odd H => algToSuperSym odd H (jet odd j.1.1 j.1.2 ^ (m.1 j)))
            (m.1.support.sort (· ≤ ·))).prod = _
        rw [hfn]
        exact SuperSym.single_even_sorted_prod odd H m.1
      have hodd : algToSuperSym odd H (((m.2.sort (· ≤ ·)).map fun j => jet odd j.1.1 j.1.2).prod) =
          SuperSym.single odd H (0, m.2) 1 := by
        rw [map_list_prod, List.map_map]
        have hfn : (fun j : OddJet odd H => algToSuperSym odd H (jet odd j.1.1 j.1.2)) =
            (fun j : OddJet odd H => SuperSym.single odd H (0, {j}) 1) := by
          funext j; rw [algToSuperSym_jet]; simp [SuperSym.genJet, j.prop]
        change (List.map (fun j : OddJet odd H => algToSuperSym odd H (jet odd j.1.1 j.1.2))
            (m.2.sort (· ≤ ·))).prod = _
        rw [hfn]
        exact SuperSym.single_odd_sorted_prod odd H m.2
      rw [heven, hodd, SuperSym.single_even_mul, add_zero]
    rw [h1, SuperSym.smul_single, mul_one]

/-- The two maps are inverse to each other. -/
theorem superSymToAlg_algToSuperSym (x : Alg odd H) :
    superSymToAlg odd H (algToSuperSym odd H x) = x := by
  have hmul : ∀ (a : Alg odd H) (y : SuperSym odd H),
      superSymToAlg odd H (algToSuperSym odd H a * y) = a * superSymToAlg odd H y := by
    intro a
    induction a using Operator.induction odd with
    | c z =>
      intro y
      rw [AlgHom.commutes, ← Algebra.smul_def, map_smul, ← Algebra.smul_def]
    | j i p =>
      intro y
      rw [algToSuperSym_jet]
      exact superSymToAlg_genJet_mul odd H i p y
    | mul u v hu hv =>
      intro y
      rw [map_mul (algToSuperSym odd H), mul_assoc, hu, hv, ← mul_assoc]
    | add u v hu hv =>
      intro y
      rw [map_add, add_mul, map_add, hu, hv, add_mul]
  have h := hmul x 1
  rw [mul_one, superSymToAlg_one, mul_one] at h
  exact h

/-- **The ordered monomials are a basis** of `Alg odd H`. -/
def algEquivSuperSym : Alg odd H ≃ₐ[ℂ] SuperSym odd H :=
  AlgEquiv.ofLinearEquiv
    { toLinearMap := (algToSuperSym odd H).toLinearMap
      invFun := superSymToAlg odd H
      left_inv := superSymToAlg_algToSuperSym odd H
      right_inv := algToSuperSym_superSymToAlg odd H }
    (map_one (algToSuperSym odd H))
    (map_mul (algToSuperSym odd H))

theorem algToSuperSym_injective : Function.Injective (algToSuperSym odd H) :=
  (algEquivSuperSym odd H).injective

theorem algToSuperSym_monoToAlg (m : SuperMono odd H) :
    algToSuperSym odd H (monoToAlg odd H m) = SuperSym.single odd H m 1 := by
  have h := algToSuperSym_superSymToAlg odd H (SuperSym.single odd H m 1)
  rwa [superSymToAlg_single, one_smul] at h

end SuperSymAlgebra

end HTProof.Pairing
end

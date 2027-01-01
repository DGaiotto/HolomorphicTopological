module

public import BCOV.MultiTrace

/-!
# One contraction of a multi-trace monomial

`edgeOp` removes two letters from an element of the operator algebra at rank `K` and pairs their
labels. On a multi-trace monomial with distinct letters its value is as follows, where `X_s` is the
letter marked `s` and `|M|` is the number of letters of the word `M`.

* A closed and an open letter are not paired.
* Two closed letters are removed, with a sign from the letters and traces that they pass.
* Two open letters of one trace split it:
  `STr(X_s M₁ X_t M₂) ↦ (-1)^|M₁| STr(M₁) STr(M₂)` (`edgeOp_split`).
* Two open letters of different traces join them:
  `STr(X_s M₁) STr(X_t M₂) ↦ (-1)^|M₁| STr(M₁ M₂)` (`edgeOp_join`).

The supertrace of the empty word is zero, since the superdimension of `gl(K|K)` vanishes. The
constants do not depend on `K`. This gives `edge_contraction`.

The computation uses the entries `wordEntry K w i j` of the product of the matrices of the letters
of a word `w`, with the identity matrix for the empty word.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

namespace TraceContraction

/-! ### Labels and signs of matrix entries -/

/-- Parity of the matrix entry `(i, j)` of `gl(K|K)`. -/
def entryOdd {K : ℕ} (i j : GlIdx K) : Bool := glIsOdd K (i, j)

/-- The label of the entry `(i, j)` of the open field. -/
def openLab {K : ℕ} (i j : GlIdx K) : BCOVField (glSuper K) := .openF (i, j)

theorem entryOdd_self {K : ℕ} (i : GlIdx K) : entryOdd i i = false := by
  simp [entryOdd, glIsOdd]

theorem entryOdd_symm {K : ℕ} (i j : GlIdx K) : entryOdd i j = entryOdd j i := by
  simp [entryOdd, glIsOdd, Bool.xor_comm]

theorem entryOdd_trans {K : ℕ} (i j k : GlIdx K) :
    (entryOdd i j != entryOdd j k) = entryOdd i k := by
  cases i <;> cases j <;> cases k <;> rfl

theorem odd_openLab {K : ℕ} (i j : GlIdx K) :
    bcovOdd (glSuper K) (openLab i j) = !entryOdd i j := rfl

theorem openLab_inj {K : ℕ} {i j k l : GlIdx K} :
    openLab i j = openLab k l ↔ i = k ∧ j = l := by
  constructor
  · intro h; exact Prod.mk.inj (BCOVField.openF.inj h)
  · rintro ⟨rfl, rfl⟩; rfl

/-- The relative sign of two diagonal entries is the parity of the entry between them. -/
theorem blockSign_eq {K : ℕ} (i j : GlIdx K) :
    TracedSuperAlg.blockSign K i =
      (if entryOdd i j = true then -1 else 1) * TracedSuperAlg.blockSign K j := by
  cases i <;> cases j <;> simp [TracedSuperAlg.blockSign, entryOdd, glIsOdd]

section Twist

variable {ι : Type} {odd : ι → Bool} {H : ℕ}

theorem twist_twist (a b : Bool) (x : Alg odd H) :
    parityTwist a (parityTwist b x) = parityTwist (a != b) x := by
  cases a <;> cases b <;> simp [parityTwist, reflect_twice]

theorem twist_sum {β : Type} (a : Bool) (S : Finset β) (f : β → Alg odd H) :
    parityTwist a (∑ x ∈ S, f x) = ∑ x ∈ S, parityTwist a (f x) := by
  unfold parityTwist; split_ifs <;> simp [map_sum]

theorem twist_false (x : Alg odd H) : parityTwist false x = x := by
  simp [parityTwist]

/-- An element killed by a derivative stays so after the parity involution. -/
theorem diffJet_twist {i : ι} {p : Fin H → ℕ} (a : Bool) {x : Alg odd H}
    (hx : diffJet odd H i p x = 0) : diffJet odd H i p (parityTwist a x) = 0 := by
  unfold parityTwist
  split_ifs
  · have h := diffJet_reflect (odd := odd) i p x
    rw [hx, map_zero] at h
    split_ifs at h <;> simpa using h.symm
  · exact hx

end Twist

/-! ### Entries of matrix words -/

/-- The entry `(i, j)` of the product of the matrices `∂^p A`, for `p` in a word. The empty word
gives the identity matrix. -/
def wordEntry (K : ℕ) : List DIdx → GlIdx K → GlIdx K → Alg (bcovOdd (glSuper K)) 3
  | [], i, j => if i = j then 1 else 0
  | p :: w, i, j => ∑ k : GlIdx K,
      parityTwist (entryOdd k j) (jet (bcovOdd (glSuper K)) (openLab i k) p) *
        wordEntry K w k j

theorem wordEntry_nil (K : ℕ) (i j : GlIdx K) : wordEntry K [] i j = if i = j then 1 else 0 := rfl

theorem wordEntry_cons (K : ℕ) (p : DIdx) (w : List DIdx) (i j : GlIdx K) :
    wordEntry K (p :: w) i j = ∑ k : GlIdx K,
      parityTwist (entryOdd k j) (jet (bcovOdd (glSuper K)) (openLab i k) p) *
        wordEntry K w k j := rfl

theorem wordEntry_singleton (K : ℕ) (p : DIdx) (i j : GlIdx K) :
    wordEntry K [p] i j = jet (bcovOdd (glSuper K)) (openLab i j) p := by
  rw [wordEntry_cons, Finset.sum_eq_single j]
  · simp [wordEntry_nil, entryOdd_self, twist_false]
  · intro k _ hk; simp [wordEntry_nil, hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Concatenation of words is the product of matrices, with the signs of `gl(K|K)`. -/
theorem wordEntry_append (K : ℕ) (w₁ w₂ : List DIdx) (i j : GlIdx K) :
    wordEntry K (w₁ ++ w₂) i j =
      ∑ k : GlIdx K, parityTwist (entryOdd k j) (wordEntry K w₁ i k) * wordEntry K w₂ k j := by
  induction w₁ generalizing i with
  | nil =>
    rw [List.nil_append, Finset.sum_eq_single i]
    · simp [wordEntry_nil, parityTwist]
    · intro k _ hk; simp [wordEntry_nil, Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | cons p w ih =>
    rw [List.cons_append, wordEntry_cons]
    simp_rw [ih, wordEntry_cons, twist_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [parityTwist_mul, twist_twist, mul_assoc]
    congr 3
    rw [entryOdd_symm l j, entryOdd_symm k l, entryOdd_symm k j, entryOdd_trans]

/-- The parity of an entry of a word is that of its number of letters plus that of the entry. -/
theorem wordEntry_reflect (K : ℕ) (w : List DIdx) (i j : GlIdx K) :
    reflectFields (bcovOdd (glSuper K)) 3 (wordEntry K w i j) =
      ((-1 : ℂ) ^ w.length * (if entryOdd i j = true then -1 else 1)) • wordEntry K w i j := by
  induction w generalizing i with
  | nil =>
    rw [wordEntry_nil]
    split_ifs with h h' h'
    · subst h; rw [entryOdd_self] at h'; exact (Bool.false_ne_true h').elim
    · simp
    · simp
    · simp
  | cons p w ih =>
    rw [wordEntry_cons, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ih, parityTwist_jet, map_smul, reflect_jet, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [fieldSign, odd_openLab, ← entryOdd_trans i k j, List.length_cons, pow_succ]
    cases entryOdd i k <;> cases entryOdd k j <;> simp

theorem wordEntry_eq (K : ℕ) (w : List DIdx) (hw : w ≠ []) (i j : GlIdx K) :
    wordEntry K w i j = evalMatWordFun (glSuper K) w (i, j) := by
  induction w generalizing i with
  | nil => exact (hw rfl).elim
  | cons p w ih =>
    cases w with
    | nil => exact wordEntry_singleton K p i j
    | cons q w =>
      refine Eq.trans ?_ (matMul_glSuper_apply K _ _ i j).symm
      rw [wordEntry_cons]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih (List.cons_ne_nil _ _)]
      rfl

theorem evalTraceAlgFun_nil (K : ℕ) : evalTraceAlgFun (glSuper K) [] = 0 := by
  simp [evalTraceAlgFun, evalMatWordFun, matStr]

/-- The supertrace of a word. For the empty word both sides vanish, because the superdimension of
`gl(K|K)` is zero. -/
theorem evalTraceAlgFun_eq_sum (K : ℕ) (w : List DIdx) :
    evalTraceAlgFun (glSuper K) w =
      ∑ i : GlIdx K, TracedSuperAlg.blockSign K i • wordEntry K w i i := by
  by_cases hw : w = []
  · subst hw
    have h : ∑ i : GlIdx K, TracedSuperAlg.blockSign K i • wordEntry K [] i i = 0 := by
      simp only [wordEntry_nil, ite_true]
      rw [Fintype.sum_sum_type]
      simp [TracedSuperAlg.blockSign]
    rw [h, evalTraceAlgFun_nil]
  · refine (matStr_glSuper_apply K _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [wordEntry_eq K w hw]

/-! ### Derivatives of matrix words -/

theorem diffJet_wordEntry (K : ℕ) (a : BCOVField (glSuper K)) (p : DIdx) (w : List DIdx)
    (hp : p ∉ w) (i j : GlIdx K) :
    diffJet (bcovOdd (glSuper K)) 3 a p (wordEntry K w i j) = 0 := by
  induction w generalizing i with
  | nil =>
    rw [wordEntry_nil]
    split_ifs
    · exact diffJet_one _ _
    · exact map_zero _
  | cons q w ih =>
    rw [wordEntry_cons, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hq : q ≠ p := fun h => hp (h ▸ List.mem_cons_self)
    rw [diffJet_mul, ih (fun h => hp (List.mem_cons_of_mem _ h)), mul_zero, add_zero,
      diffJet_twist, zero_mul]
    rw [diffJet_jet]
    simp [hq]

/-- A supertrace is killed by the derivatives in letters that it does not contain. -/
theorem diffJet_evalTraceAlgFun (K : ℕ) (a : BCOVField (glSuper K)) (p : DIdx) (w : List DIdx)
    (hp : p ∉ w) : diffJet (bcovOdd (glSuper K)) 3 a p (evalTraceAlgFun (glSuper K) w) = 0 := by
  rw [evalTraceAlgFun_eq_sum, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul, diffJet_wordEntry K a p w hp, smul_zero]

/-- The derivative of an entry of a word in its first letter. -/
theorem diffJet_wordEntry_cons (K : ℕ) (p : DIdx) (w : List DIdx) (hp : p ∉ w)
    (x y i j : GlIdx K) :
    diffJet (bcovOdd (glSuper K)) 3 (openLab x y) p (wordEntry K (p :: w) i j) =
      if i = x then
        (if entryOdd y j = true ∧ entryOdd x y = false then (-1 : ℂ) else 1) • wordEntry K w y j
      else 0 := by
  rw [wordEntry_cons, map_sum]
  have hk : ∀ k : GlIdx K, diffJet (bcovOdd (glSuper K)) 3 (openLab x y) p
      (parityTwist (entryOdd k j) (jet (bcovOdd (glSuper K)) (openLab i k) p) *
        wordEntry K w k j) =
      if k = y then (if i = x then
        (if entryOdd y j = true ∧ entryOdd x y = false then (-1 : ℂ) else 1) • wordEntry K w y j
      else 0) else 0 := by
    intro k
    rw [diffJet_mul, diffJet_wordEntry K _ p w hp, mul_zero, add_zero, parityTwist_jet,
      map_smul, diffJet_jet, openLab_inj]
    by_cases h : k = y
    · subst h
      by_cases h' : i = x
      · subst h'
        rw [fieldSign, odd_openLab]
        cases entryOdd k j <;> cases entryOdd i k <;> simp
      · simp [h']
    · simp [h]
  rw [Finset.sum_congr rfl fun k _ => hk k]
  simp

/-- The derivative of a supertrace in its first letter is an entry of the remaining word. -/
theorem diffJet_trace_cons (K : ℕ) (p : DIdx) (w : List DIdx) (hp : p ∉ w) (x y : GlIdx K) :
    diffJet (bcovOdd (glSuper K)) 3 (openLab x y) p (evalTraceAlgFun (glSuper K) (p :: w)) =
      TracedSuperAlg.blockSign K x • wordEntry K w y x := by
  rw [evalTraceAlgFun_eq_sum, map_sum, Finset.sum_eq_single x]
  · rw [map_smul, diffJet_wordEntry_cons K p w hp, ite_eq_left rfl, entryOdd_symm y x]
    cases entryOdd x y <;> simp
  · intro i _ hi
    rw [map_smul, diffJet_wordEntry_cons K p w hp, ite_eq_right hi, smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The derivative of the entry `(y, x)` of a word in the entry `(y, x)` of a letter in its
middle. -/
theorem diffJet_wordEntry_middle (K : ℕ) (r : DIdx) (w₁ w₂ : List DIdx) (h₁ : r ∉ w₁)
    (h₂ : r ∉ w₂) (x y : GlIdx K) :
    diffJet (bcovOdd (glSuper K)) 3 (openLab y x) r (wordEntry K (w₁ ++ r :: w₂) y x) =
      (-1 : ℂ) ^ w₁.length • (wordEntry K w₁ y y * wordEntry K w₂ x x) := by
  rw [wordEntry_append, map_sum, Finset.sum_eq_single y]
  · rw [diffJet_mul, diffJet_twist _ (diffJet_wordEntry K _ r w₁ h₁ y y), zero_mul, zero_add,
      diffJet_wordEntry_cons K r w₂ h₂, ite_eq_left rfl, entryOdd_self, twist_twist, odd_openLab]
    have h : ((!entryOdd y x) != entryOdd y x) = true := by cases entryOdd y x <;> rfl
    rw [h]
    simp only [parityTwist, ite_true]
    rw [wordEntry_reflect, entryOdd_self]
    simp
  · intro k _ hk
    rw [diffJet_mul, diffJet_twist _ (diffJet_wordEntry K _ r w₁ h₁ y k), zero_mul, zero_add,
      diffJet_wordEntry_cons K r w₂ h₂, ite_eq_right hk, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Contractions of two open letters -/

/-- The contraction of two open letters, in terms of matrix entries. -/
theorem edgeOp_open (K : ℕ) (p r : DIdx) (x : Alg (bcovOdd (glSuper K)) 3) :
    edgeOp K none none p r x = ∑ i : GlIdx K, ∑ j : GlIdx K, TracedSuperAlg.blockSign K j •
      diffJet (bcovOdd (glSuper K)) 3 (openLab j i) r
        (diffJet (bcovOdd (glSuper K)) 3 (openLab i j) p x) := by
  have hinj : Function.Injective (BCOVField.openF : (glSuper K).Index → BCOVField (glSuper K)) :=
    fun _ _ h => BCOVField.openF.inj h
  have h1 : edgeOp K none none p r x = ∑ a : (glSuper K).Index, ∑ b : (glSuper K).Index,
      (glSuper K).invMetric a b • diffJet (bcovOdd (glSuper K)) 3 (.openF b) r
        (diffJet (bcovOdd (glSuper K)) 3 (.openF a) p x) := by
    unfold edgeOp labelSet
    rw [Finset.sum_image fun _ _ _ _ h => hinj h, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image fun _ _ _ _ h => hinj h, LinearMap.sum_apply]
    rfl
  rw [h1]
  change ∑ a : GlIdx K × GlIdx K, _ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ∑ b : GlIdx K × GlIdx K, glInvMetric K (i, j) b •
    diffJet (bcovOdd (glSuper K)) 3 (openLab b.1 b.2) r
        (diffJet (bcovOdd (glSuper K)) 3 (openLab i j) p x) = _
  rw [Finset.sum_eq_single (j, i)]
  · simp [glInvMetric]
  · intro b _ hb
    have h : ¬(j = b.1 ∧ i = b.2) := fun h => hb (Prod.ext h.1.symm h.2.symm)
    simp [glInvMetric, h]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- A contraction inside a trace splits it. -/
theorem edgeOp_split (K : ℕ) (p r : DIdx) (w₁ w₂ : List DIdx) (hpr : p ≠ r) (hp₁ : p ∉ w₁)
    (hp₂ : p ∉ w₂) (hr₁ : r ∉ w₁) (hr₂ : r ∉ w₂) :
    edgeOp K none none p r (evalTraceAlgFun (glSuper K) (p :: (w₁ ++ r :: w₂))) =
      (-1 : ℂ) ^ w₁.length •
        (evalTraceAlgFun (glSuper K) w₁ * evalTraceAlgFun (glSuper K) w₂) := by
  have hp : p ∉ w₁ ++ r :: w₂ := by simp [hpr, hp₁, hp₂]
  rw [edgeOp_open, evalTraceAlgFun_eq_sum K w₁, evalTraceAlgFun_eq_sum K w₂, Finset.sum_mul_sum,
    Finset.smul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diffJet_trace_cons K p _ hp, map_smul, diffJet_wordEntry_middle K r w₁ w₂ hr₁ hr₂,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- A contraction between two traces joins them. -/
theorem edgeOp_join (K : ℕ) (p r : DIdx) (w₁ w₂ : List DIdx) (hpr : p ≠ r) (hp₁ : p ∉ w₁)
    (hp₂ : p ∉ w₂) (hr₁ : r ∉ w₁) (hr₂ : r ∉ w₂) :
    edgeOp K none none p r
        (evalTraceAlgFun (glSuper K) (p :: w₁) * evalTraceAlgFun (glSuper K) (r :: w₂)) =
      (-1 : ℂ) ^ w₁.length • evalTraceAlgFun (glSuper K) (w₁ ++ w₂) := by
  have hp : p ∉ r :: w₂ := by simp [hpr, hp₂]
  rw [edgeOp_open, evalTraceAlgFun_eq_sum K (w₁ ++ w₂), Finset.smul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [wordEntry_append, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diffJet_mul, diffJet_evalTraceAlgFun K _ p _ hp, mul_zero, add_zero,
    diffJet_trace_cons K p _ hp₁, smul_mul_assoc, map_smul, diffJet_mul,
    diffJet_wordEntry K _ r w₁ hr₁, zero_mul, zero_add, diffJet_trace_cons K r _ hr₂,
    mul_smul_comm, smul_smul, smul_smul, smul_smul]
  have h1 : parityTwist (bcovOdd (glSuper K) (openLab y x)) (wordEntry K w₁ y x) =
      (if entryOdd y x = true then 1 else (-1 : ℂ) ^ w₁.length) • wordEntry K w₁ y x := by
    rw [odd_openLab]
    unfold parityTwist
    rw [wordEntry_reflect]
    cases entryOdd y x <;> simp
  have h2 : parityTwist (entryOdd x y) (wordEntry K w₁ y x) =
      (if entryOdd y x = true then -(-1 : ℂ) ^ w₁.length else 1) • wordEntry K w₁ y x := by
    rw [entryOdd_symm x y]
    unfold parityTwist
    rw [wordEntry_reflect]
    cases entryOdd y x <;> simp
  rw [h1, h2, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]
  congr 1
  have hn : (-1 : ℂ) ^ w₁.length * (-1 : ℂ) ^ w₁.length = 1 := by
    rw [← mul_pow]; simp
  have hx := glBlockSign_sq K x
  rw [blockSign_eq y x]
  cases entryOdd y x
  · simp only [Bool.false_eq_true, ite_false, one_mul, mul_one]
    linear_combination (TracedSuperAlg.blockSign K x * (-1 : ℂ) ^ w₁.length) * hx
  · simp only [ite_true, mul_one]
    linear_combination (TracedSuperAlg.blockSign K x) * hx - TracedSuperAlg.blockSign K x * hn

/-! ### Closed letters and spectators -/

/-- The contraction of two closed letters is the product of the two derivatives. -/
theorem edgeOp_closed (K : ℕ) (I J : Finset (Fin 3)) (k l : ℕ) (p r : DIdx)
    (x : Alg (bcovOdd (glSuper K)) 3) :
    edgeOp K (some (I, k)) (some (J, l)) p r x =
      diffJet (bcovOdd (glSuper K)) 3 (.closed J l) r
        (diffJet (bcovOdd (glSuper K)) 3 (.closed I k) p x) := by
  simp [edgeOp, labelSet, pairLab]

theorem edgeOp_closed_open (K : ℕ) (x : Finset (Fin 3) × ℕ) (p r : DIdx) :
    edgeOp K (some x) none p r = 0 := by
  unfold edgeOp
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  simp only [labelSet, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
  obtain ⟨b, rfl⟩ := hb
  subst ha
  simp [pairLab]

theorem edgeOp_open_closed (K : ℕ) (x : Finset (Fin 3) × ℕ) (p r : DIdx) :
    edgeOp K none (some x) p r = 0 := by
  unfold edgeOp
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  simp only [labelSet, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
  obtain ⟨a, rfl⟩ := ha
  subst hb
  simp [pairLab]

/-- A factor on the right that contains neither of the two letters is not affected. -/
theorem edgeOp_mul_right (K : ℕ) (κs κt : Kind) (p r : DIdx) (x y : Alg (bcovOdd (glSuper K)) 3)
    (hp : ∀ a, diffJet (bcovOdd (glSuper K)) 3 a p y = 0)
    (hr : ∀ a, diffJet (bcovOdd (glSuper K)) 3 a r y = 0) :
    edgeOp K κs κt p r (x * y) = edgeOp K κs κt p r x * y := by
  unfold edgeOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [diffJet_mul, hp, mul_zero, add_zero, diffJet_mul, hr, mul_zero, add_zero, smul_mul_assoc]

/-! ### Monomials -/

variable {α : Type}

theorem letters_cons (f : Fac α) (L : Mono α) :
    Mono.letters (f :: L) = f.letters ++ L.letters := by
  simp [Mono.letters]

theorem marks_cons (f : Fac α) (L : Mono α) :
    Mono.marks (f :: L) = f.letters.map Prod.snd ++ L.marks := by
  simp [Mono.marks, letters_cons]

theorem nH_cons (f : Fac α) (L : Mono α) : Mono.nH (f :: L) = f.nH + L.nH := by
  simp [Mono.nH]

theorem letters_perm {L L₁ : Mono α} (h : L.Perm L₁) : L.letters.Perm L₁.letters :=
  h.flatMap_right _

/-- A monomial is killed by the derivatives in letters that it does not contain. -/
theorem diffJet_evalMono (K : ℕ) {q : α → DIdx} (hq : Function.Injective q)
    (a : BCOVField (glSuper K)) {s : α} {L : Mono α} (hs : s ∉ L.marks) :
    diffJet (bcovOdd (glSuper K)) 3 a (q s) (evalMono K q L) = 0 := by
  induction L with
  | nil => simpa [evalMono] using diffJet_one (odd := bcovOdd (glSuper K)) a (q s)
  | cons f L ih =>
    rw [marks_cons, List.mem_append, not_or] at hs
    rw [evalMono_cons, diffJet_mul, ih hs.2, mul_zero, add_zero]
    have hf : diffJet (bcovOdd (glSuper K)) 3 a (q s) (evalFac K q f) = 0 := by
      cases f with
      | closed I k x =>
        have hx : x ≠ s := fun h => hs.1 (by simp [Fac.letters, h])
        change diffJet _ 3 a (q s) (jet _ _ (q x)) = 0
        rw [diffJet_jet]
        simp [hq.ne hx]
      | trace w =>
        refine diffJet_evalTraceAlgFun K a (q s) _ fun h => hs.1 ?_
        obtain ⟨x, hx, hxs⟩ := List.mem_map.mp h
        rw [← hq hxs]
        simpa [Fac.letters] using hx
    rw [hf, zero_mul]

/-- Every factor is homogeneous, with a parity that does not depend on the rank. -/
theorem exists_reflect_evalFac (f : Fac α) : ∃ b : Bool, ∀ (K : ℕ) (q : α → DIdx),
    reflectFields (bcovOdd (glSuper K)) 3 (evalFac K q f) =
      (if b then (-1 : ℂ) else 1) • evalFac K q f := by
  refine ⟨decide ¬Even f.gh, fun K q => ?_⟩
  rw [evalFac_reflect]
  by_cases h : Even f.gh <;> simp [h]

/-- A permutation of the factors changes the value of a monomial by a constant that does not depend
on the rank. -/
theorem exists_evalMono_perm {L L₁ : Mono α} (h : L.Perm L₁) :
    ∃ ε : ℂ, ∀ (K : ℕ) (q : α → DIdx), evalMono K q L = ε • evalMono K q L₁ := by
  induction h with
  | nil => exact ⟨1, fun K q => (one_smul _ _).symm⟩
  | cons f _ ih =>
    obtain ⟨ε, h⟩ := ih
    exact ⟨ε, fun K q => by rw [evalMono_cons, evalMono_cons, h, mul_smul_comm]⟩
  | swap f g L =>
    obtain ⟨a, ha⟩ := exists_reflect_evalFac f
    obtain ⟨b, hb⟩ := exists_reflect_evalFac g
    refine ⟨if b = true ∧ a = true then -1 else 1, fun K q => ?_⟩
    rw [evalMono_cons, evalMono_cons, evalMono_cons, evalMono_cons, ← mul_assoc, ← mul_assoc,
      alg_supercommute (hb K q) (ha K q), smul_mul_assoc]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ε₁, h₁⟩ := ih₁
    obtain ⟨ε₂, h₂⟩ := ih₂
    exact ⟨ε₁ * ε₂, fun K q => by rw [h₁, h₂, smul_smul]⟩

/-! ### Contractions of the first letters of a monomial -/

/-- Two closed letters at the front are removed. -/
theorem edgeOp_evalMono_closed (K : ℕ) {q : α → DIdx} (hq : Function.Injective q)
    (I J : Finset (Fin 3)) (k l : ℕ) {s t : α} {P : Mono α} (hst : s ≠ t) (hs : s ∉ P.marks)
    (ht : t ∉ P.marks) :
    edgeOp K (some (I, k)) (some (J, l)) (q s) (q t)
      (evalMono K q (.closed I k s :: .closed J l t :: P)) = evalMono K q P := by
  have hne : q t ≠ q s := hq.ne (Ne.symm hst)
  rw [edgeOp_closed, evalMono_cons, evalMono_cons]
  simp only [evalFac]
  rw [diffJet_mul, diffJet_mul, diffJet_evalMono K hq _ hs, diffJet_jet, diffJet_jet]
  simp only [hne, and_false, and_self, ite_true, ite_false, zero_mul, mul_zero, add_zero, one_mul]
  rw [diffJet_mul, diffJet_evalMono K hq _ ht, diffJet_jet]
  simp

/-- The marks `s` and `t` do not occur elsewhere. -/
private theorem nodup_facts {s t : α} {w₁ w₂ m : List α}
    (h : (s :: (w₁ ++ t :: w₂) ++ m).Nodup) :
    s ≠ t ∧ s ∉ w₁ ∧ s ∉ w₂ ∧ t ∉ w₁ ∧ t ∉ w₂ ∧ s ∉ m ∧ t ∉ m := by
  obtain ⟨hw, -, hd⟩ := List.nodup_append.mp h
  obtain ⟨hs, hw⟩ := List.nodup_cons.mp hw
  have ht := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp hw)).1
  simp only [List.mem_append, List.mem_cons, not_or] at hs ht
  exact ⟨hs.2.1, hs.1, hs.2.2, ht.1, ht.2, fun h => hd s (by simp) s h rfl,
    fun h => hd t (by simp) t h rfl⟩

private theorem notMem_map {q : α → DIdx} (hq : Function.Injective q) {x : α} {w : List α}
    (hx : x ∉ w) : q x ∉ w.map q := fun h => hx ((List.mem_map_of_injective hq).mp h)

/-- Two letters of the first trace. -/
theorem edgeOp_evalMono_split (K : ℕ) {q : α → DIdx} (hq : Function.Injective q) {s t : α}
    {w₁ w₂ : List α} {P : Mono α} (hnd : (s :: (w₁ ++ t :: w₂) ++ P.marks).Nodup) :
    edgeOp K none none (q s) (q t) (evalMono K q (.trace (s :: (w₁ ++ t :: w₂)) :: P)) =
      (-1 : ℂ) ^ w₁.length • evalMono K q (.trace w₁ :: .trace w₂ :: P) := by
  obtain ⟨hst, hs₁, hs₂, ht₁, ht₂, hsP, htP⟩ := nodup_facts hnd
  rw [evalMono_cons, evalMono_cons, evalMono_cons, edgeOp_mul_right K _ _ _ _ _ _
    (fun a => diffJet_evalMono K hq a hsP) (fun a => diffJet_evalMono K hq a htP)]
  have h := edgeOp_split K (q s) (q t) (w₁.map q) (w₂.map q) (hq.ne hst) (notMem_map hq hs₁)
    (notMem_map hq hs₂) (notMem_map hq ht₁) (notMem_map hq ht₂)
  simp only [evalFac, List.map_cons, List.map_append]
  rw [h, smul_mul_assoc, mul_assoc, List.length_map]

/-- A letter of the first trace and a letter of the second trace. -/
theorem edgeOp_evalMono_join (K : ℕ) {q : α → DIdx} (hq : Function.Injective q) {s t : α}
    {w₁ w₂ : List α} {P : Mono α} (hnd : (s :: (w₁ ++ t :: w₂) ++ P.marks).Nodup) :
    edgeOp K none none (q s) (q t) (evalMono K q (.trace (s :: w₁) :: .trace (t :: w₂) :: P)) =
      (-1 : ℂ) ^ w₁.length • evalMono K q (.trace (w₁ ++ w₂) :: P) := by
  obtain ⟨hst, hs₁, hs₂, ht₁, ht₂, hsP, htP⟩ := nodup_facts hnd
  rw [evalMono_cons, evalMono_cons, evalMono_cons, ← mul_assoc, edgeOp_mul_right K _ _ _ _ _ _
    (fun a => diffJet_evalMono K hq a hsP) (fun a => diffJet_evalMono K hq a htP)]
  have h := edgeOp_join K (q s) (q t) (w₁.map q) (w₂.map q) (hq.ne hst) (notMem_map hq hs₁)
    (notMem_map hq hs₂) (notMem_map hq ht₁) (notMem_map hq ht₂)
  simp only [evalFac, List.map_cons, List.map_append]
  rw [h, smul_mul_assoc, List.length_map]

/-- A monomial with an empty trace vanishes. -/
theorem evalMono_eq_zero_of_nil_mem (K : ℕ) (q : α → DIdx) {L : Mono α} (h : .trace [] ∈ L) :
    evalMono K q L = 0 := by
  refine List.prod_eq_zero (List.mem_map.mpr ⟨.trace [], h, ?_⟩)
  exact evalTraceAlgFun_nil K

/-! ### Normal forms up to a constant -/

/-- `L` and `L₁` agree up to the order of the factors, rotations of the traces, and a constant that
does not depend on the rank. -/
structure Sim (L L₁ : Mono α) : Prop where
  eval : ∃ ε : ℂ, ∀ (K : ℕ) (q : α → DIdx), evalMono K q L = ε • evalMono K q L₁
  letters : L.letters.Perm L₁.letters
  nH : L.nH = L₁.nH
  good : L.Good → L₁.Good
  traces : ∀ {V : Type} (c : α → V), L.TracesIn c → L₁.TracesIn c

namespace Sim

theorem trans {L L₁ L₂ : Mono α} (h : Sim L L₁) (h' : Sim L₁ L₂) : Sim L L₂ where
  eval := by
    obtain ⟨ε₁, h₁⟩ := h.eval
    obtain ⟨ε₂, h₂⟩ := h'.eval
    exact ⟨ε₁ * ε₂, fun K q => by rw [h₁, h₂, smul_smul]⟩
  letters := h.letters.trans h'.letters
  nH := h.nH.trans h'.nH
  good hL := h'.good (h.good hL)
  traces c hL := h'.traces c (h.traces c hL)

theorem of_perm {L L₁ : Mono α} (h : L.Perm L₁) : Sim L L₁ where
  eval := exists_evalMono_perm h
  letters := letters_perm h
  nH := (h.map _).sum_eq
  good hL f hf := hL f (h.mem_iff.mpr hf)
  traces _ hL w hw := hL w (h.mem_iff.mpr hw)

/-- Rotation of the first trace. -/
theorem rotate (w : List α) (n : ℕ) (L : Mono α) :
    Sim (.trace w :: L) (.trace (w.rotate n) :: L) where
  eval := by
    refine ⟨rotSign w.length n, fun K q => ?_⟩
    have h : evalFac K q (.trace (w.rotate n)) = rotSign w.length n • evalFac K q (.trace w) := by
      change evalTraceAlgFun (glSuper K) ((w.rotate n).map q) =
        rotSign w.length n • evalTraceAlgFun (glSuper K) (w.map q)
      rw [List.map_rotate, evalTraceAlgFun_rotate, List.length_map]
    rw [evalMono_cons, evalMono_cons, h, smul_mul_assoc, smul_smul, rotSign_mul_self, one_smul]
  letters := by
    rw [letters_cons, letters_cons]
    exact ((List.rotate_perm w n).symm.map _).append_right _
  nH := by simp [nH_cons, Fac.nH]
  good hL f hf := by
    rcases List.mem_cons.mp hf with rfl | hf
    · have h : w ≠ [] := hL (.trace w) List.mem_cons_self
      change w.rotate n ≠ []
      simpa using h
    · exact hL f (List.mem_cons_of_mem _ hf)
  traces c hL w' hw' := by
    rcases List.mem_cons.mp hw' with hw' | hw'
    · obtain rfl := Fac.trace.inj hw'
      intro x hx y hy
      exact hL w List.mem_cons_self x (List.mem_rotate.mp hx) y (List.mem_rotate.mp hy)
    · exact hL w' (List.mem_cons_of_mem _ hw')

theorem cons (f : Fac α) {L L₁ : Mono α} (h : Sim L L₁) : Sim (f :: L) (f :: L₁) where
  eval := by
    obtain ⟨ε, h⟩ := h.eval
    exact ⟨ε, fun K q => by rw [evalMono_cons, evalMono_cons, h, mul_smul_comm]⟩
  letters := by
    rw [letters_cons, letters_cons]
    exact h.letters.append_left _
  nH := by rw [nH_cons, nH_cons, h.nH]
  good hL g hg := by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hL _ List.mem_cons_self
    · exact h.good (fun g hg => hL g (List.mem_cons_of_mem _ hg)) g hg
  traces c hL w hw := by
    rcases List.mem_cons.mp hw with hw | hw
    · exact hL w (hw ▸ List.mem_cons_self)
    · exact h.traces c (fun w hw => hL w (List.mem_cons_of_mem _ hw)) w hw

theorem marks_nodup {L L₁ : Mono α} (h : Sim L L₁) (hL : L.marks.Nodup) : L₁.marks.Nodup :=
  (h.letters.map Prod.snd).nodup_iff.mp hL

end Sim

/-- The factor of a letter can be moved to the front. -/
theorem exists_sim_cons {L : Mono α} {x : Kind × α} (hx : x ∈ L.letters) :
    ∃ (f : Fac α) (P : Mono α), x ∈ f.letters ∧ Sim L (f :: P) := by
  obtain ⟨f, hf, hxf⟩ := List.mem_flatMap.mp hx
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hf
  exact ⟨f, L₁ ++ L₂, hxf, .of_perm List.perm_middle⟩

/-- A closed letter can be moved to the front. -/
theorem exists_sim_closed {L : Mono α} {I : Finset (Fin 3)} {k : ℕ} {s : α}
    (hs : (some (I, k), s) ∈ L.letters) : ∃ P : Mono α, Sim L (.closed I k s :: P) := by
  obtain ⟨f, P, hf, h⟩ := exists_sim_cons hs
  cases f with
  | closed J l x =>
    simp only [Fac.letters, List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at hf
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hf
    exact ⟨P, h⟩
  | trace w => simp [Fac.letters] at hf

/-- The trace of an open letter can be moved to the front and rotated so that it starts with this
letter. -/
theorem exists_sim_trace {L : Mono α} {s : α} (hs : (none, s) ∈ L.letters) :
    ∃ (w : List α) (P : Mono α), Sim L (.trace (s :: w) :: P) := by
  obtain ⟨f, P, hf, h⟩ := exists_sim_cons hs
  cases f with
  | closed J l x => simp [Fac.letters] at hf
  | trace w =>
    have hw : s ∈ w := by simpa [Fac.letters] using hf
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hw
    refine ⟨v ++ u, P, h.trans ?_⟩
    have h' := Sim.rotate (u ++ s :: v) u.length P
    rwa [List.rotate_append_length_eq, List.cons_append] at h'

/-! ### One contraction -/

/-- The conclusion of `edge_contraction` for one monomial and two of its letters. -/
def EdgeResult (L : Mono α) (κs κt : Kind) (s t : α) : Prop :=
  (∀ (K : ℕ) (q : α → DIdx), Function.Injective q →
    edgeOp K κs κt (q s) (q t) (evalMono K q L) = 0) ∨
  ∃ (c : ℂ) (L' : Mono α),
    (∀ (K : ℕ) (q : α → DIdx), Function.Injective q →
      edgeOp K κs κt (q s) (q t) (evalMono K q L) = c • evalMono K q L') ∧
    L'.Good ∧ L.letters.Perm ((κs, s) :: (κt, t) :: L'.letters) ∧
    (κs = none ↔ κt = none) ∧ Even (L'.nH + L.nH + if κs = none then 1 else 0) ∧
    ∀ {V : Type} (c : α → V), L.TracesIn c →
      L'.TracesIn (mergeTo (c s) (c t) ∘ c) ∧
      L'.nH + (if c s = c t then 0 else 2) ≤ L.nH + (if κs = none then 1 else 2)

/-- It is enough to consider a normal form. -/
theorem EdgeResult.of_sim {L L₁ : Mono α} (h : Sim L L₁) {κs κt : Kind} {s t : α}
    (h₁ : EdgeResult L₁ κs κt s t) : EdgeResult L κs κt s t := by
  obtain ⟨ε, hε⟩ := h.eval
  rcases h₁ with h₁ | ⟨c, L', he, hg, hl, hk, hev, ht⟩
  · exact .inl fun K q hq => by rw [hε, map_smul, h₁ K q hq, smul_zero]
  · refine .inr ⟨ε * c, L', fun K q hq => ?_, hg, h.letters.trans hl, hk, h.nH ▸ hev,
      fun c hL => ?_⟩
    · rw [hε, map_smul, he K q hq, smul_smul]
    · rw [h.nH]; exact ht c (h.traces c hL)

theorem mergeTo_left {V : Type} (u v : V) : mergeTo u v u = u := by
  unfold mergeTo; split_ifs <;> rfl

theorem mergeTo_right {V : Type} (u v : V) : mergeTo u v v = u := by
  unfold mergeTo; simp

theorem edgeResult_closed (I J : Finset (Fin 3)) (k l : ℕ) (s t : α) (P : Mono α)
    (hnd : (Mono.marks (.closed I k s :: .closed J l t :: P)).Nodup)
    (hgood : Mono.Good (.closed I k s :: .closed J l t :: P)) :
    EdgeResult (.closed I k s :: .closed J l t :: P) (some (I, k)) (some (J, l)) s t := by
  have hnd' : (s :: t :: P.marks).Nodup := by
    simpa [marks_cons, Fac.letters] using hnd
  obtain ⟨hs, hnd'⟩ := List.nodup_cons.mp hnd'
  obtain ⟨ht, -⟩ := List.nodup_cons.mp hnd'
  rw [List.mem_cons, not_or] at hs
  refine .inr ⟨1, P, fun K q hq => ?_,
    fun f hf => hgood f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)), ?_, by simp,
    ⟨Mono.nH P, by simp [nH_cons, Fac.nH]⟩, fun c hc => ⟨?_, ?_⟩⟩
  · rw [edgeOp_evalMono_closed K hq I J k l hs.1 hs.2 ht, one_smul]
  · rw [letters_cons, letters_cons]
    rfl
  · intro w hw x hx y hy
    exact congrArg (mergeTo (c s) (c t))
      (hc w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) x hx y hy)
  · simp only [nH_cons, Fac.nH, zero_add]
    split_ifs <;> simp_all

theorem edgeResult_split (s t : α) (w₁ w₂ : List α) (P : Mono α)
    (hnd : (Mono.marks (.trace (s :: (w₁ ++ t :: w₂)) :: P)).Nodup)
    (hgood : Mono.Good (.trace (s :: (w₁ ++ t :: w₂)) :: P)) :
    EdgeResult (.trace (s :: (w₁ ++ t :: w₂)) :: P) none none s t := by
  have hnd' : (s :: (w₁ ++ t :: w₂) ++ P.marks).Nodup := by
    simpa [marks_cons, Fac.letters, Function.comp_def] using hnd
  by_cases h₁ : w₁ = []
  · refine .inl fun K q hq => ?_
    rw [edgeOp_evalMono_split K hq hnd', evalMono_eq_zero_of_nil_mem K q (by simp [h₁]), smul_zero]
  by_cases h₂ : w₂ = []
  · refine .inl fun K q hq => ?_
    rw [edgeOp_evalMono_split K hq hnd', evalMono_eq_zero_of_nil_mem K q (by simp [h₂]), smul_zero]
  refine .inr ⟨(-1) ^ w₁.length, .trace w₁ :: .trace w₂ :: P,
    fun K q hq => edgeOp_evalMono_split K hq hnd', ?_, ?_, Iff.rfl,
    ⟨Mono.nH P + 2, by simp only [nH_cons, Fac.nH, ite_true]; omega⟩, fun c hc => ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h₁
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h₂
    · exact hgood f (List.mem_cons_of_mem _ hf)
  · simp only [letters_cons, Fac.letters, List.map_cons, List.map_append, List.cons_append,
      List.append_assoc]
    exact List.perm_middle.cons _
  · have hc₀ := hc (s :: (w₁ ++ t :: w₂)) List.mem_cons_self
    refine ⟨fun w hw x hx y hy => congrArg (mergeTo (c s) (c t)) ?_, ?_⟩
    · rcases List.mem_cons.mp hw with hw | hw
      · obtain rfl := Fac.trace.inj hw
        exact hc₀ x (by simp [hx]) y (by simp [hy])
      rcases List.mem_cons.mp hw with hw | hw
      · obtain rfl := Fac.trace.inj hw
        exact hc₀ x (by simp [hx]) y (by simp [hy])
      · exact hc w (List.mem_cons_of_mem _ hw) x hx y hy
    · rw [ite_eq_left (hc₀ s (by simp) t (by simp))]
      simp only [nH_cons, Fac.nH, ite_true]
      omega

theorem edgeResult_join (s t : α) (w₁ w₂ : List α) (P : Mono α)
    (hnd : (Mono.marks (.trace (s :: w₁) :: .trace (t :: w₂) :: P)).Nodup)
    (hgood : Mono.Good (.trace (s :: w₁) :: .trace (t :: w₂) :: P)) :
    EdgeResult (.trace (s :: w₁) :: .trace (t :: w₂) :: P) none none s t := by
  have hnd' : (s :: (w₁ ++ t :: w₂) ++ P.marks).Nodup := by
    simpa [marks_cons, Fac.letters, Function.comp_def] using hnd
  by_cases h₀ : w₁ ++ w₂ = []
  · refine .inl fun K q hq => ?_
    rw [edgeOp_evalMono_join K hq hnd', evalMono_eq_zero_of_nil_mem K q (by simp [h₀]), smul_zero]
  refine .inr ⟨(-1) ^ w₁.length, .trace (w₁ ++ w₂) :: P,
    fun K q hq => edgeOp_evalMono_join K hq hnd', ?_, ?_, Iff.rfl,
    ⟨Mono.nH P + 2, by simp only [nH_cons, Fac.nH, ite_true]; omega⟩, fun c hc => ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h₀
    · exact hgood f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
  · simp only [letters_cons, Fac.letters, List.map_cons, List.map_append, List.cons_append,
      List.append_assoc]
    exact List.perm_middle.cons _
  · have hc₁ := hc (s :: w₁) List.mem_cons_self
    have hc₂ := hc (t :: w₂) (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨fun w hw => ?_, ?_⟩
    · rcases List.mem_cons.mp hw with hw | hw
      · obtain rfl := Fac.trace.inj hw
        have h : ∀ x ∈ w₁ ++ w₂, (mergeTo (c s) (c t) ∘ c) x = c s := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · have : c x = c s := hc₁ x (by simp [hx]) s (by simp)
            rw [Function.comp_apply, this, mergeTo_left]
          · have : c x = c t := hc₂ x (by simp [hx]) t (by simp)
            rw [Function.comp_apply, this, mergeTo_right]
        exact fun x hx y hy => (h x hx).trans (h y hy).symm
      · exact fun x hx y hy => congrArg (mergeTo (c s) (c t))
          (hc w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) x hx y hy)
    · simp only [nH_cons, Fac.nH, ite_true]
      split_ifs <;> omega

end TraceContraction

open TraceContraction in
/-- Contracting two letters of a multi-trace monomial gives zero or a constant times a multi-trace
monomial, and the constant does not depend on the rank. -/
theorem edge_contraction :
  ∀ {α : Type} (L : Mono α), L.marks.Nodup → L.Good → ∀ (κs κt : Kind) (s t : α), s ≠ t →
    (κs, s) ∈ L.letters → (κt, t) ∈ L.letters →
    (∀ (K : ℕ) (q : α → DIdx), Function.Injective q →
      edgeOp K κs κt (q s) (q t) (evalMono K q L) = 0) ∨
    ∃ (c : ℂ) (L' : Mono α),
      (∀ (K : ℕ) (q : α → DIdx), Function.Injective q →
        edgeOp K κs κt (q s) (q t) (evalMono K q L) = c • evalMono K q L') ∧
      L'.Good ∧ L.letters.Perm ((κs, s) :: (κt, t) :: L'.letters) ∧
      (κs = none ↔ κt = none) ∧ Even (L'.nH + L.nH + if κs = none then 1 else 0) ∧
      ∀ {V : Type} (c : α → V), L.TracesIn c →
        L'.TracesIn (mergeTo (c s) (c t) ∘ c) ∧
        L'.nH + (if c s = c t then 0 else 2) ≤ L.nH + (if κs = none then 1 else 2) := by
  intro α L hnd hgood κs κt s t hst hs ht
  change EdgeResult L κs κt s t
  cases κs with
  | none =>
    cases κt with
    | some y => exact .inl fun K q _ => by rw [edgeOp_open_closed]; rfl
    | none =>
      obtain ⟨w, P, h⟩ := exists_sim_trace hs
      have ht' := h.letters.mem_iff.mp ht
      rw [letters_cons, List.mem_append] at ht'
      rcases ht' with ht' | ht'
      · have htw : t ∈ w := by simpa [Fac.letters, Ne.symm hst] using ht'
        obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem htw
        exact .of_sim h (edgeResult_split s t w₁ w₂ P (h.marks_nodup hnd) (h.good hgood))
      · obtain ⟨w', P', h'⟩ := exists_sim_trace ht'
        have h'' := h.trans (h'.cons _)
        exact .of_sim h'' (edgeResult_join s t w w' P' (h''.marks_nodup hnd) (h''.good hgood))
  | some x =>
    obtain ⟨I, k⟩ := x
    cases κt with
    | none => exact .inl fun K q _ => by rw [edgeOp_closed_open]; rfl
    | some y =>
      obtain ⟨J, l⟩ := y
      obtain ⟨P, h⟩ := exists_sim_closed hs
      have ht' := h.letters.mem_iff.mp ht
      rw [letters_cons, List.mem_append] at ht'
      rcases ht' with ht' | ht'
      · simp [Fac.letters, Ne.symm hst] at ht'
      · obtain ⟨P', h'⟩ := exists_sim_closed ht'
        have h'' := h.trans (h'.cons _)
        exact .of_sim h'' (edgeResult_closed I J k l s t P' (h''.marks_nodup hnd) (h''.good hgood))

end BCOV
end

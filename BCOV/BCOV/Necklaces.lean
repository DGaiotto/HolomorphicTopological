module

public import BCOV.AnnulusFunctionals
public import BCOV.TraceWords

/-!
# Cyclic words

The supertrace `str(∂^{q_0} A ⋯ ∂^{q_m} A)` of a word in the derivatives of the odd field `A` changes by a sign if the word is rotated
(`evalTraceAlgFun_rotate`). It is zero if the word is equal to one of its rotations and the sign of this rotation is `-1`
(`IsCyclicZero`).

A `Necklace` represents a cyclic word whose trace is not zero for this reason. It is the least rotation in the lexicographic order.
`wordToNecklace` gives the necklace of a word, together with the sign.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing hiding blockSign
open HTProof.Pairing.Operator TracedSuperAlg
open scoped Classical

/-! ### Rotations of the trace of a word -/

section Necklaces

/-- The sign `((-1)^(L - 1))^k` of the rotation by `k` positions of a word with `L` odd letters. -/
def rotSign (L k : ℕ) : ℂ :=
  if ((L - 1) * k) % 2 = 1 then -1 else 1

theorem rotSign_zero (L : ℕ) : rotSign L 0 = 1 := by
  simp [rotSign]

theorem rotSign_add (L k₁ k₂ : ℕ) :
    rotSign L (k₁ + k₂) = rotSign L k₁ * rotSign L k₂ := by
  unfold rotSign
  have h : ((L - 1) * (k₁ + k₂)) % 2 = (((L - 1) * k₁) % 2 + ((L - 1) * k₂) % 2) % 2 := by
    rw [mul_add, Nat.add_mod]
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one ((L - 1) * k₁) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one ((L - 1) * k₂) with h2 | h2 <;>
    simp [h1, h2]

theorem rotSign_mul_self (L k : ℕ) : rotSign L k * rotSign L k = 1 := by
  unfold rotSign; split_ifs <;> norm_num

theorem rotSign_add_length (L k : ℕ) : rotSign L (k + L) = rotSign L k := by
  rw [rotSign_add]
  have hev : ((L - 1) * L) % 2 = 0 := by
    rcases Nat.even_or_odd L with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show m + m = 2 * m by omega, mul_comm, mul_assoc]; simp
    · rw [hm, show 2 * m + 1 - 1 = 2 * m by omega, mul_assoc]; simp
  simp [rotSign, hev]

theorem rotSign_mod_length (L k : ℕ) : rotSign L (k % L) = rotSign L k := by
  by_cases hL : L = 0
  · subst hL; simp [rotSign]
  · conv_rhs => rw [← Nat.div_add_mod k L]
    induction (k / L) with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_right_comm, rotSign_add_length, ih]

theorem evalMatWordFun_append (A : TracedSuperAlg) (w₁ w₂ : List (Fin 3 → ℕ))
    (h₁ : w₁ ≠ []) (h₂ : w₂ ≠ []) :
    evalMatWordFun A (w₁ ++ w₂) =
      matMul A (evalMatWordFun A w₁) (evalMatWordFun A w₂) := by
  induction w₁ with
  | nil => exact (h₁ rfl).elim
  | cons q rest ih =>
    cases rest with
    | nil =>
      cases w₂ with
      | nil => exact (h₂ rfl).elim
      | cons q₂ t₂ => rfl
    | cons q' tail =>
      change matMul A (evalMatWordFun A [q]) (evalMatWordFun A ((q' :: tail) ++ w₂)) =
        matMul A (matMul A (evalMatWordFun A [q]) (evalMatWordFun A (q' :: tail)))
          (evalMatWordFun A w₂)
      rw [ih (List.cons_ne_nil _ _), matMul_assoc]

/-- The supertrace of a word which is rotated by one position. -/
theorem evalTraceAlgFun_rotate_one (A : TracedSuperAlg) (w : List (Fin 3 → ℕ)) :
    evalTraceAlgFun A (w.rotate 1) = rotSign w.length 1 • evalTraceAlgFun A w := by
  cases w with
  | nil => simp [evalTraceAlgFun, evalMatWordFun, matStr]
  | cons q rest =>
    cases rest with
    | nil => simp [rotSign]
    | cons q' tail =>
      have hrot : (q :: q' :: tail).rotate 1 = (q' :: tail) ++ [q] := by
        simp [List.rotate_cons_succ]
      rw [hrot]
      unfold evalTraceAlgFun
      rw [evalMatWordFun_append A (q' :: tail) [q] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]
      have h1 : evalMatWordFun A (q :: q' :: tail) =
          matMul A (evalMatWordFun A [q]) (evalMatWordFun A (q' :: tail)) := rfl
      rw [h1]
      have hcomm := matStr_comm A (evalMatWordFun_homog A (q' :: tail)) (evalMatWordFun_homog A [q])
      rw [hcomm]
      congr 1
      simp [rotSign]

/-- **The supertrace of a word is cyclic** up to the sign `rotSign`. -/
theorem evalTraceAlgFun_rotate (A : TracedSuperAlg) (w : List (Fin 3 → ℕ)) (k : ℕ) :
    evalTraceAlgFun A (w.rotate k) = rotSign w.length k • evalTraceAlgFun A w := by
  induction k with
  | zero => simp [rotSign_zero]
  | succ k ih =>
    rw [show k + 1 = k + 1 from rfl, ← List.rotate_rotate, evalTraceAlgFun_rotate_one,
      List.length_rotate, ih, smul_smul, rotSign_add, mul_comm]

theorem evalTraceAlgFun_reflect (A : TracedSuperAlg) (w : List (Fin 3 → ℕ)) :
    reflectFields (bcovOdd A) 3 (evalTraceAlgFun A w) =
      (if w.length % 2 = 1 then (-1 : ℂ) else 1) • evalTraceAlgFun A w := by
  have h := matStr_reflect A (evalMatWordFun_homog A w)
  simpa only [evalTraceAlgFun, decide_eq_true_eq] using h

theorem evalTraceAlgFun_constant (A : TracedSuperAlg) (w : List (Fin 3 → ℕ)) :
    constant (bcovOdd A) 3 (evalTraceAlgFun A w) = 0 := by
  have hword : ∀ (L : List (Fin 3 → ℕ)) (a : A.Index),
      constant (bcovOdd A) 3 (evalMatWordFun A L a) = 0 := by
    intro L
    induction L with
    | nil => intro a; simp [evalMatWordFun]
    | cons q rest ih =>
      cases rest with
      | nil => intro a; simp [evalMatWordFun, constant_jet]
      | cons q' tail =>
        intro a
        simp only [evalMatWordFun, matMul, map_sum, map_smul, map_mul]
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
        rw [ih c, mul_zero, smul_zero]
  unfold evalTraceAlgFun matStr
  rw [map_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [map_smul, hword w a, smul_zero]

theorem glRestrictAlg_evalTraceAlgFun (K m : ℕ) (w : List (Fin 3 → ℕ)) :
    glRestrictAlg K m (evalTraceAlgFun (glSuper (K + m)) w) =
      evalTraceAlgFun (glSuper K) w := by
  have hconv : ∀ (A : TracedSuperAlg) (L : List (Fin 3 → ℕ)),
      evalMatWordFun A L = evalMatWord A (L.map Finsupp.equivFunOnFinite.symm) := by
    intro A L
    induction L with
    | nil => rfl
    | cons q rest ih =>
      have hsingle : evalMatWordFun A [q] = evalMatWord A [Finsupp.equivFunOnFinite.symm q] := by
        funext a
        change jet (bcovOdd A) (.openF a) q =
          polyDeriv (bcovOdd A) (orders ⇑(Finsupp.equivFunOnFinite.symm q))
            (jet (bcovOdd A) (.openF a) 0)
        rw [polyDeriv_orders_jet, zero_add]
        rfl
      cases rest with
      | nil => exact hsingle
      | cons q' tail =>
        change matMul A (evalMatWordFun A [q]) (evalMatWordFun A (q' :: tail)) =
          matMul A (evalMatWord A [Finsupp.equivFunOnFinite.symm q])
            (evalMatWord A ((q' :: tail).map Finsupp.equivFunOnFinite.symm))
        rw [hsingle, ih]
  unfold evalTraceAlgFun
  rw [hconv (glSuper (K + m)) w, hconv (glSuper K) w]
  exact glRestrictAlg_evalTraceAlg K m (w.map Finsupp.equivFunOnFinite.symm)

/-! ### Necklaces -/

/-- The key for the lexicographic order on multi-indices. -/
def multiIdxKey (q : Fin 3 → ℕ) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (q 0, toLex (q 1, q 2))

theorem multiIdxKey_injective : Function.Injective multiIdxKey := by
  intro q₁ q₂ h
  have h0 : q₁ 0 = q₂ 0 := congrArg (fun x => (ofLex x).1) h
  have h12 : toLex (q₁ 1, q₁ 2) = toLex (q₂ 1, q₂ 2) := congrArg (fun x => (ofLex x).2) h
  have h1 : q₁ 1 = q₂ 1 := congrArg (fun x => (ofLex x).1) h12
  have h2 : q₁ 2 = q₂ 2 := congrArg (fun x => (ofLex x).2) h12
  funext i; fin_cases i <;> assumption

/-- The lexicographic order on multi-indices. -/
@[instance_reducible]
def multiIdxLinearOrder : LinearOrder (Fin 3 → ℕ) :=
  LinearOrder.lift' multiIdxKey multiIdxKey_injective

/-- The lexicographic order on words. -/
def wordLe (w₁ w₂ : List (Fin 3 → ℕ)) : Prop :=
  let _ : LinearOrder (Fin 3 → ℕ) := multiIdxLinearOrder
  w₁ ≤ w₂

/-- **A necklace**: a word of multi-indices which is not empty, which is the least of its rotations in the lexicographic order, and for
which every rotation that does not change it has the sign `+1`. -/
@[ext]
structure Necklace where
  word : List (Fin 3 → ℕ)
  nonempty : word ≠ []
  isMin : ∀ k : Fin word.length, wordLe word (word.rotate k.val)
  nonvanishing : ∀ k : Fin word.length, word.rotate k.val = word → ((word.length - 1) * k.val) % 2 = 0

theorem Necklace.length_pos (n : Necklace) : 0 < n.word.length :=
  List.length_pos_of_ne_nil n.nonempty

theorem Necklace.isMin_all (n : Necklace) (k : ℕ) : wordLe n.word (n.word.rotate k) := by
  rw [← List.rotate_mod]
  exact n.isMin ⟨k % n.word.length, Nat.mod_lt k n.length_pos⟩

theorem Necklace.nonvanishing_all (n : Necklace) (k : ℕ) (h : n.word.rotate k = n.word) :
    rotSign n.word.length k = 1 := by
  rw [← rotSign_mod_length]
  rw [← List.rotate_mod] at h
  have h0 := n.nonvanishing ⟨k % n.word.length, Nat.mod_lt k n.length_pos⟩ h
  simp [rotSign, h0]

/-- The word `w` is equal to a rotation of itself with the sign `-1`. Then its trace is zero. -/
def IsCyclicZero (w : List (Fin 3 → ℕ)) : Prop :=
  w = [] ∨ ∃ k : Fin w.length, w.rotate k.val = w ∧ ((w.length - 1) * k.val) % 2 = 1

theorem evalTraceAlgFun_eq_zero_of_isCyclicZero (A : TracedSuperAlg) {w : List (Fin 3 → ℕ)}
    (h : IsCyclicZero w) : evalTraceAlgFun A w = 0 := by
  rcases h with rfl | ⟨k, hrot, hodd⟩
  · simp [evalTraceAlgFun, evalMatWordFun, matStr]
  · have heq := evalTraceAlgFun_rotate A w k.val
    rw [hrot] at heq
    have hsgn : rotSign w.length k.val = -1 := by simp [rotSign, hodd]
    rw [hsgn, neg_one_smul] at heq
    have h2 : (2 : ℂ) • evalTraceAlgFun A w = 0 := by
      rw [two_smul]
      calc evalTraceAlgFun A w + evalTraceAlgFun A w
          = evalTraceAlgFun A w + (-evalTraceAlgFun A w) := by conv_rhs => rw [← heq]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem isCyclicZero_rotate_iff (w : List (Fin 3 → ℕ)) (r : ℕ) :
    IsCyclicZero (w.rotate r) ↔ IsCyclicZero w := by
  have hrot_inv : ∀ (L : List (Fin 3 → ℕ)), (L.rotate r).rotate (L.length - r % L.length) = L := by
    intro L
    by_cases hL : L = []
    · subst hL; simp
    · have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
      have hrlt : r % L.length < L.length := Nat.mod_lt r hpos
      have hmod : (r + (L.length - r % L.length)) % L.length = 0 := by
        have h1 : r = L.length * (r / L.length) + r % L.length := (Nat.div_add_mod r L.length).symm
        calc (r + (L.length - r % L.length)) % L.length
            = (L.length * (r / L.length) + L.length) % L.length := by congr 1; omega
          _ = (L.length * (r / L.length + 1)) % L.length := by rw [Nat.mul_succ]
          _ = 0 := Nat.mul_mod_right _ _
      rw [List.rotate_rotate, ← List.rotate_mod, hmod, List.rotate_zero]
  unfold IsCyclicZero
  simp only [List.rotate_eq_nil_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨k, hrot, hodd⟩
    refine ⟨⟨k.val, by simpa [List.length_rotate] using k.isLt⟩, ?_, by
      simpa [List.length_rotate] using hodd⟩
    have h1 : (w.rotate r).rotate k.val = (w.rotate k.val).rotate r := by
      rw [List.rotate_rotate, List.rotate_rotate, add_comm]
    rw [h1] at hrot
    have h2 := congrArg (fun L => L.rotate (w.length - r % w.length)) hrot
    have hlen : (w.rotate k.val).length = w.length := List.length_rotate w k.val
    rw [← hlen] at h2
    rw [hrot_inv (w.rotate k.val), hlen, hrot_inv w] at h2
    exact h2
  · rintro ⟨k, hrot, hodd⟩
    refine ⟨⟨k.val, by simp [List.length_rotate]⟩, ?_, by
      simpa [List.length_rotate] using hodd⟩
    rw [List.rotate_rotate, add_comm, ← List.rotate_rotate, hrot]

/-- If a word is not zero by a rotation, then one of its rotations is a necklace. -/
theorem exists_necklace_of_not_isCyclicZero {w : List (Fin 3 → ℕ)} (h : ¬IsCyclicZero w) :
    ∃ (n : Necklace) (k : Fin w.length), w.rotate k.val = n.word := by
  let _ : LinearOrder (Fin 3 → ℕ) := multiIdxLinearOrder
  have hne : w ≠ [] := fun hw => h (Or.inl hw)
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
  let S : Finset (List (Fin 3 → ℕ)) := Finset.univ.image fun k : Fin w.length => w.rotate k.val
  have hS_ne : S.Nonempty := ⟨w.rotate 0, Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, rfl⟩⟩
  let wMin := S.min' hS_ne
  have hwMin_mem : wMin ∈ S := Finset.min'_mem S hS_ne
  rcases Finset.mem_image.mp hwMin_mem with ⟨k₀, _, hk₀⟩
  have hwMin_ne : wMin ≠ [] := by
    rw [← hk₀]; simpa using hne
  have hmin : ∀ j : Fin wMin.length, wordLe wMin (wMin.rotate j.val) := by
    intro j
    show wMin ≤ wMin.rotate j.val
    apply Finset.min'_le
    let jn : ℕ := j.val
    change wMin.rotate jn ∈ S
    rw [← hk₀, List.rotate_rotate, ← List.rotate_mod]
    exact Finset.mem_image.mpr
      ⟨⟨(k₀.val + jn) % w.length, Nat.mod_lt _ hpos⟩, Finset.mem_univ _, rfl⟩
  have hnv : ∀ j : Fin wMin.length, wMin.rotate j.val = wMin →
      ((wMin.length - 1) * j.val) % 2 = 0 := by
    intro j hj
    by_contra hne0
    have hodd : ((wMin.length - 1) * j.val) % 2 = 1 := by omega
    have hcz : IsCyclicZero wMin := Or.inr ⟨j, hj, hodd⟩
    rw [← hk₀, isCyclicZero_rotate_iff] at hcz
    exact h hcz
  exact ⟨⟨wMin, hwMin_ne, hmin, hnv⟩, k₀, hk₀⟩

/-- The necklace of a word, with the sign of the rotation, or `none` if `IsCyclicZero w`. -/
def wordToNecklace (w : List (Fin 3 → ℕ)) : Option (ℂ × Necklace) :=
  if h : IsCyclicZero w then none
  else
    let hex := exists_necklace_of_not_isCyclicZero h
    some (rotSign w.length hex.choose_spec.choose.val, hex.choose)

theorem wordToNecklace_eq_none_iff (w : List (Fin 3 → ℕ)) :
    wordToNecklace w = none ↔ IsCyclicZero w := by
  unfold wordToNecklace
  split_ifs with h <;> simp [h]

theorem wordToNecklace_eq_some_iff (w : List (Fin 3 → ℕ)) (c : ℂ) (n : Necklace) :
    wordToNecklace w = some (c, n) ↔
      ∃ k : ℕ, w.rotate k = n.word ∧ c = rotSign w.length k := by
  let _ : LinearOrder (Fin 3 → ℕ) := multiIdxLinearOrder
  constructor
  · intro h
    unfold wordToNecklace at h
    by_cases hcz : IsCyclicZero w
    · simp only [hcz, ↓reduceDIte] at h
      cases h
    · simp only [hcz, ↓reduceDIte] at h
      injection h with hpair
      rcases Prod.mk.inj hpair with ⟨hc, hn⟩
      subst hc; subst hn
      exact ⟨(exists_necklace_of_not_isCyclicZero hcz).choose_spec.choose.val,
        (exists_necklace_of_not_isCyclicZero hcz).choose_spec.choose_spec, rfl⟩
  · rintro ⟨k, hk, hc⟩
    have hnot : ¬IsCyclicZero w := by
      intro hcz
      rw [← isCyclicZero_rotate_iff w k, hk] at hcz
      rcases hcz with hnil | ⟨j, hj, hodd⟩
      · exact n.nonempty hnil
      · have h0 := n.nonvanishing j hj
        omega
    unfold wordToNecklace
    simp only [hnot, ↓reduceDIte]
    set n' := (exists_necklace_of_not_isCyclicZero hnot).choose
    set k' := (exists_necklace_of_not_isCyclicZero hnot).choose_spec.choose
    have hk' : w.rotate k'.val = n'.word :=
      (exists_necklace_of_not_isCyclicZero hnot).choose_spec.choose_spec
    have hlen_w : w.length = n.word.length := by rw [← hk, List.length_rotate]
    have hlen_w' : w.length = n'.word.length := by rw [← hk', List.length_rotate]
    have hle1 : n.word ≤ n'.word := by
      have hrot : n'.word = n.word.rotate ((w.length - k % w.length) + k'.val) := by
        rw [← hk, List.rotate_rotate, ← add_assoc]
        have hmod : (k + (w.length - k % w.length)) % w.length = 0 := by
          have hklt : k % w.length < w.length := Nat.mod_lt k (by rw [hlen_w]; exact n.length_pos)
          have h1 : k = w.length * (k / w.length) + k % w.length := (Nat.div_add_mod k w.length).symm
          calc (k + (w.length - k % w.length)) % w.length
              = (w.length * (k / w.length) + w.length) % w.length := by congr 1; omega
            _ = (w.length * (k / w.length + 1)) % w.length := by rw [Nat.mul_succ]
            _ = 0 := Nat.mul_mod_right _ _
        rw [← List.rotate_mod, Nat.add_mod, hmod, zero_add, Nat.mod_mod, List.rotate_mod, hk']
      rw [hrot]; exact n.isMin_all _
    have hle2 : n'.word ≤ n.word := by
      have hrot : n.word = n'.word.rotate ((w.length - k'.val % w.length) + k) := by
        rw [← hk', List.rotate_rotate, ← add_assoc]
        have hmod : (k'.val + (w.length - k'.val % w.length)) % w.length = 0 := by
          have hklt : k'.val % w.length < w.length :=
            Nat.mod_lt k'.val (by rw [hlen_w']; exact n'.length_pos)
          have h1 : k'.val = w.length * (k'.val / w.length) + k'.val % w.length :=
            (Nat.div_add_mod k'.val w.length).symm
          calc (k'.val + (w.length - k'.val % w.length)) % w.length
              = (w.length * (k'.val / w.length) + w.length) % w.length := by congr 1; omega
            _ = (w.length * (k'.val / w.length + 1)) % w.length := by rw [Nat.mul_succ]
            _ = 0 := Nat.mul_mod_right _ _
        rw [← List.rotate_mod, Nat.add_mod, hmod, zero_add, Nat.mod_mod, List.rotate_mod, hk]
      rw [hrot]; exact n'.isMin_all _
    have hn_eq : n' = n := Necklace.ext (le_antisymm hle2 hle1)
    have hsgn_eq : rotSign w.length k'.val = c := by
      rw [hc]
      have hself : n.word.rotate ((w.length - k % w.length) + k'.val) = n.word := by
        conv_lhs => rw [← hk]
        rw [List.rotate_rotate, ← add_assoc]
        have hmod : (k + (w.length - k % w.length)) % w.length = 0 := by
          have hklt : k % w.length < w.length := Nat.mod_lt k (by rw [hlen_w]; exact n.length_pos)
          have h1 : k = w.length * (k / w.length) + k % w.length := (Nat.div_add_mod k w.length).symm
          calc (k + (w.length - k % w.length)) % w.length
              = (w.length * (k / w.length) + w.length) % w.length := by congr 1; omega
            _ = (w.length * (k / w.length + 1)) % w.length := by rw [Nat.mul_succ]
            _ = 0 := Nat.mul_mod_right _ _
        rw [← List.rotate_mod, Nat.add_mod, hmod, zero_add, Nat.mod_mod, List.rotate_mod, hk', hn_eq]
      have h1 := n.nonvanishing_all ((w.length - k % w.length) + k'.val) hself
      rw [← hlen_w, rotSign_add] at h1
      have h2 : rotSign w.length (w.length - k % w.length) = rotSign w.length k := by
        have hklt : k % w.length < w.length := Nat.mod_lt k (by rw [hlen_w]; exact n.length_pos)
        have hadd : rotSign w.length (k % w.length) * rotSign w.length (w.length - k % w.length) = 1 := by
          rw [← rotSign_add, Nat.add_sub_of_le (le_of_lt hklt)]
          have := rotSign_add_length w.length 0
          simpa [rotSign_zero] using this
        rw [rotSign_mod_length] at hadd
        calc rotSign w.length (w.length - k % w.length)
            = rotSign w.length k * (rotSign w.length k * rotSign w.length (w.length - k % w.length)) := by
              rw [← mul_assoc, rotSign_mul_self, one_mul]
          _ = rotSign w.length k := by rw [hadd, mul_one]
      rw [h2] at h1
      calc rotSign w.length k'.val
          = rotSign w.length k * (rotSign w.length k * rotSign w.length k'.val) := by
            rw [← mul_assoc, rotSign_mul_self, one_mul]
        _ = rotSign w.length k := by rw [h1, mul_one]
    show some (rotSign w.length k'.val, n') = some (c, n)
    rw [hsgn_eq, hn_eq]

theorem wordToNecklace_necklace (n : Necklace) :
    wordToNecklace n.word = some (1, n) :=
  (wordToNecklace_eq_some_iff n.word 1 n).mpr ⟨0, by simp, (rotSign_zero _).symm⟩

theorem evalTraceAlgFun_eq_of_wordToNecklace_some (A : TracedSuperAlg)
    {w : List (Fin 3 → ℕ)} {c : ℂ} {n : Necklace} (h : wordToNecklace w = some (c, n)) :
    evalTraceAlgFun A w = c • evalTraceAlgFun A n.word := by
  rcases (wordToNecklace_eq_some_iff w c n).mp h with ⟨k, hk, rfl⟩
  have hrot := evalTraceAlgFun_rotate A w k
  rw [hk] at hrot
  rw [hrot, smul_smul, rotSign_mul_self, one_smul]

end Necklaces

end BCOV
end

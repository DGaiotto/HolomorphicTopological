module

public import BCOV.DiskCoupling
public import BCOV.LargeRank

/-!
# The Chern–Simons differential of traces

The bracket with the Chern–Simons action is an odd derivation, which replaces one letter `A` by a product of two. On the trace of a word
it replaces each letter `∂^q A`, one after the other, by the pairs `∂^r A ∂^(q-r) A`, with binomial coefficients and signs
(`hcsDerivAlg_evalTraceAlgFun`). The same formula defines the differential `univHcsDerivAlg` of the universal algebra and the differential
`univHcsDerivIn` of local functionals.

It squares to zero. It anticommutes with `D_{t∂}`, and it commutes with the derivatives, with the scaling and with the linear changes of
the coordinates.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator MvPolynomial TensorProduct

open scoped Classical DirectSum

/-! ### The differential of the trace of a word -/

section HcsTraceFormula

/-- The multi-indices `r` with `r_a ≤ p_a` for all `a`. -/
def splitBox (p : Fin 3 → ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun a : Fin 3 => Finset.range (p a + 1)

theorem mem_splitBox_iff {p r : Fin 3 → ℕ} :
    r ∈ splitBox p ↔ ∀ a : Fin 3, r a ≤ p a := by
  simp only [splitBox, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

/-- The product `∏_a (p_a choose r_a)` of binomial coefficients. -/
def multiChoose (p r : Fin 3 → ℕ) : ℂ :=
  ∏ a : Fin 3, (Nat.choose (p a) (r a) : ℂ)

/-- The word in which the letter `j` is replaced by the two letters `r` and `w_j - r`. -/
def wordSplit (w : List (Fin 3 → ℕ)) (j : Fin w.length) (r : Fin 3 → ℕ) : List (Fin 3 → ℕ) :=
  w.take j.val ++ [r, w[j] - r] ++ w.drop (j.val + 1)

theorem wordSplit_length (w : List (Fin 3 → ℕ)) (j : Fin w.length) (r : Fin 3 → ℕ) :
    (wordSplit w j r).length = w.length + 1 := by
  unfold wordSplit
  simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
    List.length_drop]
  have hj : j.val < w.length := j.isLt
  omega

theorem wordSplit_cons_zero (q : Fin 3 → ℕ) (rest : List (Fin 3 → ℕ)) (r : Fin 3 → ℕ) :
    wordSplit (q :: rest) ⟨0, Nat.succ_pos _⟩ r = r :: (q - r) :: rest := by
  simp [wordSplit]

theorem wordSplit_cons_succ (q : Fin 3 → ℕ) (rest : List (Fin 3 → ℕ))
    (j : Fin rest.length) (r : Fin 3 → ℕ) :
    wordSplit (q :: rest) j.succ r = q :: wordSplit rest j r := by
  simp [wordSplit]

theorem wordSplit_getElem_lt (w : List (Fin 3 → ℕ)) (j : Fin w.length) (r : Fin 3 → ℕ)
    (i : ℕ) (hi : i < j.val) :
    (wordSplit w j r)[i]'(by rw [wordSplit_length]; omega) = w[i]'(by omega) := by
  have hj := j.isLt
  simp only [wordSplit, List.append_assoc]
  rw [List.getElem_append_left (by simp; omega), List.getElem_take]

theorem wordSplit_getElem_eq (w : List (Fin 3 → ℕ)) (j : Fin w.length) (r : Fin 3 → ℕ) :
    (wordSplit w j r)[j.val]'(by rw [wordSplit_length]; omega) = r := by
  have hj := j.isLt
  simp only [wordSplit, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  have hlen : (w.take j.val).length = j.val := by simp [Nat.le_of_lt hj]
  simp [hlen]

theorem wordSplit_getElem_succ (w : List (Fin 3 → ℕ)) (j : Fin w.length) (r : Fin 3 → ℕ) :
    (wordSplit w j r)[j.val + 1]'(by rw [wordSplit_length]; omega) = w[j] - r := by
  have hj := j.isLt
  simp only [wordSplit, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  have hlen : (w.take j.val).length = j.val := by simp [Nat.le_of_lt hj]
  simp [hlen]

theorem wordSplit_getElem_gt (w : List (Fin 3 → ℕ)) (j : Fin w.length) (r : Fin 3 → ℕ)
    (i : ℕ) (hgt : j.val + 1 < i) (hi : i < w.length + 1) :
    (wordSplit w j r)[i]'(by rw [wordSplit_length]; exact hi) = w[i - 1]'(by omega) := by
  have hj := j.isLt
  simp only [wordSplit, List.append_assoc]
  rw [List.getElem_append_right (by simp; omega)]
  have hlen : (w.take j.val).length = j.val := by simp [Nat.le_of_lt hj]
  have hsub : i - (w.take j.val).length = (i - j.val - 2) + 2 := by omega
  simp only [List.cons_append, List.nil_append]
  have hget : ∀ (k : ℕ) (hk : k + 2 < (r :: (w[j] - r) :: w.drop (j.val + 1)).length),
      (r :: (w[j] - r) :: w.drop (j.val + 1))[k + 2]'hk = w[j.val + 1 + k]'(by simp at hk; omega) := by
    intro k hk; simp [List.getElem_drop]
  trans (r :: (w[j] - r) :: w.drop (j.val + 1))[(i - j.val - 2) + 2]'(by simp; omega)
  · congr 1
  · rw [hget]; congr 1; omega

variable (A : TracedSuperAlg)

theorem matDeriv_neg (c : Fin 3) (f : MatAlg A) :
    matDeriv A c (-f) = -matDeriv A c f := by
  funext a; simp [matDeriv, map_neg]

theorem matDeriv_smul (c : Fin 3) (z : ℂ) (f : MatAlg A) :
    matDeriv A c (z • f) = z • matDeriv A c f := by
  funext a; simp [matDeriv, map_smul]

theorem matDeriv_sum {ι : Type*} (c : Fin 3) (s : Finset ι) (F : ι → MatAlg A) :
    matDeriv A c (∑ i ∈ s, F i) = ∑ i ∈ s, matDeriv A c (F i) := by
  funext a; simp [matDeriv, map_sum]

/-- The iterated derivative `∂_c^k` on `MatAlg A`. -/
def matDerivIter (c : Fin 3) : ℕ → MatAlg A → MatAlg A
  | 0, f => f
  | k + 1, f => matDeriv A c (matDerivIter c k f)

theorem matDerivIter_neg (c : Fin 3) (k : ℕ) (f : MatAlg A) :
    matDerivIter A c k (-f) = -matDerivIter A c k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp [matDerivIter, ih, matDeriv_neg]

theorem matDerivIter_smul (c : Fin 3) (k : ℕ) (z : ℂ) (f : MatAlg A) :
    matDerivIter A c k (z • f) = z • matDerivIter A c k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp [matDerivIter, ih, matDeriv_smul]

theorem matDerivIter_sum {ι : Type*} (c : Fin 3) (k : ℕ) (s : Finset ι) (F : ι → MatAlg A) :
    matDerivIter A c k (∑ i ∈ s, F i) = ∑ i ∈ s, matDerivIter A c k (F i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [matDerivIter, ih, matDeriv_sum]

theorem matDeltaCS_matDerivIter (c : Fin 3) (k : ℕ) (f : MatAlg A) :
    matDeltaCS A (matDerivIter A c k f) = matDerivIter A c k (matDeltaCS A f) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [matDerivIter, matDeltaCS_deriv, ih]

theorem matDerivIter_evalMatWordFun_singleton (c : Fin 3) (k : ℕ) (p : Fin 3 → ℕ) :
    matDerivIter A c k (evalMatWordFun A [p]) = evalMatWordFun A [p + Pi.single c k] := by
  induction k with
  | zero => simp [matDerivIter]
  | succ k ih =>
    rw [matDerivIter, ih]
    funext a
    simp only [matDeriv, evalMatWordFun, step]
    congr 1
    funext b
    by_cases hbc : b = c
    · subst hbc; simp [Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hbc]

theorem evalMatWordFun_singleton_eq_matDerivIter (p : Fin 3 → ℕ) :
    evalMatWordFun A [p] =
      matDerivIter A 2 (p 2) (matDerivIter A 1 (p 1) (matDerivIter A 0 (p 0) (fieldA A))) := by
  have hf : fieldA A = evalMatWordFun A [0] := rfl
  rw [hf, matDerivIter_evalMatWordFun_singleton, matDerivIter_evalMatWordFun_singleton,
    matDerivIter_evalMatWordFun_singleton]
  congr 1; congr 1
  funext b
  fin_cases b <;> simp

/-- The iterated derivative of a product. -/
theorem matDerivIter_matMul (c : Fin 3) (k : ℕ) (f g : MatAlg A) :
    matDerivIter A c k (matMul A f g) =
      ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℂ) •
        matMul A (matDerivIter A c r f) (matDerivIter A c (k - r) g) := by
  induction k with
  | zero => simp [matDerivIter]
  | succ k ih =>
    simp only [matDerivIter, ih, matDeriv_sum, matDeriv_smul, matDeriv_matMul, smul_add,
      Finset.sum_add_distrib]
    have h1 : (∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℂ) •
          matMul A (matDeriv A c (matDerivIter A c r f)) (matDerivIter A c (k - r) g)) =
        ∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℂ) •
          matMul A (matDerivIter A c (r + 1) f) (matDerivIter A c ((k + 1) - (r + 1)) g) := by
      refine Finset.sum_congr rfl fun r _ => by simp [matDerivIter, Nat.succ_sub_succ]
    rw [h1]
    have hsplit1 : (∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℂ) •
          matMul A (matDerivIter A c (r + 1) f) (matDerivIter A c ((k + 1) - (r + 1)) g)) =
        ∑ r ∈ Finset.range k, (Nat.choose k r : ℂ) •
          matMul A (matDerivIter A c (r + 1) f) (matDerivIter A c ((k + 1) - (r + 1)) g) +
        (1 : ℂ) • matMul A (matDerivIter A c (k + 1) f) (matDerivIter A c 0 g) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self]
    have hsplit2 : (∑ r ∈ Finset.range (k + 1), (Nat.choose k r : ℂ) •
          matMul A (matDerivIter A c r f) (matDeriv A c (matDerivIter A c (k - r) g))) =
        (1 : ℂ) • matMul A (matDerivIter A c 0 f) (matDerivIter A c (k + 1) g) +
        ∑ r ∈ Finset.range k, (Nat.choose k (r + 1) : ℂ) •
          matMul A (matDerivIter A c (r + 1) f) (matDerivIter A c ((k + 1) - (r + 1)) g) := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r < k := Finset.mem_range.mp hr
      have hsub : k - (r + 1) + 1 = (k + 1) - (r + 1) := by omega
      change (Nat.choose k (r + 1) : ℂ) •
          matMul A (matDerivIter A c (r + 1) f) (matDerivIter A c (k - (r + 1) + 1) g) = _
      rw [hsub]
    rw [hsplit1, hsplit2]
    have hrhs : (∑ r ∈ Finset.range (k + 2), (Nat.choose (k + 1) r : ℂ) •
          matMul A (matDerivIter A c r f) (matDerivIter A c ((k + 1) - r) g)) =
        (1 : ℂ) • matMul A (matDerivIter A c 0 f) (matDerivIter A c (k + 1) g) +
        (∑ r ∈ Finset.range k, ((Nat.choose k r : ℂ) + (Nat.choose k (r + 1) : ℂ)) •
          matMul A (matDerivIter A c (r + 1) f) (matDerivIter A c ((k + 1) - (r + 1)) g)) +
        (1 : ℂ) • matMul A (matDerivIter A c (k + 1) f) (matDerivIter A c 0 g) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.choose_zero_right,
        Nat.cast_one, Nat.sub_zero, Nat.sub_self]
      have hmid : (∑ x ∈ Finset.range k, (Nat.choose (k + 1) (x + 1) : ℂ) •
            matMul A (matDerivIter A c (x + 1) f) (matDerivIter A c (k + 1 - (x + 1)) g)) =
          ∑ x ∈ Finset.range k, ((Nat.choose k x : ℂ) + (Nat.choose k (x + 1) : ℂ)) •
            matMul A (matDerivIter A c (x + 1) f) (matDerivIter A c (k + 1 - (x + 1)) g) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
      rw [hmid]; abel
    rw [hrhs]
    simp_rw [add_smul, Finset.sum_add_distrib]
    abel

theorem matMul_smul_left (z : ℂ) (f g : MatAlg A) :
    matMul A (z • f) g = z • matMul A f g := by
  funext c
  simp only [matMul, Pi.smul_apply, matAct_smul, smul_mul_assoc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_comm]

theorem matMul_smul_right (z : ℂ) (f g : MatAlg A) :
    matMul A f (z • g) = z • matMul A f g := by
  funext c
  simp only [matMul, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_comm]

theorem matMul_sum_left {ι : Type*} (s : Finset ι) (F : ι → MatAlg A) (g : MatAlg A) :
    matMul A (∑ i ∈ s, F i) g = ∑ i ∈ s, matMul A (F i) g := by
  induction s using Finset.induction_on with
  | empty => funext c; simp [matMul, matAct]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    funext c
    simp only [matMul, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_add, ← add_mul]
    congr 2; unfold matAct; split_ifs <;> simp [map_add]

theorem matMul_sum_right {ι : Type*} (f : MatAlg A) (s : Finset ι) (G : ι → MatAlg A) :
    matMul A f (∑ i ∈ s, G i) = ∑ i ∈ s, matMul A f (G i) := by
  induction s using Finset.induction_on with
  | empty => funext c; simp [matMul]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    funext c
    simp only [matMul, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_add, ← mul_add]

theorem matStr_neg (f : MatAlg A) : matStr A (-f) = -matStr A f := by
  unfold matStr
  simp [Pi.neg_apply]

theorem matStr_smul (z : ℂ) (f : MatAlg A) : matStr A (z • f) = z • matStr A f := by
  unfold matStr
  simp only [Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

theorem matStr_sum {ι : Type*} (s : Finset ι) (F : ι → MatAlg A) :
    matStr A (∑ i ∈ s, F i) = ∑ i ∈ s, matStr A (F i) := by
  unfold matStr
  simp only [Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

/-- The Chern–Simons differential of one letter `∂^p A`. -/
theorem matDeltaCS_evalMatWordFun_singleton (p : Fin 3 → ℕ) :
    matDeltaCS A (evalMatWordFun A [p]) =
      -∑ r ∈ splitBox p, multiChoose p r • evalMatWordFun A [r, p - r] := by
  rw [evalMatWordFun_singleton_eq_matDerivIter,
    matDeltaCS_matDerivIter, matDeltaCS_matDerivIter, matDeltaCS_matDerivIter,
    matDeltaCS_fieldA, matDerivIter_neg, matDerivIter_neg, matDerivIter_neg]
  congr 1
  rw [matDerivIter_matMul, matDerivIter_sum]
  simp_rw [matDerivIter_smul, matDerivIter_matMul]
  rw [matDerivIter_sum]
  simp_rw [matDerivIter_smul, matDerivIter_sum, matDerivIter_smul, matDerivIter_matMul]
  simp_rw [Finset.smul_sum, smul_smul]
  have hiter : ∀ (r0 r1 r2 : ℕ),
      matDerivIter A 2 r2 (matDerivIter A 1 r1 (matDerivIter A 0 r0 (fieldA A))) =
        evalMatWordFun A [![r0, r1, r2]] := by
    intro r0 r1 r2
    rw [evalMatWordFun_singleton_eq_matDerivIter]
    rfl
  simp_rw [hiter]
  -- Reindex the nested sum over `range (p 0 + 1) × range (p 1 + 1) × range (p 2 + 1)` to `splitBox p`.
  rw [← Finset.sum_product', ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun r _ => ((r 0, r 1), r 2)) ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_splitBox_iff] at hr
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨⟨hr 0, hr 1⟩, hr 2⟩
  · intro r₁ _ r₂ _ h
    funext a
    fin_cases a
    · exact congrArg (fun x => x.1.1) h
    · exact congrArg (fun x => x.1.2) h
    · exact congrArg Prod.snd h
  · rintro ⟨⟨r0, r1⟩, r2⟩ h
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at h
    refine ⟨![r0, r1, r2], ?_, rfl⟩
    rw [mem_splitBox_iff]
    intro a; fin_cases a <;> simp [h.1.1, h.1.2, h.2]
  · intro r _
    have hcoeff : multiChoose p r =
        (Nat.choose (p 0) (r 0) : ℂ) * ((Nat.choose (p 1) (r 1) : ℂ) * (Nat.choose (p 2) (r 2) : ℂ)) := by
      simp [multiChoose, Fin.prod_univ_three, mul_assoc]
    have hr_eq : ![r 0, r 1, r 2] = r := by funext a; fin_cases a <;> rfl
    have hsub_eq : ![p 0 - r 0, p 1 - r 1, p 2 - r 2] = p - r := by
      funext a; fin_cases a <;> rfl
    rw [hcoeff, hr_eq, hsub_eq]
    rfl

/-- The Chern–Simons differential of a word. -/
theorem matDeltaCS_evalMatWordFun (w : List (Fin 3 → ℕ)) :
    matDeltaCS A (evalMatWordFun A w) =
      -∑ j : Fin w.length, ((-1 : ℂ) ^ j.val) •
        ∑ r ∈ splitBox (w[j]), multiChoose (w[j]) r • evalMatWordFun A (wordSplit w j r) := by
  induction w with
  | nil =>
    funext a; simp [evalMatWordFun, matDeltaCS]
  | cons q rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_singleton]
      rw [Fin.sum_univ_one]
      have hws : ∀ x, wordSplit [q] 0 x = [x, q - x] := fun x => wordSplit_cons_zero q [] x
      simp only [Fin.val_zero, pow_zero, one_smul, hws]
      exact matDeltaCS_evalMatWordFun_singleton A q
    | cons q' tail =>
      have hhead : evalMatWordFun A (q :: q' :: tail) =
          matMul A (evalMatWordFun A [q]) (evalMatWordFun A (q' :: tail)) := rfl
      rw [hhead, matDeltaCS_matMul A (evalMatWordFun_homog A [q]) (evalMatWordFun A (q' :: tail))]
      simp only [List.length_singleton, Nat.one_mod, decide_true, ↓reduceIte, neg_one_smul]
      rw [matDeltaCS_evalMatWordFun_singleton, ih, matMul_neg_left, matMul_neg_right, neg_neg,
        matMul_sum_left, matMul_sum_right]
      conv_rhs => simp only [List.length_cons]; rw [Fin.sum_univ_succ, neg_add]
      congr 1
      · simp only [Fin.val_zero, pow_zero, one_smul]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [matMul_smul_left]
        congr 1
        have hws : wordSplit (q :: q' :: tail) 0 r = r :: (q - r) :: q' :: tail :=
          wordSplit_cons_zero q (q' :: tail) r
        rw [hws]
        have h2 : evalMatWordFun A [r, q - r] =
            matMul A (evalMatWordFun A [r]) (evalMatWordFun A [q - r]) := rfl
        have h3 : evalMatWordFun A (r :: (q - r) :: q' :: tail) =
            matMul A (evalMatWordFun A [r])
              (matMul A (evalMatWordFun A [q - r]) (evalMatWordFun A (q' :: tail))) := rfl
        rw [h2, h3, matMul_assoc]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_neg, matMul_smul_right]
        congr 1
        rw [matMul_sum_right]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [matMul_smul_right]
        congr 1
        rw [wordSplit_cons_succ]
        have hne : wordSplit (q' :: tail) j r ≠ [] := by
          intro h0
          have hlen := wordSplit_length (q' :: tail) j r
          rw [h0] at hlen; simp at hlen
        cases hws : wordSplit (q' :: tail) j r with
        | nil => exact (hne hws).elim
        | cons x xs => rfl

/-- **The Chern–Simons differential of the supertrace of a word**: a sum over the letters, each of which is replaced by pairs of letters. -/
theorem hcsDerivAlg_evalTraceAlgFun (w : List (Fin 3 → ℕ)) :
    hcsDerivAlg A (evalTraceAlgFun A w) =
      -∑ j : Fin w.length, ((-1 : ℂ) ^ j.val) •
        ∑ r ∈ splitBox (w[j]), multiChoose (w[j]) r • evalTraceAlgFun A (wordSplit w j r) := by
  unfold evalTraceAlgFun
  rw [hcsDerivAlg_matStr, matDeltaCS_evalMatWordFun, matStr_neg, matStr_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matStr_smul, matStr_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [matStr_smul]

end HcsTraceFormula

/-! ### The differential of the universal algebra -/

section UnivHcsDifferential

/-- The Chern–Simons differential of the trace of a word, as an element of the universal algebra. -/
def univHcsTrace (w : List (Fin 3 → ℕ)) : UnivAlg :=
  -∑ j : Fin w.length, ((-1 : ℂ) ^ j.val) •
    ∑ r ∈ splitBox (w[j]), multiChoose (w[j]) r • univTrace (wordSplit w j r)

theorem univHcsTrace_reflect (w : List (Fin 3 → ℕ)) :
    reflectFields univOdd 0 (univHcsTrace w) =
      (if w.length % 2 = 1 then (1 : ℂ) else -1) • univHcsTrace w := by
  unfold univHcsTrace
  rw [map_neg, map_sum, smul_neg, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_comm]
  congr 1
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, univTrace_reflect, wordSplit_length, smul_comm]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one w.length with h | h
  · have h1 : (w.length + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (w.length + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- **The Chern–Simons differential of the universal algebra.** -/
def univHcsDerivAlg : UnivAlg →ₗ[ℂ] UnivAlg :=
  superDerivAlg (odd := univOdd) (H := 0) (isOdd := true)
    (fun g _ =>
      match g with
      | .closed _ _ _ => 0
      | .trace n => univHcsTrace n.word)
    (by
      intro g _
      cases g with
      | closed I k p => simp
      | trace n =>
        simp only [↓reduceIte, fieldSign, univOdd]
        rw [univHcsTrace_reflect]
        rcases Nat.mod_two_eq_zero_or_one n.word.length with h | h <;> simp [h])

theorem univHcsDerivAlg_scalar (z : ℂ) :
    univHcsDerivAlg (algebraMap ℂ UnivAlg z) = 0 := by
  unfold univHcsDerivAlg; exact superDerivAlg_scalar true _ _ z

theorem univHcsDerivAlg_mul (x y : UnivAlg) :
    univHcsDerivAlg (x * y) =
      univHcsDerivAlg x * y + reflectFields univOdd 0 x * univHcsDerivAlg y := by
  unfold univHcsDerivAlg
  simpa [parityTwist] using superDerivAlg_mul (odd := univOdd) (H := 0) true _ _ x y

theorem univHcsDerivAlg_closed (I : Finset (Fin 3)) (k : ℕ) (p : Fin 3 → ℕ) :
    univHcsDerivAlg (univGen (.closed I k p)) = 0 := by
  unfold univHcsDerivAlg univGen
  exact superDerivAlg_jet true _ _ (UnivGen.closed I k p) Fin.elim0

theorem univHcsDerivAlg_trace (n : Necklace) :
    univHcsDerivAlg (univGen (.trace n)) = univHcsTrace n.word := by
  unfold univHcsDerivAlg univGen
  exact superDerivAlg_jet true _ _ (UnivGen.trace n) Fin.elim0

theorem evalUnivAlg_univHcsTrace (K : ℕ) (w : List (Fin 3 → ℕ)) :
    evalUnivAlg K (univHcsTrace w) = hcsDerivAlg (TracedSuperAlg.glSuper K) (evalTraceAlgFun (TracedSuperAlg.glSuper K) w) := by
  rw [hcsDerivAlg_evalTraceAlgFun]
  unfold univHcsTrace
  rw [map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, evalUnivAlg_univTrace]

/-- The evaluation at the rank `K` maps this differential to the one for `gl(K|K)`. -/
theorem evalUnivAlg_univHcsDerivAlg (K : ℕ) (x : UnivAlg) :
    evalUnivAlg K (univHcsDerivAlg x) = hcsDerivAlg (TracedSuperAlg.glSuper K) (evalUnivAlg K x) := by
  induction x using Operator.induction univOdd with
  | c z =>
    rw [univHcsDerivAlg_scalar, map_zero, AlgHom.commutes]
    change 0 = (hcsOddDeriv (TracedSuperAlg.glSuper K)).toAlg (algebraMap ℂ _ z)
    rw [(hcsOddDeriv (TracedSuperAlg.glSuper K)).toAlg_scalar]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    cases g with
    | closed I k p =>
      change evalUnivAlg K (univHcsDerivAlg (univGen (.closed I k p))) =
        hcsDerivAlg (TracedSuperAlg.glSuper K) (evalUnivAlg K (univGen (.closed I k p)))
      rw [univHcsDerivAlg_closed, map_zero, evalUnivAlg_closed]
      have hp : jet (bcovOdd (TracedSuperAlg.glSuper K)) (.closed I k) p =
          polyDeriv (bcovOdd (TracedSuperAlg.glSuper K)) (orders p)
            (closedJet (TracedSuperAlg.glSuper K) I k) := by
        rw [closedJet, polyDeriv_orders_jet, zero_add]
      rw [hp]
      change 0 = (hcsOddDeriv (TracedSuperAlg.glSuper K)).toAlg _
      rw [(hcsOddDeriv (TracedSuperAlg.glSuper K)).toAlg_polyDeriv]
      change 0 = polyDeriv _ _ (hcsDerivAlg (TracedSuperAlg.glSuper K) (closedJet _ I k))
      rw [hcsDerivAlg_closed, map_zero]
    | trace n =>
      change evalUnivAlg K (univHcsDerivAlg (univGen (.trace n))) =
        hcsDerivAlg (TracedSuperAlg.glSuper K) (evalUnivAlg K (univGen (.trace n)))
      rw [univHcsDerivAlg_trace, evalUnivAlg_trace, evalUnivAlg_univHcsTrace]
  | mul a b ha hb =>
    rw [univHcsDerivAlg_mul, map_add, map_mul, map_mul, map_mul, ha, hb,
      evalUnivAlg_reflect, hcsDerivAlg_mul]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The Chern–Simons differential commutes with the scaling. -/
theorem physScaleAlg_hcsDerivAlg (A : TracedSuperAlg) (s : ℂˣ) (x : Alg (bcovOdd A) 3) :
    physScaleAlg A s (hcsDerivAlg A x) = hcsDerivAlg A (physScaleAlg A s x) := by
  induction x using Operator.induction (bcovOdd A) with
  | c z =>
    rw [AlgHom.commutes]
    change physScaleAlg A s ((hcsOddDeriv A).toAlg (algebraMap ℂ _ z)) =
      (hcsOddDeriv A).toAlg (algebraMap ℂ _ z)
    rw [(hcsOddDeriv A).toAlg_scalar, map_zero]
  | j i p =>
    induction hn : jetOrder p generalizing p with
    | zero =>
      have hp0 : p = 0 := by
        funext c
        have hle : p c ≤ jetOrder p :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        rw [hn] at hle
        exact Nat.le_zero.mp hle
      subst hp0
      cases i with
      | closed I k =>
        change physScaleAlg A s (hcsDerivAlg A (closedJet A I k)) =
          hcsDerivAlg A (physScaleAlg A s (jet (bcovOdd A) (.closed I k) 0))
        rw [hcsDerivAlg_closed, map_zero, physScaleAlg_jet, map_smul]
        change 0 = _ • hcsDerivAlg A (closedJet A I k)
        rw [hcsDerivAlg_closed, smul_zero]
      | openF d =>
        change physScaleAlg A s (hcsDerivAlg A (openJet A d)) =
          hcsDerivAlg A (physScaleAlg A s (jet (bcovOdd A) (.openF d) 0))
        rw [physScaleAlg_jet]
        simp only [physScaleExp, jetOrder_zero, Nat.cast_zero, mul_zero, sub_zero, zpow_zero,
          Units.val_one, one_smul]
        change physScaleAlg A s (hcsDerivAlg A (openJet A d)) = hcsDerivAlg A (openJet A d)
        rw [hcsDerivAlg_open, map_smul]
        congr 1
        simp only [matMul, fieldA, openJet, map_sum, map_smul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1
        rw [map_mul]
        have h0 : ∀ e : A.Index, physScaleAlg A s (jet (bcovOdd A) (.openF e) 0) =
            jet (bcovOdd A) (.openF e) 0 := fun e => by
          rw [physScaleAlg_jet]
          simp [physScaleExp, jetOrder_zero]
        have hact : physScaleAlg A s (matAct A b (jet (bcovOdd A) (.openF a) 0)) =
            matAct A b (jet (bcovOdd A) (.openF a) 0) := by
          unfold matAct; split_ifs
          · rw [← physScaleAlg_reflect, h0]
          · exact h0 a
        rw [hact, h0]
    | succ n ih =>
      have hex : ∃ a : Fin 3, 0 < p a := by
        by_contra h; push Not at h
        have h0 : jetOrder p = 0 := Finset.sum_eq_zero fun c _ => Nat.le_zero.mp (h c)
        omega
      obtain ⟨a, ha⟩ := hex
      let q : Fin 3 → ℕ := Function.update p a (p a - 1)
      have hpq : p = q + Pi.single a 1 := by
        funext c
        simp only [Pi.add_apply, q]
        by_cases hc : c = a
        · subst hc; simp [Pi.single_eq_same]; omega
        · simp [Function.update_of_ne hc, Pi.single_eq_of_ne hc]
      have hqord : jetOrder q = n := by
        have h1 : jetOrder p = jetOrder q + 1 := by rw [hpq, jetOrder_add, jetOrder_single]
        omega
      have hstep : jet (bcovOdd A) i p = (derivatives (bcovOdd A) 3).D a (jet (bcovOdd A) i q) := by
        rw [hpq, ← step]
      rw [hstep, hcsDerivAlg_deriv, physScaleAlg_deriv, ih q hqord, physScaleAlg_deriv, map_smul,
        hcsDerivAlg_deriv]
  | mul a b ha hb =>
    rw [hcsDerivAlg_mul, map_add, map_mul, map_mul, ha, hb, ← physScaleAlg_reflect, map_mul,
      hcsDerivAlg_mul]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The linear changes of the coordinates preserve the parity of fields. -/
theorem sl3PhysAlg_reflect (A : TracedSuperAlg) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (x : Alg (bcovOdd A) 3) :
    reflectFields (bcovOdd A) 3 (sl3PhysAlg A M x) =
      sl3PhysAlg A M (reflectFields (bcovOdd A) 3 x) := by
  simp only [sl3PhysAlg, AlgHom.comp_apply, glAlg_reflect, JetEmbedding.algMap_reflect]

/-- The Chern–Simons differential commutes with the linear changes of the coordinates. -/
theorem sl3PhysAlg_hcsDerivAlg (A : TracedSuperAlg) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (x : Alg (bcovOdd A) 3) :
    sl3PhysAlg A M (hcsDerivAlg A x) = hcsDerivAlg A (sl3PhysAlg A M x) := by
  have hopen0 : ∀ d : A.Index,
      sl3PhysAlg A M (jet (bcovOdd A) (.openF d) 0) = jet (bcovOdd A) (.openF d) 0 := by
    intro d
    simp only [sl3PhysAlg, AlgHom.comp_apply]
    have h1 : (sl3PhysLabelEmb A M).algMap (jet (bcovOdd A) (.openF d) 0) =
        jet (bcovOdd A) (.openF d) 0 := by
      rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
        one_apply_eq_self, JetEmbedding.genImg]
      change ((sl3PhysLabelMap A M (.openF d)).mapRange MvPolynomial.C (map_zero _)).sum
        (fun k P => polyDeriv (bcovOdd A) P (jet (bcovOdd A) k 0)) = _
      rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
      simp [sl3PhysLabelMap, Finsupp.sum_single_index]
    rw [h1, glAlg_jet_zero]
  have hclosed0 : ∀ (I : Finset (Fin 3)) (k : ℕ),
      hcsDerivAlg A (sl3PhysAlg A M (jet (bcovOdd A) (.closed I k) 0)) = 0 := by
    intro I k
    simp only [sl3PhysAlg, AlgHom.comp_apply]
    have h1 : (sl3PhysLabelEmb A M).algMap (jet (bcovOdd A) (.closed I k) 0) =
        ∑ J : Finset (Fin 3), sl3PolyMat M I J • jet (bcovOdd A) (.closed J k) (0 : Fin 3 → ℕ) := by
      rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
        one_apply_eq_self, JetEmbedding.genImg]
      change ((sl3PhysLabelMap A M (.closed I k)).mapRange MvPolynomial.C (map_zero _)).sum
        (fun l P => polyDeriv (bcovOdd A) P (jet (bcovOdd A) l 0)) = _
      rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
      unfold sl3PhysLabelMap
      have hsum : ∀ (s : Finset (Finset (Fin 3))),
          (∑ J ∈ s, Finsupp.single (BCOVField.closed J k : BCOVField A) (sl3PolyMat M I J)).sum
            (fun l c => polyDeriv (bcovOdd A) (MvPolynomial.C c) (jet (bcovOdd A) l (0 : Fin 3 → ℕ))) =
          ∑ J ∈ s, sl3PolyMat M I J • jet (bcovOdd A) (.closed J k) (0 : Fin 3 → ℕ) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [Finsupp.sum_zero_index]
        | insert J s hJ ih =>
          rw [Finset.sum_insert hJ, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add]),
            ih, Finset.sum_insert hJ, Finsupp.sum_single_index (by simp), polyDeriv_C]
      exact hsum Finset.univ
    rw [h1, map_sum, map_sum]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [map_smul, glAlg_jet_zero, map_smul]
    change _ • hcsDerivAlg A (closedJet A J k) = 0
    rw [hcsDerivAlg_closed, smul_zero]
  induction x using Operator.induction (bcovOdd A) with
  | c z =>
    rw [AlgHom.commutes]
    change sl3PhysAlg A M ((hcsOddDeriv A).toAlg (algebraMap ℂ _ z)) =
      (hcsOddDeriv A).toAlg (algebraMap ℂ _ z)
    rw [(hcsOddDeriv A).toAlg_scalar, map_zero]
  | j i p =>
    induction hn : jetOrder p generalizing p with
    | zero =>
      have hp0 : p = 0 := by
        funext c
        have hle : p c ≤ jetOrder p :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        rw [hn] at hle
        exact Nat.le_zero.mp hle
      subst hp0
      cases i with
      | closed I k =>
        change sl3PhysAlg A M (hcsDerivAlg A (closedJet A I k)) =
          hcsDerivAlg A (sl3PhysAlg A M (jet (bcovOdd A) (.closed I k) 0))
        rw [hcsDerivAlg_closed, map_zero, hclosed0]
      | openF d =>
        rw [hopen0]
        change sl3PhysAlg A M (hcsDerivAlg A (openJet A d)) = hcsDerivAlg A (openJet A d)
        rw [hcsDerivAlg_open, map_smul]
        congr 1
        simp only [matMul, fieldA, openJet, map_sum, map_smul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1
        rw [map_mul, hopen0]
        congr 1
        unfold matAct; split_ifs
        · rw [← sl3PhysAlg_reflect, hopen0]
        · exact hopen0 a
    | succ n ih =>
      have hex : ∃ a : Fin 3, 0 < p a := by
        by_contra h; push Not at h
        have h0 : jetOrder p = 0 := Finset.sum_eq_zero fun c _ => Nat.le_zero.mp (h c)
        omega
      obtain ⟨a, ha⟩ := hex
      let q : Fin 3 → ℕ := Function.update p a (p a - 1)
      have hpq : p = q + Pi.single a 1 := by
        funext c
        simp only [Pi.add_apply, q]
        by_cases hc : c = a
        · subst hc; simp [Pi.single_eq_same]; omega
        · simp [Function.update_of_ne hc, Pi.single_eq_of_ne hc]
      have hqord : jetOrder q = n := by
        have h1 : jetOrder p = jetOrder q + 1 := by rw [hpq, jetOrder_add, jetOrder_single]
        omega
      have hstep : jet (bcovOdd A) i p = (derivatives (bcovOdd A) 3).D a (jet (bcovOdd A) i q) := by
        rw [hpq, ← step]
      rw [hstep, hcsDerivAlg_deriv, sl3PhysAlg_deriv, sl3PhysAlg_deriv, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, hcsDerivAlg_deriv, ih q hqord]
  | mul a b ha hb =>
    rw [hcsDerivAlg_mul, map_add, map_mul, map_mul, ha, hb, ← sl3PhysAlg_reflect, map_mul,
      hcsDerivAlg_mul]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The Chern–Simons differential squares to zero. -/
theorem univHcsDerivAlg_sq_zero (x : UnivAlg) :
    univHcsDerivAlg (univHcsDerivAlg x) = 0 := by
  apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [evalUnivAlg_univHcsDerivAlg, evalUnivAlg_univHcsDerivAlg, hcsDerivAlg_sq_zero]

/-- It commutes with the derivatives. -/
theorem univHcsDerivAlg_derivUniv (a : Fin 3) (x : UnivAlg) :
    univHcsDerivAlg (derivUniv a x) = derivUniv a (univHcsDerivAlg x) := by
  apply sub_eq_zero.mp
  apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [map_sub, evalUnivAlg_univHcsDerivAlg, evalUnivAlg_derivUniv,
    evalUnivAlg_derivUniv, evalUnivAlg_univHcsDerivAlg, hcsDerivAlg_deriv, sub_self]

/-- Its values have no constant term. -/
theorem univHcsDerivAlg_constant (x : UnivAlg) :
    constant univOdd 0 (univHcsDerivAlg x) = 0 := by
  rw [← constant_evalUnivAlg 0, evalUnivAlg_univHcsDerivAlg]
  exact (hcsOddDeriv (TracedSuperAlg.glSuper 0)).toAlg_constant _

/-- It is odd. -/
theorem univHcsDerivAlg_reflect (x : UnivAlg) :
    reflectFields univOdd 0 (univHcsDerivAlg x) = -univHcsDerivAlg (reflectFields univOdd 0 x) := by
  apply sub_eq_zero.mp
  apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [map_sub, map_neg, evalUnivAlg_reflect, evalUnivAlg_univHcsDerivAlg,
    evalUnivAlg_univHcsDerivAlg, evalUnivAlg_reflect, hcsDerivAlg_reflect, sub_self]

/-- It anticommutes with `D_{t∂}`. -/
theorem univHcsDerivAlg_univTDivAlg (x : UnivAlg) :
    univHcsDerivAlg (univTDivAlg x) + univTDivAlg (univHcsDerivAlg x) = 0 := by
  induction x using Operator.induction univOdd with
  | c z => rw [univTDivAlg_scalar, univHcsDerivAlg_scalar, map_zero, map_zero, add_zero]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    cases g with
    | closed I k p =>
      change univHcsDerivAlg (univTDivAlg (univGen (.closed I k p))) +
        univTDivAlg (univHcsDerivAlg (univGen (.closed I k p))) = 0
      rw [univHcsDerivAlg_closed, map_zero, add_zero]
      cases k with
      | zero => rw [univTDivAlg_closed_zero, map_zero]
      | succ k =>
        rw [univTDivAlg_closed_succ, map_sum]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [map_smul, univHcsDerivAlg_closed, smul_zero]
    | trace n =>
      change univHcsDerivAlg (univTDivAlg (univGen (.trace n))) +
        univTDivAlg (univHcsDerivAlg (univGen (.trace n))) = 0
      rw [univTDivAlg_trace, map_zero, zero_add, univHcsDerivAlg_trace]
      unfold univHcsTrace
      rw [map_neg, map_sum]
      refine neg_eq_zero.mpr (Finset.sum_eq_zero fun j _ => ?_)
      rw [map_smul, map_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
      rw [map_smul]
      have h0 : ∀ w : List (Fin 3 → ℕ), univTDivAlg (univTrace w) = 0 := fun w => by
        unfold univTrace
        cases wordToNecklace w with
        | none => exact map_zero _
        | some cn => rw [map_smul, univTDivAlg_trace, smul_zero]
      rw [h0, smul_zero]
  | mul a b ha hb =>
    rw [univTDivAlg_mul, univHcsDerivAlg_mul, map_add, map_add,
      univHcsDerivAlg_mul, univHcsDerivAlg_mul, univTDivAlg_mul, univTDivAlg_mul]
    have hrt : reflectFields univOdd 0 (univTDivAlg a) = -univTDivAlg (reflectFields univOdd 0 a) := by
      apply sub_eq_zero.mp; apply evalUnivAlg_eq_zero_of_forall; intro K
      rw [map_sub, map_neg, evalUnivAlg_reflect, evalUnivAlg_univTDivAlg,
        evalUnivAlg_univTDivAlg, evalUnivAlg_reflect]
      exact sub_eq_zero.mpr ((tDivDeriv (TracedSuperAlg.glSuper K)).toAlg_reflect _)
    rw [univHcsDerivAlg_reflect, hrt, reflect_twice]
    have h1 : (univHcsDerivAlg (univTDivAlg a) + univTDivAlg (univHcsDerivAlg a)) * b = 0 := by
      rw [ha, zero_mul]
    have h2 : a * (univHcsDerivAlg (univTDivAlg b) + univTDivAlg (univHcsDerivAlg b)) = 0 := by
      rw [hb, mul_zero]
    rw [add_mul] at h1
    rw [mul_add] at h2
    simp only [neg_mul]
    calc (univHcsDerivAlg (univTDivAlg a) * b + -(univTDivAlg (reflectFields univOdd 0 a) * univHcsDerivAlg b)) +
          (univHcsDerivAlg (reflectFields univOdd 0 a) * univTDivAlg b + a * univHcsDerivAlg (univTDivAlg b)) +
          ((univTDivAlg (univHcsDerivAlg a) * b + -(univHcsDerivAlg (reflectFields univOdd 0 a) * univTDivAlg b)) +
            (univTDivAlg (reflectFields univOdd 0 a) * univHcsDerivAlg b + a * univTDivAlg (univHcsDerivAlg b)))
        = (univHcsDerivAlg (univTDivAlg a) * b + univTDivAlg (univHcsDerivAlg a) * b) +
          (a * univHcsDerivAlg (univTDivAlg b) + a * univTDivAlg (univHcsDerivAlg b)) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add]
    calc (univHcsDerivAlg (univTDivAlg a) + univHcsDerivAlg (univTDivAlg b)) +
          (univTDivAlg (univHcsDerivAlg a) + univTDivAlg (univHcsDerivAlg b))
        = (univHcsDerivAlg (univTDivAlg a) + univTDivAlg (univHcsDerivAlg a)) +
          (univHcsDerivAlg (univTDivAlg b) + univTDivAlg (univHcsDerivAlg b)) := by abel
      _ = 0 := by rw [ha, hb, add_zero]

/-- It commutes with the linear changes of the coordinates. -/
theorem univSl3Alg_univHcsDerivAlg (M : Matrix (Fin 3) (Fin 3) ℂ) (x : UnivAlg) :
    univSl3Alg M (univHcsDerivAlg x) = univHcsDerivAlg (univSl3Alg M x) := by
  apply sub_eq_zero.mp
  apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [map_sub, evalUnivAlg_univSl3Alg, evalUnivAlg_univHcsDerivAlg,
    evalUnivAlg_univHcsDerivAlg, evalUnivAlg_univSl3Alg, sl3PhysAlg_hcsDerivAlg, sub_self]

/-- It commutes with the scaling. -/
theorem univScaleAlg_univHcsDerivAlg (s : ℂˣ) (x : UnivAlg) :
    univScaleAlg s (univHcsDerivAlg x) = univHcsDerivAlg (univScaleAlg s x) := by
  apply sub_eq_zero.mp
  apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [map_sub, evalUnivAlg_univScaleAlg, evalUnivAlg_univHcsDerivAlg,
    evalUnivAlg_univHcsDerivAlg, evalUnivAlg_univScaleAlg, physScaleAlg_hcsDerivAlg, sub_self]

/-- Its value on the trace of an arbitrary word. -/
theorem univHcsDerivAlg_univTrace (w : List (Fin 3 → ℕ)) :
    univHcsDerivAlg (univTrace w) = univHcsTrace w := by
  apply sub_eq_zero.mp
  apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [map_sub, evalUnivAlg_univHcsDerivAlg, evalUnivAlg_univTrace, evalUnivAlg_univHcsTrace,
    sub_self]

/-- The Chern–Simons differential of elements without constant term. -/
def univHcsDerivOp : UnivOp →ₗ[ℂ] UnivOp :=
  LinearMap.codRestrict (positive univOdd 0)
    (univHcsDerivAlg.comp (positive univOdd 0).subtype)
    (fun x => univHcsDerivAlg_constant x.val)

/-- **The Chern–Simons differential of local functionals.** -/
def univHcsDerivIn : UnivIn →ₗ[ℂ] UnivIn :=
  totalsUniv.mapQ totalsUniv univHcsDerivOp (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : univHcsDerivOp (derivUnivOp a x) = derivUnivOp a (univHcsDerivOp x) := by
      apply Subtype.ext
      exact univHcsDerivAlg_derivUniv a x.val
    rw [h]
    exact Submodule.mem_iSup_of_mem a ⟨univHcsDerivOp x, rfl⟩)

theorem univHcsDerivIn_algToUnivIn (x : UnivAlg) :
    univHcsDerivIn (algToUnivIn x) = algToUnivIn (univHcsDerivAlg x) := by
  change totalsUniv.mkQ (univHcsDerivOp (remove univOdd 0 x)) =
    totalsUniv.mkQ (remove univOdd 0 (univHcsDerivAlg x))
  congr 1; apply Subtype.ext
  change univHcsDerivAlg (remove univOdd 0 x).val = (remove univOdd 0 (univHcsDerivAlg x)).val
  rw [remove_val, remove_val, map_sub, univHcsDerivAlg_scalar, univHcsDerivAlg_constant,
    map_zero, sub_zero]

theorem evalUnivIn_univHcsDerivIn (K : ℕ) (x : UnivIn) :
    evalUnivIn K (univHcsDerivIn x) = hcsDerivIn (TracedSuperAlg.glSuper K) (evalUnivIn K x) := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change (totalsOp (bcovOdd (TracedSuperAlg.glSuper K)) 3).mkQ (evalUnivOp K (univHcsDerivOp y)) =
    hcsDerivIn (TracedSuperAlg.glSuper K)
      ((totalsOp (bcovOdd (TracedSuperAlg.glSuper K)) 3).mkQ (evalUnivOp K y))
  have h1 : (totalsOp (bcovOdd (TracedSuperAlg.glSuper K)) 3).mkQ (evalUnivOp K y) =
      algToIn (bcovOdd (TracedSuperAlg.glSuper K)) 3 (evalUnivOp K y).val := by
    change (totalsOp (bcovOdd (TracedSuperAlg.glSuper K)) 3).mkQ (evalUnivOp K y) =
      (totalsOp (bcovOdd (TracedSuperAlg.glSuper K)) 3).mkQ
        (remove (bcovOdd (TracedSuperAlg.glSuper K)) 3 (evalUnivOp K y).val)
    congr 1; apply Subtype.ext
    have hc : constant (bcovOdd (TracedSuperAlg.glSuper K)) 3 (evalUnivOp K y).val = 0 :=
      (evalUnivOp K y).prop
    rw [remove_val, hc, map_zero, sub_zero]
  rw [h1, hcsDerivIn_algToIn]
  change (totalsOp (bcovOdd (TracedSuperAlg.glSuper K)) 3).mkQ (evalUnivOp K (univHcsDerivOp y)) =
    (totalsOp (bcovOdd (TracedSuperAlg.glSuper K)) 3).mkQ
      (remove (bcovOdd (TracedSuperAlg.glSuper K)) 3
        (hcsDerivAlg (TracedSuperAlg.glSuper K) (evalUnivOp K y).val))
  congr 1; apply Subtype.ext
  change evalUnivAlg K (univHcsDerivAlg y.val) =
    (remove (bcovOdd (TracedSuperAlg.glSuper K)) 3
      (hcsDerivAlg (TracedSuperAlg.glSuper K) (evalUnivAlg K y.val))).val
  have hc : constant (bcovOdd (TracedSuperAlg.glSuper K)) 3
      (hcsDerivAlg (TracedSuperAlg.glSuper K) (evalUnivAlg K y.val)) = 0 :=
    (hcsOddDeriv (TracedSuperAlg.glSuper K)).toAlg_constant _
  rw [remove_val, hc, map_zero, sub_zero, evalUnivAlg_univHcsDerivAlg]

end UnivHcsDifferential

/-! ### Linear combinations of traces -/

/-- A generator as a monomial. -/
def univGenMono (g : UnivGen) : SuperMono univOdd 0 :=
  if h : univOdd g = true then
    (0, {⟨(g, Fin.elim0), h⟩})
  else
    (Finsupp.single ⟨(g, Fin.elim0), Bool.eq_false_iff.mpr h⟩ 1, ∅)

theorem algToSuperSym_univGen (g : UnivGen) :
    algToSuperSym univOdd 0 (univGen g) = SuperSym.single univOdd 0 (univGenMono g) 1 := by
  unfold univGen univGenMono
  rw [algToSuperSym_jet]
  unfold SuperSym.genJet
  split_ifs <;> rfl

/-- The linear combinations of traces. -/
def SingleTraceSubmodule : Submodule ℂ UnivAlg :=
  Submodule.span ℂ (Set.range fun n : Necklace => univGen (.trace n))

theorem univGen_trace_mem_singleTrace (n : Necklace) :
    univGen (.trace n) ∈ SingleTraceSubmodule :=
  Submodule.subset_span ⟨n, rfl⟩

theorem univTrace_mem_singleTrace (w : List (Fin 3 → ℕ)) :
    univTrace w ∈ SingleTraceSubmodule := by
  unfold univTrace
  cases wordToNecklace w with
  | none => exact Submodule.zero_mem _
  | some cn => exact Submodule.smul_mem _ _ (univGen_trace_mem_singleTrace cn.2)

theorem univHcsTrace_mem_singleTrace (w : List (Fin 3 → ℕ)) :
    univHcsTrace w ∈ SingleTraceSubmodule := by
  unfold univHcsTrace
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (univTrace_mem_singleTrace _)

theorem univHcsDerivAlg_mapsTo_singleTrace {x : UnivAlg} (hx : x ∈ SingleTraceSubmodule) :
    univHcsDerivAlg x ∈ SingleTraceSubmodule := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, rfl⟩
    dsimp only
    rw [univHcsDerivAlg_trace]
    exact univHcsTrace_mem_singleTrace n.word
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

theorem derivUniv_mapsTo_singleTrace (a : Fin 3) {x : UnivAlg} (hx : x ∈ SingleTraceSubmodule) :
    derivUniv a x ∈ SingleTraceSubmodule := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, rfl⟩
    dsimp only
    rw [derivUniv_trace]
    exact Submodule.sum_mem _ fun t _ => univTrace_mem_singleTrace _
  · simp
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

theorem univSl3Alg_mapsTo_singleTrace (M : Matrix (Fin 3) (Fin 3) ℂ)
    {x : UnivAlg} (hx : x ∈ SingleTraceSubmodule) :
    univSl3Alg M x ∈ SingleTraceSubmodule := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, rfl⟩
    dsimp only
    rw [univSl3Alg_trace]
    cases hw : n.word with
    | nil => simp [univGlTrace]
    | cons q rest =>
      unfold univGlTrace
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (univTrace_mem_singleTrace _)
  · simp
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

end BCOV
end

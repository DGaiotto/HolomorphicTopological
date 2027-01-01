module

public import HTProof.Contraction.Algebra.VectorContractions

/-!
# Cyclic words of momenta

Layer A. A word with `n + 1` letters is a polynomial `φ(y_0, …, y_n)` in the momenta `y_j ∈ ℂ^H` of its letters. It is
the value of a multilinear local functional at one point on the functions `exp (y_j · x)`. The operators are

* `openD`, the sum over the products of two neighbours, `φ(y_0 + y_1, y_2, …) - φ(y_0, y_1 + y_2, …) + …`,
* `cyclicD`, where also the last letter is multiplied with the first one,
* `turn`, the rotation `(-1)^n φ(y_n, y_0, …, y_(n-1))`, and `average`, the sum over all rotations.

They satisfy `(1 - turn) cyclicD = openD (1 - turn)` (`cyclicD_turn`) and `cyclicD average = average openD`
(`cyclicD_average`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {H : ℕ}

/-! ### The operators -/

/-- The last letter `y_m` is multiplied with the first one. -/
def wrap (m : ℕ) : Cochain H →ₐ[ℂ] Cochain H :=
  momentumHom (fun j a => if j = 0 then mom 0 a + mom m a else mom j a) fun j a => by
    split
    · exact Submodule.add_mem _ (mom_mem _ _) (mom_mem _ _)
    · exact mom_mem _ _

theorem wrap_zero (m : ℕ) (a : Fin H) : wrap m (mom 0 a) = mom 0 a + mom m a :=
  (momentumHom_mom _ _ _).trans (ite_eq_left rfl)

theorem wrap_succ (m j : ℕ) (a : Fin H) : wrap m (mom (j + 1) a) = mom (j + 1) a :=
  (momentumHom_mom _ _ _).trans (ite_eq_right (Nat.succ_ne_zero j))

theorem wrap_form (m : ℕ) (a : Fin H) : wrap m (form a) = form a := momentumHom_form _ _

/-- The rotation `φ(y_n, y_0, …, y_(n-1))`. -/
def rotate (n : ℕ) : Cochain H →ₐ[ℂ] Cochain H :=
  momentumHom (fun j a => if j = 0 then mom n a else mom (j - 1) a) fun j a => by
    split <;> exact mom_mem _ _

theorem rotate_zero (n : ℕ) (a : Fin H) : rotate n (mom 0 a) = mom n a :=
  (momentumHom_mom _ _ _).trans (ite_eq_left rfl)

theorem rotate_succ (n j : ℕ) (a : Fin H) : rotate n (mom (j + 1) a) = mom j a :=
  (momentumHom_mom _ _ _).trans (ite_eq_right (Nat.succ_ne_zero j))

theorem rotate_form (n : ℕ) (a : Fin H) : rotate n (form a) = form a := momentumHom_form _ _

/-- **The products of neighbours** in a word with `n + 1` letters. -/
def openD (n : ℕ) : Module.End ℂ (Cochain H) :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℂ) ^ i • (merge i).toLinearMap

theorem openD_apply (n : ℕ) (X : Cochain H) :
    openD n X = ∑ i ∈ Finset.range (n + 1), (-1 : ℂ) ^ i • merge i X := by
  rw [openD, LinearMap.sum_apply]
  rfl

/-- **The products of neighbours in a cyclic word** with `n + 1` letters. -/
def cyclicD (n : ℕ) : Module.End ℂ (Cochain H) := openD n + (-1 : ℂ) ^ (n + 1) • (wrap (n + 1)).toLinearMap

theorem cyclicD_apply (n : ℕ) (X : Cochain H) :
    cyclicD n X = openD n X + (-1 : ℂ) ^ (n + 1) • wrap (n + 1) X := rfl

/-- **The rotation** of a word with `n + 1` letters, with its sign. -/
def turn (n : ℕ) : Module.End ℂ (Cochain H) := (-1 : ℂ) ^ n • (rotate n).toLinearMap

theorem turn_apply (n : ℕ) (X : Cochain H) : turn n X = (-1 : ℂ) ^ n • rotate n X := rfl

/-- **The sum over all rotations.** -/
def average (n : ℕ) : Module.End ℂ (Cochain H) := ∑ k ∈ Finset.range (n + 1), turn n ^ k

theorem average_apply (n : ℕ) (X : Cochain H) : average n X = ∑ k ∈ Finset.range (n + 1), (turn n ^ k) X := by
  rw [average, LinearMap.sum_apply]

/-! ### The letters which occur -/

theorem momentumHom_vectors {f : ℕ → Fin H → Cochain H} (hf : ∀ j a, f j a ∈ parts _ 0) {m m' : ℕ}
    (h : ∀ j < m, ∀ a, f j a ∈ lettersIn _ (ChainLetter.VectorsUpto m')) {X : Cochain H}
    (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto m)) :
    momentumHom f hf X ∈ lettersIn _ (ChainLetter.VectorsUpto m') :=
  algHom_mem_lettersIn (fun x hx => by
    cases x with
    | mom j a => exact (momentumHom_mom hf j a).symm ▸ h j hx.1 a
    | form a => exact hx.2.elim) hX

theorem mom_vectors {j m : ℕ} (h : j < m) (a : Fin H) :
    mom j a ∈ lettersIn _ (ChainLetter.VectorsUpto (H := H) m) :=
  var_mem_lettersIn (x := ChainLetter.mom j a) ⟨h, trivial⟩

section Letters

variable {n : ℕ} {X : Cochain H}

theorem merge_vectors (i : ℕ) (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto n)) :
    merge i X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)) := by
  refine momentumHom_vectors _ (fun j hj a => ?_) hX
  split
  · exact mom_vectors (by omega) a
  · split
    · exact Subalgebra.add_mem _ (mom_vectors (by omega) a) (mom_vectors (by omega) a)
    · exact mom_vectors (by omega) a

theorem openD_vectors (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    openD n X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 2)) := by
  rw [openD_apply]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (merge_vectors i hX) _

theorem cyclicD_vectors (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    cyclicD n X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 2)) := by
  rw [cyclicD_apply]
  refine Subalgebra.add_mem _ (openD_vectors hX) (Subalgebra.smul_mem _ (momentumHom_vectors _ (fun j hj a => ?_) hX) _)
  split
  · exact Subalgebra.add_mem _ (mom_vectors (by omega) a) (mom_vectors (by omega) a)
  · exact mom_vectors (by omega) a

theorem rotate_vectors (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    rotate n X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)) :=
  momentumHom_vectors _ (fun j hj a => by split <;> exact mom_vectors (by omega) a) hX

theorem turn_vectors (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    turn n X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)) := Subalgebra.smul_mem _ (rotate_vectors hX) _

theorem turn_pow_vectors (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) (k : ℕ) :
    (turn n ^ k) X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)) := by
  induction k with
  | zero => exact hX
  | succ k ih => rw [pow_succ']; exact turn_vectors ih

theorem average_vectors (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    average n X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)) := by
  rw [average_apply]
  exact Subalgebra.sum_mem _ fun k _ => turn_pow_vectors hX k

end Letters

/-! ### Rotations and products -/

theorem rotate_merge_zero (n : ℕ) (X : Cochain H) : rotate (n + 1) (merge 0 X) = wrap (n + 1) X := by
  refine momentumHom_congr' (φ := (rotate (n + 1)).comp (merge 0)) (ψ := wrap (n + 1)) (fun j a => ?_)
    (fun a => by simp only [AlgHom.comp_apply, merge_form, rotate_form, wrap_form]) X
  rw [AlgHom.comp_apply]
  cases j with
  | zero => rw [merge_self, map_add, rotate_zero, rotate_succ, wrap_zero, add_comm]
  | succ j => rw [merge_gt (Nat.succ_pos j), rotate_succ, wrap_succ]

theorem rotate_merge_succ {n i : ℕ} (h : i < n) (X : Cochain H) :
    rotate (n + 1) (merge (i + 1) X) = merge i (rotate n X) := by
  refine momentumHom_congr' (φ := (rotate (n + 1)).comp (merge (i + 1))) (ψ := (merge i).comp (rotate n))
    (fun j a => ?_) (fun a => by simp only [AlgHom.comp_apply, merge_form, rotate_form]) X
  rw [AlgHom.comp_apply, AlgHom.comp_apply]
  cases j with
  | zero => rw [merge_lt (Nat.succ_pos i), rotate_zero, rotate_zero, merge_gt h]
  | succ j =>
    rw [rotate_succ]
    rcases lt_trichotomy j i with h | h | h
    · rw [merge_lt (by omega), rotate_succ, merge_lt h]
    · subst h
      rw [merge_self, map_add, rotate_succ, rotate_succ, merge_self]
    · rw [merge_gt (by omega), rotate_succ, merge_gt h]

theorem rotate_wrap {n : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    rotate (n + 1) (wrap (n + 1) X) = merge n (rotate n X) := by
  refine momentumHom_congr (φ := (rotate (n + 1)).comp (wrap (n + 1))) (ψ := (merge n).comp (rotate n)) (m := n + 1)
    (fun j hj a => ?_) (fun a => by simp only [AlgHom.comp_apply, merge_form, rotate_form, wrap_form])
      (vectors_upto hX)
  rw [AlgHom.comp_apply, AlgHom.comp_apply]
  cases j with
  | zero => rw [wrap_zero, map_add, rotate_zero, rotate_succ, rotate_zero, merge_self, add_comm]
  | succ j => rw [wrap_succ, rotate_succ, rotate_succ, merge_lt (by omega)]

/-- **Rotations and products of neighbours**: `(1 - turn) cyclicD = openD (1 - turn)`. -/
theorem cyclicD_turn {n : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    cyclicD n X - turn (n + 1) (cyclicD n X) = openD n (X - turn n X) := by
  have h1 : rotate (n + 1) (openD n X) = wrap (n + 1) X -
      ∑ i ∈ Finset.range n, (-1 : ℂ) ^ i • merge i (rotate n X) := by
    have h2 (i : ℕ) (hi : i ∈ Finset.range n) : rotate (n + 1) ((-1 : ℂ) ^ (i + 1) • merge (i + 1) X) =
        -((-1 : ℂ) ^ i • merge i (rotate n X)) := by
      rw [map_smul, rotate_merge_succ (Finset.mem_range.mp hi), pow_succ, mul_neg_one, neg_smul]
    rw [openD_apply, map_sum, Finset.sum_range_succ', Finset.sum_congr rfl h2, Finset.sum_neg_distrib, pow_zero,
      one_smul, rotate_merge_zero]
    abel
  have h3 : openD n (rotate n X) = ∑ i ∈ Finset.range n, (-1 : ℂ) ^ i • merge i (rotate n X) +
      (-1 : ℂ) ^ n • merge n (rotate n X) := by rw [openD_apply, Finset.sum_range_succ]
  have h4 : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  have h5 : (-1 : ℂ) ^ (n + 1) = -(-1 : ℂ) ^ n := by rw [pow_succ, mul_neg_one]
  have h6 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [turn_apply, cyclicD_apply, map_add, h1, map_smul, rotate_wrap hX, turn_apply, map_sub, map_smul, h3, smul_add,
    smul_smul, h4, one_smul, h5]
  simp only [neg_smul, smul_sub, smul_add, smul_smul, h6, one_smul, sub_neg_eq_add]
  abel

/-- All rotations of a word, one after the other, are the identity. -/
theorem turn_pow {n : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) : (turn n ^ (n + 1)) X = X := by
  have h1 : turn n ^ (n + 1) = ((-1 : ℂ) ^ n) ^ (n + 1) • (rotate (H := H) n ^ (n + 1)).toLinearMap := by
    rw [turn, smul_pow]
    exact congrArg _ (map_pow AlgHom.toEnd (rotate (H := H) n) (n + 1)).symm
  have h2 (j k : ℕ) (a : Fin H) : (rotate n ^ k) (mom (j + k) a) = mom j a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, AlgHom.mul_apply, ← add_assoc, rotate_succ, ih]
  have h3 : (rotate n ^ (n + 1)) X = X := by
    refine momentumHom_congr (φ := rotate n ^ (n + 1)) (ψ := AlgHom.id ℂ _) (m := n + 1) (fun j hj a => ?_) (fun a => ?_) (vectors_upto hX)
    · -- the letter `y_j` goes to `y_0`, then to `y_n`, and then to `y_j`
      have h4 := h2 0 j a
      have h5 := h2 j (n - j) a
      rw [zero_add] at h4
      rw [show j + (n - j) = n by omega] at h5
      rw [show n + 1 = (n - j) + (1 + j) by omega, pow_add, pow_add, pow_one, AlgHom.mul_apply, AlgHom.mul_apply, h4, rotate_zero, h5]
      rfl
    · generalize n + 1 = k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, AlgHom.mul_apply, rotate_form, ih]
  rw [h1, LinearMap.smul_apply, AlgHom.toLinearMap_apply, h3, ← pow_mul, (Nat.even_mul_succ_self n).neg_one_pow, one_smul]

/-! ### Averages -/

section Averages

variable {n : ℕ} {X : Cochain H}

theorem turn_average (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) : turn n (average n X) = average n X := by
  have h1 : turn n (average n X) = ∑ k ∈ Finset.range (n + 1), (turn n ^ (k + 1)) X := by
    rw [average_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']; rfl
  have h2 := Finset.sum_range_succ' (fun k => (turn n ^ k) X) (n + 1)
  rw [Finset.sum_range_succ, turn_pow hX, pow_zero] at h2
  rw [h1, average_apply]
  exact (add_right_cancel h2).symm

theorem average_turn (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    average n (turn n X) = average n X := by
  rw [← turn_average hX, average_apply, average_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']

/-- A factor which is invariant under rotations. -/
theorem average_mul {Y : Cochain H} (hY : rotate n Y = Y) (X : Cochain H) : average n (Y * X) = Y * average n X := by
  have h (k : ℕ) : (turn n ^ k) (Y * X) = Y * (turn n ^ k) X := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, turn_apply, map_mul, hY, mul_apply_eq_comp, turn_apply, mul_smul_comm]
  simp only [average_apply, h, Finset.mul_sum]

theorem average_turn_pow (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) (k : ℕ) :
    average n ((turn n ^ k) X) = average n X := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, average_turn (turn_pow_vectors hX k), ih]

/-- **The sum over the rotations of a word** `t_0` is `t_0 + … + t_n`, if `turn` maps `t_(i+1)` to `t_i`. -/
theorem average_orbit {t : ℕ → Cochain H} (ht : t n ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)))
    (h : ∀ i < n, turn n (t (i + 1)) = t i) : average n (t 0) = ∑ i ∈ Finset.range (n + 1), t i := by
  have h1 (k : ℕ) (hk : k ≤ n) : (turn n ^ k) (t n) = t (n - k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih (by omega), show n - k = n - (k + 1) + 1 by omega, h _ (by omega)]
  have h2 := h1 n le_rfl
  rw [Nat.sub_self] at h2
  rw [← h2, average_turn_pow ht, average_apply, ← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun j hj => (h1 _ (by omega)).trans (congrArg t (by have := Finset.mem_range.mp hj; omega))

theorem average_of_turn (h : turn n X = X) : average n X = ((n + 1 : ℕ) : ℂ) • X := by
  have h1 (k : ℕ) : (turn n ^ k) X = X := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, h, ih]
  rw [average_apply, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

/-- The averages of the products of neighbours. -/
theorem average_merge (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) {i : ℕ} (hi : i ≤ n) :
    average (n + 1) (merge i X) = (-1 : ℂ) ^ i • average (n + 1) (merge 0 ((turn n ^ i) X)) := by
  induction i generalizing X with
  | zero => rw [pow_zero, one_smul, pow_zero]; rfl
  | succ i ih =>
    have h1 : turn (n + 1) (merge (i + 1) X) = -merge i (turn n X) := by
      rw [turn_apply, rotate_merge_succ (by omega), turn_apply, map_smul, pow_succ, mul_neg_one, neg_smul]
    have h2 := average_turn (merge_vectors (i + 1) hX)
    rw [h1, map_neg, ih (turn_vectors hX) (by omega)] at h2
    rw [← h2, pow_succ, mul_neg_one, neg_smul, pow_succ (turn n)]
    rfl

theorem average_openD (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    average (n + 1) (openD n X) = average (n + 1) (merge 0 (average n X)) := by
  rw [openD_apply, map_sum, average_apply n, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, average_merge hX (by have := Finset.mem_range.mp hi; omega), smul_smul, ← mul_pow]
  norm_num

/-- **Averages and products of neighbours**: `cyclicD average = average openD`. -/
theorem cyclicD_average (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    cyclicD n (average n X) = average (n + 1) (openD n X) := by
  let Y := average n X
  have hY : Y ∈ lettersIn _ (ChainLetter.VectorsUpto (H := H) (n + 1)) := average_vectors hX
  have h1 : turn (n + 1) (cyclicD n Y) = cyclicD n Y := by
    have h := cyclicD_turn hY
    rw [turn_average hX, sub_self, map_zero] at h
    exact (sub_eq_zero.mp h).symm
  have h2 : average (n + 1) (cyclicD n Y) = ((n + 1 + 1 : ℕ) : ℂ) • cyclicD n Y := average_of_turn h1
  have h3 : average n Y = ((n + 1 : ℕ) : ℂ) • Y := average_of_turn (turn_average hX)
  have h4 : (-1 : ℂ) ^ (n + 1) • average (n + 1) (wrap (n + 1) Y) = average (n + 1) (merge 0 Y) := by
    rw [← average_turn (merge_vectors 0 hY), turn_apply, rotate_merge_zero, map_smul]
  have h5 : ((n + 1 + 1 : ℕ) : ℂ) • cyclicD n Y = ((n + 1 + 1 : ℕ) : ℂ) • average (n + 1) (merge 0 Y) := by
    rw [← h2, cyclicD_apply, map_add, average_openD hY, h3, map_smul, map_smul, map_smul, h4, Nat.cast_succ (n + 1),
      add_smul, one_smul]
  have h6 : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h7 := congrArg (((n + 1 + 1 : ℕ) : ℂ)⁻¹ • ·) h5
  simp only [smul_smul, inv_mul_cancel₀ h6, one_smul] at h7
  rw [average_openD hX]
  exact h7

end Averages

end HTProof.Graded

end

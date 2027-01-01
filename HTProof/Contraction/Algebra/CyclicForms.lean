module

public import HTProof.Contraction.Algebra.CyclicWords

/-!
# The words of forms

Layer A. For a form `ω` of degree `n`, whose coefficients are polynomials in one vector, the word `ω(P; y_1 ∧ … ∧ y_n)` with `P = y_0 + … + y_n` (`closedWord`)
is closed for the products of neighbours. If the contraction of `ω` with `P` is zero, then the word is invariant under the signed rotations
(`turn_closedWord`).

In the letters `P, y_1, …, y_n` the products of neighbours in cyclic words are the differential of the cochains of the additive group with the
parameter `P` (`shear_cyclicD`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {H : ℕ}

/-! ### Words and cochains -/

/-- The sum of the vectors `y_1, …, y_n`. -/
def laterSum (n : ℕ) (a : Fin H) : Cochain H := ∑ j ∈ Finset.range n, mom (j + 1) a

theorem laterSum_succ (n : ℕ) (a : Fin H) : laterSum (n + 1) a = laterSum n a + mom (n + 1) a := Finset.sum_range_succ _ _

theorem laterSum_vectors (n : ℕ) (a : Fin H) : laterSum n a ∈ lettersIn _ (ChainLetter.VectorsUpto (H := H) (n + 1)) :=
  Subalgebra.sum_mem _ fun j hj => mom_vectors (by have := Finset.mem_range.mp hj; omega) a

/-- **The first letter is the total momentum** minus the other letters. -/
def shear (n : ℕ) : Cochain H →ₐ[ℂ] Cochain H :=
  momentumHom (fun j a => if j = 0 then mom 0 a - laterSum n a else mom j a) fun j a => by
    split
    · exact Submodule.sub_mem _ (mom_mem _ _) (Submodule.sum_mem _ fun _ _ => mom_mem _ _)
    · exact mom_mem _ _

/-- The total momentum instead of the first letter. -/
def unshear (n : ℕ) : Cochain H →ₐ[ℂ] Cochain H :=
  momentumHom (fun j a => if j = 0 then mom 0 a + laterSum n a else mom j a) fun j a => by
    split
    · exact Submodule.add_mem _ (mom_mem _ _) (Submodule.sum_mem _ fun _ _ => mom_mem _ _)
    · exact mom_mem _ _

theorem shear_zero (n : ℕ) (a : Fin H) : shear n (mom 0 a) = mom 0 a - laterSum n a :=
  (momentumHom_mom _ _ _).trans (ite_eq_left rfl)

theorem shear_succ (n j : ℕ) (a : Fin H) : shear n (mom (j + 1) a) = mom (j + 1) a :=
  (momentumHom_mom _ _ _).trans (ite_eq_right (Nat.succ_ne_zero j))

theorem shear_form (n : ℕ) (a : Fin H) : shear n (form a) = form a := momentumHom_form _ _

theorem unshear_zero (n : ℕ) (a : Fin H) : unshear n (mom 0 a) = mom 0 a + laterSum n a :=
  (momentumHom_mom _ _ _).trans (ite_eq_left rfl)

theorem unshear_succ (n j : ℕ) (a : Fin H) : unshear n (mom (j + 1) a) = mom (j + 1) a :=
  (momentumHom_mom _ _ _).trans (ite_eq_right (Nat.succ_ne_zero j))

theorem unshear_form (n : ℕ) (a : Fin H) : unshear n (form a) = form a := momentumHom_form _ _

theorem shear_laterSum (n m : ℕ) (a : Fin H) : shear n (laterSum m a) = laterSum m a := by
  rw [laterSum, map_sum]
  exact Finset.sum_congr rfl fun j _ => shear_succ n j a

theorem unshear_laterSum (n m : ℕ) (a : Fin H) : unshear n (laterSum m a) = laterSum m a := by
  rw [laterSum, map_sum]
  exact Finset.sum_congr rfl fun j _ => unshear_succ n j a

theorem shear_momentum (n : ℕ) (a : Fin H) : shear n (mom 0 a + laterSum n a) = mom 0 a := by
  rw [map_add, shear_zero, shear_laterSum, sub_add_cancel]

theorem shear_unshear (n : ℕ) (X : Cochain H) : shear n (unshear n X) = X := by
  refine momentumHom_congr' (φ := (shear n).comp (unshear n)) (ψ := AlgHom.id ℂ _) (fun j a => ?_)
    (fun a => by simp only [AlgHom.comp_apply, shear_form, unshear_form, AlgHom.id_apply]) X
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  cases j with
  | zero => rw [unshear_zero, shear_momentum]
  | succ j => rw [unshear_succ, shear_succ]

theorem unshear_shear (n : ℕ) (X : Cochain H) : unshear n (shear n X) = X := by
  refine momentumHom_congr' (φ := (unshear n).comp (shear n)) (ψ := AlgHom.id ℂ _) (fun j a => ?_)
    (fun a => by simp only [AlgHom.comp_apply, shear_form, unshear_form, AlgHom.id_apply]) X
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  cases j with
  | zero => rw [shear_zero, map_sub, unshear_zero, unshear_laterSum, add_sub_cancel_right]
  | succ j => rw [shear_succ, unshear_succ]

theorem shear_vectors {n : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    shear n X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)) := by
  refine momentumHom_vectors _ (fun j hj a => ?_) hX
  split
  · exact Subalgebra.sub_mem _ (mom_vectors (by omega) a) (laterSum_vectors n a)
  · exact mom_vectors hj a

theorem unshear_vectors {n : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    unshear n X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)) := by
  refine momentumHom_vectors _ (fun j hj a => ?_) hX
  split
  · exact Subalgebra.add_mem _ (mom_vectors (by omega) a) (laterSum_vectors n a)
  · exact mom_vectors hj a

theorem merge_laterSum {n i : ℕ} (h : i < n) (a : Fin H) : merge (i + 1) (laterSum n a) = laterSum (n + 1) a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [laterSum_succ, map_add, laterSum_succ (n + 1)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · rw [ih h, merge_gt (by omega)]
    · have h1 : merge (i + 1) (laterSum i a) = laterSum i a := by
        rw [laterSum, map_sum]
        exact Finset.sum_congr rfl fun j hj => merge_lt (by have := Finset.mem_range.mp hj; omega) a
      rw [h1, merge_self, laterSum_succ]
      exact (add_assoc _ _ _).symm

theorem skip_laterSum (n : ℕ) (a : Fin H) : skip (laterSum n a) = laterSum (n + 1) a - mom 1 a := by
  have h : laterSum (n + 1) a = ∑ j ∈ Finset.range n, mom (j + 1 + 1) a + mom 1 a := Finset.sum_range_succ' _ _
  rw [h, add_sub_cancel_right, laterSum, map_sum]
  exact Finset.sum_congr rfl fun j _ => skip_succ j a

theorem shear_merge_zero (n : ℕ) (X : Cochain H) : shear (n + 1) (merge 0 X) = skip (shear n X) := by
  refine momentumHom_congr' (φ := (shear (n + 1)).comp (merge 0)) (ψ := skip.comp (shear n)) (fun j a => ?_)
    (fun a => by simp only [AlgHom.comp_apply, shear_form, merge_form, skip_form]) X
  rw [AlgHom.comp_apply, AlgHom.comp_apply]
  cases j with
  | zero =>
    rw [merge_self, map_add, shear_zero, shear_succ, shear_zero, map_sub, skip_zero, skip_laterSum]
    abel
  | succ j => rw [merge_gt (Nat.succ_pos j), shear_succ, shear_succ, skip_succ]

theorem shear_merge_succ {n i : ℕ} (h : i < n) (X : Cochain H) :
    shear (n + 1) (merge (i + 1) X) = merge (i + 1) (shear n X) := by
  refine momentumHom_congr' (φ := (shear (n + 1)).comp (merge (i + 1))) (ψ := (merge (i + 1)).comp (shear n))
    (fun j a => ?_) (fun a => by simp only [AlgHom.comp_apply, shear_form, merge_form]) X
  rw [AlgHom.comp_apply, AlgHom.comp_apply]
  cases j with
  | zero => rw [merge_lt (Nat.succ_pos i), shear_zero, shear_zero, map_sub, merge_lt (Nat.succ_pos i), merge_laterSum h]
  | succ j =>
    rw [shear_succ]
    rcases lt_trichotomy j i with h | h | h
    · rw [merge_lt (by omega), shear_succ]
    · subst h
      rw [merge_self, map_add, shear_succ, shear_succ]
    · rw [merge_gt (by omega), shear_succ]

theorem shear_wrap (n : ℕ) (X : Cochain H) : shear (n + 1) (wrap (n + 1) X) = shear n X := by
  refine momentumHom_congr' (φ := (shear (n + 1)).comp (wrap (n + 1))) (ψ := shear n) (fun j a => ?_)
    (fun a => by simp only [AlgHom.comp_apply, shear_form, wrap_form]) X
  rw [AlgHom.comp_apply]
  cases j with
  | zero =>
    rw [wrap_zero, map_add, shear_zero, shear_succ, shear_zero, laterSum_succ]
    abel
  | succ j => rw [wrap_succ, shear_succ, shear_succ]

/-- **The products of neighbours in cyclic words** are the differential of the cochains. -/
theorem shear_cyclicD (n : ℕ) (X : Cochain H) : shear (n + 1) (cyclicD n X) = cochainD n (shear n X) := by
  have h1 (i : ℕ) (hi : i ∈ Finset.range n) : shear (n + 1) ((-1 : ℂ) ^ (i + 1) • merge (i + 1) X) =
      -((-1 : ℂ) ^ i • merge (i + 1) (shear n X)) := by
    rw [map_smul, shear_merge_succ (Finset.mem_range.mp hi), pow_succ, mul_neg_one, neg_smul]
  rw [cyclicD_apply, map_add, openD_apply, map_sum, Finset.sum_range_succ', Finset.sum_congr rfl h1,
    Finset.sum_neg_distrib, pow_zero, one_smul, shear_merge_zero, map_smul, shear_wrap, cochainD_apply, faceSum_apply,
    pow_succ, mul_neg_one, neg_smul]
  abel

theorem unshear_cochainD (n : ℕ) (X : Cochain H) : unshear (n + 1) (cochainD n X) = cyclicD n (unshear n X) := by
  rw [← unshear_shear (n + 1) (cyclicD n _), shear_cyclicD, shear_unshear]

/-! ### The words of forms -/

/-- **The word of a form** `ω` of degree `n`: `ω(P; y_1 ∧ … ∧ y_n)`, where `P` is the total momentum. -/
def closedWord (n : ℕ) : Module.End ℂ (Cochain H) := contractAt (List.range' 1 n) ∘ₗ (unshear n).toLinearMap

theorem closedWord_apply (n : ℕ) (ω : Cochain H) : closedWord n ω = contractAt (List.range' 1 n) (unshear n ω) := rfl

theorem unshear_isVector (n j : ℕ) :
    IsVector (H := H) (fun a => if j = 0 then mom 0 a + laterSum n a else mom j a) := fun a => by
  split
  · exact Subalgebra.add_mem _ (isVector_mom 0 a) (vectors_momentum (laterSum_vectors n a))
  · exact isVector_mom j a

theorem closedWord_eq (n : ℕ) (ω : Cochain H) : closedWord n ω = unshear n (contractAt (List.range' 1 n) ω) := by
  refine (((momentumHom_contractAt _ (unshear_isVector n) (s := id) (fun j hj => funext fun a => ?_) ω)).trans ?_).symm
  · exact ite_eq_right (by have := (List.mem_range'_1.mp hj).1; omega)
  · rw [List.map_id]; rfl

theorem shear_closedWord (n : ℕ) (ω : Cochain H) : shear n (closedWord n ω) = contractAt (List.range' 1 n) ω := by
  rw [closedWord_eq, shear_unshear]

/-- The contraction with the total momentum. -/
theorem contract_total (n : ℕ) (X : Cochain H) :
    contract (fun a => mom 0 a + laterSum n a) X = contract (mom 0) X + ∑ j ∈ Finset.range n, contract (mom (j + 1)) X := by
  rw [← contract_sum, ← contract_add]
  exact congrArg (contract · X) (funext fun a => by rw [Pi.add_apply, Finset.sum_apply]; rfl)

theorem unshear_contract (n : ℕ) (X : Cochain H) :
    unshear n (contract (mom 0) X) = contract (fun a => mom 0 a + laterSum n a) (unshear n X) :=
  (momentumHom_contract _ (unshear_isVector n) (mom 0) X).trans (congrArg (contract · _) (funext (unshear_zero n)))

/-- **The word of a contraction with the total momentum** `P`: it is enough to contract with the first letter, because the word already
contains the contractions with the other letters. -/
theorem closedWord_contract (n : ℕ) (ω : Cochain H) :
    closedWord n (contract (mom 0) ω) = contractAt (List.range' 1 n) (contract (mom 0) (unshear n ω)) := by
  rw [closedWord_apply, unshear_contract, contract_total, map_add, map_sum, Finset.sum_eq_zero fun j hj => ?_, add_zero]
  exact contractAt_mem (List.mem_range'_1.mpr (by have := Finset.mem_range.mp hj; omega)) _

section ClosedWord

variable {n : ℕ} {ω : Cochain H} (hω : ω ∈ lettersIn _ (ChainLetter.Upto 1))

include hω

theorem closedWord_vectors (hd : IsHomogeneous formDegree (n : ℤ) ω) :
    closedWord n ω ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)) := by
  rw [closedWord_eq]
  exact unshear_vectors (contractAt_vectors (fun j hj => by have := List.mem_range'_1.mp hj; omega) (upto_mono (by omega) hω)
    (by rwa [List.length_range']))

theorem rotate_unshear : rotate n (unshear n ω) = unshear n ω := by
  refine momentumHom_congr (φ := (rotate n).comp (unshear n)) (ψ := unshear n) (m := 1) (fun j hj a => ?_)
    (fun a => by simp only [AlgHom.comp_apply, unshear_form, rotate_form]) hω
  obtain rfl : j = 0 := by omega
  have h1 : rotate n (laterSum n a) = ∑ j ∈ Finset.range n, mom j a := by
    rw [laterSum, map_sum]
    exact Finset.sum_congr rfl fun j _ => rotate_succ n j a
  have h2 : mom 0 a + laterSum n a = ∑ j ∈ Finset.range (n + 1), mom j a :=
    (add_comm _ _).trans (Finset.sum_range_succ' (fun j => mom j a) n).symm
  rw [AlgHom.comp_apply, unshear_zero, map_add, rotate_zero, h1, h2, Finset.sum_range_succ, add_comm]

omit hω in
theorem rotate_isVector (n j : ℕ) : IsVector (H := H) (fun a => if j = 0 then mom n a else mom (j - 1) a) := fun a => by
  split
  · exact isVector_mom n a
  · exact isVector_mom (j - 1) a

omit hω in
theorem map_range'_pred (k : ℕ) : (List.range' 1 k).map (· - 1) = List.range' 0 k := by
  rw [← map_range'_succ, List.map_map]
  conv_rhs => rw [← List.map_id (List.range' 0 k)]
  exact List.map_congr_left fun j _ => Nat.add_sub_cancel j 1

theorem rotate_partial (k : ℕ) : rotate n (contractAt (List.range' 1 k) (unshear n ω)) =
    contractAt (List.range' 0 k) (unshear n ω) := by
  refine (momentumHom_contractAt _ (rotate_isVector n) (s := (· - 1)) (fun j hj => funext fun a => ?_) _).trans ?_
  · exact ite_eq_right (by have := (List.mem_range'_1.mp hj).1; omega)
  · rw [map_range'_pred]
    exact congrArg _ (rotate_unshear hω)

/-- **The word of a form is invariant under the rotations** if the contraction of the form with the total momentum is zero. -/
theorem turn_closedWord (h : contract (mom 0) ω = 0) : turn n (closedWord n ω) = closedWord n ω := by
  cases n with
  | zero => exact (one_smul ℂ _).trans (rotate_unshear hω)
  | succ k =>
    let X := contractAt (List.range' 1 k) (unshear (k + 1) ω)
    -- the contractions of `X` with all letters add up to zero, and only two of them are left
    have h1 : contract (mom 0) X + contract (mom (k + 1)) X = 0 := by
      have h2 : contract (fun a => mom 0 a + laterSum (k + 1) a) X = 0 := by
        rw [contract_contractAt (v := fun a => mom 0 a + laterSum (k + 1) a) (unshear_isVector (k + 1) 0), ← unshear_contract, h, map_zero,
          map_zero, smul_zero]
      rwa [contract_total, Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => ?_, zero_add] at h2
      rw [contract_contractAt (isVector_mom _), contractAt_mem (List.mem_range'_1.mpr (by have := Finset.mem_range.mp hj; omega)),
        smul_zero]
    have h2 : contract (mom (k + 1)) X = (-1 : ℂ) ^ k • closedWord (k + 1) ω := by
      rw [contract_contractAt (isVector_mom _), List.length_range', closedWord_apply, List.range'_1_concat, contractAt_append, add_comm 1 k]
      rfl
    rw [turn_apply, closedWord_apply, rotate_partial hω]
    change (-1 : ℂ) ^ (k + 1) • contract (mom 0) X = closedWord (k + 1) ω
    rw [eq_neg_of_add_eq_zero_left h1, h2, pow_succ, mul_neg_one, neg_smul_neg, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_smul]

end ClosedWord

end HTProof.Graded

end

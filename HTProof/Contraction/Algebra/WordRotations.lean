module

public import HTProof.Contraction.Algebra.SeveralDerivatives
public import HTProof.Contraction.Algebra.WordHomotopy

/-!
# Sums over the rotations of a word

Layer A. As in `WordHomotopy.lean` let `b` be the sum of the products of neighbours in a cyclic word, `ω(X)` the word of a form `X`, `ε f`
the form of a word `f`, and `K` the homotopy for words. Let `ρ` be the rotation of a word, with its sign (`turn`), and let
`A_a f = ∑_r ρ^r (y_0^a f)` be the sum over the rotations of the product of `f` with a component of its first letter. The operator `A_a`

* commutes with the products of neighbours, `b (A_a f) = A_a (b f)` (`cyclicD_average_mul`), and
* satisfies `A_a ω(X) = ω(ι_P (θ_a X))` for forms `X` of the degree `n` and words with `n + 1` letters, where `P = y_0 + … + y_n`
  (`average_mul_closedWord`). Both sides are the sum of the terms `(-1)^i y_i^a X(P; y_0 ∧ … ∧ y_n)`, where the vector `y_i` is left out in
  the exterior product.

So the operator `A_a K` (`markedContraction`) satisfies `b A_a K + A_a K b = A_a - ω ι_P θ_a ε` (`markedContraction_homotopy`).

The last section is about the derivative in a component of the first letter (`startDeriv`). It commutes with `b`, `ω` and `ε`, because the
letter `y_0` occurs in the values of these operators only as a summand of the first argument of the word or of the form.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {H : ℕ}

/-! ### Contractions of products -/

/-- **Several contractions of a product with** `θ_a`: one of the vectors is contracted with `θ_a`, or none of them. -/
theorem contractAt_form_mul (a : Fin H) (X : Cochain H) (l : List ℕ) : (-1 : ℂ) ^ l.length • contractAt l (form a * X) =
    form a * contractAt l X - ∑ i ∈ Finset.range l.length, (-1 : ℂ) ^ i • (mom (l.getD i 0) a * contractAt (l.eraseIdx i) X) := by
  induction l with
  | nil => simp [contractAt_nil]
  | cons j l ih =>
    have h (i : ℕ) : (-1 : ℂ) ^ (i + 1) • (mom ((j :: l).getD (i + 1) 0) a * contractAt ((j :: l).eraseIdx (i + 1)) X) =
        -contract (mom j) ((-1 : ℂ) ^ i • (mom (l.getD i 0) a * contractAt (l.eraseIdx i) X)) := by
      rw [map_smul, contract_even_mul (isVector_mom j) (isVector_mom _ a), pow_succ, mul_neg_one, neg_smul]; rfl
    rw [List.length_cons, Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => h i, Finset.sum_neg_distrib, ← map_sum, pow_succ,
      mul_neg_one, neg_smul, contractAt_cons, ← map_smul, ih, map_sub, contract_form_mul (isVector_mom j), pow_zero, one_smul,
      contractAt_cons]
    change _ = _ - (_ + mom j a * contractAt l X)
    abel

/-! ### Sums over the rotations -/

/-- **The sum over the rotations of the product with** `y_0^a` commutes with the products of neighbours. -/
theorem cyclicD_average_mul (n : ℕ) (a : Fin H) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    cyclicD n (average n (mom 0 a * X)) = average (n + 1) (mom 0 a * cyclicD n X) := by
  have h1 : openD n (mom 0 a * X) = mom 0 a * openD n X + mom 1 a * merge 0 X := by
    have h (i : ℕ) : (-1 : ℂ) ^ (i + 1) • merge (i + 1) (mom 0 a * X) = mom 0 a * ((-1 : ℂ) ^ (i + 1) • merge (i + 1) X) := by
      rw [map_mul, merge_lt (Nat.succ_pos i), mul_smul_comm]
    rw [openD_apply, openD_apply, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => h i, mul_add,
      Finset.mul_sum, map_mul, merge_self, pow_zero, one_smul, one_smul, add_mul, zero_add]
    abel
  -- the rotation of the second term contains the product of the last letter with the first one
  have h2 : turn (n + 1) (mom 1 a * merge 0 X) = mom 0 a * ((-1 : ℂ) ^ (n + 1) • wrap (n + 1) X) := by
    rw [turn_apply, map_mul, rotate_succ, rotate_merge_zero, mul_smul_comm]
  rw [cyclicD_average (Subalgebra.mul_mem _ (mom_vectors (by omega) a) hX), h1, map_add,
    ← average_turn (Subalgebra.mul_mem _ (mom_vectors (by omega) a) (merge_vectors 0 hX)), h2, ← map_add, ← mul_add, ← cyclicD_apply]

/-- **The sum over the rotations for the word of a form.** -/
theorem average_mul_closedWord {n : ℕ} (a : Fin H) {ω : Cochain H} (hω : ω ∈ lettersIn _ (ChainLetter.Upto 1))
    (hd : IsHomogeneous formDegree (n : ℤ) ω) :
    average n (mom 0 a * closedWord n ω) = closedWord n (contract (mom 0) (form a * ω)) := by
  let Ω := unshear n ω
  let t (i : ℕ) : Cochain H := (-1 : ℂ) ^ i • (mom i a * contractAt ((List.range' 0 (n + 1)).eraseIdx i) Ω)
  have hl : List.range' 0 (n + 1) = List.range' 0 n ++ [n] := by rw [List.range'_1_concat, zero_add]
  have ht : t n ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)) := by
    have h : contractAt ((List.range' 0 (n + 1)).eraseIdx n) Ω = rotate n (closedWord n ω) := by
      rw [closedWord_apply, rotate_partial hω, hl, List.eraseIdx_append_of_length_le (by simp)]
      simp [Ω]
    exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (mom_vectors n.lt_succ_self a) (h ▸ rotate_vectors (closedWord_vectors hω hd))) _
  -- the words `t i` are rotations of each other
  have h1 (i : ℕ) (hi : i < n) : turn n (t (i + 1)) = t i := by
    have h2 : rotate n (contractAt (0 :: (List.range' 1 n).eraseIdx i) Ω) =
        (-1 : ℂ) ^ (n + 1) • contractAt ((List.range' 0 (n + 1)).eraseIdx i) Ω := by
      refine (momentumHom_contractAt _ (rotate_isVector n) (s := fun j => if j = 0 then n else j - 1) (fun j _ => funext fun a => ?_)
        Ω).trans ?_
      · split <;> rfl
      · have h3 : ((List.range' 1 n).eraseIdx i).map (fun j => if j = 0 then n else j - 1) = (List.range' 0 n).eraseIdx i := by
          rw [← List.eraseIdx_map, ← map_range'_pred]
          exact congrArg (List.eraseIdx · i) (List.map_congr_left fun j hj => ite_eq_right (by have := (List.mem_range'_1.mp hj).1; omega))
        have h4 : ((List.range' 0 n).eraseIdx i).length + 2 = n + 1 := by
          rw [List.length_eraseIdx_of_lt (by simpa using hi), List.length_range']; omega
        have h5 := contract_contractAt (isVector_mom n) ((List.range' 0 n).eraseIdx i) Ω
        rw [List.map_cons, h3, ite_eq_left rfl, hl, List.eraseIdx_append_of_lt_length (by simpa using hi), contractAt_append, ← h4, pow_add,
          neg_one_sq, mul_one]
        exact (congrArg _ (rotate_unshear hω)).trans h5
    have h3 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (i + 1) * (-1 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ i := by
      rw [← pow_add, ← pow_add, show n + (i + 1) + (n + 1) = 2 * (n + 1) + i by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    change (-1 : ℂ) ^ n • rotate n ((-1 : ℂ) ^ (i + 1) • (mom (i + 1) a * contractAt (0 :: (List.range' 1 n).eraseIdx i) Ω)) = _
    rw [map_smul, map_mul, rotate_succ, h2, mul_smul_comm, smul_smul, smul_smul, h3]
  -- the contractions of `θ_a Ω` with all letters
  have h2 := contractAt_form_mul a Ω (List.range' 0 (n + 1))
  have h3 : contractAt (List.range' 0 (n + 1)) Ω = 0 := contract_of_momentum _ (vectors_momentum (closedWord_vectors hω hd))
  have h4 : contractAt (List.range' 0 (n + 1)) (form a * Ω) = (-1 : ℂ) ^ n • closedWord n (contract (mom 0) (form a * ω)) := by
    rw [closedWord_contract, map_mul (unshear n), unshear_form]
    exact (contract_contractAt (isVector_mom 0) _ _).trans (by rw [List.length_range'])
  rw [h3, h4, mul_zero, zero_sub, List.length_range', smul_smul, pow_succ, mul_neg_one, neg_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    neg_one_smul, neg_inj] at h2
  rw [h2]
  refine Eq.trans (congrArg (average n) (one_smul ℂ _).symm) ((average_orbit ht h1).trans (Finset.sum_congr rfl fun i hi => ?_))
  rw [show (List.range' 0 (n + 1)).getD i 0 = i by simp [Finset.mem_range.mp hi]]

/-- **The homotopy for words, multiplied by** `y_0^a`, **and summed over the rotations.** -/
def markedContraction (n : ℕ) (a : Fin H) : Module.End ℂ (Cochain H) :=
  average n ∘ₗ LinearMap.mulLeft ℂ (mom 0 a) ∘ₗ wordHomotopy n

theorem markedContraction_apply (n : ℕ) (a : Fin H) (X : Cochain H) :
    markedContraction n a X = average n (mom 0 a * wordHomotopy n X) := rfl

/-- **The homotopy formula** `b A_a K + A_a K b = A_a - ω ι_P θ_a ε`, for all words. -/
theorem markedContraction_homotopy (n : ℕ) (a : Fin H) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 2))) :
    cyclicD n (markedContraction n a X) + markedContraction (n + 1) a (cyclicD (n + 1) X) =
      average (n + 1) (mom 0 a * X) - closedWord (n + 1) (contract (mom 0) (form a * wordClass (n + 1) X)) := by
  rw [markedContraction_apply, markedContraction_apply, cyclicD_average_mul n a (wordHomotopy_vectors n hX), ← map_add, ← mul_add,
    wordHomotopy_homotopy n hX, mul_sub, map_sub, average_mul_closedWord a (wordClass_upto hX) (wordClass_homogeneous hX)]

/-! ### The derivative in the first letter -/

/-- **The derivative in a component of the first letter** `y_0`. For forms this is the derivative in the total momentum. -/
def startDeriv (a : Fin H) : Module.End ℂ (Cochain H) := partialDeriv (.mom 0 a)

theorem startDeriv_mom (a : Fin H) (j : ℕ) (b : Fin H) : startDeriv a (mom j b) = if j = 0 ∧ b = a then 1 else 0 :=
  (partialDeriv_letter _ _).trans (if_congr (by simp) rfl rfl)

theorem startDeriv_form (a b : Fin H) : startDeriv a (form (H := H) b) = 0 := partialDeriv_ne (by simp)

theorem startDeriv_laterSum (a : Fin H) (n : ℕ) (b : Fin H) : startDeriv a (laterSum n b) = 0 := by
  rw [laterSum, map_sum]
  exact Finset.sum_eq_zero fun j _ => by simp [startDeriv_mom]

/-- **Substitutions of vectors** commute with the derivative in the first letter `y_0`, if `y_0` occurs only in the value of `y_0`, and
there with the coefficient one. -/
theorem startDeriv_hom {f : ℕ → Fin H → Cochain H} (hf : ∀ j a, f j a ∈ parts _ 0)
    (h0 : ∀ a b, startDeriv a (f 0 b) = if b = a then 1 else 0) (h1 : ∀ j a b, startDeriv a (f (j + 1) b) = 0) (a : Fin H) (X : Cochain H) :
    startDeriv a (momentumHom f hf X) = momentumHom f hf (startDeriv a X) := by
  refine partialDeriv_hom_letters (p := ChainLetter.parity) (momentumHom_mem hf) (P := fun _ => True) rfl (fun x _ => ?_)
    (Rule.mem_lettersIn_true X)
  match x with
  | .form b => exact ((congrArg _ (momentumHom_form hf b)).trans (startDeriv_form a b)).trans (ite_eq_right (by simp)).symm
  | .mom 0 b => exact ((congrArg _ (momentumHom_mom hf 0 b)).trans (h0 a b)).trans (if_congr (by simp) rfl rfl)
  | .mom (j + 1) b => exact ((congrArg _ (momentumHom_mom hf (j + 1) b)).trans (h1 j a b)).trans (ite_eq_right (by simp)).symm

theorem startDeriv_merge (a : Fin H) (i : ℕ) (X : Cochain H) : startDeriv a (merge i X) = merge i (startDeriv a X) :=
  startDeriv_hom _ (fun a b => by split_ifs <;> simp [startDeriv_mom] <;> omega)
    (fun j a b => by split_ifs <;> simp [startDeriv_mom]; omega) a X

theorem startDeriv_wrap (a : Fin H) (m : ℕ) (X : Cochain H) : startDeriv a (wrap (m + 1) X) = wrap (m + 1) (startDeriv a X) :=
  startDeriv_hom _ (fun a b => by simp [startDeriv_mom]) (fun j a b => by simp [startDeriv_mom]) a X

theorem startDeriv_shear (a : Fin H) (n : ℕ) (X : Cochain H) : startDeriv a (shear n X) = shear n (startDeriv a X) :=
  startDeriv_hom _ (fun a b => by simp [startDeriv_mom, startDeriv_laterSum]) (fun j a b => by simp [startDeriv_mom]) a X

theorem startDeriv_unshear (a : Fin H) (n : ℕ) (X : Cochain H) : startDeriv a (unshear n X) = unshear n (startDeriv a X) :=
  startDeriv_hom _ (fun a b => by simp [startDeriv_mom, startDeriv_laterSum]) (fun j a b => by simp [startDeriv_mom]) a X

theorem startDeriv_zeroPoint (a : Fin H) (X : Cochain H) : startDeriv a (zeroPoint X) = zeroPoint (startDeriv a X) :=
  startDeriv_hom _ (fun a b => by simp [startDeriv_mom]) (fun j a b => by
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    split_ifs <;> simp [startDeriv_mom]
    omega) a X

theorem startDeriv_exteriorD (a : Fin H) (X : Cochain H) : startDeriv a (exteriorD X) = exteriorD (startDeriv a X) := by
  have h : startDeriv a (exteriorD X) = sign (0 * 1) • exteriorD (startDeriv a X) :=
    Rule.partialDeriv_derivation (x := ChainLetter.mom 0 a) (hW := pointForm_mem) (fun x => by
      cases x with
      | mom j b =>
        change startDeriv a (if j = 1 then form b else 0) = 0
        split_ifs
        exacts [startDeriv_form a b, map_zero _]
      | form b => exact map_zero _) X
  rwa [zero_mul, sign_zero, one_smul] at h

theorem startDeriv_contract (a : Fin H) (j : ℕ) (X : Cochain H) :
    startDeriv a (contract (mom (j + 1)) X) = contract (mom (j + 1)) (startDeriv a X) := by
  rw [contract_apply, contract_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : startDeriv a (mom (j + 1) b * partialDeriv (.form b) X) =
      startDeriv a (mom (j + 1) b) * partialDeriv (.form b) X + mom (j + 1) b * startDeriv a (partialDeriv (.form b) X) :=
    partialDeriv_even_mul _ (mom_mem (j + 1) b) _
  have h2 : startDeriv a (partialDeriv (.form b) X) = sign (0 * 1) • partialDeriv (.form b) (startDeriv a X) := partialDeriv_exchange _ _ X
  rw [h1, h2, startDeriv_mom, ite_eq_right (by simp), zero_mul, zero_add, zero_mul, sign_zero, one_smul]

/-- **The derivative in the first letter commutes with the products of neighbours.** -/
theorem startDeriv_cyclicD (a : Fin H) (n : ℕ) (X : Cochain H) : startDeriv a (cyclicD n X) = cyclicD n (startDeriv a X) := by
  simp only [cyclicD_apply, openD_apply, map_add, map_sum, map_smul, startDeriv_merge, startDeriv_wrap]

/-- **The derivative in the total momentum commutes with the words of forms.** -/
theorem startDeriv_closedWord (a : Fin H) (n : ℕ) (ω : Cochain H) : startDeriv a (closedWord n ω) = closedWord n (startDeriv a ω) := by
  rw [closedWord_apply, contractAt_comm (fun j hj X => ?_), startDeriv_unshear, closedWord_apply]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (List.mem_range'_1.mp hj).1
  exact startDeriv_contract a i X

/-- **The derivative in the first letter and the form of a word.** -/
theorem startDeriv_wordClass (a : Fin H) (n : ℕ) (X : Cochain H) : startDeriv a (wordClass n X) = wordClass n (startDeriv a X) := by
  rw [wordClass_apply, map_smul, cochainClass_comm (startDeriv_zeroPoint a) (startDeriv_exteriorD a), startDeriv_shear, wordClass_apply]

end HTProof.Graded

end

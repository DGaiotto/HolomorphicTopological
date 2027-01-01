module

public import BCOV.Recursion.ClosedForms
public import BCOV.Recursion.TraceWords
public import BCOV.UniversalGradings

/-!
# The leading differential on forms and cyclic words

The generators of the universal algebra are the closed fields and the traces of words. They are written as the polynomials of
`HTProof.Contraction.Algebra.GeneratorComplex`: forms in one momentum for the closed fields with a fixed number of descendants, and
cyclic words for the traces (`toUniv`). With the normalizations `genFactor` and `wordFactor` the leading differential `dCL_Alg lam` of
the master equation acts on them as follows:

* a closed field with `l + 1` descendants goes to the contraction of its form with the momentum (`dCL_toUniv_form_succ`),
* a closed field without descendants goes to the words of this contraction (`dCL_toUniv_form_zero`); this is the coupling to the disks,
* a cyclic word goes to the products of neighbours (`dCL_toUniv_word`); this is the Chern–Simons differential.
-/

@[expose] public section
noncomputable section

namespace BCOV.Recursion

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg
open HTProof.Graded (Cochain ChainLetter mom form lettersIn even_mul_comm average openD cyclicD cyclicSpace partialDeriv contract
  closedWord unshear formPart formToWord formDegree Generator generatorSpace totalMomentum)
open scoped Classical

/-! ### The normalization -/

/-- The normalization of the traces of words with `n + 1` letters. -/
def wordFactor (lam : ℂ) (n : ℕ) : ℂ := -lam * (-1) ^ n * ((n + 1 : ℕ) : ℂ)⁻¹

theorem wordFactor_ne_zero {lam : ℂ} (hlam : lam ≠ 0) (n : ℕ) : wordFactor lam n ≠ 0 :=
  mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hlam) (pow_ne_zero _ (by norm_num))) (inv_ne_zero (Nat.cast_ne_zero.mpr n.succ_ne_zero))

/-- **The element of the universal algebra** of a polynomial for a generator: a form in the total momentum for the closed fields with `l`
descendants, and a cyclic word with `n + 1` letters. -/
def toUniv (lam : ℂ) : Generator → Cochain 3 →ₗ[ℂ] UnivAlg
  | .form l => toGen l ∘ₗ ofForm
  | .word n => wordFactor lam n • ofWord n

theorem toUniv_form (lam : ℂ) (l : ℕ) (Z : Cochain 3) : toUniv lam (.form l) Z = toGen l (ofForm Z) := rfl

theorem toUniv_word (lam : ℂ) (n : ℕ) (Z : Cochain 3) : toUniv lam (.word n) Z = wordFactor lam n • ofWord n Z := rfl

/-! ### Derivatives -/

/-- **The derivatives are the products with the total momentum.** -/
theorem derivUniv_toUniv (lam : ℂ) (a : Fin 3) (g : Generator) {Z : Cochain 3} (hZ : Z ∈ generatorSpace g) :
    derivUniv a (toUniv lam g Z) = toUniv lam g (totalMomentum g a * Z) := by
  cases g with
  | form l =>
    change _ = toGen l (ofForm (mom 0 a * Z))
    rw [toUniv_form, derivUniv_toGen, ofForm_mom]
  | word n => rw [toUniv_word, toUniv_word, map_smul, derivUniv_ofWord a hZ.1]

/-! ### Words -/

private theorem univTDivAlg_univTrace' (w : List (Fin 3 → ℕ)) : univTDivAlg (univTrace w) = 0 := by
  unfold univTrace
  split
  · exact map_zero _
  · rw [map_smul, univTDivAlg_trace, smul_zero]

private theorem univDisk1ClosedDerivAlg_univTrace' (w : List (Fin 3 → ℕ)) : univDisk1ClosedDerivAlg (univTrace w) = 0 := by
  unfold univTrace
  split
  · exact map_zero _
  · rw [map_smul, univDisk1ClosedDerivAlg_trace, smul_zero]

theorem univTDivAlg_ofWord (n : ℕ) (Z : Cochain 3) : univTDivAlg (ofWord n Z) = 0 := by
  have h : univTDivAlg ∘ₗ traceMv n = 0 := (MvPolynomial.basisMonomials (ℕ × Fin 3) ℂ).ext fun m => by
    rw [LinearMap.comp_apply, traceMv, Module.Basis.constr_basis, univTDivAlg_univTrace']; rfl
  exact LinearMap.congr_fun h (toMv Z)

theorem univDisk1ClosedDerivAlg_ofWord (n : ℕ) (Z : Cochain 3) : univDisk1ClosedDerivAlg (ofWord n Z) = 0 := by
  have h : univDisk1ClosedDerivAlg ∘ₗ traceMv n = 0 := (MvPolynomial.basisMonomials (ℕ × Fin 3) ℂ).ext fun m => by
    rw [LinearMap.comp_apply, traceMv, Module.Basis.constr_basis, univDisk1ClosedDerivAlg_univTrace']; rfl
  exact LinearMap.congr_fun h (toMv Z)

/-- **The leading differential of a cyclic word** is the sum of the products of neighbours. -/
theorem dCL_toUniv_word (lam : ℂ) (n : ℕ) {Z : Cochain 3} (hZ : Z ∈ cyclicSpace n) :
    dCL_Alg lam (toUniv lam (.word n) Z) = toUniv lam (.word (n + 1)) (cyclicD n Z) := by
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  have h2 : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h3 : ((n + 1 : ℕ) : ℂ) • cyclicD n Z = average (n + 1) (openD n Z) := by
    rw [← HTProof.Graded.cyclicD_average hZ.1, HTProof.Graded.average_of_turn hZ.2, map_smul]
  have h4 : ((n + 1 : ℕ) : ℂ) • ofWord (n + 1) (cyclicD n Z) = ((n + 1 + 1 : ℕ) : ℂ) • ofWord (n + 1) (openD n Z) := by
    rw [← map_smul, h3, ofWord_average (HTProof.Graded.openD_vectors hZ.1)]
  rw [toUniv_word, toUniv_word, map_smul, dCL_Alg, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, univTDivAlg_ofWord,
    univDisk1ClosedDerivAlg_ofWord, smul_zero, add_zero, zero_add, univHcsDerivAlg_ofWord hZ.1]
  have h5 : ofWord (n + 1) (cyclicD n Z) = (((n + 1 : ℕ) : ℂ)⁻¹ * ((n + 1 + 1 : ℕ) : ℂ)) • ofWord (n + 1) (openD n Z) := by
    rw [mul_smul, ← h4, inv_smul_smul₀ h1]
  rw [h5, smul_smul, smul_neg, ← neg_smul]
  congr 1
  unfold wordFactor
  rw [pow_succ]
  field_simp

/-! ### Closed fields with descendants -/

/-- **The leading differential of a closed field with descendants** is the contraction of its form with the momentum. -/
theorem dCL_toUniv_form_succ (lam : ℂ) (l : ℕ) (Z : Cochain 3) :
    dCL_Alg lam (toUniv lam (.form (l + 1)) Z) = toUniv lam (.form l) (contract (mom 0) Z) := by
  rw [toUniv_form, toUniv_form, dCL_Alg, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, univTDivAlg_toGen_succ,
    univHcsDerivAlg_toGen, univDisk1ClosedDerivAlg_toGen_succ, smul_zero, add_zero, add_zero, ofForm_contract]

/-! ### The coupling to the disks -/

theorem toMv_keep {m : ℕ} {Z : Cochain 3} (hZ : Z ∈ lettersIn _ (ChainLetter.Upto m)) :
    toMv (HTProof.Graded.keep _ (ChainLetter.VectorsUpto m) Z) = toMv Z := by
  refine HTProof.Graded.algHom_congr_letters (f := toMv.comp (HTProof.Graded.keep _ (ChainLetter.VectorsUpto m))) (g := toMv)
    (fun x hx => ?_) hZ
  match x with
  | .mom j a =>
    rw [AlgHom.comp_apply, HTProof.Graded.keep_var, ite_eq_left (show ChainLetter.VectorsUpto m (.mom j a) from ⟨hx, trivial⟩)]
  | .form a =>
    rw [AlgHom.comp_apply, HTProof.Graded.keep_var, ite_eq_right (show ¬ ChainLetter.VectorsUpto m (.form a) from fun h => h.2), map_zero]
    exact (toMv_form a).symm

/-- The derivatives of traces, for polynomials which may contain odd letters. -/
theorem ofWord_totalMomentum (a : Fin 3) {n : ℕ} {Z : Cochain 3} (hZ : Z ∈ lettersIn _ (ChainLetter.Upto (n + 1))) :
    ofWord n (totalMomentum (.word n) a * Z) = derivUniv a (ofWord n Z) := by
  have h := derivUniv_ofWord a (HTProof.Graded.keep_mem_lettersIn (ChainLetter.VectorsUpto (H := 3) (n + 1)) Z)
  rw [ofWord_apply n (HTProof.Graded.keep _ _ Z), toMv_keep hZ, ofWord_apply n (_ * _), map_mul, toMv_keep hZ, ← map_mul] at h
  exact h.symm

/-- The linear map which evaluates the scalar part of a form, a polynomial in the momentum, as a differential operator on `u`. -/
def scalarAt (u : UnivAlg) : ClosedSpan →ₗ[ℂ] UnivAlg := onSym fun I p => if I = Finset.univ then derivUnivIter p u else 0

theorem scalarAt_sym (u : UnivAlg) (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    scalarAt u (sym I p) = if I = Finset.univ then derivUnivIter p u else 0 := onSym_sym _ I p

theorem scalarAt_mulMom (u : UnivAlg) (a : Fin 3) (v : ClosedSpan) : scalarAt u (mulMom a v) = derivUniv a (scalarAt u v) := by
  refine LinearMap.congr_fun (f := scalarAt u ∘ₗ mulMom a) (g := derivUniv a ∘ₗ scalarAt u) (sym_ext fun I p => ?_) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mulMom_sym, scalarAt_sym, scalarAt_sym]
  split_ifs
  · rw [derivUnivIter_derivUniv]
  · rw [map_zero]

theorem scalarAt_mulForm (u : UnivAlg) (a : Fin 3) (v : ClosedSpan) : scalarAt u (mulForm a v) = 0 := by
  refine LinearMap.congr_fun (f := scalarAt u ∘ₗ mulForm a) (g := 0) (sym_ext fun I p => ?_) v
  rw [LinearMap.comp_apply, mulForm_sym, LinearMap.zero_apply]
  split_ifs
  · rw [map_smul, scalarAt_sym, ite_eq_right fun h => Finset.notMem_erase a I (by rw [h]; exact Finset.mem_univ a),
      smul_zero]
  · exact map_zero _

/-- **Words with the scalar part of a form in the total momentum.** -/
theorem ofWord_mul_unshear {n : ℕ} {U : Cochain 3} (hU : U ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) {Y : Cochain 3}
    (hY : Y ∈ lettersIn _ (ChainLetter.Upto 1)) : ofWord n (U * unshear n Y) = scalarAt (ofWord n U) (ofForm Y) := by
  have hU0 := HTProof.Graded.even_of_momentum (HTProof.Graded.vectors_momentum hU)
  induction hY using HTProof.Graded.lettersIn_induction with
  | one => rw [map_one, mul_one, ofForm_one, scalarAt_sym, ite_eq_left rfl, derivUnivIter_zero]
  | cons x hx Y hY ih =>
    match x with
    | .mom 0 a =>
      change ofWord n (U * unshear n (mom 0 a * Y)) = scalarAt (ofWord n U) (ofForm (mom 0 a * Y))
      have h1 : U * unshear n Y ∈ lettersIn _ (ChainLetter.Upto (H := 3) (n + 1)) :=
        Subalgebra.mul_mem _ (HTProof.Graded.vectors_upto hU) (HTProof.Graded.momentumHom_lettersIn _ (fun j hj b => by
          split
          · exact Subalgebra.add_mem _ (HTProof.Graded.mom_mem_upto n.succ_pos b)
              (HTProof.Graded.vectors_upto (HTProof.Graded.laterSum_vectors n b))
          · next h => exact (h (Nat.lt_one_iff.mp hj)).elim) hY)
      have h2 : U * unshear n (mom 0 a * Y) = totalMomentum (.word n) a * (U * unshear n Y) := by
        rw [map_mul, HTProof.Graded.unshear_zero, ← mul_assoc, even_mul_comm hU0, mul_assoc]; rfl
      rw [h2, ofForm_mom, scalarAt_mulMom, ← ih]
      exact ofWord_totalMomentum a h1
    | .form a =>
      change ofWord n (U * unshear n (form a * Y)) = scalarAt (ofWord n U) (ofForm (form a * Y))
      have h2 : toMv (U * unshear n (form a * Y)) = 0 := by
        rw [map_mul, map_mul, HTProof.Graded.unshear_form, map_mul, toMv_form, zero_mul, mul_zero]
      rw [ofForm_form, scalarAt_mulForm, ofWord_apply, h2, map_zero]
  | add Y Y' _ _ h h' => rw [map_add, mul_add, map_add, map_add, map_add, h, h']
  | smul z Y _ h => rw [map_smul, mul_smul_comm, map_smul, map_smul, map_smul, h]

/-- The odd letters are put to zero, so only forms of degree zero contribute. -/
theorem toMv_formDegree (Z : Cochain 3) : toMv (HTProof.Graded.degreePart formDegree 0 Z) = toMv Z := by
  refine LinearMap.congr_fun (f := toMv.toLinearMap ∘ₗ HTProof.Graded.degreePart formDegree 0) (g := toMv.toLinearMap)
    (HTProof.Graded.monomial_ext fun w => ?_) Z
  rw [LinearMap.comp_apply, HTProof.Graded.degreePart, HTProof.Graded.scaleTerms_prod, map_smul]
  split_ifs with h
  · rw [one_smul]
  · rw [zero_smul]
    change 0 = toMv _
    rw [map_list_prod]
    refine (List.prod_eq_zero ?_).symm
    obtain ⟨a, ha⟩ : ∃ a, ChainLetter.form a ∈ w := by
      by_contra h1
      push Not at h1
      refine h (List.sum_eq_zero fun d hd => ?_)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      match x with
      | .mom j a => rfl
      | .form a => exact (h1 a hx).elim
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, ha, rfl⟩, toMv_form a⟩

theorem ofWord_closedWord_formPart (n : ℕ) (Y : Cochain 3) : ofWord n (closedWord n (formPart n Y)) = ofWord n (closedWord n Y) := by
  have h1 : HTProof.Graded.ShiftsDegree formDegree formDegree 0 (unshear (H := 3) n).toLinearMap :=
    HTProof.Graded.momentumHom_degree _ (fun j a => by
      split
      · exact (HTProof.Graded.homogeneous_var (ChainLetter.mom 0 a)).add
          (.sum fun j _ => HTProof.Graded.homogeneous_var (ChainLetter.mom (j + 1) a))
      · exact HTProof.Graded.homogeneous_var (ChainLetter.mom j a)) fun _ => rfl
  have h2 : HTProof.Graded.ShiftsDegree formDegree formDegree (-(n : ℤ)) (closedWord (H := 3) n) :=
    ((HTProof.Graded.contractAt_degree (H := 3) (deg := formDegree) (e := -1) (fun _ _ => rfl) (List.range' 1 n)).comp h1).cast
      (by rw [List.length_range']; ring)
  have h3 := HTProof.Graded.degreePart_shift h2 (n : ℤ) Y
  rw [add_neg_cancel] at h3
  rw [formPart, ← h3, ofWord_apply, toMv_formDegree, ← ofWord_apply]

/-! The words of a form `Y` in the total momentum, with one, two and three letters. -/

theorem ofWord_closedWord_zero {Y : Cochain 3} (hY : Y ∈ lettersIn _ (ChainLetter.Upto 1)) :
    ofWord 0 (closedWord 0 Y) = scalarAt (univTrace [0]) (ofForm Y) := by
  have h1 : ofWord 0 1 = univTrace [0] := by
    rw [ofWord_apply, map_one, ← traceMv_wordPoly (n := 0) (w := [0]) rfl, wordPoly, wordPoly, letterPoly_zero, one_mul]
  have h2 := ofWord_mul_unshear (n := 0) (U := 1) (Subalgebra.one_mem _) hY
  rwa [one_mul, h1] at h2

theorem ofWord_closedWord_one {Y : Cochain 3} (hY : Y ∈ lettersIn _ (ChainLetter.Upto 1)) :
    ofWord 1 (closedWord 1 Y) = ∑ b, scalarAt (univTrace [0, Pi.single b 1]) (delForm b (ofForm Y)) := by
  have h1 (b : Fin 3) : ofWord 1 (mom 1 b) = univTrace [0, Pi.single b 1] := by
    rw [ofWord_apply, toMv_mom, ← traceMv_wordPoly (n := 1) (w := [0, Pi.single b 1]) rfl, wordPoly, wordPoly, wordPoly, letterPoly_zero,
      one_mul, mul_one]
    have h := X_mul_letterPoly 1 b 0
    rw [letterPoly_zero, mul_one, zero_add] at h
    rw [h]
  have h2 : closedWord 1 Y = ∑ b, mom 1 b * unshear 1 (partialDeriv (.form b) Y) := by
    rw [HTProof.Graded.closedWord_eq]
    change unshear 1 (contract (mom 1) Y) = _
    rw [HTProof.Graded.contract_apply, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_mul, HTProof.Graded.unshear_succ]
  rw [h2, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ofWord_mul_unshear (HTProof.Graded.mom_vectors (by omega) b) (HTProof.Graded.partialDeriv_mem_lettersIn _ hY), h1, ofForm_delForm]

theorem ofWord_closedWord_two {Y : Cochain 3} (hY : Y ∈ lettersIn _ (ChainLetter.Upto 1)) :
    ofWord 2 (closedWord 2 Y) = ∑ b, ∑ c, scalarAt (univTrace [0, Pi.single b 1, Pi.single c 1]) (delForm b (delForm c (ofForm Y))) := by
  have h1 (b c : Fin 3) : ofWord 2 (mom 1 b * mom 2 c) = univTrace [0, Pi.single b 1, Pi.single c 1] := by
    rw [ofWord_apply, map_mul, toMv_mom, toMv_mom, ← traceMv_wordPoly (n := 2) (w := [0, Pi.single b 1, Pi.single c 1]) rfl, wordPoly, wordPoly,
      wordPoly, wordPoly, letterPoly_zero, one_mul, mul_one]
    have h := X_mul_letterPoly 1 b 0
    have h' := X_mul_letterPoly 2 c 0
    rw [letterPoly_zero, mul_one, zero_add] at h h'
    rw [h, h']
  have h2 : closedWord 2 Y = ∑ b, ∑ c, (mom 1 b * mom 2 c) * unshear 2 (partialDeriv (.form b) (partialDeriv (.form c) Y)) := by
    rw [HTProof.Graded.closedWord_eq]
    change unshear 2 (contract (mom 1) (contract (mom 2) Y)) = _
    rw [HTProof.Graded.contract_apply, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [HTProof.Graded.contract_apply, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h3 : partialDeriv (.form b) (mom 2 c * partialDeriv (.form c) Y) = mom 2 c * partialDeriv (.form b) (partialDeriv (.form c) Y) := by
      refine (HTProof.Graded.partialDeriv_cons _ _ _).trans ?_
      rw [ite_eq_right (by simp), zero_mul, zero_add]
      change HTProof.Graded.sign (1 * 0) • _ = _
      rw [mul_zero, HTProof.Graded.sign_zero, one_smul]; rfl
    rw [h3, map_mul, map_mul, HTProof.Graded.unshear_succ, HTProof.Graded.unshear_succ, mul_assoc]
  rw [h2, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ofWord_mul_unshear (Subalgebra.mul_mem _ (HTProof.Graded.mom_vectors (by omega) b) (HTProof.Graded.mom_vectors (by omega) c))
    (HTProof.Graded.partialDeriv_mem_lettersIn _ (HTProof.Graded.partialDeriv_mem_lettersIn _ hY)), h1, ofForm_delForm, ofForm_delForm]

theorem derivUnivIter_comm (a : Fin 3) (p : Fin 3 → ℕ) (x : UnivAlg) :
    derivUnivIter p (derivUniv a x) = derivUniv a (derivUnivIter p x) := by
  have h (b : Fin 3) (n : ℕ) (y : UnivAlg) : linPow (derivUniv b) n (derivUniv a y) = derivUniv a (linPow (derivUniv b) n y) := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih => rw [linPow_succ_apply, ih, derivUniv_comm, ← linPow_succ_apply]
  simp only [derivUnivIter, LinearMap.comp_apply, h]

/-- The sign of two insertions if they give all components, and zero otherwise. -/
def discSign (J : Finset (Fin 3)) : List (Fin 3) → ℤ
  | [] => if J = Finset.univ then 1 else 0
  | a :: l => insertSignZ a J * discSign (insert a J) l

theorem scalarAt_delForm_sym (u : UnivAlg) (J : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    scalarAt u (sym J p) = (discSign J [] : ℂ) • derivUnivIter p u := by
  rw [scalarAt_sym, discSign]
  split_ifs
  · rw [Int.cast_one, one_smul]
  · rw [Int.cast_zero, zero_smul]

/-- The sign of a shuffle as an integer. -/
def shuffleSignZ (I J : Finset (Fin 3)) : ℤ :=
  if Disjoint I J ∧ I ∪ J = Finset.univ then (if inversions I J % 2 = 0 then 1 else -1) else 0

theorem shuffleSign_eq (I J : Finset (Fin 3)) : shuffleSign I J = (shuffleSignZ I J : ℂ) := by
  unfold shuffleSign shuffleSignZ
  split_ifs with h h1
  · rw [Int.cast_one]
    exact (Nat.even_iff.mpr h1).neg_one_pow
  · rw [Int.cast_neg, Int.cast_one]
    exact (Nat.odd_iff.mpr (by omega)).neg_one_pow
  · rw [Int.cast_zero]

theorem leviCivita_eq (a b c : Fin 3) : leviCivita a b c = (discSign ∅ [a, c, b] : ℂ) := by
  have h : ∀ a b c : Fin 3, discSign ∅ [a, c, b] = if a = 0 ∧ b = 1 ∧ c = 2 then 1 else if a = 1 ∧ b = 2 ∧ c = 0 then 1
      else if a = 2 ∧ b = 0 ∧ c = 1 then 1 else if a = 0 ∧ b = 2 ∧ c = 1 then -1 else if a = 2 ∧ b = 1 ∧ c = 0 then -1
      else if a = 1 ∧ b = 0 ∧ c = 2 then -1 else 0 := by decide
  rw [h, leviCivita]
  split_ifs <;> simp

/-- **The coupling of one closed field to the disks**, in terms of the signs of insertions. -/
theorem discCoupling (lam : ℂ) (J : Finset (Fin 3)) : (lam * genFactor J 0) • univDisk1ClosedGenZero J =
    ∑ a, derivUniv a (wordFactor lam 0 • (discSign J [a] : ℂ) • univTrace [0] +
      wordFactor lam 1 • ∑ b, (discSign J [a, b] : ℂ) • univTrace [0, Pi.single b 1] +
        wordFactor lam 2 • ∑ b, ∑ c, (discSign J [a, c, b] : ℂ) • univTrace [0, Pi.single b 1, Pi.single c 1]) := by
  have h0 : wordFactor lam 0 = -lam := by simp [wordFactor]
  have h1 : wordFactor lam 1 = lam * 2⁻¹ := by rw [wordFactor]; push_cast; ring
  have h2 : wordFactor lam 2 = -lam * 3⁻¹ := by rw [wordFactor]; push_cast; ring
  have f0 : ∀ (J : Finset (Fin 3)) (a : Fin 3), J.card = 2 → insertSignZ a J * shuffleSignZ ∅ (insert a J) = discSign J [a] := by decide
  have f1 : ∀ (J : Finset (Fin 3)) (a b : Fin 3), J.card = 1 → insertSignZ a J * shuffleSignZ {b} (insert a J) = discSign J [a, b] := by
    decide
  have g0 : ∀ (J : Finset (Fin 3)) (a : Fin 3), J.card ≠ 2 → discSign J [a] = 0 := by decide
  have g1 : ∀ (J : Finset (Fin 3)) (a b : Fin 3), J.card ≠ 1 → discSign J [a, b] = 0 := by decide
  have g2 : ∀ (J : Finset (Fin 3)) (a b c : Fin 3), J.card ≠ 0 → discSign J [a, b, c] = 0 := by decide
  rw [h0, h1, h2, univDisk1ClosedGenZero]
  split_ifs with c2 c1 c0
  · have h3 : genFactor J 0 = 1 := ite_eq_right fun h => by rw [h.1] at c2; simp at c2
    simp only [h3, mul_one, g1 J _ _ (by omega), g2 J _ _ _ (by omega), Int.cast_zero, zero_smul, Finset.sum_const_zero, smul_zero, add_zero,
      map_smul, smul_neg, Finset.smul_sum, neg_smul, map_neg, Finset.sum_neg_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
    rw [insertSign_eq, shuffleSign_eq, ← f0 J a c2, Int.cast_mul]
  · have h3 : genFactor J 0 = 1 := ite_eq_right fun h => by rw [h.1] at c1; simp at c1
    simp only [h3, mul_one, g0 J _ (by omega), g2 J _ _ _ (by omega), Int.cast_zero, zero_smul, Finset.sum_const_zero, smul_zero, add_zero,
      zero_add, map_smul, map_sum, mul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [insertSign_eq, shuffleSign_eq, ← f1 J a b c1, Int.cast_mul, mul_smul]
  · have hJ : J = ∅ := Finset.card_eq_zero.mp c0
    subst hJ
    have h3 : genFactor ∅ 0 = -2 := ite_eq_left ⟨rfl, rfl⟩
    simp only [h3, g0 ∅ _ (by simp), g1 ∅ _ _ (by simp), Int.cast_zero, zero_smul, Finset.sum_const_zero, smul_zero, zero_add, map_smul,
      map_sum, Finset.smul_sum, leviCivita_eq, smul_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ring
  · simp only [g0 J _ c2, g1 J _ _ c1, g2 J _ _ _ c0, Int.cast_zero, zero_smul, Finset.sum_const_zero, smul_zero, add_zero, map_zero]

/-- **The leading differential of a closed field without descendants** is the sum of the words of the contraction of its form with the
momentum. This is the coupling of the closed field to disks with one, two and three gauge fields. -/
theorem dCL_toUniv_form_zero (lam : ℂ) {Z : Cochain 3} (hZ : Z ∈ lettersIn _ (ChainLetter.Upto 1)) :
    dCL_Alg lam (toUniv lam (.form 0) Z) = ∑ n ∈ Finset.range 3, toUniv lam (.word n) (formToWord n Z) := by
  have hY := HTProof.Graded.contract_upto (H := 3) one_pos hZ
  have h0 (n : ℕ) : toUniv lam (.word n) (formToWord n Z) = wordFactor lam n • ofWord n (closedWord n (contract (mom 0) Z)) := by
    rw [toUniv_word]
    exact congrArg _ (ofWord_closedWord_formPart n _)
  have hL : dCL_Alg lam (toUniv lam (.form 0) Z) = lam • univDisk1ClosedDerivAlg (toGen 0 (ofForm Z)) := by
    rw [toUniv_form, dCL_Alg, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, univTDivAlg_toGen_zero, univHcsDerivAlg_toGen,
      add_zero, zero_add]
  rw [hL, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h0, h0,
    ofWord_closedWord_zero hY, ofWord_closedWord_one hY, ofWord_closedWord_two hY, ofForm_contract]
  generalize ofForm Z = v
  -- both sides are linear in the symbols of the form
  let A : ClosedSpan →ₗ[ℂ] UnivAlg := lam • univDisk1ClosedDerivAlg ∘ₗ toGen 0
  let B : ClosedSpan →ₗ[ℂ] UnivAlg := (wordFactor lam 0 • scalarAt (univTrace [0]) +
    wordFactor lam 1 • ∑ b, scalarAt (univTrace [0, Pi.single b 1]) ∘ₗ delForm b +
      wordFactor lam 2 • ∑ b, ∑ c, scalarAt (univTrace [0, Pi.single b 1, Pi.single c 1]) ∘ₗ delForm b ∘ₗ delForm c) ∘ₗ
        ∑ a, mulMom a ∘ₗ delForm a
  have h1 : A = B := sym_ext fun J p => by
    change lam • univDisk1ClosedDerivAlg (toGen 0 (sym J p)) = _
    rw [toGen_sym, map_smul, univDisk1ClosedDerivAlg_closed_zero, smul_smul, ← map_smul, discCoupling]
    simp only [B, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_sum, delForm_mulMom,
      scalarAt_mulMom, delForm_sym, map_smul, scalarAt_delForm_sym, derivUnivIter_comm, map_add, insertSign_eq, smul_smul, discSign,
      Int.cast_mul, Finset.smul_sum, Finset.sum_add_distrib]
    simp only [smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_)) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_)
    all_goals
      congr 1
      ring
  have h2 := LinearMap.congr_fun h1 v
  simpa only [A, B, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply] using h2

end BCOV.Recursion
end

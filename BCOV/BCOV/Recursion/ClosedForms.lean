module

public import BCOV.DiskDifferential
public import HTProof.Contraction.Algebra.FieldContraction

/-!
# Closed fields as differential forms

The closed fields `∂^p μ_(I, k)` with a fixed number `k` of descendants are written as forms with
polynomial coefficients in one momentum `P`: the symbol `(I, p)` is `P^p` times the product of the odd
letters `θ_a`, `a ∉ I`, up to a sign. In this way the operators of
`HTProof.Contraction.Algebra.FieldContraction` act on closed fields.

* `ClosedSpan` is the space of the linear combinations of the symbols. The product with `P_a`, the
  product with `θ_a` and the derivatives `∂/∂θ_a` and `∂/∂P_a` are `mulMom`, `mulForm`, `delForm` and
  `delMom`.
* `ofForm X` is the combination of symbols of the form `X`. It commutes with these operators.
* `toGen k` maps the symbol `(I, p)` to the generator `∂^p μ_(I, k)` of the universal algebra, with the
  factor `-2` for `I = ∅` and `k = 0`.
-/

@[expose] public section
noncomputable section

namespace BCOV.Recursion

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg
open HTProof.Graded (Cochain ChainLetter mom form partialDeriv derivAt lettersIn PolyField
  formContraction contract)
open scoped Classical

/-! ### Symbols -/

/-- **The symbols** `(I, p)`, which stand for `∂^p μ_I`, and their linear combinations. -/
abbrev ClosedSpan := (Finset (Fin 3) × (Fin 3 → ℕ)) →₀ ℂ

/-- The symbol `(I, p)`. -/
def sym (I : Finset (Fin 3)) (p : Fin 3 → ℕ) : ClosedSpan := Finsupp.single (I, p) 1

section Linear

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The linear map with the values `f I p` on the symbols. -/
def onSym (f : Finset (Fin 3) → (Fin 3 → ℕ) → M) : ClosedSpan →ₗ[ℂ] M :=
  Finsupp.linearCombination ℂ fun x => f x.1 x.2

theorem onSym_sym (f : Finset (Fin 3) → (Fin 3 → ℕ) → M) (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    onSym f (sym I p) = f I p := by
  rw [onSym, sym, Finsupp.linearCombination_single, one_smul]

/-- Linear maps are determined by their values on the symbols. -/
theorem sym_ext {A B : ClosedSpan →ₗ[ℂ] M} (h : ∀ I p, A (sym I p) = B (sym I p)) : A = B :=
  Finsupp.lhom_ext fun x z => by
    have h1 : Finsupp.single x z = z • sym x.1 x.2 := by rw [sym, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, h]

end Linear

/-! ### The operators -/

/-- The product with `P_a`. -/
def mulMom (a : Fin 3) : Module.End ℂ ClosedSpan := onSym fun I p => sym I (p + Pi.single a 1)

/-- The product with `θ_a`. -/
def mulForm (a : Fin 3) : Module.End ℂ ClosedSpan :=
  onSym fun I p => if a ∈ I then insertSign a (I.erase a) • sym (I.erase a) p else 0

/-- The derivative `∂/∂θ_a`. -/
def delForm (a : Fin 3) : Module.End ℂ ClosedSpan :=
  onSym fun I p => insertSign a I • sym (insert a I) p

/-- The derivative `∂/∂P_a`. -/
def delMom (a : Fin 3) : Module.End ℂ ClosedSpan :=
  onSym fun I p => (p a : ℂ) • sym I (p - Pi.single a 1)

theorem mulMom_sym (a : Fin 3) (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    mulMom a (sym I p) = sym I (p + Pi.single a 1) := onSym_sym _ I p

theorem mulForm_sym (a : Fin 3) (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    mulForm a (sym I p) = if a ∈ I then insertSign a (I.erase a) • sym (I.erase a) p else 0 :=
  onSym_sym _ I p

theorem delForm_sym (a : Fin 3) (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    delForm a (sym I p) = insertSign a I • sym (insert a I) p := onSym_sym _ I p

theorem delMom_sym (a : Fin 3) (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    delMom a (sym I p) = (p a : ℂ) • sym I (p - Pi.single a 1) := onSym_sym _ I p

/-- The sign of an insertion as an integer. -/
def insertSignZ (a : Fin 3) (I : Finset (Fin 3)) : ℤ :=
  if a ∈ I then 0 else if (I.filter (· < a)).card % 2 = 0 then 1 else -1

theorem insertSign_eq (a : Fin 3) (I : Finset (Fin 3)) : insertSign a I = (insertSignZ a I : ℂ) := by
  unfold insertSign insertSignZ
  split_ifs with h h1
  · rw [Int.cast_zero]
  · rw [Int.cast_one]
    exact (Nat.even_iff.mpr h1).neg_one_pow
  · rw [Int.cast_neg, Int.cast_one]
    exact (Nat.odd_iff.mpr (by omega)).neg_one_pow

theorem mulMom_comm (a b : Fin 3) (v : ClosedSpan) : mulMom a (mulMom b v) = mulMom b (mulMom a v) := by
  refine LinearMap.congr_fun (f := mulMom a ∘ₗ mulMom b) (g := mulMom b ∘ₗ mulMom a) (sym_ext fun I p => ?_) v
  simp only [LinearMap.comp_apply, mulMom_sym, add_right_comm]

theorem mulMom_mulForm (a b : Fin 3) (v : ClosedSpan) : mulMom a (mulForm b v) = mulForm b (mulMom a v) := by
  refine LinearMap.congr_fun (f := mulMom a ∘ₗ mulForm b) (g := mulForm b ∘ₗ mulMom a) (sym_ext fun I p => ?_) v
  simp only [LinearMap.comp_apply, mulMom_sym, mulForm_sym]
  split_ifs
  · rw [map_smul, mulMom_sym]
  · exact map_zero _

theorem mulForm_mulForm (a b : Fin 3) (v : ClosedSpan) : mulForm a (mulForm b v) = -mulForm b (mulForm a v) := by
  refine LinearMap.congr_fun (f := mulForm a ∘ₗ mulForm b) (g := -(mulForm b ∘ₗ mulForm a)) (sym_ext fun I p => ?_) v
  have h : ∀ (a b : Fin 3) (I : Finset (Fin 3)), a ∈ I → b ∈ I → a ≠ b →
      insertSignZ b (I.erase b) * insertSignZ a ((I.erase b).erase a) =
        -(insertSignZ a (I.erase a) * insertSignZ b ((I.erase b).erase a)) := by decide
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, mulForm_sym]
  by_cases hab : a = b
  · subst hab
    split_ifs with h1
    · rw [map_smul, mulForm_sym, ite_eq_right (Finset.notMem_erase a I), smul_zero, neg_zero]
    · rw [map_zero, neg_zero]
  · by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · rw [ite_eq_left ha, ite_eq_left hb, map_smul, map_smul, mulForm_sym, mulForm_sym,
        ite_eq_left (Finset.mem_erase.mpr ⟨hab, ha⟩), ite_eq_left (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩),
        smul_smul, smul_smul, Finset.erase_right_comm (a := a), ← neg_smul]
      congr 1
      simp only [insertSign_eq]
      exact_mod_cast h a b I ha hb hab
    · rw [ite_eq_right hb, ite_eq_left ha, map_zero, map_smul, mulForm_sym,
        ite_eq_right fun h1 => hb (Finset.mem_of_mem_erase h1), smul_zero, neg_zero]
    · rw [ite_eq_left hb, ite_eq_right ha, map_zero, map_smul, mulForm_sym,
        ite_eq_right fun h1 => ha (Finset.mem_of_mem_erase h1), smul_zero, neg_zero]
    · rw [ite_eq_right hb, ite_eq_right ha, map_zero, map_zero, neg_zero]

theorem delForm_mulMom (a b : Fin 3) (v : ClosedSpan) : delForm a (mulMom b v) = mulMom b (delForm a v) := by
  refine LinearMap.congr_fun (f := delForm a ∘ₗ mulMom b) (g := mulMom b ∘ₗ delForm a) (sym_ext fun I p => ?_) v
  simp only [LinearMap.comp_apply, mulMom_sym, delForm_sym, map_smul]

theorem delForm_mulForm (a b : Fin 3) (v : ClosedSpan) :
    delForm a (mulForm b v) = (if a = b then v else 0) - mulForm b (delForm a v) := by
  have h : ∀ (a b : Fin 3) (I : Finset (Fin 3)), a ∉ I → b ∈ I →
      insertSignZ b (I.erase b) * insertSignZ a (I.erase b) =
        -(insertSignZ a I * insertSignZ b ((insert a I).erase b)) := by decide
  have h0 : ∀ (b : Fin 3) (I : Finset (Fin 3)), b ∈ I → insertSignZ b (I.erase b) * insertSignZ b (I.erase b) = 1 := by decide
  have h1 : ∀ (b : Fin 3) (I : Finset (Fin 3)), b ∉ I → insertSignZ b I * insertSignZ b I = 1 := by decide
  have h2 : ∀ (b : Fin 3) (I : Finset (Fin 3)), b ∈ I → insertSignZ b I = 0 := by decide
  refine LinearMap.congr_fun (f := delForm a ∘ₗ mulForm b)
    (g := (if a = b then LinearMap.id else 0) - mulForm b ∘ₗ delForm a) (sym_ext fun I p => ?_) v |>.trans ?_
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, mulForm_sym, delForm_sym, map_smul]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, LinearMap.id_apply, ite_eq_left (Finset.mem_insert_self a I)]
      by_cases ha : a ∈ I
      · rw [ite_eq_left ha, map_smul, delForm_sym, smul_smul, Finset.insert_erase ha, insertSign_eq, insertSign_eq a I,
          h2 a I ha, Int.cast_zero, zero_smul, sub_zero]
        have h3 : ((insertSignZ a (I.erase a) : ℤ) : ℂ) * (insertSignZ a (I.erase a) : ℤ) = 1 := by exact_mod_cast h0 a I ha
        rw [h3, one_smul]
      · rw [ite_eq_right ha, map_zero, Finset.erase_insert ha, smul_smul, insertSign_eq]
        have h3 : ((insertSignZ a I : ℤ) : ℂ) * (insertSignZ a I : ℤ) = 1 := by exact_mod_cast h1 a I ha
        rw [h3, one_smul, sub_self]
    · rw [ite_eq_right hab, LinearMap.zero_apply, zero_sub]
      by_cases hb : b ∈ I
      · rw [ite_eq_left hb, map_smul, delForm_sym, ite_eq_left (Finset.mem_insert_of_mem hb), smul_smul, smul_smul, ← neg_smul,
          Finset.erase_insert_of_ne hab]
        by_cases ha : a ∈ I
        · rw [insertSign_eq a (I.erase b), h2 a (I.erase b) (Finset.mem_erase.mpr ⟨hab, ha⟩), insertSign_eq a I, h2 a I ha]
          simp
        · congr 1
          simp only [insertSign_eq]
          rw [← Finset.erase_insert_of_ne hab]
          exact_mod_cast h a b I ha hb
      · rw [ite_eq_right hb, map_zero, ite_eq_right fun h3 => hb ((Finset.mem_insert.mp h3).resolve_left (Ne.symm hab)),
          smul_zero, neg_zero]
  · rw [LinearMap.sub_apply]
    split_ifs <;> rfl

theorem delMom_mulMom (a b : Fin 3) (v : ClosedSpan) :
    delMom a (mulMom b v) = (if a = b then v else 0) + mulMom b (delMom a v) := by
  refine LinearMap.congr_fun (f := delMom a ∘ₗ mulMom b)
    (g := (if a = b then LinearMap.id else 0) + mulMom b ∘ₗ delMom a) (sym_ext fun I p => ?_) v |>.trans ?_
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, mulMom_sym, delMom_sym, map_smul]
    by_cases hab : a = b
    · subst hab
      have h1 : p + Pi.single a 1 - Pi.single a 1 = p := funext fun c => Nat.add_sub_cancel _ _
      rw [ite_eq_left rfl, LinearMap.id_apply, h1, Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul, add_comm]
      congr 1
      rcases Nat.eq_zero_or_pos (p a) with h | h
      · rw [h, Nat.cast_zero, zero_smul, zero_smul]
      · refine congrArg (fun q => (p a : ℂ) • sym I q) (funext fun c => ?_)
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
        split_ifs with hc
        · subst hc; omega
        · omega
    · rw [ite_eq_right hab, LinearMap.zero_apply, zero_add, Pi.add_apply, Pi.single_eq_of_ne hab, add_zero]
      congr 2
      funext c
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs with h1 h2 <;> omega
  · rw [LinearMap.add_apply]
    split_ifs <;> rfl

theorem delMom_mulForm (a b : Fin 3) (v : ClosedSpan) : delMom a (mulForm b v) = mulForm b (delMom a v) := by
  refine LinearMap.congr_fun (f := delMom a ∘ₗ mulForm b) (g := mulForm b ∘ₗ delMom a) (sym_ext fun I p => ?_) v
  simp only [LinearMap.comp_apply, mulForm_sym, delMom_sym, map_smul]
  split_ifs
  · rw [map_smul, delMom_sym, smul_comm]
  · rw [map_zero, smul_zero]

theorem delMom_comm (a b : Fin 3) : Commute (delMom a) (delMom b) := by
  refine sym_ext fun I p => ?_
  change delMom a (delMom b (sym I p)) = delMom b (delMom a (sym I p))
  have h1 : p - Pi.single b 1 - Pi.single a 1 = p - Pi.single a 1 - Pi.single b 1 := funext fun c => Nat.sub_right_comm _ _ _
  rw [delMom_sym, delMom_sym, map_smul, map_smul, delMom_sym, delMom_sym, smul_smul, smul_smul, h1]
  congr 1
  by_cases hab : a = b
  · rw [hab]
  · simp only [Pi.sub_apply, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne (Ne.symm hab), Nat.sub_zero, mul_comm]

/-! ### The symbols of a form -/

/-- **The action of the polynomials in the momentum and in the odd letters** on the symbols. The other vectors act as zero. -/
def closedAct : Cochain 3 →ₐ[ℂ] Module.End ℂ ClosedSpan :=
  HTProof.Graded.lift (fun
    | .mom j a => if j = 0 then mulMom a else 0
    | .form a => mulForm a) fun x y => by
      cases x with
      | mom j a =>
        cases y with
        | mom i b =>
          change _ = HTProof.Graded.sign (0 * 0) • _
          rw [zero_mul, HTProof.Graded.sign_zero, one_smul]
          dsimp only
          split_ifs
          · exact LinearMap.ext (mulMom_comm a b)
          all_goals simp only [zero_mul, mul_zero]
        | form b =>
          change _ = HTProof.Graded.sign (0 * 1) • _
          rw [zero_mul, HTProof.Graded.sign_zero, one_smul]
          dsimp only
          split_ifs
          · exact LinearMap.ext (mulMom_mulForm a b)
          · rw [zero_mul, mul_zero]
      | form a =>
        cases y with
        | mom i b =>
          change _ = HTProof.Graded.sign (1 * 0) • _
          rw [mul_zero, HTProof.Graded.sign_zero, one_smul]
          dsimp only
          split_ifs
          · exact LinearMap.ext fun v => (mulMom_mulForm b a v).symm
          · rw [zero_mul, mul_zero]
        | form b =>
          change _ = HTProof.Graded.sign (1 * 1) • _
          rw [mul_one, HTProof.Graded.sign_one, neg_one_smul]
          exact LinearMap.ext (mulForm_mulForm a b)

/-- **The symbols of a form**: its action on the symbol of the constant `1`. -/
def ofForm : Cochain 3 →ₗ[ℂ] ClosedSpan := LinearMap.applyₗ (sym Finset.univ 0) ∘ₗ closedAct.toLinearMap

theorem ofForm_apply (X : Cochain 3) : ofForm X = closedAct X (sym Finset.univ 0) := rfl

theorem ofForm_one : ofForm 1 = sym Finset.univ 0 := by rw [ofForm_apply, map_one]; rfl

theorem ofForm_mom (a : Fin 3) (X : Cochain 3) : ofForm (mom 0 a * X) = mulMom a (ofForm X) := by
  rw [ofForm_apply, map_mul]
  have h : closedAct (mom 0 a) = mulMom a := (HTProof.Graded.lift_var _ _).trans (ite_eq_left rfl)
  rw [h]; rfl

theorem ofForm_mom_succ (j : ℕ) (a : Fin 3) (X : Cochain 3) : ofForm (mom (j + 1) a * X) = 0 := by
  rw [ofForm_apply, map_mul]
  have h : closedAct (mom (j + 1) a) = 0 := (HTProof.Graded.lift_var _ _).trans (ite_eq_right (Nat.succ_ne_zero j))
  rw [h]; rfl

theorem ofForm_form (a : Fin 3) (X : Cochain 3) : ofForm (form a * X) = mulForm a (ofForm X) := by
  rw [ofForm_apply, map_mul]
  have h : closedAct (form a) = mulForm a := HTProof.Graded.lift_var _ _
  rw [h]; rfl

/-- Two linear maps on the polynomials agree if they agree on `1` and on products with a letter in front. -/
theorem cochain_ext {M : Type*} [AddCommGroup M] [Module ℂ M] {A B : Cochain 3 →ₗ[ℂ] M} (one : A 1 = B 1)
    (hmom : ∀ a X, A X = B X → A (mom 0 a * X) = B (mom 0 a * X)) (hsucc : ∀ j a X, A (mom (j + 1) a * X) = B (mom (j + 1) a * X))
    (hform : ∀ a X, A X = B X → A (form a * X) = B (form a * X)) : A = B :=
  HTProof.Graded.linearMap_ext one fun x X h => by
    match x with
    | .mom 0 a => exact hmom a X h
    | .mom (j + 1) a => exact hsucc j a X
    | .form a => exact hform a X h

theorem ofForm_delForm (a : Fin 3) (X : Cochain 3) : ofForm (partialDeriv (.form a) X) = delForm a (ofForm X) := by
  refine LinearMap.congr_fun (f := ofForm ∘ₗ partialDeriv (.form a)) (g := delForm a ∘ₗ ofForm)
    (cochain_ext ?_ (fun b X h => ?_) (fun j b X => ?_) fun b X h => ?_) X
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, HTProof.Graded.partialDeriv_one, map_zero, ofForm_one, delForm_sym]
    simp [insertSign]
  · simp only [LinearMap.comp_apply] at h ⊢
    have h1 : partialDeriv (.form a) (mom 0 b * X) = mom 0 b * partialDeriv (.form a) X := by
      refine (HTProof.Graded.partialDeriv_cons _ _ X).trans ?_
      rw [ite_eq_right (by simp), zero_mul, zero_add]
      change HTProof.Graded.sign (1 * 0) • _ = _
      rw [mul_zero, HTProof.Graded.sign_zero, one_smul]; rfl
    rw [h1, ofForm_mom, ofForm_mom, h, delForm_mulMom]
  · simp only [LinearMap.comp_apply]
    have h1 : partialDeriv (.form a) (mom (j + 1) b * X) = mom (j + 1) b * partialDeriv (.form a) X := by
      refine (HTProof.Graded.partialDeriv_cons _ _ X).trans ?_
      rw [ite_eq_right (by simp), zero_mul, zero_add]
      change HTProof.Graded.sign (1 * 0) • _ = _
      rw [mul_zero, HTProof.Graded.sign_zero, one_smul]; rfl
    rw [h1, ofForm_mom_succ, ofForm_mom_succ, map_zero]
  · simp only [LinearMap.comp_apply] at h ⊢
    have h1 : partialDeriv (.form a) (form b * X) = (if a = b then X else 0) - form b * partialDeriv (.form a) X := by
      refine (HTProof.Graded.partialDeriv_cons _ _ X).trans ?_
      change _ + HTProof.Graded.sign (1 * 1) • _ = _
      rw [mul_one, HTProof.Graded.sign_one, neg_one_smul, ← sub_eq_add_neg]
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]; rfl
      · rw [ite_eq_right (by simpa using Ne.symm hab), ite_eq_right hab, zero_mul]; rfl
    rw [h1, map_sub, ofForm_form, ofForm_form, h, delForm_mulForm]
    congr 1
    split_ifs
    · rfl
    · exact map_zero _

theorem ofForm_delMom (a : Fin 3) (X : Cochain 3) : ofForm (partialDeriv (.mom 0 a) X) = delMom a (ofForm X) := by
  have h0 (y : ChainLetter 3) (X : Cochain 3) : partialDeriv (.mom 0 a) (HTProof.Graded.var _ y * X) =
      (if y = .mom 0 a then X else 0) + HTProof.Graded.var _ y * partialDeriv (.mom 0 a) X := by
    refine (HTProof.Graded.partialDeriv_cons _ _ X).trans ?_
    change _ + HTProof.Graded.sign (0 * _) • _ = _
    rw [zero_mul, HTProof.Graded.sign_zero, one_smul, ite_mul, one_mul, zero_mul]
  refine LinearMap.congr_fun (f := ofForm ∘ₗ partialDeriv (.mom 0 a)) (g := delMom a ∘ₗ ofForm)
    (cochain_ext ?_ (fun b X h => ?_) (fun j b X => ?_) fun b X h => ?_) X
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, HTProof.Graded.partialDeriv_one, map_zero, ofForm_one, delMom_sym]
    simp
  · simp only [LinearMap.comp_apply] at h ⊢
    have h1 : partialDeriv (.mom 0 a) (mom 0 b * X) = (if a = b then X else 0) + mom 0 b * partialDeriv (.mom 0 a) X := by
      refine (h0 _ X).trans ?_
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
      · rw [ite_eq_right (by simpa using Ne.symm hab), ite_eq_right hab]; rfl
    rw [h1, map_add, ofForm_mom, ofForm_mom, h, delMom_mulMom]
    congr 1
    split_ifs
    · rfl
    · exact map_zero _
  · simp only [LinearMap.comp_apply]
    have h1 : partialDeriv (.mom 0 a) (mom (j + 1) b * X) = mom (j + 1) b * partialDeriv (.mom 0 a) X := by
      refine (h0 _ X).trans ?_
      rw [ite_eq_right (by simp), zero_add]; rfl
    rw [h1, ofForm_mom_succ, ofForm_mom_succ, map_zero]
  · simp only [LinearMap.comp_apply] at h ⊢
    have h1 : partialDeriv (.mom 0 a) (form b * X) = form b * partialDeriv (.mom 0 a) X := by
      refine (h0 _ X).trans ?_
      rw [ite_eq_right (by simp), zero_add]; rfl
    rw [h1, ofForm_form, ofForm_form, h, delMom_mulForm]

/-- The polynomials in the derivatives `∂/∂P_a`. -/
def delPoly : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Module.End ℂ ClosedSpan := HTProof.Graded.commutingPolynomial delMom_comm

theorem ofForm_derivAt (f : MvPolynomial (Fin 3) ℂ) (X : Cochain 3) : ofForm (derivAt 0 f X) = delPoly f (ofForm X) := by
  induction f using MvPolynomial.induction_on generalizing X with
  | C z =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact map_smul ofForm z X
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | mul_X f a hf =>
    rw [HTProof.Graded.derivAt_mul_X, hf, ofForm_delMom]
    exact (HTProof.Graded.commutingPolynomial_mul_X delMom_comm f a _).symm

/-! ### Contractions of closed fields with vector fields -/

/-- **The contraction of the closed fields with a vector field** `v`: `∑_a θ_a v_a(∂/∂P)`. -/
def closedContraction (v : PolyField 3) : Module.End ℂ ClosedSpan := ∑ a, mulForm a ∘ₗ delPoly (v a)

theorem closedContraction_apply (v : PolyField 3) (x : ClosedSpan) :
    closedContraction v x = ∑ a, mulForm a (delPoly (v a) x) := LinearMap.sum_apply _ _ _

theorem ofForm_formContraction (v : PolyField 3) (X : Cochain 3) :
    ofForm (formContraction v X) = closedContraction v (ofForm X) := by
  rw [formContraction, HTProof.Graded.fieldSum_apply, map_sum, closedContraction_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [LinearMap.mulLeft_apply, ofForm_form, ofForm_derivAt]

theorem ofForm_contract (X : Cochain 3) : ofForm (contract (mom 0) X) = ∑ a, mulMom a (delForm a (ofForm X)) := by
  rw [HTProof.Graded.contract_apply, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [ofForm_mom, ofForm_delForm]

/-- **Every symbol is the symbol of a form.** -/
theorem exists_ofForm (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    ∃ X ∈ lettersIn ChainLetter.parity (ChainLetter.Upto (H := 3) 1), ofForm X = sym I p := by
  have hform (a : Fin 3) : form a ∈ lettersIn ChainLetter.parity (ChainLetter.Upto (H := 3) 1) :=
    HTProof.Graded.var_mem_lettersIn (x := ChainLetter.form a) trivial
  have h1 : ∀ n, ∀ I : Finset (Fin 3), Iᶜ.card = n →
      ∃ X ∈ lettersIn ChainLetter.parity (ChainLetter.Upto (H := 3) 1), ofForm X = sym I 0 := by
    intro n
    induction n with
    | zero =>
      intro I hI
      refine ⟨1, Subalgebra.one_mem _, ?_⟩
      rw [ofForm_one, show I = Finset.univ by simpa using Finset.card_eq_zero.mp hI]
    | succ n ih =>
      intro I hI
      obtain ⟨a, ha⟩ : ∃ a, a ∈ Iᶜ := Finset.card_pos.mp (by omega)
      have ha' : a ∉ I := Finset.mem_compl.mp ha
      obtain ⟨X, hX, h⟩ := ih (insert a I) (by rw [Finset.compl_insert, Finset.card_erase_of_mem ha]; omega)
      refine ⟨(insertSign a I)⁻¹ • (form a * X), Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (hform a) hX) _, ?_⟩
      have h2 : insertSign a I ≠ 0 := by
        rw [insertSign, ite_eq_right ha']
        exact pow_ne_zero _ (by norm_num)
      rw [map_smul, ofForm_form, h, mulForm_sym, ite_eq_left (Finset.mem_insert_self a I), Finset.erase_insert ha', smul_smul,
        inv_mul_cancel₀ h2, one_smul]
  obtain ⟨X, hX, h⟩ := h1 _ I rfl
  have h2 : ∀ n, ∀ q : Fin 3 → ℕ, ∑ a, q a = n →
      ∃ X ∈ lettersIn ChainLetter.parity (ChainLetter.Upto (H := 3) 1), ofForm X = sym I q := by
    intro n
    induction n with
    | zero =>
      intro q hq
      refine ⟨X, hX, ?_⟩
      rw [h, show q = 0 from funext fun a => Finset.sum_eq_zero_iff.mp hq a (Finset.mem_univ a)]
    | succ n ih =>
      intro q hq
      obtain ⟨a, ha⟩ : ∃ a, 0 < q a := by
        by_contra h3
        push Not at h3
        rw [Finset.sum_eq_zero fun a _ => Nat.le_zero.mp (h3 a)] at hq
        omega
      have h3 : q - Pi.single a 1 + Pi.single a 1 = q := funext fun c => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
        split_ifs with hc
        · subst hc; omega
        · omega
      obtain ⟨Y, hY, h4⟩ := ih (q - Pi.single a 1) (by
        have h5 := congrArg (fun r : Fin 3 → ℕ => ∑ c, r c) h3
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true] at h5
        omega)
      exact ⟨mom 0 a * Y, Subalgebra.mul_mem _ (HTProof.Graded.mom_mem_upto one_pos a) hY, by rw [ofForm_mom, h4, mulMom_sym, h3]⟩
  exact h2 _ p rfl

/-! ### Parity -/

/-- The symbol `(I, p)` has the parity of the number of odd letters, which is that of `|I| + 1`. -/
def flip : Module.End ℂ ClosedSpan := onSym fun I p => (-1 : ℂ) ^ (I.card + 1) • sym I p

theorem flip_sym (I : Finset (Fin 3)) (p : Fin 3 → ℕ) : flip (sym I p) = (-1 : ℂ) ^ (I.card + 1) • sym I p := onSym_sym _ I p

theorem ofForm_twist (X : Cochain 3) : ofForm (HTProof.Graded.twist _ 1 X) = flip (ofForm X) := by
  have hm (a : Fin 3) (v : ClosedSpan) : flip (mulMom a v) = mulMom a (flip v) := by
    refine LinearMap.congr_fun (f := flip ∘ₗ mulMom a) (g := mulMom a ∘ₗ flip) (sym_ext fun I p => ?_) v
    simp only [LinearMap.comp_apply, mulMom_sym, flip_sym, map_smul]
  have hf (a : Fin 3) (v : ClosedSpan) : flip (mulForm a v) = -mulForm a (flip v) := by
    refine LinearMap.congr_fun (f := flip ∘ₗ mulForm a) (g := -(mulForm a ∘ₗ flip)) (sym_ext fun I p => ?_) v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, mulForm_sym, flip_sym, map_smul]
    split_ifs with h
    · rw [map_smul, flip_sym, smul_comm, ← neg_smul, ← Finset.card_erase_add_one h, pow_succ (-1 : ℂ) ((I.erase a).card + 1)]
      congr 1
      ring
    · rw [map_zero, smul_zero, neg_zero]
  refine LinearMap.congr_fun (f := ofForm ∘ₗ (HTProof.Graded.twist ChainLetter.parity 1).toLinearMap) (g := flip ∘ₗ ofForm)
    (cochain_ext ?_ (fun a X h => ?_) (fun j a X => ?_) fun a X h => ?_) X
  · change ofForm (HTProof.Graded.twist _ 1 1) = flip (ofForm 1)
    rw [map_one, ofForm_one, flip_sym, Finset.card_univ, Fintype.card_fin, show (-1 : ℂ) ^ (3 + 1) = 1 by norm_num, one_smul]
  · change ofForm (HTProof.Graded.twist _ 1 X) = flip (ofForm X) at h
    change ofForm (HTProof.Graded.twist _ 1 (mom 0 a * X)) = flip (ofForm (mom 0 a * X))
    rw [map_mul, HTProof.Graded.twist_of_mem (HTProof.Graded.mom_mem 0 a), mul_zero, HTProof.Graded.sign_zero, one_smul, ofForm_mom, ofForm_mom,
      h, hm]
  · change ofForm (HTProof.Graded.twist _ 1 (mom (j + 1) a * X)) = flip (ofForm (mom (j + 1) a * X))
    rw [map_mul, HTProof.Graded.twist_of_mem (HTProof.Graded.mom_mem (j + 1) a), mul_zero, HTProof.Graded.sign_zero, one_smul, ofForm_mom_succ,
      ofForm_mom_succ, map_zero]
  · change ofForm (HTProof.Graded.twist _ 1 X) = flip (ofForm X) at h
    change ofForm (HTProof.Graded.twist _ 1 (form a * X)) = flip (ofForm (form a * X))
    rw [map_mul, HTProof.Graded.twist_of_mem (HTProof.Graded.form_mem a), mul_one, HTProof.Graded.sign_one, neg_one_smul, neg_mul, map_neg,
      ofForm_form, ofForm_form, h, hf]

/-! ### The generators of the universal algebra -/

/-- The normalization of the closed fields: `μ_(∅, 0)` has the factor `-2`, which belongs to its disk coupling. -/
def genFactor (I : Finset (Fin 3)) (k : ℕ) : ℂ := if I = ∅ ∧ k = 0 then -2 else 1

theorem genFactor_ne_zero (I : Finset (Fin 3)) (k : ℕ) : genFactor I k ≠ 0 := by
  unfold genFactor
  split_ifs <;> norm_num

theorem genFactor_succ (I : Finset (Fin 3)) (k : ℕ) : genFactor I (k + 1) = 1 := ite_eq_right fun h => Nat.succ_ne_zero k h.2

theorem genFactor_insert (a : Fin 3) (I : Finset (Fin 3)) (k : ℕ) : genFactor (insert a I) k = 1 :=
  ite_eq_right fun h => Finset.insert_ne_empty a I h.1

/-- **The closed fields of the universal algebra** with `k` descendants, for the symbols. -/
def toGen (k : ℕ) : ClosedSpan →ₗ[ℂ] UnivAlg := onSym fun I p => genFactor I k • univGen (.closed I k p)

theorem toGen_sym (k : ℕ) (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    toGen k (sym I p) = genFactor I k • univGen (.closed I k p) := onSym_sym _ I p

theorem toGen_succ_sym (k : ℕ) (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    toGen (k + 1) (sym I p) = univGen (.closed I (k + 1) p) := by rw [toGen_sym, genFactor_succ, one_smul]

theorem univGen_closed_eq (k : ℕ) (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    univGen (.closed I k p) = toGen k ((genFactor I k)⁻¹ • sym I p) := by
  rw [map_smul, toGen_sym, smul_smul, inv_mul_cancel₀ (genFactor_ne_zero I k), one_smul]

theorem derivUniv_toGen (a : Fin 3) (k : ℕ) (v : ClosedSpan) : derivUniv a (toGen k v) = toGen k (mulMom a v) := by
  refine LinearMap.congr_fun (f := derivUniv a ∘ₗ toGen k) (g := toGen k ∘ₗ mulMom a) (sym_ext fun I p => ?_) v
  simp only [LinearMap.comp_apply, toGen_sym, mulMom_sym, map_smul, derivUniv_closed]

theorem univTDivAlg_toGen_succ (k : ℕ) (v : ClosedSpan) :
    univTDivAlg (toGen (k + 1) v) = toGen k (∑ a, mulMom a (delForm a v)) := by
  refine LinearMap.congr_fun (f := univTDivAlg ∘ₗ toGen (k + 1)) (g := toGen k ∘ₗ ∑ a, mulMom a ∘ₗ delForm a)
    (sym_ext fun I p => ?_) v |>.trans ?_
  · simp only [LinearMap.comp_apply, LinearMap.sum_apply, toGen_succ_sym, univTDivAlg_closed_succ, delForm_sym, map_smul, map_sum,
      mulMom_sym, toGen_sym, genFactor_insert, one_smul]
  · simp only [LinearMap.comp_apply, LinearMap.sum_apply]

theorem univTDivAlg_toGen_zero (v : ClosedSpan) : univTDivAlg (toGen 0 v) = 0 := by
  refine LinearMap.congr_fun (f := univTDivAlg ∘ₗ toGen 0) (g := 0) (sym_ext fun I p => ?_) v
  rw [LinearMap.comp_apply, toGen_sym, map_smul, univTDivAlg_closed_zero, smul_zero]; rfl

theorem univHcsDerivAlg_toGen (k : ℕ) (v : ClosedSpan) : univHcsDerivAlg (toGen k v) = 0 := by
  refine LinearMap.congr_fun (f := univHcsDerivAlg ∘ₗ toGen k) (g := 0) (sym_ext fun I p => ?_) v
  rw [LinearMap.comp_apply, toGen_sym, map_smul, univHcsDerivAlg_closed, smul_zero]; rfl

theorem univDisk1ClosedDerivAlg_toGen_succ (k : ℕ) (v : ClosedSpan) : univDisk1ClosedDerivAlg (toGen (k + 1) v) = 0 := by
  refine LinearMap.congr_fun (f := univDisk1ClosedDerivAlg ∘ₗ toGen (k + 1)) (g := 0) (sym_ext fun I p => ?_) v
  rw [LinearMap.comp_apply, toGen_sym, map_smul, univDisk1ClosedDerivAlg_closed_succ, smul_zero]; rfl

theorem reflect_toGen (k : ℕ) (v : ClosedSpan) : reflectFields univOdd 0 (toGen k v) = -toGen k (flip v) := by
  refine LinearMap.congr_fun (f := (reflectFields univOdd 0).toLinearMap ∘ₗ toGen k) (g := -(toGen k ∘ₗ flip)) (sym_ext fun I p => ?_) v
  change reflectFields univOdd 0 (toGen k (sym I p)) = -toGen k (flip (sym I p))
  rw [toGen_sym, map_smul, flip_sym, map_smul, toGen_sym, univGen, reflect_jet, smul_comm, ← neg_smul]
  congr 1
  rw [pow_succ, mul_neg_one, neg_neg]
  unfold fieldSign univOdd
  rcases Nat.mod_two_eq_zero_or_one I.card with h | h
  · rw [(Nat.even_iff.mpr h).neg_one_pow]; simp [h]
  · rw [(Nat.odd_iff.mpr h).neg_one_pow]; simp [h]

end BCOV.Recursion
end

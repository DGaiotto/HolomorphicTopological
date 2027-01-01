module

public import HTProof.Contraction.Algebra.LetterIntegrals
public import HTProof.Contraction.Algebra.WordForms

/-!
# Forms and cyclic words as generators

Layer A. A **generator** is a form with `l` descendants, `form l`, or a cyclic word with `n + 1` letters, `word n`. The polynomials for a generator are the
polynomials in the total momentum and the odd letters, or the cyclic polynomials in `n + 1` vectors (`generatorSpace`).

The linear part of the gluing of words and forms has three pieces: the contraction of a form with the total momentum, the products of neighbours in
words, and the words of contracted forms. This file contains the properties of these pieces.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

/-! ### Matrices with finite rows -/

/-- **The generators**: forms with a number of descendants, and cyclic words with `n + 1` letters. -/
inductive Generator : Type
  /-- A form with `l` descendants. -/
  | form (l : ℕ)
  /-- A cyclic word with `n + 1` letters. -/
  | word (n : ℕ)

/-- **An operator on families** with one member for each generator, as a matrix with finite rows. -/
structure GeneratorMap (M : Type*) [AddCommGroup M] [Module ℂ M] where
  /-- The entries. -/
  entry (g g' : Generator) : Module.End ℂ M
  /-- The columns which contribute to a row. -/
  support (g : Generator) : Finset Generator
  /-- The other entries are zero. -/
  entry_eq_zero {g g' : Generator} (h : g' ∉ support g) : entry g g' = 0

namespace GeneratorMap

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The product of matrices. -/
def mul (A B : GeneratorMap M) : GeneratorMap M where
  entry g g'' := ∑ g' ∈ A.support g, A.entry g g' ∘ₗ B.entry g' g''
  support g := (A.support g).biUnion B.support
  entry_eq_zero {g g''} h := Finset.sum_eq_zero fun g' hg' => by
    rw [B.entry_eq_zero fun h' => h (Finset.mem_biUnion.mpr ⟨g', hg', h'⟩), LinearMap.comp_zero]

end GeneratorMap

/-! ### Forms of a given degree -/

variable {H : ℕ}

/-- The part of the form degree `n`. -/
def formPart (n : ℕ) : Module.End ℂ (Cochain H) := degreePart formDegree (n : ℤ)

theorem formPart_homogeneous (n : ℕ) (X : Cochain H) : IsHomogeneous formDegree (n : ℤ) (formPart n X) :=
  degreePart_homogeneous _ _ _

theorem formPart_of_homogeneous {n n' : ℕ} {X : Cochain H} (hX : IsHomogeneous formDegree (n : ℤ) X) :
    formPart n' X = if n = n' then X else 0 := by
  refine (hX fun e => if e = (n' : ℤ) then 1 else 0).trans ?_
  simp only [Nat.cast_inj, ite_smul, one_smul, zero_smul]

theorem formPart_upto (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto 1)) :
    formPart n X ∈ lettersIn _ (ChainLetter.Upto (H := H) 1) := scaleTerms_lettersIn _ _ hX

theorem contract_formPart (n : ℕ) (X : Cochain H) (h : contract (mom 0) X = 0) :
    contract (mom 0) (formPart n X) = 0 := by
  rw [formPart, ← degreePart_shift (contract_formDegree 0), h, map_zero]

theorem twist_word {L : Type*} {p : L → ZMod 2} (w : List L) :
    twist p 1 (w.map (var p)).prod = sign ((w.map p).sum) • (w.map (var p)).prod := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, map_one, List.map_nil, List.sum_nil, sign_zero, one_smul]
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [map_mul, ih, twist_var, one_mul, smul_mul_smul_comm, sign_add]

/-- **An odd letter which occurs twice** gives zero. -/
theorem odd_letter_mul_word {L : Type*} {p : L → ZMod 2} {y : L} (hy : p y = 1) {w : List L} (h : y ∈ w) :
    var p y * (w.map (var p)).prod = 0 := by
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem h
  rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, ← mul_assoc _ (var p y), mul_var, ← mul_assoc, ← mul_assoc,
    odd_mul_self (hy ▸ var_mem y), zero_mul, zero_mul]

/-- The form degree of a word is at most `H`, or the product is zero. -/
theorem word_formDegree_le (w : List (ChainLetter H)) :
    (w.map (var ChainLetter.parity)).prod = 0 ∨ (w.map formDegree).sum ≤ H := by
  suffices h : (w.map (var ChainLetter.parity)).prod = 0 ∨
      (w.map formDegree).sum = (Finset.univ.filter fun a => ChainLetter.form a ∈ w).card by
    refine h.imp id fun h => h.trans_le ?_
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin H)
  induction w with
  | nil => exact .inr (by simp)
  | cons x w ih =>
    rcases ih with ih | ih
    · exact .inl (by rw [List.map_cons, List.prod_cons, ih, mul_zero])
    · cases x with
      | mom j a => exact .inr (by simp [ih, formDegree])
      | form a =>
        by_cases h : .form a ∈ w
        · exact .inl (odd_letter_mul_word (p := ChainLetter.parity) rfl h)
        · refine .inr ?_
          have h1 : (Finset.univ.filter fun b => ChainLetter.form b ∈ .form a :: w) =
              insert a (Finset.univ.filter fun b => ChainLetter.form b ∈ w) := by ext b; simp
          rw [h1, Finset.card_insert_of_notMem (by simpa), List.map_cons, List.sum_cons, ih, Nat.cast_succ, add_comm]
          rfl

/-- **Forms of a degree greater than** `H` are zero. -/
theorem eq_zero_of_formDegree {n : ℕ} (hn : H < n) {X : Cochain H} (hX : IsHomogeneous formDegree (n : ℤ) X) :
    X = 0 := by
  have h1 : formPart n X = 0 := by
    refine LinearMap.congr_fun (f := formPart n) (g := 0) (monomial_ext fun w => ?_) X
    rw [formPart, degreePart, scaleTerms_prod, LinearMap.zero_apply]
    rcases word_formDegree_le w with h | h
    · rw [h, smul_zero]
    · rw [ite_eq_right (by omega), zero_smul]
  rwa [formPart_of_homogeneous hX, ite_eq_left rfl] at h1

/-- The parity of a form is its degree. -/
theorem parts_of_formDegree {n : ℕ} {X : Cochain H} (hX : IsHomogeneous formDegree (n : ℤ) X) :
    X ∈ parts _ (n : ZMod 2) := by
  have h : twist ChainLetter.parity 1 X = scaleTerms formDegree (fun d => sign (d : ZMod 2)) X := by
    refine LinearMap.congr_fun (f := (twist _ 1).toLinearMap) (monomial_ext fun w => ?_) X
    rw [scaleTerms_prod, AlgHom.toLinearMap_apply, twist_word]
    refine congrArg (sign · • _) ?_
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Int.cast_add, ih]
      cases x <;> simp [ChainLetter.parity, formDegree]
  rw [mem_parts, h, hX, Int.cast_natCast]

/-- **A form is the sum of its parts.** -/
theorem sum_formPart (X : Cochain H) : ∑ n ∈ Finset.range (H + 1), formPart n X = X := by
  refine (LinearMap.sum_apply _ _ _).symm.trans (LinearMap.congr_fun (f := ∑ n ∈ Finset.range (H + 1), formPart n)
    (g := LinearMap.id) (monomial_ext fun w => ?_) X)
  · rw [LinearMap.sum_apply, LinearMap.id_apply]
    simp only [formPart, degreePart, scaleTerms_prod]
    rw [← Finset.sum_smul]
    rcases word_formDegree_le w with h | h
    · rw [h, smul_zero]
    · have h1 := formDegree_nonneg w
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h1
      rw [hd]
      simp only [Nat.cast_inj]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega)), one_smul]

/-! ### The differential -/

/-- **The polynomials for a generator**: forms in one vector, or cyclic words. -/
def generatorSpace : Generator → Submodule ℂ (Cochain H)
  | .form _ => (lettersIn ChainLetter.parity (ChainLetter.Upto 1)).toSubmodule
  | .word n => cyclicSpace n

/-- The operator from a form without descendants to a word. -/
def formToWord (n : ℕ) : Module.End ℂ (Cochain H) := closedWord n ∘ₗ formPart n ∘ₗ contract (mom 0)

/-- The word of a contracted form. -/
theorem formToWord_mem (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto 1)) :
    formToWord n X ∈ cyclicSpace (H := H) n :=
  closedWord_mem (formPart_upto n (contract_upto one_pos hX)) (formPart_homogeneous n _)
    (contract_formPart n _ (contract_self (isVector_mom 0) X))

/-! ### Projections and degrees -/

/-- The other letters than `y_0` and the forms are zero. -/
def keepStart : Cochain H →ₐ[ℂ] Cochain H := keep _ (ChainLetter.Upto 1)

/-- The projection to the polynomials for a generator. -/
def generatorPart : Generator → Module.End ℂ (Cochain H)
  | .form _ => keepStart.toLinearMap
  | .word n => cyclicPart n

theorem generatorPart_mem (g : Generator) (X : Cochain H) : generatorPart g X ∈ generatorSpace g := by
  cases g with
  | form l => exact keep_mem_lettersIn _ X
  | word n => exact cyclicPart_mem n X

theorem generatorPart_of_mem {g : Generator} {X : Cochain H} (hX : X ∈ generatorSpace g) : generatorPart g X = X := by
  cases g with
  | form l => exact keep_of_mem hX
  | word n => exact cyclicPart_of_mem hX

/-! ### The total momentum -/

/-- **The total momentum** of a generator. -/
def totalMomentum : Generator → Fin H → Cochain H
  | .form _, a => mom 0 a
  | .word n, a => mom 0 a + laterSum n a

theorem average_totalMomentum (n : ℕ) (a : Fin H) (X : Cochain H) :
    average n (totalMomentum (.word n) a * X) = totalMomentum (.word n) a * average n X := by
  refine average_mul ?_ X
  change rotate n (mom 0 a + laterSum n a) = mom 0 a + laterSum n a
  rw [← unshear_zero]
  exact rotate_unshear (mom_mem_upto Nat.zero_lt_one a)

theorem generatorPart_momentum (g : Generator) (a : Fin H) (X : Cochain H) :
    generatorPart g (totalMomentum g a * X) = totalMomentum g a * generatorPart g X := by
  cases g with
  | form l => exact (map_mul keepStart _ _).trans (congrArg (· * _) (keep_of_mem (mom_mem_upto Nat.zero_lt_one a)))
  | word n =>
    have h : totalMomentum (.word n) a ∈ lettersIn _ (ChainLetter.VectorsUpto (H := H) (n + 1)) :=
      Subalgebra.add_mem _ (mom_vectors (Nat.succ_pos n) a) (laterSum_vectors n a)
    change ((n + 1 : ℕ) : ℂ)⁻¹ • average n (keep _ _ (_ * X)) = _ * (((n + 1 : ℕ) : ℂ)⁻¹ • average n (keep _ _ X))
    rw [map_mul, keep_of_mem h, average_totalMomentum, mul_smul_comm]

/-! ### Parities -/

/-- The parity of a slot: forms are attached to odd volumes, and the letters of a word have odd points. -/
def Generator.slotParity : Generator → ZMod 2
  | .form _ => 1
  | .word n => (n + 1 : ℕ)

end HTProof.Graded

end

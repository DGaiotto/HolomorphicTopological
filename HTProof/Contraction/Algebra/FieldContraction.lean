module

public import HTProof.Contraction.Algebra.ChainRule
public import HTProof.Contraction.Algebra.PolynomialFields
public import HTProof.Contraction.Algebra.WordCovariance

/-!
# Contractions with vector fields for one generator

Layer A. The differential `D` of the gluing of forms and words acts on families which consist of a form `X_l` in the total momentum `P` for each
number `l` of descendants, and of a cyclic word `f_n` with `n + 1` letters for each `n`. In the notation of `WordRotations.lean` the forms
of `D x` are `ι_P X_(l+1)`, and the words are `ω(ι_P X_0) + b f_(n-1)`. A vector field `v = ∑_a v_a ∂/∂x_a` on `ℂ^H` with polynomial
coefficients gives an operator `I(v)` in the opposite direction (`fieldContraction`). It maps

* a form `X` with `l` descendants to the form `∑_a θ_a v_a(∂/∂P) X` with `l + 1` descendants,
* a word `f` to the form `∑_a θ_a v_a(∂/∂P) ε f` without descendants, where `ε f` is the form of the word,
* a word `f` with `n + 2` letters to the word `∑_a A_a K v_a(∂/∂y_0) f` with `n + 1` letters, where `K` is the homotopy for words, and `A_a`
  is the sum over the rotations of the product with `y_0^a`.

**Cartan's formula**: `D I(v) + I(v) D` is the Lie derivative `L(v)` (`fieldLie`). On words `L(v)` is
`∑_(a, j) y_j^a v_a(∂/∂y_j)`, and on forms it is `∑_a P^a v_a(∂/∂P) + ∑_(a, b) θ_a (∂v_a/∂x_b)(∂/∂P) ∂/∂θ_b`. For the proof on words one
uses that the operators `v_a(∂/∂y_0)` commute with `b`, `ω` and `ε`. So the formula `b A_a K + A_a K b = A_a - ω ι_P θ_a ε` gives

  `b I(v) f + I(v) b f = ∑_a A_a v_a(∂/∂y_0) f - ω(ι_P X)`   with   `X = ∑_a θ_a v_a(∂/∂P) ε f`   (`wordContraction_homotopy`).

The form `X` is a part of `I(v) f`, and the differential maps it to `ω(ι_P X)`. In the sum over the rotations of a cyclic word `f` the first
letter runs through all letters, so `∑_a A_a v_a(∂/∂y_0) f = L(v) f` (`fieldLie_cyclic`).

**Further properties.**

* `I(v) P_b - P_b I(v) = I(∂v/∂x_b)`, where `P_b` is the product with a component of the total momentum (`fieldContraction_momentum`).
* The Lie derivative along `∂/∂x_a` is the product with `P_a` (`fieldLie_translation`), and along `x_c ∂/∂x_d` it is the derivation which
  belongs to the linear changes of the coordinates (`fieldLie_linear`). Along the Euler field it is the degree in all letters
  (`fieldLie_euler`).
* If a linear change of the coordinates maps `v` to `w`, then it maps `I(v)` to `I(w)` (`vectorChange_fieldContraction`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

open MvPolynomial (X)

variable {H : ℕ}

/-! ### The contraction and the Lie derivative -/

/-- **The contraction on forms**: `∑_a θ_a v_a(∂/∂P)`, where `P` is the total momentum. -/
def formContraction : PolyField H →ₗ[ℂ] Module.End ℂ (Cochain H) := fieldSum fun a => LinearMap.mulLeft ℂ (form a)

/-- **The contraction on words**, from `n + 2` to `n + 1` letters: `∑_a average (y_0^a K (v_a(∂/∂y_0) f))`, where `K` is the homotopy for
words. -/
def wordContraction (n : ℕ) : PolyField H →ₗ[ℂ] Module.End ℂ (Cochain H) := fieldSum (markedContraction n)

/-- The entries of the contraction for one generator, as linear functions of the vector field. -/
def contractionEntry : Generator → Generator → PolyField H →ₗ[ℂ] Module.End ℂ (Cochain H)
  | .form l, .form l' => if l = l' + 1 then formContraction else 0
  | .form l, .word n => if l = 0 ∧ n ≤ H then LinearMap.lcomp ℂ (Cochain H) (wordClass n) ∘ₗ formContraction else 0
  | .word _, .form _ => 0
  | .word n, .word n' => if n' = n + 1 then wordContraction n else 0

/-- **The contraction with a vector field** for one generator. It maps forms to forms with one more descendant, words to forms without
descendants, and words to words with one letter less. Only the words with `n ≤ H` contribute to the forms, because forms of a degree greater
than `H` are zero. -/
def fieldContraction (v : PolyField H) : GeneratorMap (Cochain H) where
  entry g g' := contractionEntry g g' v
  support
    | .form l => insert (.form (l - 1)) ((Finset.range (H + 1)).image .word)
    | .word n => {.word (n + 1)}
  entry_eq_zero {g g'} h := by
    suffices h1 : contractionEntry g g' = 0 by rw [h1, LinearMap.zero_apply]
    match g, g' with
    | .form l, .form l' => exact ite_eq_right fun h' => h (by subst h'; exact Finset.mem_insert_self (Generator.form l') _)
    | .form l, .word n =>
      exact ite_eq_right fun h' => h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
    | .word n, .form l => rfl
    | .word n, .word n' => exact ite_eq_right fun h' => h (by rw [h', Finset.mem_singleton])

/-- **The entries of the contraction**: a property of the entries holds for all entries if it holds for zero and for the three kinds of
entries which are not zero. -/
theorem contractionEntry_cases {C : Generator → Generator → (PolyField H →ₗ[ℂ] Module.End ℂ (Cochain H)) → Prop} (zero : ∀ g g', C g g' 0)
    (form : ∀ l, C (.form (l + 1)) (.form l) formContraction)
    (word_form : ∀ n, C (.form 0) (.word n) (LinearMap.lcomp ℂ (Cochain H) (wordClass n) ∘ₗ formContraction))
    (word : ∀ n, C (.word n) (.word (n + 1)) (wordContraction n)) (g g' : Generator) : C g g' (contractionEntry g g') := by
  match g, g' with
  | .word n, .form l => exact zero _ _
  | .form l, .form l' =>
    change C _ _ (if l = l' + 1 then formContraction else 0)
    split_ifs with h
    exacts [h ▸ form l', zero _ _]
  | .form l, .word n =>
    change C _ _ (if l = 0 ∧ n ≤ H then _ else 0)
    split_ifs with h
    exacts [h.1 ▸ word_form n, zero _ _]
  | .word n, .word n' =>
    change C _ _ (if n' = n + 1 then wordContraction n else 0)
    split_ifs with h
    exacts [h ▸ word n, zero _ _]

/-- **The Lie derivative** along a vector field for one generator: `∑_a P^a v_a(∂/∂P) + ∑_(a, b) θ_a (∂v_a/∂x_b)(∂/∂P) ∂/∂θ_b` on forms, and
`∑_(a, j) y_j^a v_a(∂/∂y_j)` on words. -/
def fieldLie (v : PolyField H) : Generator → Module.End ℂ (Cochain H)
  | .form _ => ∑ a, (LinearMap.mulLeft ℂ (mom 0 a) ∘ₗ derivAt 0 (v a) +
      ∑ b, LinearMap.mulLeft ℂ (form a) ∘ₗ derivAt 0 (MvPolynomial.pderiv b (v a)) ∘ₗ partialDeriv (.form b))
  | .word n => ∑ a, ∑ j ∈ Finset.range (n + 1), LinearMap.mulLeft ℂ (mom j a) ∘ₗ derivAt j (v a)

theorem fieldLie_form (v : PolyField H) (l : ℕ) (Z : Cochain H) : fieldLie v (.form l) Z =
    ∑ a, (mom 0 a * derivAt 0 (v a) Z + ∑ b, form a * derivAt 0 (MvPolynomial.pderiv b (v a)) (partialDeriv (.form b) Z)) := by
  simp [fieldLie]

theorem fieldLie_word (v : PolyField H) (n : ℕ) (Z : Cochain H) :
    fieldLie v (.word n) Z = ∑ a, ∑ j ∈ Finset.range (n + 1), mom j a * derivAt j (v a) Z := by
  simp [fieldLie]

/-! ### The contraction of a family -/

section Families

variable (v : PolyField H) {x : Generator → Cochain H}

theorem formContraction_upto {Z : Cochain H} (hZ : Z ∈ lettersIn _ (ChainLetter.Upto 1)) :
    formContraction v Z ∈ lettersIn _ (ChainLetter.Upto (H := H) 1) := by
  rw [formContraction, fieldSum_apply]
  exact Subalgebra.sum_mem _ fun a _ =>
    Subalgebra.mul_mem _ (var_mem_lettersIn (x := ChainLetter.form a) trivial) (derivAt_mem_lettersIn _ hZ)

theorem formContraction_formDegree : ShiftsDegree formDegree formDegree 1 (formContraction v) :=
  (fieldSum_shifts (fun a => mulLeft_shifts (homogeneous_var (ChainLetter.form a))) fun a => derivAt_formDegree (v a)).cast (zero_add 1)

theorem wordContraction_mem (n : ℕ) {Z : Cochain H} (hZ : Z ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 2))) :
    wordContraction n v Z ∈ cyclicSpace n := by
  rw [wordContraction, fieldSum_apply]
  refine Submodule.sum_mem _ fun a _ => ?_
  have h : mom 0 a * wordHomotopy n (derivAt 0 (v a) Z) ∈ lettersIn _ (ChainLetter.VectorsUpto (H := H) (n + 1)) :=
    Subalgebra.mul_mem _ (mom_vectors (by omega) a) (wordHomotopy_vectors n (derivAt_mem_lettersIn _ hZ))
  exact ⟨average_vectors h, turn_average h⟩

end Families

/-! ### Cartan's formula -/

section Cartan

variable (v : PolyField H)

/-- **Cartan's formula for forms**, for all polynomials. -/
theorem contract_formContraction (l : ℕ) (Z : Cochain H) :
    contract (mom 0) (formContraction v Z) + formContraction v (contract (mom 0) Z) = fieldLie v (.form l) Z := by
  rw [formContraction, fieldSum_apply, fieldSum_apply, map_sum, ← Finset.sum_add_distrib, fieldLie_form]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, contract_form_mul (isVector_mom 0), derivAt_contract, mul_add, Finset.mul_sum]
  abel

/-- **The sum over the rotations** for a cyclic word: the marked letter runs through all letters. -/
theorem average_derivAt {n : ℕ} (a : Fin H) (f : MvPolynomial (Fin H) ℂ) {Z : Cochain H} (hZ : Z ∈ cyclicSpace n) :
    average n (mom 0 a * derivAt 0 f Z) = ∑ j ∈ Finset.range (n + 1), mom j a * derivAt j f Z := by
  refine average_orbit (t := fun j => mom j a * derivAt j f Z)
    (Subalgebra.mul_mem _ (mom_vectors n.lt_succ_self a) (derivAt_mem_lettersIn f hZ.1)) fun j hj => ?_
  have h (b : Fin H) (Y : Cochain H) : partialDeriv (.mom j b) (turn n Y) = turn n (partialDeriv (.mom (j + 1) b) Y) := by
    rw [turn_apply, turn_apply, map_smul]
    refine congrArg _ (partialDeriv_hom_letters (f := rotate n) (y := .mom (j + 1) b) (z := .mom j b) (momentumHom_mem _)
      (P := fun _ => True) rfl (fun x _ => ?_) (Rule.mem_lettersIn_true Y))
    match x with
    | .form c => exact ((congrArg _ (rotate_form n c)).trans (partialDeriv_ne (by simp))).trans (ite_eq_right (by simp)).symm
    | .mom 0 c => exact ((congrArg _ (rotate_zero n c)).trans (partialDeriv_ne (by simp; omega))).trans (ite_eq_right (by simp)).symm
    | .mom (i + 1) c => exact ((congrArg _ (rotate_succ n i c)).trans (partialDeriv_letter _ _)).trans (if_congr (by simp) rfl rfl)
  rw [turn_apply, map_mul, rotate_succ, ← mul_smul_comm, ← turn_apply, ← derivAt_comm h f Z, hZ.2]

/-- **The Lie derivative of a cyclic word** as a sum over the rotations. -/
theorem fieldLie_cyclic {n : ℕ} {Z : Cochain H} (hZ : Z ∈ cyclicSpace n) :
    fieldLie v (.word n) Z = ∑ a, average n (mom 0 a * derivAt 0 (v a) Z) := by
  rw [fieldLie_word]
  exact Finset.sum_congr rfl fun a _ => (average_derivAt a (v a) hZ).symm

/-- **The homotopy formula for words** with at least two letters, cyclic or not. -/
theorem wordContraction_homotopy (n : ℕ) {Z : Cochain H} (hZ : Z ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 2))) :
    cyclicD n (wordContraction n v Z) + wordContraction (n + 1) v (cyclicD (n + 1) Z) = ∑ a, average (n + 1) (mom 0 a * derivAt 0 (v a) Z) -
      closedWord (n + 1) (contract (mom 0) (formContraction v (wordClass (n + 1) Z))) := by
  have h (a : Fin H) := markedContraction_homotopy n a (derivAt_mem_lettersIn (j := 0) (v a) hZ)
  simp only [← derivAt_comm (fun b Z => startDeriv_cyclicD b (n + 1) Z), ← derivAt_comm (fun b Z => startDeriv_wordClass b (n + 1) Z)] at h
  simp only [wordContraction, formContraction, fieldSum_apply, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => h a

/-- **The formula for words with one letter**, where `b` and `K` do not contribute. These words are words of forms. -/
theorem wordContraction_one_letter {Z : Cochain H} (hZ : Z ∈ lettersIn _ (ChainLetter.VectorsUpto (0 + 1))) :
    closedWord 0 (contract (mom 0) (formContraction v (wordClass 0 Z))) = ∑ a, average 0 (mom 0 a * derivAt 0 (v a) Z) := by
  have h (Y : Cochain H) : closedWord 0 (wordClass 0 Y) = Y := by
    rw [wordClass_apply, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    exact unshear_shear 0 Y
  simp only [formContraction, fieldSum_apply, map_sum, LinearMap.mulLeft_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := derivAt_mem_lettersIn (j := 0) (v a) hZ
  rw [derivAt_comm fun b Z => startDeriv_wordClass b 0 Z, ← average_mul_closedWord a (wordClass_upto h1) (wordClass_homogeneous h1), h]

/-- The words of forms are contracted to zero. -/
theorem wordContraction_formToWord (n : ℕ) {Z : Cochain H} (hZ : Z ∈ lettersIn _ (ChainLetter.Upto 1)) :
    wordContraction n v (formToWord (n + 1) Z) = 0 := by
  rw [wordContraction, fieldSum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h1 : derivAt 0 (v a) (formToWord (n + 1) Z) = closedWord (n + 1) (derivAt 0 (v a) (formPart (n + 1) (contract (mom 0) Z))) :=
    derivAt_comm (fun b Z => startDeriv_closedWord b (n + 1) Z) _ _
  rw [h1, markedContraction_apply, wordHomotopy_closedWord n (derivAt_mem_lettersIn _ (formPart_upto _ (contract_upto one_pos hZ)))
    ((derivAt_formDegree (v a)).homogeneous (formPart_homogeneous (n + 1) _)), mul_zero, map_zero]

variable {x : Generator → Cochain H} (hx : ∀ g, x g ∈ generatorSpace g)

include hx

end Cartan

/-! ### The total momentum -/

/-- **The commutator of the differential operators with the total momentum.** -/
theorem derivAt_totalMomentum (g : Generator) (b : Fin H) (f : MvPolynomial (Fin H) ℂ) (Z : Cochain H) :
    derivAt 0 f (totalMomentum g b * Z) = totalMomentum g b * derivAt 0 f Z + derivAt 0 (MvPolynomial.pderiv b f) Z := by
  cases g with
  | form l => exact derivAt_mom_mul f b Z
  | word n =>
    change derivAt 0 f ((mom 0 b + laterSum n b) * Z) = (mom 0 b + laterSum n b) * derivAt 0 f Z + _
    rw [add_mul, map_add, derivAt_mom_mul, derivAt_mul_left fun a => startDeriv_laterSum a n b, add_mul]
    abel

/-- **The form of a word and the total momentum.** -/
theorem wordClass_totalMomentum (n : ℕ) (a : Fin H) (Z : Cochain H) :
    wordClass n (totalMomentum (.word n) a * Z) = mom 0 a * wordClass n Z := by
  change wordClass n ((mom 0 a + laterSum n a) * Z) = _
  rw [wordClass_apply, map_mul, shear_momentum, wordClass_apply, mul_smul_comm]
  exact congrArg _ (cochainClass_comm (T := LinearMap.mulLeft ℂ (mom 0 a)) (fun Y => by simp [zeroPoint_zero])
    (fun Y => (exteriorD_parameter a Y).symm) n _).symm

/-- **The commutator with the total momentum**: `I(v) P_b = P_b I(v) + I(∂v/∂x_b)`. -/
theorem fieldContraction_momentum (v : PolyField H) (b : Fin H) (g g' : Generator) (Z : Cochain H) :
    (fieldContraction v).entry g g' (totalMomentum g' b * Z) =
      totalMomentum g b * (fieldContraction v).entry g g' Z + (fieldContraction (v.deriv b)).entry g g' Z := by
  have h1 (Y : Cochain H) : formContraction v (mom 0 b * Y) = mom 0 b * formContraction v Y + formContraction (v.deriv b) Y :=
    fieldSum_mul (P := mom 0 b) (fun a Z => by
      rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, ← even_mul_comm (mom_mem 0 b), mul_assoc])
        (fun f => derivAt_mom_mul f b) v Y
  have h2 (n : ℕ) : wordContraction n v (totalMomentum (.word (n + 1)) b * Z) =
      totalMomentum (.word n) b * wordContraction n v Z + wordContraction n (v.deriv b) Z :=
    fieldSum_mul (fun a Z => by
      have h : wordHomotopy n (totalMomentum (.word (n + 1)) b * Z) = totalMomentum (.word n) b * wordHomotopy n Z :=
        wordHomotopy_momentum n b Z
      rw [markedContraction_apply, h, ← mul_assoc, even_mul_comm (mom_mem 0 a), mul_assoc, average_totalMomentum, markedContraction_apply])
        (derivAt_totalMomentum (.word (n + 1)) b) v Z
  exact contractionEntry_cases (C := fun g g' E => E v (totalMomentum g' b * Z) = totalMomentum g b * E v Z + E (v.deriv b) Z)
    (fun g _ => by simp) (fun _ => h1 Z) (fun n => by
      simp only [LinearMap.comp_apply, LinearMap.lcomp_apply, wordClass_totalMomentum, h1]; rfl) h2 g g'

/-! ### Special vector fields -/

theorem fieldLie_single_form (a : Fin H) (f : MvPolynomial (Fin H) ℂ) (l : ℕ) (Z : Cochain H) : fieldLie (.single a f) (.form l) Z =
    mom 0 a * derivAt 0 f Z + ∑ b, form a * derivAt 0 (MvPolynomial.pderiv b f) (partialDeriv (.form b) Z) := by
  rw [fieldLie_form, Finset.sum_eq_single a (fun b _ hb => by simp [PolyField.single, hb]) fun h => (h (Finset.mem_univ a)).elim]
  simp [PolyField.single]

theorem fieldLie_single_word (a : Fin H) (f : MvPolynomial (Fin H) ℂ) (n : ℕ) (Z : Cochain H) :
    fieldLie (.single a f) (.word n) Z = ∑ j ∈ Finset.range (n + 1), mom j a * derivAt j f Z := by
  rw [fieldLie_word, Finset.sum_eq_single a (fun b _ hb => by simp [PolyField.single, hb]) fun h => (h (Finset.mem_univ a)).elim]
  simp [PolyField.single]

/-- **The Lie derivative along the translation** in the direction `a` is the product with the total momentum. -/
theorem fieldLie_translation (a : Fin H) (g : Generator) (Z : Cochain H) :
    fieldLie (.single a 1) g Z = totalMomentum g a * Z := by
  cases g with
  | form l => simp [fieldLie_single_form, totalMomentum]
  | word n =>
    simp only [fieldLie_single_word, map_one, one_apply_eq_self, ← Finset.sum_mul]
    rw [Finset.sum_range_succ', add_comm]
    rfl

section Letters

variable {k : ZMod 2} {W : ChainLetter H → Cochain H} (hW : ∀ x, W x ∈ parts ChainLetter.parity (k + ChainLetter.parity x)) {Z : Cochain H}

/-- A derivation on forms as a sum over the letters. -/
theorem derivation_of_upto (hZ : Z ∈ lettersIn _ (ChainLetter.Upto 1)) : derivation k W hW Z =
    ∑ a, (W (.mom 0 a) * partialDeriv (.mom 0 a) Z + W (.form a) * partialDeriv (.form a) Z) := by
  let e : Fin H ⊕ Fin H → ChainLetter H := Sum.elim (.mom 0) .form
  have he : Function.Injective e := by
    rintro (a | a) (b | b) h <;> cases h <;> rfl
  have hZ' : Z ∈ lettersIn ChainLetter.parity (· ∈ Finset.univ.image e) := lettersIn_mono (fun x hx => by
    match x with
    | .mom 0 a => exact Finset.mem_image_of_mem e (Finset.mem_univ (.inl a))
    | .form a => exact Finset.mem_image_of_mem e (Finset.mem_univ (.inr a))) hZ
  rw [derivation_eq_sum hW hZ', Finset.sum_image fun _ _ _ _ h => he h, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

/-- A derivation on words as a sum over the letters. -/
theorem derivation_of_vectors {n : ℕ} (hZ : Z ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) : derivation k W hW Z =
    ∑ a, ∑ j ∈ Finset.range (n + 1), W (.mom j a) * partialDeriv (.mom j a) Z := by
  let e : Fin H × ℕ → ChainLetter H := fun x => .mom x.2 x.1
  have he : Function.Injective e := fun x y h => by injection h with h1 h2; exact Prod.ext h2 h1
  have hZ' : Z ∈ lettersIn ChainLetter.parity (· ∈ (Finset.univ ×ˢ Finset.range (n + 1)).image e) := lettersIn_mono (fun x hx => by
    match x with
    | .mom j a => exact Finset.mem_image.mpr ⟨(a, j), Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_range.mpr hx.1⟩, rfl⟩) hZ
  rw [derivation_eq_sum hW hZ', Finset.sum_image fun _ _ _ _ h => he h, Finset.sum_product]

end Letters

theorem sum_derivAt_pderiv (j : ℕ) (c : Fin H) (Y : Fin H → Cochain H) : ∑ b, derivAt j (MvPolynomial.pderiv b (X c)) (Y b) = Y c := by
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [MvPolynomial.pderiv_X, hb.symm]) fun h => (h (Finset.mem_univ c)).elim]
  simp

/-- **The Lie derivative along a linear vector field** `x_c ∂/∂x_d`. -/
theorem fieldLie_linear (c d : Fin H) (g : Generator) {Z : Cochain H} (hZ : Z ∈ generatorSpace g) :
    fieldLie (.single d (X c)) g Z = linearDerivation c d Z := by
  cases g with
  | form l =>
    rw [fieldLie_single_form, ← Finset.mul_sum, sum_derivAt_pderiv, derivAt_X, linearDerivation, derivation_of_upto _ hZ]
    simp only [ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | word n =>
    rw [fieldLie_single_word, linearDerivation, derivation_of_vectors _ hZ.1, Finset.sum_comm]
    simp only [derivAt_X, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The Lie derivative along the Euler field** is the degree in all letters. -/
theorem fieldLie_euler (g : Generator) {Z : Cochain H} (hZ : Z ∈ generatorSpace g) : fieldLie .euler g Z = degreeW Z := by
  rw [degreeW, weightOperator_eq, Int.cast_zero, zero_smul, add_zero]
  cases g with
  | form l =>
    rw [fieldLie_form, derivation_of_upto _ hZ]
    simp only [PolyField.euler, ← Finset.mul_sum, sum_derivAt_pderiv, derivAt_X, wordDegree, Int.cast_one, one_smul]
    rfl
  | word n =>
    rw [fieldLie_word, derivation_of_vectors _ hZ.1]
    simp only [PolyField.euler, derivAt_X, wordDegree, Int.cast_one, one_smul]
    rfl

/-! ### Linear changes of the coordinates -/

section LinearChange

variable (A : Matrix (Fin H) (Fin H) ℂ)

/-- **The chain rule** for a linear change of the coordinates. -/
theorem partialDeriv_vectorChange (j : ℕ) (a : Fin H) (Z : Cochain H) :
    partialDeriv (.mom j a) (vectorChange A Z) = ∑ c, A a c • vectorChange A (partialDeriv (.mom j c) Z) := by
  have h : Function.Injective (ChainLetter.mom (H := H) j) := fun a b h => by injection h
  refine partialDeriv_hom_matrix (B := A.transpose) (vectorChange_parity A) h h (vectorChange_mom A j) (fun b y hy => ?_) a Z
  cases y with
  | mom i c =>
    have hi : i ≠ j := fun hi => hy ⟨c, by rw [hi]⟩
    change partialDeriv (.mom j b) (vectorChange A (mom i c)) = 0
    rw [vectorChange_mom, map_sum]
    exact Finset.sum_eq_zero fun d _ => by rw [map_smul, mom, partialDeriv_ne (by simp [hi]), smul_zero]
  | form c =>
    change partialDeriv (.mom j b) (vectorChange A (form c)) = 0
    rw [vectorChange_form, map_sum]
    exact Finset.sum_eq_zero fun d _ => by rw [map_smul, form, partialDeriv_ne (by simp), smul_zero]

/-- **The differential operators and a linear change of the coordinates**: the variables of the polynomial are changed, too. -/
theorem derivAt_vectorChange (j : ℕ) (f : MvPolynomial (Fin H) ℂ) (Z : Cochain H) : derivAt j f (vectorChange A Z) =
    vectorChange A (derivAt j (MvPolynomial.aeval (fun a => ∑ c, A a c • (X c : MvPolynomial (Fin H) ℂ)) f) Z) := by
  induction f using MvPolynomial.induction_on generalizing Z with
  | C z => simp [← MvPolynomial.algebraMap_eq]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | mul_X f a hf =>
    rw [derivAt_mul_X, partialDeriv_vectorChange, map_sum, map_mul, map_mul, MvPolynomial.aeval_X, map_sum]
    simp [derivAt_X, hf]

/-- **The contraction and a linear change of the coordinates**: if the linear map `x ↦ A x` maps the vector field `v` to `w`, then the
change of the coordinates maps `I(v)` to `I(w)`. -/
theorem vectorChange_fieldContraction {v w : PolyField H} (h : v.IsImage A w) (g g' : Generator) (Z : Cochain H) :
    vectorChange A ((fieldContraction v).entry g g' Z) = (fieldContraction w).entry g g' (vectorChange A Z) := by
  have h0 {B : Fin H → Module.End ℂ (Cochain H)} (hB : ∀ a Z, vectorChange A (B a Z) = ∑ b, A b a • B b (vectorChange A Z))
      (Z : Cochain H) : vectorChange A (fieldSum B v Z) = fieldSum B w (vectorChange A Z) := by
    simp only [fieldSum_apply, map_sum, hB, derivAt_vectorChange, h _, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_comm
  have h1 : ∀ Z, vectorChange A (formContraction v Z) = formContraction w (vectorChange A Z) :=
    h0 fun a Z => by simp [vectorChange_form, Finset.sum_mul]
  have h2 (n : ℕ) : vectorChange A (wordContraction n v Z) = wordContraction n w (vectorChange A Z) :=
    h0 (fun a Z => by simp only [markedContraction_apply, vectorChange_average, map_mul, vectorChange_mom, vectorChange_wordHomotopy,
      Finset.sum_mul, map_sum, smul_mul_assoc, map_smul]) Z
  exact contractionEntry_cases (C := fun g g' E => vectorChange A (E v Z) = E w (vectorChange A Z)) (fun _ _ => map_zero _) (fun _ => h1 Z)
    (fun n => by simp only [LinearMap.comp_apply, LinearMap.lcomp_apply, h1, vectorChange_wordClass]) h2 g g'

end LinearChange

end HTProof.Graded

end

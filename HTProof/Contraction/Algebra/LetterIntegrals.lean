module

public import HTProof.Contraction.Algebra.LinearChanges
public import HTProof.Contraction.Algebra.Monomials
public import HTProof.Contraction.Algebra.Parity

/-!
# Derivatives of polynomials in some of the letters

Layer A. Derivatives of products and of polynomials which do not contain a letter, and homomorphisms which respect a set of letters.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

/-! ### The parity of a linear map -/

section Parity

variable {L₁ L : Type*} {p₁ : L₁ → ZMod 2} {p : L → ZMod 2}

variable {k : ZMod 2} {I : Poly p₁ →ₗ[ℂ] Poly p}

/-- The derivative in a letter is a polynomial in the same letters. -/
theorem partialDeriv_mem_lettersIn {Q : L → Prop} (x : L) {X : Poly p} (hX : X ∈ lettersIn p Q) :
    partialDeriv x X ∈ lettersIn p Q :=
  Rule.derivation_mem_lettersIn (fun y _ => by
    split
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _) hX

/-- The derivative in a letter of a product with an even polynomial in front. -/
theorem partialDeriv_even_mul (x : L) {X : Poly p} (hX : X ∈ parts p 0) (Y : Poly p) :
    partialDeriv x (X * Y) = partialDeriv x X * Y + X * partialDeriv x Y := by
  have h : partialDeriv x (X * Y) = partialDeriv x X * Y + sign (p x * 0) • (X * partialDeriv x Y) :=
    derivation_mul_of_mem _ hX Y
  rw [h, mul_zero, sign_zero, one_smul]

theorem partialDeriv_self (x : L) : partialDeriv x (var p x) = 1 := (derivation_var _ x).trans (ite_eq_left rfl)

theorem partialDeriv_letter (x y : L) : partialDeriv x (var p y) = if y = x then 1 else 0 := derivation_var _ y

theorem partialDeriv_ne {x y : L} (h : y ≠ x) : partialDeriv x (var p y) = 0 :=
  (derivation_var _ y).trans (ite_eq_right h)

/-- A product of two even polynomials is even. -/
theorem even_mul_mem {X Y : Poly p} (hX : X ∈ parts p 0) (hY : Y ∈ parts p 0) : X * Y ∈ parts p 0 := by
  have h := mul_mem hX hY
  rwa [add_zero] at h

/-- Two odd polynomials anticommute. -/
theorem odd_mul_comm {X Y : Poly p} (hX : X ∈ parts p 1) (hY : Y ∈ parts p 1) : X * Y = -(Y * X) := by
  have h := GradedCommutative.exchange hX hY
  rwa [mul_one, sign_one, neg_one_smul] at h

/-- The square of an odd polynomial is zero. -/
theorem odd_mul_self {X : Poly p} (hX : X ∈ parts p 1) : X * X = 0 := by
  have h : (2 : ℂ) • (X * X) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [odd_mul_comm hX hX]
    exact neg_add_cancel _
  rw [← one_smul ℂ (X * X), ← inv_mul_cancel₀ (two_ne_zero (α := ℂ)), mul_smul, h, smul_zero]

/-- A homomorphism maps polynomials in some letters to polynomials in the letters of their values. -/
theorem algHom_mem_lettersIn {f : Poly p₁ →ₐ[ℂ] Poly p} {P : L₁ → Prop} {Q : L → Prop}
    (h : ∀ y, P y → f (var p₁ y) ∈ lettersIn p Q) {X : Poly p₁} (hX : X ∈ lettersIn p₁ P) :
    f X ∈ lettersIn p Q := by
  induction hX using lettersIn_induction with
  | one => rw [map_one]; exact Subalgebra.one_mem _
  | cons y hy X _ ih => rw [map_mul]; exact Subalgebra.mul_mem _ (h y hy) ih
  | add X Y _ _ hX hY => rw [map_add]; exact Subalgebra.add_mem _ hX hY
  | smul z X _ hX => rw [map_smul]; exact Subalgebra.smul_mem _ hX z

/-- Even polynomials commute with all others. -/
theorem even_mul_comm {Y : Poly p} (hY : Y ∈ parts p 0) (Z : Poly p) : Y * Z = Z * Y := by
  rw [mul_eq_twist_mul hY, twist_zero]

end Parity

/-! ### Forms with parameters -/

section Parameters

variable {L₁ L₂ : Type*} {p₁ : L₁ → ZMod 2} {p₂ : L₂ → ZMod 2}

variable (I : Poly p₁ →ₗ[ℂ] Poly p₂)

/-- The polynomials which are left if only the letters with the property `Q` are kept. -/
theorem keep_mem_lettersIn {L : Type*} {p : L → ZMod 2} (Q : L → Prop) (X : Poly p) : keep p Q X ∈ lettersIn p Q :=
  algHom_mem _ (fun x => by
    rw [keep_var]
    split
    · next h => exact var_mem_lettersIn h
    · exact Subalgebra.zero_mem _) X

variable {I} {k : ZMod 2}

variable {L₂' : Type*} {p₂' : L₂' → ZMod 2} {f : Poly p₂ →ₐ[ℂ] Poly p₂'}
  (hf : ∀ y, f (var p₂ y) ∈ parts p₂' (p₂ y))

variable {L₁' : Type*} {p₁' : L₁' → ZMod 2} (r : L₁ → L₁') (hr : ∀ y, p₁' (r y) = p₁ y)

end Parameters

end HTProof.Graded

end

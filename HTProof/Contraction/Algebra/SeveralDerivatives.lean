module

public import HTProof.Contraction.Algebra.LetterDegrees

/-!
# Derivatives and homomorphisms of letters

Layer A. The derivative of a value `f X` is the value of a derivative of `X`, if the letter occurs in the value of one letter only, and there with the
coefficient one (`partialDeriv_hom_letters`). The choice of letters commutes with homomorphisms which respect it (`keep_algHom_comm`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

variable {L L' : Type*} {p : L → ZMod 2} {p' : L' → ZMod 2} {deg : L → ℤ}

/-! ### Homomorphisms -/

section Homomorphisms

variable [DecidableEq L] {f : Poly p →ₐ[ℂ] Poly p'} (hf : ∀ x, f (var p x) ∈ parts p' (p x)) {P : L → Prop}

include hf

/-- **A derivative of a value** is the value of a derivative, if the letter `z` occurs only in the value of the letter `y`. -/
theorem partialDeriv_hom_letters {y : L} {z : L'} (hz : p' z = p y)
    (h : ∀ x, P x → partialDeriv z (f (var p x)) = if x = y then 1 else 0) {X : Poly p} (hX : X ∈ lettersIn p P) :
    partialDeriv z (f X) = f (partialDeriv y X) := by
  induction hX using lettersIn_induction with
  | one => rw [map_one, partialDeriv_one, partialDeriv_one, map_zero]
  | add X Y _ _ hX hY => simp only [map_add, hX, hY]
  | smul c X _ hX => simp only [map_smul, hX]
  | cons x hx X _ ih =>
    have h1 : partialDeriv z (f (var p x) * f X) = partialDeriv z (f (var p x)) * f X +
        sign (p' z * p x) • (f (var p x) * partialDeriv z (f X)) := derivation_mul_of_mem _ (hf x) _
    rw [map_mul, h1, h x hx, ih, hz, partialDeriv_cons, map_add, map_smul, map_mul, map_mul]
    by_cases hxy : x = y
    · rw [ite_eq_left hxy, ite_eq_left hxy, map_one]
    · rw [ite_eq_right hxy, ite_eq_right hxy, map_zero]

end Homomorphisms

/-! ### The choice of letters -/

section Choice

open scoped Classical

/-- **The choice of letters commutes with a homomorphism** which maps the chosen letters to polynomials in chosen letters, and the other
letters to polynomials which become zero. -/
theorem keep_algHom_comm {f : Poly p →ₐ[ℂ] Poly p'} {Q : L → Prop} {Q' : L' → Prop} (h : ∀ x, Q x → f (var p x) ∈ lettersIn p' Q')
    (h' : ∀ x, ¬ Q x → keep p' Q' (f (var p x)) = 0) (X : Poly p) : keep p' Q' (f X) = f (keep p Q X) := by
  refine AlgHom.congr_fun (φ₁ := (keep p' Q').comp f) (φ₂ := f.comp (keep p Q)) (algHom_ext fun x => ?_) X
  rw [AlgHom.comp_apply, AlgHom.comp_apply, keep_var]
  by_cases hx : Q x
  · rw [ite_eq_left hx, keep_of_mem (h x hx)]
  · rw [ite_eq_right hx, h' x hx, map_zero]

end Choice

end HTProof.Graded

end

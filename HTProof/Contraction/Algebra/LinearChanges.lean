module

public import HTProof.Contraction.Algebra.Maps
public import HTProof.Contraction.Algebra.PartialDerivatives

/-!
# Derivations and homomorphisms

Layer A. Two derivations which are related by a homomorphism on the letters are related by it on all polynomials (`hom_derivation`). Derivatives in letters
commute with derivations up to a sign and a derivative of the values (`partialDeriv_derivation`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical Nat

namespace Rule

variable {L L' : Type*} {p : L → ZMod 2} {p' : L' → ZMod 2} {P : L → Prop} {P' : L' → Prop}

variable (C : Rule p P)

/-- A homomorphism intertwines two derivations if it does so for the letters. -/
theorem hom_derivation {f : Poly p →ₐ[ℂ] Poly p'} (hf : ∀ x, f (var p x) ∈ parts p' (p x))
    {k : ZMod 2} {W : L → Poly p} {hW : ∀ x, W x ∈ parts p (k + p x)} {W' : L' → Poly p'}
    {hW' : ∀ x, W' x ∈ parts p' (k + p' x)}
    (h : ∀ x, f (W x) = derivation k W' hW' (f (var p x))) (X : Poly p) :
    f (derivation k W hW X) = derivation k W' hW' (f X) := by
  induction X using Poly.induction with
  | one => rw [derivation_one, map_zero, map_one, derivation_one]
  | add X Y hX hY => simp only [map_add, hX, hY]
  | smul z X hX => simp only [map_smul, hX]
  | cons x X ih =>
    rw [derivation_cons, map_add, map_smul, map_mul, map_mul, map_mul, ih, h, derivation_mul,
      twist_of_mem (hf x), smul_mul_assoc]

/-- A derivation maps the polynomials in the letters with the property `Q` to such polynomials, if it
does so for these letters. -/
theorem derivation_mem_lettersIn {k : ZMod 2} {W : L → Poly p} {hW : ∀ x, W x ∈ parts p (k + p x)}
    {Q : L → Prop} (h : ∀ x, Q x → W x ∈ lettersIn p Q) {X : Poly p} (hX : X ∈ lettersIn p Q) :
    derivation k W hW X ∈ lettersIn p Q := by
  induction hX using lettersIn_induction with
  | one => rw [derivation_one]; exact Subalgebra.zero_mem _
  | add X Y _ _ hX hY => rw [map_add]; exact Subalgebra.add_mem _ hX hY
  | smul z X _ hX => rw [map_smul]; exact Subalgebra.smul_mem _ hX z
  | cons x hx X hX ih =>
    rw [derivation_cons]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (h x hx) hX) (Subalgebra.smul_mem _
      (Subalgebra.mul_mem _ (var_mem_lettersIn hx) ih) _)

/-- The derivative in a letter commutes, up to a sign, with a derivation whose values do not contain
this letter. -/
theorem partialDeriv_derivation {x : L} {k : ZMod 2} {W : L → Poly p}
    {hW : ∀ y, W y ∈ parts p (k + p y)} (h : ∀ y, partialDeriv x (W y) = 0) (X : Poly p) : partialDeriv x (derivation k W hW X) =
      sign (p x * k) • derivation k W hW (partialDeriv x X) := by
  refine derivation_comm _ hW (fun y => ?_) X
  change partialDeriv x (W y) = sign _ • derivation k W hW (if y = x then 1 else 0)
  rw [h]
  split
  · rw [derivation_one, smul_zero]
  · rw [map_zero, smul_zero]

/-! ### Changes of the letters -/

/-- All polynomials are polynomials in all letters. -/
theorem mem_lettersIn_true (X : Poly p) : X ∈ lettersIn p fun _ => True := by
  induction X using Poly.induction with
  | one => exact Subalgebra.one_mem _
  | cons x X ih => exact Subalgebra.mul_mem _ (var_mem_lettersIn trivial) ih
  | add X Y hX hY => exact Subalgebra.add_mem _ hX hY
  | smul z X hX => exact Subalgebra.smul_mem _ hX z

end Rule

end HTProof.Graded

end

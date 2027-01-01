module

public import HTProof.Contraction.Algebra.Parity
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Sorting a polynomial by words

Layer A. `sortTerms` maps a polynomial to the finitely supported function on the degrees of its words.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {L D : Type*} [AddCommMonoid D] (p : L → ZMod 2) (deg : L → D)

/-- The terms of a polynomial, sorted by their degrees: the letter `x` is mapped to `x T^(deg x)`,
where `T` is a formal variable with exponents in `D`. -/
def sortTerms : Poly p →ₐ[ℂ] AddMonoidAlgebra (Poly p) D :=
  lift (fun x => .single (deg x) (var p x)) fun x y => by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, var_mul_var,
      add_comm (deg y), AddMonoidAlgebra.smul_single]

/-- The value on a monomial. -/
theorem sortTerms_prod (w : List L) : sortTerms p deg (w.map (var p)).prod =
    .single (w.map deg).sum (w.map (var p)).prod := by
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, map_one]; rfl
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, sortTerms, lift_var,
      AddMonoidAlgebra.single_mul_single, List.map_cons, List.sum_cons]

end HTProof.Graded

end

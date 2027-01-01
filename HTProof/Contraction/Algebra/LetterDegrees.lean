module

public import HTProof.Contraction.Algebra.EulerHomotopy
public import HTProof.Contraction.Algebra.GeneratorComplex
public import HTProof.Contraction.Algebra.GroupCochains
public import HTProof.Contraction.Algebra.LetterIntegrals

/-!
# The degree of a derivative

Layer A. The derivative in a letter lowers the degree by the degree of this letter.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {L : Type*} {p : L → ZMod 2}

theorem partialDeriv_shifts {deg : L → ℤ} {y : L} {e : ℤ} (h : deg y + e = 0) :
    ShiftsDegree deg deg e (partialDeriv (p := p) y) := by
  refine derivation_shifts _ fun x => ?_
  split
  · next hx => exact hx ▸ h ▸ isHomogeneous_word deg []
  · exact .zero

end HTProof.Graded

end

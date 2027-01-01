module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Basic.Complex.Basic

/-!
# Iterates of a linear map
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open TensorProduct

section LinearHelpers

variable {A B C : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]

/-- The iterate of a linear map. -/
def linPow (f : A →ₗ[ℂ] A) : ℕ → (A →ₗ[ℂ] A)
  | 0 => LinearMap.id
  | n + 1 => f.comp (linPow f n)

@[simp] theorem linPow_zero (f : A →ₗ[ℂ] A) : linPow f 0 = LinearMap.id := rfl

theorem linPow_succ_apply (f : A →ₗ[ℂ] A) (n : ℕ) (x : A) :
    linPow f (n + 1) x = f (linPow f n x) := rfl

end LinearHelpers

end HTProof.Pairing
end

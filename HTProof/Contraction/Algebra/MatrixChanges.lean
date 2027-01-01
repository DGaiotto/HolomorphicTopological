module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A matrix and its inverse

Layer A. The pairing `∑_a ⟨u_a, v_a⟩` does not change if `u` is changed by a matrix and `v` by its inverse (`sum_matrix_pairing`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

/-! ### A matrix and its inverse -/

section Inverse

variable {ι N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup N] [Module ℂ N] {A B : Matrix ι ι ℂ}

/-- Two linear changes, one after the other, with matrices which are inverse to each other. -/
theorem sum_matrix_smul (h : A * B = 1) (v : ι → N) (a : ι) : ∑ b, A a b • ∑ c, B b c • v c = v a := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- **A bilinear pairing** `∑_a ⟨u_a, v_a⟩` does not change if `u` is changed by a matrix and `v` by its inverse. -/
theorem sum_matrix_pairing {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P] (β : M →ₗ[ℂ] N →ₗ[ℂ] P)
    (h : A * B = 1) (u : ι → M) (v : ι → N) : ∑ a, β (∑ b, A b a • u b) (∑ c, B a c • v c) = ∑ a, β (u a) (v a) := by
  simp only [map_sum β, map_smul β, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← congrArg (β (u b)) (sum_matrix_smul h v b), map_sum]
  exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).symm

end Inverse

end HTProof.Graded

end

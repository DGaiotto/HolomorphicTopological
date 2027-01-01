module

public import HTProof.Contraction.Algebra.Maps
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomials in commuting derivations

Layer A. Let `T_i` be commuting operators, and let `P(T)` be the operator of a polynomial `P` (`commutingPolynomial`). A subspace which is stable under the
operators `T_i` is stable under `P(T)` (`commutingPolynomial_mem`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open MvPolynomial (X C)

/-! ### Values -/

section Values

variable {ι M : Type*} [AddCommGroup M] [Module ℂ M] {T : ι → Module.End ℂ M} (hT : ∀ i j, Commute (T i) (T j))

theorem commutingPolynomial_C (z : ℂ) (x : M) : commutingPolynomial hT (C z) x = z • x := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl

theorem commutingPolynomial_X_mul (i : ι) (P : MvPolynomial ι ℂ) (x : M) :
    commutingPolynomial hT (X i * P) x = T i (commutingPolynomial hT P x) := by
  rw [map_mul, commutingPolynomial_X]; rfl

theorem commutingPolynomial_mul_X (P : MvPolynomial ι ℂ) (i : ι) (x : M) :
    commutingPolynomial hT (P * X i) x = commutingPolynomial hT P (T i x) := by
  rw [map_mul, commutingPolynomial_X]; rfl

/-- **Subspaces which are stable under commuting operators** are stable under all polynomials in them. -/
theorem commutingPolynomial_mem {N : Submodule ℂ M} (h : ∀ i, ∀ x ∈ N, T i x ∈ N) (P : MvPolynomial ι ℂ) {x : M} (hx : x ∈ N) :
    commutingPolynomial hT P x ∈ N := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [commutingPolynomial_C]; exact N.smul_mem z hx
  | add P Q hP hQ => rw [map_add]; exact N.add_mem hP hQ
  | mul_X P i hP => rw [mul_comm, commutingPolynomial_X_mul]; exact h i _ hP

end Values

end HTProof.Graded

end

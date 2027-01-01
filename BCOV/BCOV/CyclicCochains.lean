module

public import HTProof.Analysis.CoeffHomogeneous
public import HTProof.Analysis.Wedge
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Operations on polynomials in several momenta

`CH n` is the algebra of polynomials in `n + 1` momenta. This file defines the homomorphisms `coface n j`, which replace one momentum by
the sum of two, their alternating sums `bMap` and `bPrime`, the rotation with a sign (`cycTInv`), the linear changes of the coordinates
(`glCH`) and the product with the total momentum (`mulTotalP`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open HTProof MvPolynomial TensorProduct
open scoped Classical DirectSum

/-- The polynomials in `n + 1` momenta `x_0, …, x_n`. -/
abbrev CH (n : ℕ) := MvPolynomial (Fin (n + 1) × Fin 3) ℂ

/-- The homomorphism with `x_j ↦ x_j + x_{j+1}` and a shift of the later momenta for `j ≤ n`, and with `x_0 ↦ x_{n+1} + x_0` for `j = n + 1`. -/
def coface (n : ℕ) (j : Fin (n + 2)) : CH n →ₐ[ℂ] CH (n + 1) :=
  MvPolynomial.aeval fun p =>
    if _ : j.val ≤ n then
      if p.1.val < j.val then MvPolynomial.X (p.1.castSucc, p.2)
      else if p.1.val = j.val then
        MvPolynomial.X (p.1.castSucc, p.2) + MvPolynomial.X (p.1.succ, p.2)
      else MvPolynomial.X (p.1.succ, p.2)
    else
      if p.1.val = 0 then
        MvPolynomial.X (Fin.last (n + 1), p.2) + MvPolynomial.X (0, p.2)
      else MvPolynomial.X (p.1.castSucc, p.2)

/-- The alternating sum of all `coface n j`. -/
def bMap (n : ℕ) : CH n →ₗ[ℂ] CH (n + 1) :=
  ∑ j : Fin (n + 2), ((-1 : ℂ) ^ j.val) • (coface n j).toLinearMap

/-- The alternating sum of `coface n j` for `j ≤ n`. -/
def bPrime (n : ℕ) : CH n →ₗ[ℂ] CH (n + 1) :=
  ∑ j : Fin (n + 1), ((-1 : ℂ) ^ j.val) • (coface n j.castSucc).toLinearMap

/-- The rotation of the momenta. -/
def cycShiftInvAlg (n : ℕ) : CH n →ₐ[ℂ] CH n :=
  MvPolynomial.aeval fun p =>
    MvPolynomial.X (⟨(p.1.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩, p.2)

/-- The rotation of the momenta with the sign `(-1)^n`. -/
def cycTInv (n : ℕ) : CH n →ₗ[ℂ] CH n :=
  ((-1 : ℂ) ^ n) • (cycShiftInvAlg n).toLinearMap

/-- The linear change `M` of the coordinates. -/
def glCH (n : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) : CH n →ₐ[ℂ] CH n :=
  MvPolynomial.aeval fun p => ∑ b : Fin 3, M p.2 b • MvPolynomial.X (p.1, b)

/-- The product with a component of the total momentum. -/
def mulTotalP (n : ℕ) (a : Fin 3) : CH n →ₗ[ℂ] CH n :=
  LinearMap.mulLeft ℂ (∑ i : Fin (n + 1), MvPolynomial.X (i, a))

end HTProof.Pairing
end

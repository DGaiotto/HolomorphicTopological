module

public import HTProof.Contraction.Algebra.Contractions
public import HTProof.Contraction.Algebra.Degrees
public import HTProof.Contraction.Algebra.Monomials
public import HTProof.Contraction.Algebra.Parity

/-!
# Derivatives of polynomials in even and odd letters

Layer A. `partialDeriv x` is the left derivative in the letter `x`. **The chain rule** (`derivation_chain`): `D (g X) = ∑_x D (g x) g (∂_x X)` for a derivation
`D` and a homomorphism `g`. In particular `D X = ∑_x W x ∂_x X` for the values `W x` of `D` (`derivation_eq_sum`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {L : Type*} {p : L → ZMod 2}

/-! ### The derivative in a letter -/

section Derivative

/-- **The left derivative in the letter `x`.** -/
def partialDeriv (x : L) : Poly p →ₗ[ℂ] Poly p :=
  derivation (p x) (fun y => if y = x then 1 else 0) fun y => by
    split
    · next h => rw [h, CharTwo.add_self_eq_zero]; exact one_mem
    · exact Submodule.zero_mem _

/-- The derivative of a constant is zero. -/
theorem partialDeriv_one (x : L) : partialDeriv x (1 : Poly p) = 0 := derivation_one _

/-- The derivative of a product with a letter in front. -/
theorem partialDeriv_cons (x y : L) (X : Poly p) : partialDeriv x (var p y * X) =
    (if y = x then 1 else 0) * X + sign (p x * p y) • (var p y * partialDeriv x X) :=
  derivation_cons _ y X

/-- The derivative in a letter which does not occur is zero. -/
theorem partialDeriv_eq_zero {P : L → Prop} {x : L} (hx : ¬ P x) {X : Poly p}
    (hX : X ∈ lettersIn p P) : partialDeriv x X = 0 := by
  induction hX using lettersIn_induction with
  | one => exact partialDeriv_one x
  | cons y hy X hX ih =>
    rw [partialDeriv_cons, ih, mul_zero, smul_zero, add_zero,
      ite_eq_right fun h : y = x => hx (h ▸ hy), zero_mul]
  | add X Y _ _ hX hY => rw [map_add, hX, hY, add_zero]
  | smul z X _ hX => rw [map_smul, hX, smul_zero]

end Derivative

/-! ### The linear part of a change of the letters -/

/-- **The chain rule** for a derivation `D` and a homomorphism `g` which preserves the parity:
`D (g X) = ∑_x D (g x) g (∂_x X)` for a polynomial `X` in the letters `x` of a finite set `S`. -/
theorem derivation_chain {L' : Type*} {p' : L' → ZMod 2} {g : Poly p →ₐ[ℂ] Poly p'}
    (hg : ∀ x, g (var p x) ∈ parts p' (p x)) {k : ZMod 2} {W : L' → Poly p'}
    (hW : ∀ x, W x ∈ parts p' (k + p' x)) {S : Finset L} {X : Poly p}
    (hX : X ∈ lettersIn p (· ∈ S)) : derivation k W hW (g X) =
      ∑ x ∈ S, derivation k W hW (g (var p x)) * g (partialDeriv x X) := by
  induction hX using lettersIn_induction with
  | one =>
    simp only [map_one, derivation_one, partialDeriv_one, map_zero, mul_zero, Finset.sum_const_zero]
  | add X Y _ _ hX hY => simp only [map_add, mul_add, Finset.sum_add_distrib, hX, hY]
  | smul z X _ hX => simp only [map_smul, mul_smul_comm, ← Finset.smul_sum, hX]
  | cons y hy X _ ih =>
    have h (x : L) : derivation k W hW (g (var p x)) * g (partialDeriv x (var p y * X)) =
        (if y = x then derivation k W hW (g (var p x)) * g X else 0) + sign (k * p y) •
          (g (var p y) * (derivation k W hW (g (var p x)) * g (partialDeriv x X))) := by
      rw [partialDeriv_cons, map_add, map_smul, map_mul, map_mul, mul_add, mul_smul_comm,
        ← mul_assoc _ (g (var p y)), GradedCommutative.exchange (derivation_mem hW (hg x)) (hg y),
        smul_mul_assoc, smul_smul, ← sign_add, mul_assoc,
        (show ∀ i a b : ZMod 2, a * b + (i + a) * b = i * b by decide)]
      refine congrArg (· + _) ?_
      split
      · rw [map_one, one_mul]
      · rw [map_zero, zero_mul, mul_zero]
    rw [map_mul, derivation_mul_of_mem hW (hg y), ih, Finset.sum_congr rfl fun x _ => h x,
      Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hy, ← Finset.smul_sum,
      ← Finset.mul_sum]

/-- **The value of a derivation** as a sum over the letters. -/
theorem derivation_eq_sum {k : ZMod 2} {W : L → Poly p} (hW : ∀ x, W x ∈ parts p (k + p x))
    {S : Finset L} {X : Poly p} (hX : X ∈ lettersIn p (· ∈ S)) :
    derivation k W hW X = ∑ x ∈ S, W x * partialDeriv x X :=
  (derivation_chain (g := AlgHom.id ℂ _) var_mem hW hX).trans
    (Finset.sum_congr rfl fun x _ => congrArg (· * _) (derivation_var hW x))

end HTProof.Graded

end

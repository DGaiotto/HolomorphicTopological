module

public import HTProof.Contraction.Algebra.LetterIntegrals
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The chain rule

Layer A. Let `f` be a homomorphism between algebras of graded commuting polynomials which respects the
parities. Then `∂/∂z (f P) = ∑_y ∂ f(y)/∂z · f (∂P/∂y)`, where the sum is over the letters `y` for which
`f(y)` contains `z` (`partialDeriv_hom`). If `f` changes some letters by a matrix, then the derivatives are changed by the same matrix
(`partialDeriv_hom_matrix`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {L L' : Type} {p : L → ZMod 2} {p' : L' → ZMod 2}

/-- **The chain rule** for the derivative in a letter `z`. -/
theorem partialDeriv_hom {f : Poly p →ₐ[ℂ] Poly p'} (hf : ∀ y, f (var p y) ∈ parts p' (p y)) {z : L'}
    {S : Finset L} (hS : ∀ y, y ∉ S → partialDeriv z (f (var p y)) = 0) (P : Poly p) :
    partialDeriv z (f P) = ∑ y ∈ S, partialDeriv z (f (var p y)) * f (partialDeriv y P) := by
  induction P using Poly.induction with
  | one =>
    rw [map_one, partialDeriv_one, Finset.sum_eq_zero fun y _ => by
      rw [partialDeriv_one, map_zero, mul_zero]]
  | add X Y hX hY =>
    simp only [map_add, hX, hY, mul_add, Finset.sum_add_distrib]
  | smul c X hX => simp only [map_smul, hX, mul_smul_comm, Finset.smul_sum]
  | cons x X ih =>
    have h1 (y : L) : partialDeriv z (f (var p y)) ∈ parts p' (p' z + p y) :=
      derivation_mem _ (hf y)
    have h2 (y : L) : partialDeriv z (f (var p y)) * f (partialDeriv y (var p x * X)) =
        (if x = y then partialDeriv z (f (var p x)) * f X else 0) + sign (p' z * p x) •
          (f (var p x) * (partialDeriv z (f (var p y)) * f (partialDeriv y X))) := by
      have h3 : sign (p y * p x) * sign ((p' z + p y) * p x) = sign (p' z * p x) := by
        rw [← sign_add]
        refine congrArg _ ?_
        generalize p y = a
        generalize p x = b
        generalize p' z = c
        revert a b c
        decide
      rw [partialDeriv_cons, map_add, map_smul, map_mul, map_mul, mul_add, mul_smul_comm,
        ← mul_assoc (partialDeriv z _) (f (var p x)), GradedCommutative.exchange (h1 y) (hf x),
        smul_mul_assoc, smul_smul, h3, mul_assoc]
      refine congrArg (· + _) ?_
      by_cases h : x = y
      · rw [ite_eq_left h, ite_eq_left h, map_one, one_mul, h]
      · rw [ite_eq_right h, ite_eq_right h, map_zero, zero_mul, mul_zero]
    have h3 : partialDeriv z (f (var p x) * f X) = partialDeriv z (f (var p x)) * f X +
        sign (p' z * p x) • (f (var p x) * partialDeriv z (f X)) :=
      derivation_mul_of_mem _ (hf x) _
    rw [map_mul, h3, ih, Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_add_distrib,
      Finset.sum_ite_eq, ← Finset.smul_sum, ← Finset.mul_sum]
    refine congrArg (· + _) ?_
    by_cases h : x ∈ S
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, hS x h, zero_mul]

/-- **The chain rule for a linear change of some letters**: the homomorphism `f` maps the letters `u_a` to linear combinations of the
letters `v_b` with the coefficients `B_ab`, and the values of the other letters do not contain the `v_b`. -/
theorem partialDeriv_hom_matrix {ι : Type} [Fintype ι] {B : Matrix ι ι ℂ} {f : Poly p →ₐ[ℂ] Poly p'}
    (hf : ∀ y, f (var p y) ∈ parts p' (p y)) {u : ι → L} (hu : Function.Injective u) {v : ι → L'} (hv : Function.Injective v)
    (h1 : ∀ a, f (var p (u a)) = ∑ b, B a b • var p' (v b))
    (h0 : ∀ b y, y ∉ Set.range u → partialDeriv (v b) (f (var p y)) = 0) (b : ι) (P : Poly p) :
    partialDeriv (v b) (f P) = ∑ a, B a b • f (partialDeriv (u a) P) := by
  rw [partialDeriv_hom hf (S := Finset.univ.map ⟨u, hu⟩) (fun y hy => h0 b y fun ⟨a, ha⟩ => hy (Finset.mem_map.mpr
    ⟨a, Finset.mem_univ a, ha⟩)) P, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : partialDeriv (v b) (f (var p (u a))) = B a b • 1 := by
    rw [h1, map_sum, Finset.sum_eq_single b (fun c _ hc => by rw [map_smul, partialDeriv_ne fun h => hc (hv h), smul_zero])
      fun h => (h (Finset.mem_univ b)).elim, map_smul, partialDeriv_self]
  change partialDeriv (v b) (f (var p (u a))) * _ = _
  rw [h, smul_mul_assoc, one_mul]
  rfl

end HTProof.Graded

end

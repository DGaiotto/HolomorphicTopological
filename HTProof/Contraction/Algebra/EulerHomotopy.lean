module

public import HTProof.Contraction.Algebra.HomogeneousPolynomials

/-!
# Euler's homotopy

Layer A. Let the letters have integers as degrees. `weightOperator deg c` multiplies a monomial of the degree `d` by
`d + c`, and `divideWeight deg c` divides by this number, where terms with `d + c = 0` are mapped to zero.

Let `D` and `K` be linear maps on polynomials with `D K + K D = weightOperator deg c`, where `D` respects the
degrees. Then the operator `h = K (divideWeight deg c ·)` satisfies `D h + h D = 1`, up to the terms with `d + c = 0`
(`divideWeight_homotopy`). For the derivations `D = ∑ θ_a ∂/∂q_a` and `K = ∑ q_a ∂/∂θ_a` this is the polynomial Poincaré
lemma, and for the multiplication by `∑ p_a τ_a` it is the exactness of the Koszul complex.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {L : Type*} {p : L → ZMod 2}

/-! ### The weight -/

/-- **The operator which multiplies the terms of the degree `d` by `d + c`.** -/
def weightOperator (deg : L → ℤ) (c : ℤ) : Poly p →ₗ[ℂ] Poly p := scaleTerms deg fun d => ((d + c : ℤ) : ℂ)

/-- The terms of the degree `d` are divided by `d + c`, and mapped to zero if this number is zero. -/
def divideWeight (deg : L → ℤ) (c : ℤ) : Poly p →ₗ[ℂ] Poly p := scaleTerms deg fun d => ((d + c : ℤ) : ℂ)⁻¹

/-- **The terms of the weight zero**: those of the degree `-c`. -/
def weightZero (deg : L → ℤ) (c : ℤ) : Poly p →ₗ[ℂ] Poly p := scaleTerms deg fun d => if d + c = 0 then 1 else 0

theorem weight_divide (deg : L → ℤ) (c : ℤ) (X : Poly p) :
    weightOperator deg c (divideWeight deg c X) = X - weightZero deg c X := by
  rw [weightOperator, divideWeight, scaleTerms_comp, weightZero]
  nth_rewrite 2 [← scaleTerms_one deg X]
  rw [← scaleTerms_sub]
  refine congrArg (scaleTerms deg · X) (funext fun d => ?_)
  by_cases h : d + c = 0
  · rw [ite_eq_left h, h, Int.cast_zero, zero_mul, sub_self]
  · rw [ite_eq_right h, sub_zero, mul_inv_cancel₀ (Int.cast_ne_zero.mpr h)]

/-- The weight as a derivation, for `c = 0`. -/
theorem weightOperator_eq (deg : L → ℤ) (c : ℤ) (X : Poly p) : weightOperator deg c X =
    derivation 0 (fun x => ((deg x : ℤ) : ℂ) • var p x) (fun x => by
      rw [zero_add]; exact Submodule.smul_mem _ _ (var_mem x)) X + (c : ℂ) • X := by
  refine LinearMap.congr_fun (g := derivation 0 (fun x => ((deg x : ℤ) : ℂ) • var p x) (fun x => by
      rw [zero_add]; exact Submodule.smul_mem _ _ (var_mem x)) + (c : ℂ) • LinearMap.id)
        (monomial_ext fun w => ?_) X
  rw [weightOperator, scaleTerms_prod, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Int.cast_add,
    add_smul]
  refine congrArg (· + _) ?_
  induction w with
  | nil => simp only [List.map_nil, List.sum_nil, List.prod_nil, derivation_one, Int.cast_zero, zero_smul]
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, derivation_cons, ← ih, zero_mul, sign_zero, one_smul,
      Int.cast_add, add_smul, smul_mul_assoc, mul_smul_comm]

/-- **The anticommutator of two odd derivations** is the weight if it is so on the letters. -/
theorem weight_of_letters {W W' : L → Poly p} (hW : ∀ x, W x ∈ parts p (1 + p x))
    (hW' : ∀ x, W' x ∈ parts p (1 + p x)) {deg : L → ℤ}
    (h : ∀ x, derivation 1 W hW (W' x) + derivation 1 W' hW' (W x) = ((deg x : ℤ) : ℂ) • var p x) (X : Poly p) :
    derivation 1 W hW (derivation 1 W' hW' X) + derivation 1 W' hW' (derivation 1 W hW X) =
      weightOperator deg 0 X := by
  rw [weightOperator_eq, Int.cast_zero, zero_smul, add_zero]
  refine LinearMap.congr_fun (f := derivation 1 W hW ∘ₗ derivation 1 W' hW' + derivation 1 W' hW' ∘ₗ
    derivation 1 W hW) (linearMap_ext ?_ fun x X hX => ?_) X
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, derivation_one, map_zero, add_zero]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply] at hX ⊢
    rw [derivation_cons, derivation_cons, derivation_cons, map_add, map_add, map_smul, map_smul, derivation_cons,
      derivation_cons, derivation_mul_of_mem hW (hW' x), derivation_mul_of_mem hW' (hW x), ← h, ← hX]
    have h1 : sign (1 * (1 + p x)) = -sign (1 * p x) := by
      rcases zero_or_one (p x) with e | e <;> rw [e] <;> simp [sign_one, sign_zero, show (1 : ZMod 2) + 1 = 0 by decide]
    have h2 : sign (1 * p x) * sign (1 * p x) = 1 := sign_sq _
    rw [h1, zero_mul, sign_zero, one_smul]
    simp only [smul_add, smul_smul, h2, one_smul, add_mul, mul_add, neg_smul]
    abel

/-- **Euler's homotopy.** Let `D K + K D` be the weight, and let `D` respect the degrees. Then `K (X / weight)` is a homotopy for `D`, up to
the terms of the weight zero. -/
theorem divideWeight_homotopy {deg : L → ℤ} {c : ℤ} {D K : Poly p →ₗ[ℂ] Poly p} (hD : ShiftsDegree deg deg 0 D)
    (h : ∀ X, D (K X) + K (D X) = weightOperator deg c X) (X : Poly p) :
    D (K (divideWeight deg c X)) + K (divideWeight deg c (D X)) = X - weightZero deg c X := by
  rw [← weight_divide, ← h, divideWeight, hD.comm]

end HTProof.Graded

end

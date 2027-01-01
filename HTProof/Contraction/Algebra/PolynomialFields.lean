module

public import HTProof.Contraction.Algebra.LetterDegrees
public import HTProof.Contraction.Algebra.OperatorPolynomials
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Vector fields with polynomial coefficients

Layer A. Let `v = ∑_a v_a(x) ∂/∂x_a` be a vector field on `ℂ^H` with polynomial coefficients (`PolyField`). In momentum space the coordinate
`x_a` acts as the derivative in the component `a` of the momentum, and `∂/∂x_a` acts as the product with this component. The momenta are the
vectors `y_j` in the polynomials of `GroupCochains.lean`. So the coefficients of a vector field become operators `f(∂/∂y_j)` for polynomials
`f` (`derivAt j f`). They have the following properties.

* `f ↦ f(∂/∂y_j)` is a homomorphism of algebras. The operators commute with all operators which commute with the derivatives in the
  components of `y_j` (`derivAt_comm`).
* The commutator with the component `b` of `y_j` is the operator for `∂f/∂x_b` (`derivAt_mom_mul`). This gives the commutator with the
  contraction of the forms with `y_j` (`derivAt_contract`).
* The operators preserve the parity and the degree of the forms.

A vector field `v` and operators `B_a` give the operator `∑_a B_a v_a(∂/∂y_0)` (`fieldSum`). The contractions with vector fields in
`FieldContraction.lean` are of this form.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

open MvPolynomial (X)

variable {H : ℕ}

/-! ### Vector fields -/

/-- **Vector fields** on `ℂ^H` with polynomial coefficients: `v a` is the coefficient of `∂/∂x_a`. -/
abbrev PolyField (H : ℕ) : Type := Fin H → MvPolynomial (Fin H) ℂ

namespace PolyField

/-- The vector field `f ∂/∂x_a`. -/
def single (a : Fin H) (f : MvPolynomial (Fin H) ℂ) : PolyField H := Pi.single a f

/-- **The Euler field** `e = ∑_a x_a ∂/∂x_a`. -/
def euler : PolyField H := X

/-- The vector field `x_a e`. The fields `∂/∂x_a`, `x_a ∂/∂x_b` and `x_a e` come from the projective transformations. -/
def mulEuler (a : Fin H) : PolyField H := fun b => X a * X b

/-- The commutator with `∂/∂x_b`: the coefficients are differentiated. -/
def deriv (b : Fin H) : PolyField H →ₗ[ℂ] PolyField H := LinearMap.compLeft (MvPolynomial.pderiv b).toLinearMap (Fin H)

theorem deriv_single (a b : Fin H) (f : MvPolynomial (Fin H) ℂ) : deriv b (single a f) = single a (MvPolynomial.pderiv b f) :=
  funext fun c => Pi.apply_single (fun _ => MvPolynomial.pderiv b) (fun _ => map_zero _) a f c

theorem deriv_translation (a b : Fin H) : deriv b (single a 1) = 0 := by
  rw [deriv_single, MvPolynomial.pderiv_one, single, Pi.single_zero]

theorem deriv_linear (a b c : Fin H) : deriv c (single a (X b)) = (if b = c then (1 : ℂ) else 0) • single a 1 := by
  rw [deriv_single, MvPolynomial.pderiv_X, Pi.single_apply]
  split <;> simp [single]

theorem deriv_euler (b : Fin H) : deriv b euler = single b 1 := funext fun c => MvPolynomial.pderiv_X b c

theorem deriv_mulEuler (a b : Fin H) :
    deriv b (mulEuler a) = (if a = b then (1 : ℂ) else 0) • euler + single b (X a) := funext fun c => by
  refine (MvPolynomial.pderiv_mul (f := X a) (g := X c)).trans ?_
  simp [single, euler, Pi.single_apply, ite_apply]

theorem euler_eq_sum : (euler : PolyField H) = ∑ a, single a (X a) := (Finset.univ_sum_single (X : PolyField H)).symm

/-- The vector field `w` is the image of `v` under the linear map `x ↦ A x`: `w (A x) = A v(x)`. -/
def IsImage (A : Matrix (Fin H) (Fin H) ℂ) (v w : PolyField H) : Prop :=
  ∀ b, MvPolynomial.aeval (fun a => ∑ c, A a c • (X c : MvPolynomial (Fin H) ℂ)) (w b) = ∑ a, A b a • v a

theorem isImage_euler (A : Matrix (Fin H) (Fin H) ℂ) : IsImage A euler euler := MvPolynomial.aeval_X _

theorem isImage_translation (A : Matrix (Fin H) (Fin H) ℂ) (a : Fin H) : IsImage A (single a 1) (∑ b, A b a • single b 1) := fun b => by
  simp [single, Pi.single_apply, Finset.sum_apply]

end PolyField

/-! ### Differential operators -/

/-- The derivatives in the components of a vector commute. -/
theorem partialDeriv_mom_commute (j : ℕ) (a b : Fin H) :
    Commute (partialDeriv (.mom j a) : Module.End ℂ (Cochain H)) (partialDeriv (.mom j b)) := LinearMap.ext fun Z => by
  refine (partialDeriv_exchange (p := ChainLetter.parity (H := H)) (.mom j a) (.mom j b) Z).trans ?_
  change sign ((0 : ZMod 2) * 0) • _ = _
  rw [zero_mul, Graded.sign_zero, one_smul]
  rfl

/-- **The differential operator** `f(∂/∂y_j)` on the polynomials in vectors and forms. -/
def derivAt (j : ℕ) : MvPolynomial (Fin H) ℂ →ₐ[ℂ] Module.End ℂ (Cochain H) := commutingPolynomial (partialDeriv_mom_commute j)

section DerivAt

variable {j : ℕ}

theorem derivAt_X (a : Fin H) : derivAt j (X a) = partialDeriv (.mom j a) := commutingPolynomial_X _ a

theorem derivAt_mul_X (f : MvPolynomial (Fin H) ℂ) (a : Fin H) (Z : Cochain H) :
    derivAt j (f * X a) Z = derivAt j f (partialDeriv (.mom j a) Z) := commutingPolynomial_mul_X _ f a Z

/-- **Operators which commute with the derivatives** in the components of `y_j` commute with the operators `f(∂/∂y_j)`. More generally, the
operator can replace the derivatives in `y_i` by the derivatives in `y_j`. -/
theorem derivAt_comm {i : ℕ} {A : Module.End ℂ (Cochain H)} (h : ∀ a Z, partialDeriv (.mom j a) (A Z) = A (partialDeriv (.mom i a) Z))
    (f : MvPolynomial (Fin H) ℂ) (Z : Cochain H) : derivAt j f (A Z) = A (derivAt i f Z) :=
  (commutingPolynomial_comm _ _ (fun a Z => (h a Z).symm) f Z).symm

theorem derivAt_mem_lettersIn (f : MvPolynomial (Fin H) ℂ) {P : ChainLetter H → Prop} {Z : Cochain H} (hZ : Z ∈ lettersIn _ P) :
    derivAt j f Z ∈ lettersIn _ P :=
  commutingPolynomial_mem (partialDeriv_mom_commute j) (N := (lettersIn _ P).toSubmodule)
    (fun a _ hZ => partialDeriv_mem_lettersIn (p := ChainLetter.parity) (.mom j a) hZ) f hZ

/-- **Factors which do not contain** `y_j` pass the operators `f(∂/∂y_j)`. -/
theorem derivAt_mul_left {Y : Cochain H} (hY : ∀ a, partialDeriv (.mom j a) Y = 0) (f : MvPolynomial (Fin H) ℂ) (Z : Cochain H) :
    derivAt j f (Y * Z) = Y * derivAt j f Z := by
  refine derivAt_comm (A := LinearMap.mulLeft ℂ Y) (fun a Z => ?_) f Z
  have h : partialDeriv (.mom j a) (Y * Z) = partialDeriv (.mom j a) Y * Z +
      twist _ (ChainLetter.parity (.mom j a)) Y * partialDeriv (.mom j a) Z := derivation_mul _ Y Z
  rw [hY, zero_mul, zero_add, show ChainLetter.parity (.mom j a) = 0 from rfl, twist_zero] at h
  exact h

/-- **The commutator with a component of** `y_j`: the polynomial is differentiated. -/
theorem derivAt_mom_mul (f : MvPolynomial (Fin H) ℂ) (b : Fin H) (Z : Cochain H) :
    derivAt j f (mom j b * Z) = mom j b * derivAt j f Z + derivAt j (MvPolynomial.pderiv b f) Z := by
  have h (a : Fin H) (Z : Cochain H) : partialDeriv (.mom j a) (mom j b * Z) =
      mom j b * partialDeriv (.mom j a) Z + if a = b then Z else 0 := by
    have h1 := partialDeriv_even_mul (p := ChainLetter.parity (H := H)) (.mom j a) (mom_mem j b) Z
    have h2 : partialDeriv (.mom j a) (mom j b) = if a = b then (1 : Cochain H) else 0 :=
      (partialDeriv_letter _ _).trans (if_congr (by simp [eq_comm]) rfl rfl)
    rw [h1, h2, add_comm, ite_mul, one_mul, zero_mul]
  induction f using MvPolynomial.induction_on generalizing Z with
  | C z =>
    rw [MvPolynomial.pderiv_C, map_zero, LinearMap.zero_apply, add_zero, derivAt, commutingPolynomial_C, commutingPolynomial_C,
      mul_smul_comm]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg, mul_add]; abel
  | mul_X f a hf =>
    rw [derivAt_mul_X, derivAt_mul_X, h, map_add, hf, MvPolynomial.pderiv_mul, map_add, LinearMap.add_apply, derivAt_mul_X,
      MvPolynomial.pderiv_X, add_assoc]
    refine (add_right_inj _).mpr ((add_right_inj _).mpr ?_)
    by_cases h1 : a = b
    · rw [ite_eq_left h1, h1, Pi.single_eq_same, mul_one]
    · rw [ite_eq_right h1, Pi.single_eq_of_ne h1, mul_zero, map_zero, map_zero, LinearMap.zero_apply]

/-- **The commutator with the contraction** of the forms with `y_j`. -/
theorem derivAt_contract (f : MvPolynomial (Fin H) ℂ) (Z : Cochain H) : derivAt j f (contract (mom j) Z) =
    contract (mom j) (derivAt j f Z) + ∑ b, derivAt j (MvPolynomial.pderiv b f) (partialDeriv (.form b) Z) := by
  have h (b : Fin H) : derivAt j f (partialDeriv (.form b) Z) = partialDeriv (.form b) (derivAt j f Z) :=
    derivAt_comm (fun a Z => by
      refine (partialDeriv_exchange (p := ChainLetter.parity (H := H)) (.mom j a) (.form b) Z).trans ?_
      change sign ((0 : ZMod 2) * 1) • _ = _
      rw [zero_mul, Graded.sign_zero, one_smul]) f Z
  rw [contract_apply, contract_apply, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [derivAt_mom_mul, h]

/-- The operators `f(∂/∂y_j)` preserve the degree of the forms. -/
theorem derivAt_formDegree (f : MvPolynomial (Fin H) ℂ) : ShiftsDegree formDegree formDegree 0 (derivAt j f) := fun g Z => by
  have h (a : Fin H) : ShiftsDegree formDegree formDegree 0 (partialDeriv (.mom j a) : Module.End ℂ (Cochain H)) := partialDeriv_shifts rfl
  simp only [ShiftsDegree, add_zero] at h ⊢
  exact (derivAt_comm (fun a Z => (h a g Z).symm) f Z).symm

end DerivAt

/-! ### Sums over the coefficients of a vector field -/

/-- **The operator** `∑_a B_a v_a(∂/∂y_0)` of a vector field `v`, for given operators `B_a`. -/
def fieldSum (B : Fin H → Module.End ℂ (Cochain H)) : PolyField H →ₗ[ℂ] Module.End ℂ (Cochain H) where
  toFun v := ∑ a, B a ∘ₗ derivAt 0 (v a)
  map_add' v w := by simp only [Pi.add_apply, map_add, LinearMap.comp_add, Finset.sum_add_distrib]
  map_smul' z v := by simp only [Pi.smul_apply, map_smul, LinearMap.comp_smul, Finset.smul_sum, RingHom.id_apply]

theorem fieldSum_apply (B : Fin H → Module.End ℂ (Cochain H)) (v : PolyField H) (Z : Cochain H) :
    fieldSum B v Z = ∑ a, B a (derivAt 0 (v a) Z) := LinearMap.sum_apply _ _ _

/-- The degree of the sum, if the operators `B_a` and the operators for the coefficients shift the degree by `e` and `e'`. -/
theorem fieldSum_shifts {B : Fin H → Module.End ℂ (Cochain H)} {deg : ChainLetter H → ℤ} {e e' : ℤ} (hB : ∀ a, ShiftsDegree deg deg e (B a))
    {v : PolyField H} (hv : ∀ a, ShiftsDegree deg deg e' (derivAt 0 (v a))) : ShiftsDegree deg deg (e' + e) (fieldSum B v) :=
  ShiftsDegree.sum fun a _ => (hB a).comp (hv a)

/-- **The commutator with a product.** Let `B_a P = P' B_a` for the operators `B_a`, and let the commutator of `f(∂/∂y_0)` with `P` be the
operator for `∂f/∂x_b`. Then the commutator of the sum with these products is the sum for `∂v/∂x_b`. -/
theorem fieldSum_mul {B : Fin H → Module.End ℂ (Cochain H)} {P P' : Cochain H} (hB : ∀ a Z, B a (P * Z) = P' * B a Z) {b : Fin H}
    (hP : ∀ f Z, derivAt 0 f (P * Z) = P * derivAt 0 f Z + derivAt 0 (MvPolynomial.pderiv b f) Z) (v : PolyField H) (Z : Cochain H) :
    fieldSum B v (P * Z) = P' * fieldSum B v Z + fieldSum B (v.deriv b) Z := by
  rw [fieldSum_apply, fieldSum_apply, fieldSum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [hP, map_add, hB]; rfl

end HTProof.Graded

end

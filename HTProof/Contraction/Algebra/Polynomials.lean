module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.IntUnitsPower
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

/-!
# Polynomials in even and odd letters

Layer A. Let `L` be a set of letters with the parities `p x`, which are elements of `ZMod 2`: `0` is
even and `1` is odd. `Poly p` is the free graded commutative algebra over `ℂ` on these letters,
`var p x` is the letter `x`, and `x y = (-1)^(p x p y) y x`.

* Homomorphisms are given by their values on the letters (`lift`, `algHom_ext`).
* A linear map `Φ` is given by a recursion `Φ (x X) = A x X + B x (Φ X)` for the letters `x`
  (`recursion`, `linearMap_ext`).
* `twist k` multiplies each letter `x` by the sign `(-1)^(k p x)`, and `parts p i` is the space of
  the polynomials of parity `i`. This is a grading, and polynomials of the parities `i` and `j`
  commute up to the sign `(-1)^(i j)` (`GradedCommutative`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

/-! ### Signs -/

/-- The sign `(-1)^i` of a parity `i`. -/
def sign (i : ZMod 2) : ℂ := if i = 0 then 1 else -1

/-- There are two parities. -/
theorem zero_or_one : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide

/-- The sign of the even parity. -/
theorem sign_zero : sign 0 = 1 := ite_eq_left rfl

/-- The sign of the odd parity. -/
theorem sign_one : sign 1 = -1 := ite_eq_right (by decide)

/-- Signs are multiplicative. -/
theorem sign_add (i j : ZMod 2) : sign (i + j) = sign i * sign j := by
  rcases zero_or_one i with rfl | rfl <;> rcases zero_or_one j with rfl | rfl <;>
    simp [sign_zero, sign_one, show (1 + 1 : ZMod 2) = 0 from rfl]

/-- The square of a sign is one. -/
theorem sign_sq (i : ZMod 2) : sign i * sign i = 1 := by
  rw [← sign_add, CharTwo.add_self_eq_zero, sign_zero]

/-- The sign of the parity of a number `n` is `(-1)^n`. -/
theorem sign_natCast (n : ℕ) : sign n = (-1) ^ n := by
  induction n with
  | zero => exact sign_zero
  | succ n ih => rw [Nat.cast_succ, sign_add, ih, sign_one, pow_succ]

/-! ### The algebra -/

section Algebra

variable {L : Type*} (p : L → ZMod 2)

/-- The relations between two letters. -/
inductive Exchange : FreeAlgebra ℂ L → FreeAlgebra ℂ L → Prop
  /-- Two letters are exchanged with the sign of their parities. -/
  | swap (x y : L) : Exchange (FreeAlgebra.ι ℂ x * FreeAlgebra.ι ℂ y)
      (sign (p x * p y) • (FreeAlgebra.ι ℂ y * FreeAlgebra.ι ℂ x))

/-- **The polynomials in even and odd letters**: the free graded commutative algebra over `ℂ` on the
letters `x : L` with the parities `p x`. -/
def Poly := RingQuot (Exchange p)

/-- The polynomials are a ring. -/
instance : Ring (Poly p) := inferInstanceAs (Ring (RingQuot (Exchange p)))

/-- The polynomials are an algebra over the complex numbers. -/
instance : Algebra ℂ (Poly p) := inferInstanceAs (Algebra ℂ (RingQuot (Exchange p)))

/-- The letter `x`. -/
def var (x : L) : Poly p := RingQuot.mkAlgHom ℂ (Exchange p) (FreeAlgebra.ι ℂ x)

/-- Two letters commute up to the sign of their parities. -/
theorem var_mul_var (x y : L) : var p x * var p y = sign (p x * p y) • (var p y * var p x) := by
  simpa only [var, map_mul, map_smul] using! RingQuot.mkAlgHom_rel ℂ (Exchange.swap (p := p) x y)

/-- The exchange of two letters in front of a polynomial. -/
theorem swap (x y : L) (X : Poly p) :
    var p x * (var p y * X) = sign (p x * p y) • (var p y * (var p x * X)) := by
  rw [← mul_assoc, var_mul_var, smul_mul_assoc, mul_assoc]

variable {p}

/-- **Induction.** A property which passes to linear combinations holds for all polynomials if it
holds for `1` and passes from `X` to `x X` for all letters `x`. -/
theorem Poly.induction {C : Poly p → Prop} (one : C 1) (cons : ∀ x X, C X → C (var p x * X))
    (add : ∀ X Y, C X → C Y → C (X + Y)) (smul : ∀ (z : ℂ) X, C X → C (z • X)) (X : Poly p) :
    C X := by
  obtain ⟨X, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Exchange p) X
  let q : FreeAlgebra ℂ L →ₐ[ℂ] Poly p := RingQuot.mkAlgHom ℂ (Exchange p)
  suffices h : ∀ Y, C Y → C (q X * Y) by simpa only [mul_one] using! h 1 one
  induction X using FreeAlgebra.induction with
  | grade0 z =>
    intro Y hY
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact smul z Y hY
  | grade1 x => exact cons x
  | mul a b ha hb =>
    intro Y hY
    rw [map_mul, mul_assoc]
    exact ha _ (hb _ hY)
  | add a b ha hb =>
    intro Y hY
    rw [map_add, add_mul]
    exact add _ _ (ha _ hY) (hb _ hY)

/-- Two linear maps `Φ`, `Ψ` are equal if they agree on `1`, and if `Φ X = Ψ X` implies
`Φ (x X) = Ψ (x X)` for all letters `x`. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module ℂ N] {Φ Ψ : Poly p →ₗ[ℂ] N}
    (one : Φ 1 = Ψ 1) (cons : ∀ x X, Φ X = Ψ X → Φ (var p x * X) = Ψ (var p x * X)) : Φ = Ψ :=
  LinearMap.ext fun X => by
    induction X using Poly.induction with
    | one => exact one
    | cons x X ih => exact cons x X ih
    | add X Y hX hY => rw [map_add, map_add, hX, hY]
    | smul z X hX => rw [map_smul, map_smul, hX]

section Lift

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The homomorphism with the values `f x` on the letters `x`. -/
def lift (f : L → A) (h : ∀ x y, f x * f y = sign (p x * p y) • (f y * f x)) : Poly p →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ f, by
    rintro _ _ ⟨x, y⟩
    simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using h x y⟩

/-- The value of `lift f` on a letter. -/
theorem lift_var {f : L → A} (h : ∀ x y, f x * f y = sign (p x * p y) • (f y * f x)) (x : L) :
    lift f h (var p x) = f x := by
  erw [lift, var, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Two homomorphisms which agree on the letters are equal. -/
theorem algHom_ext {f g : Poly p →ₐ[ℂ] A} (h : ∀ x, f (var p x) = g (var p x)) : f = g :=
  AlgHom.toLinearMap_injective <| linearMap_ext (by simp) fun x X hX => by
    simp only [AlgHom.toLinearMap_apply] at hX ⊢
    rw [map_mul, map_mul, h, hX]

/-- If the values on the letters are in a subalgebra, all values are. -/
theorem algHom_mem {f : Poly p →ₐ[ℂ] A} (S : Subalgebra ℂ A) (h : ∀ x, f (var p x) ∈ S)
    (X : Poly p) : f X ∈ S := by
  induction X using Poly.induction with
  | one => rw [map_one]; exact S.one_mem
  | cons x X ih => rw [map_mul]; exact S.mul_mem (h x) ih
  | add X Y hX hY => rw [map_add]; exact S.add_mem hX hY
  | smul z X hX => rw [map_smul]; exact S.smul_mem hX z

end Lift

section Recursion

variable {N : Type*} [AddCommGroup N] [Module ℂ N] (A : L → Poly p →ₗ[ℂ] N) (B : L → N →ₗ[ℂ] N)

/-- The operator `(X, n) ↦ (x X, A x X + B x n)` of a letter `x`. -/
def recursionStep (x : L) : Module.End ℂ (Poly p × N) :=
  (LinearMap.mulLeft ℂ (var p x) ∘ₗ LinearMap.fst ℂ _ _).prod ((A x).coprod (B x))

variable (n₀ : N) (hB : ∀ x y n, B x (B y n) = sign (p x * p y) • B y (B x n))
  (hA : ∀ x y X, A x (var p y * X) + B x (A y X) =
    sign (p x * p y) • (A y (var p x * X) + B y (A x X)))

/-- The homomorphism which maps the letter `x` to the operator `recursionStep x`. -/
def recursionHom : Poly p →ₐ[ℂ] Module.End ℂ (Poly p × N) :=
  lift (recursionStep A B) fun x y => LinearMap.ext fun Z => Prod.ext (swap p x y Z.1) (by
    change A x (var p y * Z.1) + B x (A y Z.1 + B y Z.2) =
      sign (p x * p y) • (A y (var p x * Z.1) + B y (A x Z.1 + B x Z.2))
    rw [map_add, map_add, ← add_assoc, hA, hB, ← smul_add, add_assoc])

/-- **Recursion.** The linear map `Φ` with `Φ 1 = n₀` and `Φ (x X) = A x X + B x (Φ X)` for all
letters `x`. It exists if the right side respects the exchange of two letters. -/
def recursion : Poly p →ₗ[ℂ] N :=
  LinearMap.snd ℂ _ _ ∘ₗ LinearMap.applyₗ ((1, n₀) : Poly p × N) ∘ₗ
    (recursionHom A B hB hA).toLinearMap

/-- The value of the recursion on `1`. -/
theorem recursion_one : recursion A B n₀ hB hA 1 = n₀ := by
  change (recursionHom A B hB hA 1 (1, n₀)).2 = n₀
  rw [map_one]
  rfl

/-- The recursion for a product with a letter in front. -/
theorem recursion_cons (x : L) (X : Poly p) : recursion A B n₀ hB hA (var p x * X) =
    A x X + B x (recursion A B n₀ hB hA X) := by
  have h : ∀ X, (recursionHom A B hB hA X (1, n₀)).1 = X := fun X => by
    induction X using Poly.induction with
    | one => rw [map_one]; rfl
    | cons x X ih => rw [map_mul, recursionHom, lift_var]; exact congrArg (var p x * ·) ih
    | add X Y hX hY => rw [map_add, LinearMap.add_apply, Prod.fst_add, hX, hY]
    | smul z X hX => rw [map_smul, LinearMap.smul_apply, Prod.smul_fst, hX]
  change (recursionHom A B hB hA (var p x * X) (1, n₀)).2 = _
  rw [map_mul, recursionHom, lift_var]
  exact congrArg (A x · + _) (h X)

end Recursion

end Algebra

end HTProof.Graded

end

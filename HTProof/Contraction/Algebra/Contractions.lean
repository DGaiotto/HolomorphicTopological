module

public import HTProof.Contraction.Algebra.Parity
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp

/-!
# Letters in a set

Layer A. `lettersIn p P` is the algebra of the polynomials in the letters with the property `P`. This file also contains the operators which replace pairs of
letters by their values under a `Rule`.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Nat

variable {L : Type*} {p : L → ZMod 2}

variable (p) in
/-- The polynomials in the letters with the property `P`. -/
def lettersIn (P : L → Prop) : Subalgebra ℂ (Poly p) := Algebra.adjoin ℂ (var p '' {x | P x})

/-- A letter with the property `P` is a polynomial in these letters. -/
theorem var_mem_lettersIn {P : L → Prop} {x : L} (h : P x) : var p x ∈ lettersIn p P :=
  Algebra.subset_adjoin ⟨x, h, rfl⟩

/-- A weaker property allows more letters. -/
theorem lettersIn_mono {P Q : L → Prop} (h : ∀ x, P x → Q x) : lettersIn p P ≤ lettersIn p Q :=
  Algebra.adjoin_mono (Set.image_mono h)

/-- **A rule for contractions.** The value `pair x y` replaces the letters `x` and `y`. It has the
parity of `x y` and is graded symmetric. The letters with the property `P` are never contracted, and
all values are polynomials in these letters. -/
structure Rule (p : L → ZMod 2) (P : L → Prop) where
  /-- The polynomial which replaces two letters. -/
  pair : L → L → Poly p
  /-- The value has the parity of the product of the two letters. -/
  parity : ∀ x y, pair x y ∈ parts p (p x + p y)
  /-- The value is graded symmetric. -/
  symm : ∀ x y, pair x y = sign (p x * p y) • pair y x
  /-- The letters with the property `P` are not contracted. -/
  passive : ∀ x y, P y → pair x y = 0
  /-- The values are polynomials in the letters with the property `P`. -/
  closed : ∀ x y, pair x y ∈ lettersIn p P

namespace Rule

variable {P : L → Prop} (C : Rule p P)

/-! ### The contractions of one letter -/

/-- The contractions of the letter `x` with one letter of a polynomial: the left derivation of the
parity of `x` with the values `pair x y`. -/
def leg (x : L) : Poly p →ₗ[ℂ] Poly p := derivation (p x) (C.pair x) (C.parity x)

/-- The contractions of `x` with a product: with the first letter `y`, or with a later one. -/
theorem leg_cons (x y : L) (X : Poly p) : C.leg x (var p y * X) =
    C.pair x y * X + sign (p x * p y) • (var p y * C.leg x X) := derivation_cons _ y X

/-! ### One contraction -/

/-- **One contraction**: the sum over all ways to move two letters `x`, `y` of a polynomial to the
front, in this order, and to replace them by `pair x y`. -/
def once : Module.End ℂ (Poly p) :=
  recursion (fun x => C.leg x) (fun x => LinearMap.mulLeft ℂ (var p x)) 0
    (fun x y X => swap p x y X) fun x y X => by
      simp only [leg_cons, LinearMap.mulLeft_apply, C.symm y x, smul_add, smul_smul, smul_mul_assoc,
        mul_comm (p y), sign_sq, one_smul]
      abel

/-! ### Several contractions -/

/-- **The sum over all ways to contract `m` pairs of letters.** In `once^m` each set of `m` pairs is
counted `m!` times. -/
def contract (m : ℕ) : Poly p →ₗ[ℂ] Poly p := (m ! : ℂ)⁻¹ • C.once ^ m

/-- The definition of `contract m`, applied to a polynomial. -/
theorem contract_apply (m : ℕ) (X : Poly p) :
    C.contract m X = (m ! : ℂ)⁻¹ • (C.once ^ m) X := rfl

end Rule

end HTProof.Graded

end

module

public import HTProof.Contraction.Algebra.Polynomials

/-!
# The parity of polynomials, homomorphisms and derivations

Layer A. `parts p i` is the space of the polynomials of parity `i` in the letters `x` with the
parities `p x`. It consists of the polynomials which are multiplied by `(-1)^i` if the sign of each
odd letter is changed (`twist p 1`).

* The spaces `parts p i` are a grading of the algebra, and `X Y = (-1)^(i j) Y X` for polynomials of
  the parities `i` and `j`. An algebra with this property is called `GradedCommutative`.
* A homomorphism is given by polynomials `f x` of the parities `p x` (`subst`), for example the one
  which keeps the letters with a property `q` and maps the others to zero (`keep`).
* `derivation k W` is the left derivation of the parity `k` with the values `W x` on the letters:
  `D (X Y) = D X Y + (-1)^(k i) X D Y` for `X` of the parity `i`.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical DirectSum

variable {L L' : Type*} {p : L → ZMod 2} {p' : L' → ZMod 2}

/-! ### Changing the signs of the odd letters -/

variable (p) in
/-- The homomorphism which multiplies each letter `x` by the sign `(-1)^(k p x)`. -/
def twist (k : ZMod 2) : Poly p →ₐ[ℂ] Poly p :=
  lift (fun x => sign (k * p x) • var p x) fun x y => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, var_mul_var, smul_comm, mul_comm (sign _)]

/-- The value of `twist k` on a letter. -/
theorem twist_var (k : ZMod 2) (x : L) : twist p k (var p x) = sign (k * p x) • var p x :=
  lift_var _ x

/-- The change of signs for `k = 0` is the identity. -/
theorem twist_zero (X : Poly p) : twist p 0 X = X := by
  refine AlgHom.congr_fun (φ₂ := AlgHom.id ℂ _) (algHom_ext fun x => ?_) X
  rw [twist_var, zero_mul, sign_zero, one_smul, AlgHom.id_apply]

/-! ### The grading -/

variable (p) in
/-- The polynomials of parity `i`. -/
def parts (i : ZMod 2) : Submodule ℂ (Poly p) :=
  LinearMap.ker ((twist p 1).toLinearMap - sign i • LinearMap.id)

/-- A polynomial has the parity `i` if it is multiplied by `(-1)^i` under the change of the signs of
the odd letters. -/
theorem mem_parts {i : ZMod 2} {X : Poly p} : X ∈ parts p i ↔ twist p 1 X = sign i • X := by
  simp [parts, sub_eq_zero]

/-- A polynomial of the parity `i` is multiplied by `(-1)^(k i)`. -/
theorem twist_of_mem {i : ZMod 2} {X : Poly p} (hX : X ∈ parts p i) (k : ZMod 2) :
    twist p k X = sign (k * i) • X := by
  rcases zero_or_one k with rfl | rfl
  · rw [twist_zero, zero_mul, sign_zero, one_smul]
  · rw [mem_parts.mp hX, one_mul]

/-- The letter `x` has the parity `p x`. -/
theorem var_mem (x : L) : var p x ∈ parts p (p x) := by rw [mem_parts, twist_var, one_mul]

/-- The parities add up in products. -/
instance : SetLike.GradedMonoid (parts p) where
  one_mem := by rw [mem_parts, map_one, sign_zero, one_smul]
  mul_mem i j X Y hX hY := by
    rw [mem_parts, map_mul, mem_parts.mp hX, mem_parts.mp hY, smul_mul_smul_comm, sign_add]

/-- Constants are even. -/
theorem one_mem : (1 : Poly p) ∈ parts p 0 := SetLike.GradedOne.one_mem

/-- The parities add up in products. -/
theorem mul_mem {i j : ZMod 2} {X Y : Poly p} (hX : X ∈ parts p i) (hY : Y ∈ parts p j) :
    X * Y ∈ parts p (i + j) := SetLike.GradedMul.mul_mem hX hY

/-! ### Graded commutative algebras -/

/-- **Graded commutative algebras**: odd elements anticommute, and even elements commute with all
elements. -/
class GradedCommutative {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A) :
    Prop where
  /-- Elements of the parities `i` and `j` commute up to the sign `(-1)^(i j)`. -/
  exchange {i j : ZMod 2} {a b : A} : a ∈ 𝒜 i → b ∈ 𝒜 j → a * b = sign (i * j) • (b * a)

/-- A letter passes a polynomial up to the signs of its odd letters. -/
theorem mul_var (X : Poly p) (y : L) : X * var p y = var p y * twist p (p y) X := by
  refine LinearMap.congr_fun (f := LinearMap.mulRight ℂ (var p y))
    (g := LinearMap.mulLeft ℂ (var p y) ∘ₗ (twist p (p y)).toLinearMap)
    (linearMap_ext (by simp) fun x X hX => ?_) X
  change var p x * X * var p y = var p y * twist p (p y) (var p x * X)
  change X * var p y = var p y * twist p (p y) X at hX
  rw [mul_assoc, hX, swap, map_mul, twist_var, smul_mul_assoc, mul_smul_comm, mul_comm (p x)]

/-- An element of the parity `i` passes a polynomial `Y` up to the signs of the odd letters of
`Y`. -/
theorem mul_eq_twist_mul {i : ZMod 2} {X : Poly p} (hX : X ∈ parts p i) (Y : Poly p) :
    X * Y = twist p i Y * X := by
  induction Y using Poly.induction with
  | one => rw [map_one, mul_one, one_mul]
  | cons y Y ih =>
    rw [map_mul, mul_assoc, ← ih, ← mul_assoc, mul_var, twist_of_mem hX, twist_var, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_comm (p y)]
  | add Y Z hY hZ => rw [map_add, mul_add, add_mul, hY, hZ]
  | smul z Y hY => rw [map_smul, mul_smul_comm, smul_mul_assoc, hY]

/-- The polynomials in even and odd letters are graded commutative. -/
instance : GradedCommutative (parts p) where
  exchange hX hY := by rw [mul_eq_twist_mul hX, twist_of_mem hY, smul_mul_assoc]

/-! ### Homomorphisms -/

/-- The homomorphism which replaces the letters `x` by polynomials `f x` of the same parity. -/
def subst (f : L → Poly p') (hf : ∀ x, f x ∈ parts p' (p x)) : Poly p →ₐ[ℂ] Poly p' :=
  lift f fun x y => GradedCommutative.exchange (hf x) (hf y)

/-- The value of `subst f` on a letter. -/
theorem subst_var {f : L → Poly p'} (hf : ∀ x, f x ∈ parts p' (p x)) (x : L) :
    subst f hf (var p x) = f x := lift_var _ x

/-- A homomorphism which preserves the parities of the letters respects the change of the signs of
the odd letters. -/
theorem twist_map {f : Poly p →ₐ[ℂ] Poly p'} (hf : ∀ x, f (var p x) ∈ parts p' (p x)) (X : Poly p) :
    twist p' 1 (f X) = f (twist p 1 X) := by
  refine AlgHom.congr_fun (φ₁ := (twist p' 1).comp f) (φ₂ := f.comp (twist p 1))
    (algHom_ext fun x => ?_) X
  rw [AlgHom.comp_apply, mem_parts.mp (hf x), AlgHom.comp_apply, twist_var, map_smul, one_mul]

/-- A homomorphism which preserves the parities of the letters preserves all parities. -/
theorem map_mem {f : Poly p →ₐ[ℂ] Poly p'} (hf : ∀ x, f (var p x) ∈ parts p' (p x)) {i : ZMod 2}
    {X : Poly p} (hX : X ∈ parts p i) : f X ∈ parts p' i := by
  rw [mem_parts, twist_map hf, mem_parts.mp hX, map_smul]

/-- `subst f` preserves the parities. -/
theorem subst_mem {f : L → Poly p'} (hf : ∀ x, f x ∈ parts p' (p x)) {i : ZMod 2} {X : Poly p}
    (hX : X ∈ parts p i) : subst f hf X ∈ parts p' i :=
  map_mem (fun x => by rw [subst_var]; exact hf x) hX

variable (p) in
/-- The homomorphism which keeps the letters with the property `q` and maps all others to zero. -/
def keep (q : L → Prop) : Poly p →ₐ[ℂ] Poly p :=
  subst (fun x => if q x then var p x else 0) fun x => by
    split
    exacts [var_mem x, Submodule.zero_mem _]

/-- The value of `keep q` on a letter. -/
theorem keep_var (q : L → Prop) (x : L) : keep p q (var p x) = if q x then var p x else 0 :=
  subst_var _ x

/-! ### Derivations -/

section Derivation

variable (k : ZMod 2) (W : L → Poly p) (hW : ∀ x, W x ∈ parts p (k + p x))

/-- **The left derivation** of the parity `k` with the values `W x` on the letters `x`. -/
def derivation : Poly p →ₗ[ℂ] Poly p :=
  recursion (fun x => LinearMap.mulLeft ℂ (W x))
    (fun x => sign (k * p x) • LinearMap.mulLeft ℂ (var p x)) 0
    (fun x y X => by
      simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, mul_smul_comm, swap p x y]
      module)
    fun x y X => by
      have h (x y) : var p x * (W y * X) = sign (p x * (k + p y)) • (W y * (var p x * X)) := by
        rw [← mul_assoc, GradedCommutative.exchange (var_mem x) (hW y), smul_mul_assoc, mul_assoc]
      simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, h, smul_add, smul_smul, ← sign_add]
      rw [add_comm]
      congr 2
      · exact congrArg sign ((show ∀ k a b : ZMod 2, k * a + a * (k + b) = a * b by decide) _ _ _)
      · rw [(show ∀ k a b : ZMod 2, a * b + (k * b + b * (k + a)) = 0 by decide), sign_zero,
          one_smul]

variable {k W}

/-- The derivative of a constant is zero. -/
theorem derivation_one : derivation k W hW 1 = 0 := recursion_one _ _ _ _ _

/-- The derivation on a product with a letter in front. -/
theorem derivation_cons (x : L) (X : Poly p) : derivation k W hW (var p x * X) =
    W x * X + sign (k * p x) • (var p x * derivation k W hW X) := recursion_cons _ _ _ _ _ _ _

/-- The value of a derivation on a letter. -/
theorem derivation_var (x : L) : derivation k W hW (var p x) = W x := by
  have h := derivation_cons hW x 1
  rwa [derivation_one, mul_zero, smul_zero, add_zero, mul_one, mul_one] at h

/-- Leibniz' rule. -/
theorem derivation_mul (X Y : Poly p) : derivation k W hW (X * Y) =
    derivation k W hW X * Y + twist p k X * derivation k W hW Y := by
  induction X using Poly.induction with
  | one => rw [derivation_one, map_one, one_mul, one_mul, zero_mul, zero_add]
  | cons x X ih =>
    rw [mul_assoc, derivation_cons, derivation_cons, ih, map_mul, twist_var]
    simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_assoc, add_assoc]
  | add X X' hX hX' => simp only [add_mul, map_add, hX, hX']; abel
  | smul z X hX => simp only [smul_mul_assoc, map_smul, hX, smul_add]

/-- Leibniz' rule for a first factor of the parity `i`. -/
theorem derivation_mul_of_mem {i : ZMod 2} {X : Poly p} (hX : X ∈ parts p i) (Y : Poly p) :
    derivation k W hW (X * Y) =
      derivation k W hW X * Y + sign (k * i) • (X * derivation k W hW Y) := by
  rw [derivation_mul, twist_of_mem hX, smul_mul_assoc]

/-- A derivation of the parity `k` passes the change of the signs of the odd letters with the sign
`(-1)^k`. -/
theorem twist_derivation (X : Poly p) :
    twist p 1 (derivation k W hW X) = sign k • derivation k W hW (twist p 1 X) := by
  refine LinearMap.congr_fun (f := (twist p 1).toLinearMap ∘ₗ derivation k W hW)
    (g := sign k • derivation k W hW ∘ₗ (twist p 1).toLinearMap)
    (linearMap_ext (by simp [derivation_one]) fun x X hX => ?_) X
  change twist p 1 (derivation k W hW X) = sign k • derivation k W hW (twist p 1 X) at hX
  change twist p 1 (derivation k W hW (var p x * X)) =
    sign k • derivation k W hW (twist p 1 (var p x * X))
  simp only [derivation_cons, map_add, map_mul, map_smul, hX, twist_var, mem_parts.mp (hW x),
    smul_mul_assoc, mul_smul_comm, sign_add, one_mul]
  module

/-- A derivation of the parity `k` changes the parity by `k`. -/
theorem derivation_mem {i : ZMod 2} {X : Poly p} (hX : X ∈ parts p i) :
    derivation k W hW X ∈ parts p (k + i) := by
  rw [mem_parts, twist_derivation, mem_parts.mp hX, map_smul, smul_smul, sign_add]

/-- **Two derivations commute** up to the sign of their parities if they do so on the letters. -/
theorem derivation_comm {k' : ZMod 2} {W' : L → Poly p} (hW' : ∀ x, W' x ∈ parts p (k' + p x))
    (h : ∀ x, derivation k W hW (W' x) = sign (k * k') • derivation k' W' hW' (W x)) (X : Poly p) :
    derivation k W hW (derivation k' W' hW' X) =
      sign (k * k') • derivation k' W' hW' (derivation k W hW X) := by
  refine LinearMap.congr_fun (f := derivation k W hW ∘ₗ derivation k' W' hW')
    (g := sign (k * k') • derivation k' W' hW' ∘ₗ derivation k W hW)
    (linearMap_ext (by simp [derivation_one]) fun x X hX => ?_) X
  change derivation k W hW (derivation k' W' hW' X) =
    sign (k * k') • derivation k' W' hW' (derivation k W hW X) at hX
  change derivation k W hW (derivation k' W' hW' (var p x * X)) =
    sign (k * k') • derivation k' W' hW' (derivation k W hW (var p x * X))
  have h1 := sign_sq (k * k')
  simp only [derivation_cons, map_add, map_smul, derivation_mul_of_mem hW (hW' x),
    derivation_mul_of_mem hW' (hW x), h, hX, smul_mul_assoc, mul_smul_comm, mul_add, sign_add,
    mul_comm k' k]
  linear_combination (norm := module)
    -h1 • sign (k' * p x) • (W x * derivation k' W' hW' X)

end Derivation

end HTProof.Graded

end

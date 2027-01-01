module

public import HTProof.Analysis.PolynomialPaths
public import HTProof.Contraction.Algebra.WordCovariance
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The first order in a parameter

Layer A. A polynomial path `f t = a + t b + t² g(t)` has the first order `b` at `a` (`HasFirstOrder`). The rule of Leibniz holds for a linear map which depends
on the parameter (`HasFirstOrder.comp`).

Let `A = 1 + t E_dc`, where `E_dc` is a matrix unit. The first order of the linear change of the coordinates by `A` is the derivation
`linearDerivation c d`, which belongs to the vector field `x_c ∂/∂x_d` (`vectorChange_firstOrder`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical Topology

open MvPolynomial (X)

variable {H n : ℕ}

/-! ### The first order in a parameter -/

/-- **The first order of a polynomial path**: `f t = a + t b + t² g(t)`, where `g` is a polynomial path. -/
def HasFirstOrder {E : Type*} [AddCommGroup E] [Module ℂ E] (f : ℂ → E) (a b : E) : Prop :=
  ∃ g, IsPolynomialPath g ∧ ∀ t, f t = a + t • b + t ^ 2 • g t

namespace HasFirstOrder

variable {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] {f f' : ℂ → E} {a a' b b' : E}

theorem const (a : E) : HasFirstOrder (fun _ => a) a 0 := ⟨0, .const 0, fun t => by simp⟩

theorem linear (h : HasFirstOrder f a b) (S : E →ₗ[ℂ] E') : HasFirstOrder (fun t => S (f t)) (S a) (S b) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨fun t => S (g t), hg.linear S, fun t => by simp only [h, map_add, map_smul]⟩

theorem add (h : HasFirstOrder f a b) (h' : HasFirstOrder f' a' b') : HasFirstOrder (fun t => f t + f' t) (a + a') (b + b') := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', hg', h'⟩ := h'
  exact ⟨fun t => g t + g' t, hg.add hg', fun t => by beta_reduce; rw [h, h']; module⟩

theorem isPolynomialPath (h : HasFirstOrder f a b) : IsPolynomialPath f := by
  obtain ⟨g, hg, h⟩ := h
  rw [funext h]
  simpa only [pow_one] using ((IsPolynomialPath.const a).add ((IsPolynomialPath.const b).pow_smul 1)).add (hg.pow_smul 2)

/-- **The rule of Leibniz** for a linear map which depends on `t`. -/
theorem comp {S : ℂ → E →ₗ[ℂ] E'} {S₀ S₁ : E →ₗ[ℂ] E'} (hS : ∀ x, HasFirstOrder (fun t => S t x) (S₀ x) (S₁ x))
    (h : HasFirstOrder f a b) : HasFirstOrder (fun t => S t (f t)) (S₀ a) (S₁ a + S₀ b) := by
  obtain ⟨g, ⟨J, _, e, c, hg⟩, h⟩ := h
  obtain ⟨r, hr, h1⟩ := hS a
  obtain ⟨r', hr', h2⟩ := hS b
  refine ⟨fun t => r t + S₁ b + t ^ 1 • r' t + ∑ j, t ^ e j • S t (c j),
    ((hr.add (.const _)).add (hr'.pow_smul 1)).add (.sum _ fun j _ => (hS (c j)).isPolynomialPath.pow_smul _), fun t => ?_⟩
  have h3 : S t (g t) = ∑ j, t ^ e j • S t (c j) := by rw [hg, map_sum]; simp only [map_smul]
  beta_reduce at h1 h2 ⊢
  rw [h, map_add, map_add, map_smul, map_smul, h1, h2, h3]
  module

/-- **The first order is the derivative at zero.** -/
theorem hasDerivAt (h : HasFirstOrder f a b) (ℓ : E →ₗ[ℂ] ℂ) : HasDerivAt (fun t => ℓ (f t)) (ℓ b) 0 := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', -, hg'⟩ := hg.exists_deriv
  have h1 := (((hasDerivAt_id (0 : ℂ)).mul_const (ℓ b)).const_add (ℓ a)).fun_add ((hasDerivAt_pow 2 (0 : ℂ)).fun_mul (hg' ℓ 0))
  simp only [h, map_add, map_smul, smul_eq_mul]
  simpa using h1

end HasFirstOrder

section Letters

variable {L : Type*} {p : L → ZMod 2}

/-- **Homomorphisms which add** `t W(x)` **to the letters** `x`: the first order in `t` is the derivation with the values `W(x)`. -/
theorem hom_firstOrder {f : ℂ → Poly p →ₐ[ℂ] Poly p} {W : L → Poly p} (hW : ∀ x, W x ∈ parts p (0 + p x))
    (hf : ∀ t x, f t (var p x) = var p x + t • W x) (Z : Poly p) : HasFirstOrder (fun t => f t Z) Z (derivation 0 W hW Z) := by
  induction Z using Poly.induction with
  | one => simpa only [map_one, derivation_one] using HasFirstOrder.const (1 : Poly p)
  | cons x Z ih =>
    have h (Y : Poly p) : HasFirstOrder (fun t => LinearMap.mulLeft ℂ (var p x + t • W x) Y) (LinearMap.mulLeft ℂ (var p x) Y)
        (LinearMap.mulLeft ℂ (W x) Y) := ⟨0, .const 0, fun t => by simp [add_mul]⟩
    rw [derivation_cons, zero_mul, sign_zero, one_smul]
    simp only [map_mul, hf]
    exact .comp h ih
  | add X Y hX hY => simp only [map_add]; exact hX.add hY
  | smul z X hX => simp only [map_smul]; exact hX.linear (z • LinearMap.id)

end Letters

/-- The derivation `linearDerivation c d` is the first order of the linear changes `1 + t E_dc`. -/
theorem vectorChange_firstOrder (c d : Fin H) (Z : Cochain H) :
    HasFirstOrder (fun t : ℂ => vectorChange (1 + t • Matrix.single d c 1) Z) Z (linearDerivation c d Z) := by
  have h (u : Fin H → Cochain H) (t : ℂ) (a : Fin H) : ∑ b, (1 + t • Matrix.single d c 1 : Matrix (Fin H) (Fin H) ℂ) b a • u b =
      u a + t • if a = c then u d else 0 := by
    simp [Matrix.one_apply, Matrix.single_apply, add_smul, Finset.sum_add_distrib, ite_and, eq_comm]
  refine hom_firstOrder _ (fun t x => ?_) Z
  cases x with
  | mom j a => exact (vectorChange_mom _ j a).trans (h _ t a)
  | form a => exact (vectorChange_form _ a).trans (h _ t a)

end HTProof.Graded

end

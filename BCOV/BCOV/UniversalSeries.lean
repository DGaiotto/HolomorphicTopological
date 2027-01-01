module

public import BCOV.MultiTrace
public import BCOV.UniversalGradings

/-!
# Formal series of universal functionals

A series `F` gives, for every rank `K` and every truncation `ε^B = u^k = 0`, a local functional with
coefficients in `ℂ[ε, u] / (ε^B, u^k)`. This file defines the notions used in the solution of the
master equation at all orders.

* `USeries.Presents`: the series presents a given coupling. `USeries.Defect`: a series is the defect
  of another one in the master equation, at every rank and truncation.
* `dSeries lam`: the leading part of the linearized master operator. `baseSeries lam`: the classical
  action with disk coupling `lam`.
* `CoeffSystem`: extensions of `ℂ[ε, u] / (ε^B, u^k)` by further even and odd parameters, which are
  used to linearize.
* `IsQuantization lam F` and `Homotopy lam F F'`: quantizations, and homotopies between them.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Truncation, couplings and defects -/

/-- The monomial `ε^a u^b` of the open-closed parameter ring. -/
def epsu (B k a b : ℕ) : OpenClosedRing B k :=
  Ideal.Quotient.mk (openClosedIdeal B k) (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)

/-- The truncation of a formal series to `ε^B = u^k = 0`. -/
def USeries.trunc (F : USeries) (B k : ℕ) : UnivIn ⊗[ℂ] OpenClosedRing B k :=
  ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range k, F a b ⊗ₜ[ℂ] epsu B k a b

/-- `F` presents the coupling `g` at rank `K` modulo `ε^B` and `u^k`. -/
def USeries.Presents (F : USeries) {K B k d : ℕ}
    (g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) d) : Prop :=
  g.val = phys K _ (F.trunc B k)

/-- `O` is the defect of `F` in the master equation, at every rank. -/
def USeries.Defect (F O : USeries) : Prop :=
  ∀ (K B k : ℕ) (g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0)),
    F.Presents g → O.Presents ((glKKBCOVMCSystem K).etaTot (openClosedParameters B k) g)

/-! ### The leading linear operator -/

/-- The projection to `N` letters, open and closed. -/
def totProjIn (N : ℕ) : UnivIn →ₗ[ℂ] UnivIn :=
  ∑ c ∈ Finset.range (N + 1), (univOpenDegProjIn (N - c)).comp (univClosedDegProjIn c)

/-- The part of `dSeries` that comes from binary brackets. -/
def dSeries₀ (lam : ℂ) (X : USeries) : USeries := fun a b =>
  (if 1 ≤ a then univHcsDerivIn (X (a - 1) b) else 0) +
    if 1 ≤ b then lam • ∑ a' ∈ Finset.range a,
      totProjIn (a + 2 - b) (univDisk1ClosedDerivIn (X a' (b - 1))) else 0

/-- The leading linear operator: `D_{t∂}`, the Chern-Simons differential, and the closed
contraction with the disks. -/
def dSeries (lam : ℂ) (X : USeries) : USeries := fun a b =>
  univTDivIn (X a b) + dSeries₀ lam X a b

/-- The classical action with its disk coupling, as a series. -/
def baseSeries (lam : ℂ) : USeries := fun a b =>
  if b = 0 then (if a = 1 then combIn (Finsupp.single hcsMono (3 : ℂ)⁻¹) else 0)
  else if b = 1 then lam • ∑ r : Fin 4, ∑ k ∈ Finset.range a,
    (if 2 * k + r.val + 1 = a then combIn (diskMono r k) else 0)
  else 0

/-! ### Coefficient rings -/

/-- Coefficients `ρ a b j` that stand for `ε^a u^b θ_j` in a ring of parameters. A product of two
coefficients is zero or a multiple of a coefficient, `θ_one = 1`, the loop parameter is `ħ = u²`,
the parity of `θ_j` is that of the integer `sh j`, and `ρ a b j` vanishes for `a ≥ B` and for `b ≥
k`. -/
structure CoeffSystem {S : Type} [Ring S] [Algebra ℂ S] (P : Parameters S) (B k : ℕ)
    (J : Type) where
  ρ : ℕ → ℕ → J → S
  one : J
  sh : J → ℤ
  sh_one : sh one = 0
  one_mul : ∀ a b a' b' j, ρ a b one * ρ a' b' j = ρ (a + a') (b + b') j
  mul_one : ∀ a b a' b' j, ρ a b j * ρ a' b' one = ρ (a + a') (b + b') j
  mul : ∀ i j, (∀ a b a' b', ρ a b i * ρ a' b' j = 0) ∨ ∃ (c : ℂ) (l : J), sh l = sh i + sh j ∧
    ∀ a b a' b', ρ a b i * ρ a' b' j = c • ρ (a + a') (b + b') l
  hbar : ∀ a b j, P.hbar * ρ a b j = ρ a (b + 2) j
  parity : ∀ a b j, P.parity (ρ a b j) = (if Even (sh j) then (1 : ℂ) else -1) • ρ a b j
  mem : ∀ a b j, a ≠ 0 ∨ b ≠ 0 → ρ a b j ∈ P.ideal
  eps_zero : ∀ a b j, B ≤ a → ρ a b j = 0
  u_zero : ∀ a b j, k ≤ b → ρ a b j = 0

/-- The truncation of a series, multiplied by `θ_j`. -/
def CoeffSystem.trunc {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
    (ρ : CoeffSystem P B k J) (j : J) (F : USeries) : UnivIn ⊗[ℂ] S :=
  ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range k, F a b ⊗ₜ[ℂ] ρ.ρ a b j

/-! ### The linearized operator and polynomial families -/

/-- `W = Q_F Y` at every rank and truncation, where `Q_F` is the master operator linearized at
`F`. -/
def USeries.Var (F Y W : USeries) : Prop :=
  ∀ (K B k : ℕ) (g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0)),
    F.Presents g → (glKKBCOVMCSystem K).diffTot (openClosedParameters B k) g
      (phys K _ (Y.trunc B k)) = phys K _ (W.trunc B k)

/-- `G i` is the coefficient of `t^i`; every coefficient `G · a b` is a polynomial in `t`. -/
def PolyFam (G : ℕ → USeries) : Prop := ∀ a b, ∃ N, ∀ i, N ≤ i → G i a b = 0

/-- The value of a family at `t`. -/
def valueAt (G : ℕ → USeries) (t : ℂ) : USeries := fun a b => ∑ᶠ i, t ^ i • G i a b

/-- The derivative of a family. -/
def derivFam (G : ℕ → USeries) : ℕ → USeries := fun i => ((i + 1 : ℕ) : ℂ) • G (i + 1)

/-! ### Quantizations and homotopies -/

/-- A quantization with disk coupling `lam`.

* `classical`: every term of `F` has ghost number 3 and belongs to a surface, as described at `TL`.
  Up to level 2, and up to annuli without closed insertions, `F` is the classical action with disk
  coupling `lam`. (A term of level 2 with `u²` has no closed letter, so it belongs to an annulus.)
* `inv`: `F` is invariant under `SL(3)`, and the coefficient of `u^b` has scaling weight `-3b`.
* `defect`: `F` solves the master equation at every rank `K`, modulo every `ε^B` and `u^k`. -/
structure IsQuantization (lam : ℂ) (F : USeries) : Prop where
  classical : ∀ a b, (F - baseSeries lam) a b ∈ TL 3 (if b = 2 then 2 else 3) a b
  inv : F.Inv
  defect : F.Defect 0

/-- A homotopy between two quantizations `F` and `F'`. The families `G` and `Y` are polynomials in a
parameter `t`, coefficient by coefficient: `G i` and `Y i` are the coefficients of `t^i`. The value
of `G` at every `t` is a quantization, it is `F` at `t = 0` and `F'` at `t = 1`. The series `Y` are
invariant, of ghost number 2 and level at least 3, and `dG/dt = Q_G Y` for every `t`, where `Q_G` is
the master operator linearized at the value of `G`. -/
structure Homotopy (lam : ℂ) (F F' : USeries) where
  G : ℕ → USeries
  Y : ℕ → USeries
  polyG : PolyFam G
  polyY : PolyFam Y
  typedY : ∀ i, (Y i).Typed 2 3
  invY : ∀ i, (Y i).Inv
  zero : valueAt G 0 = F
  one : valueAt G 1 = F'
  solution : ∀ t, IsQuantization lam (valueAt G t)
  flow : ∀ t, (valueAt G t).Var (valueAt Y t) (valueAt (derivFam G) t)

end BCOV
end

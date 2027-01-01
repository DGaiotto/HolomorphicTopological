module

public import BCOV.QuantizationTower
public import BCOV.SeriesBasics

/-!
# Towers of admissible families from universal series

A universal series that solves the master equation presents, at every rank `K` and modulo `ε^B` and
`u^k`, a coupling of the theory with gauge algebra `gl(K|K)`. For fixed `B` and `k` these couplings
form an admissible family (`USeries.family`): they are physical and compatible with the restriction
from rank `K + m` to rank `K`. For varying `k` the families form a tower (`USeries.tower`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-- Restriction to a smaller rank does not change the universal functional. -/
theorem phys_restrict (K m : ℕ) (R : Type) [Ring R] [Algebra ℂ R] (x : UnivIn ⊗[ℂ] R) :
    (glRestrictDoubledInP K m).rTensor R (phys (K + m) R x) = phys K R x := by
  induction x using TensorProduct.inductionOn with
  | tmul x r =>
    rw [phys_tmul, phys_tmul, glRestrictDoubledIn_rTensor_inMap, glRestrictIn_evalUnivIn]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The quotient by a further power of `u` truncates a series. -/
theorem phys_quot (K B k : ℕ) (F : USeries) :
    ((openClosedQuot B k).toLinearMap.lTensor (In (doubledPairing (glSuper K)).odd 3))
        (phys K _ (F.trunc B (k + 1))) = phys K _ (F.trunc B k) := by
  rw [phys_lTensor]
  exact congrArg _ (trunc_quot F le_rfl (Nat.le_succ k))

variable (F : USeries)
  (hF : ∀ K B k, ∃ g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0),
    F.Presents g)

/-- The admissible family presented by a universal series. -/
def USeries.family (B k : ℕ) : AdmissibleFamily (openClosedParameters B k) (3 + 0) where
  atRank K := Classical.choose (hF K B k)
  inPhysical K := by
    have h := Classical.choose_spec (hF K B k)
    rw [USeries.Presents] at h
    rw [h]
    exact phys_inSub K _ _
  compatible K m := by
    apply Subtype.ext
    have h := Classical.choose_spec (hF K B k)
    have h' := Classical.choose_spec (hF (K + m) B k)
    rw [USeries.Presents] at h h'
    change (glRestrictDoubledInP K m).rTensor _ (Classical.choose (hF (K + m) B k)).val = _
    rw [h', h, phys_restrict]

/-- The family is presented by the series. -/
theorem USeries.family_presents (B k K : ℕ) : F.Presents ((F.family hF B k).atRank K) :=
  Classical.choose_spec (hF K B k)

/-- A series presents at most one coupling. -/
theorem USeries.Presents.unique {F : USeries} {K B k d : ℕ}
    {g g' : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) d}
    (h : F.Presents g) (h' : F.Presents g') : g = g' :=
  Subtype.ext (h.trans h'.symm)

/-- The tower of admissible families presented by a universal series that solves the master
equation at every rank and order. -/
def USeries.tower (hQ : ∀ (K B k : ℕ)
      (g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0)),
      F.Presents g → (glKKBCOVMCSystem K).etaTot (openClosedParameters B k) g = 0) (B k₀ : ℕ) :
    AdmissibleQuantizationTower B k₀ where
  atLevel n := F.family hF B (k₀ + n)
  solvesQME n K := hQ K B (k₀ + n) _ (F.family_presents hF B (k₀ + n) K)
  compat n := by
    have hrank : ∀ K, ((F.family hF B (k₀ + (n + 1))).reduceOpenClosed).atRank K =
        (F.family hF B (k₀ + n)).atRank K := by
      intro K
      apply Subtype.ext
      have h := F.family_presents hF B (k₀ + (n + 1)) K
      have h' := F.family_presents hF B (k₀ + n) K
      rw [USeries.Presents] at h h'
      rw [h']
      change ((openClosedQuot B (k₀ + n)).toLinearMap.lTensor
        (In (doubledPairing (glSuper K)).odd 3)) _ = _
      rw [h]
      exact phys_quot K B (k₀ + n) F
    generalize hA : (F.family hF B (k₀ + (n + 1))).reduceOpenClosed = A at hrank
    generalize hA' : F.family hF B (k₀ + n) = A' at hrank
    cases A; cases A'
    congr
    exact funext hrank

end BCOV
end

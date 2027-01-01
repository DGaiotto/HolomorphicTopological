module

public import BCOV.OpenClosedParameters
public import BCOV.RankRestriction

/-!
# Towers of solutions

Couplings with coefficients in `ℂ[ε, u] / (ε^B, u^(k+1))` can be reduced to `ℂ[ε, u] / (ε^B, u^k)` (`openClosedReduce`). The reduction
commutes with the restriction of the rank. An `AdmissibleQuantizationTower` consists of solutions of the master equation at all ranks and
at all orders in `u`, which are compatible with both.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing HTProof.Pairing.Operator TensorProduct
open scoped Classical

section OpenClosedStep

/-- The reduction `ℂ[ε, u] / (ε^B, u^(k+1)) → ℂ[ε, u] / (ε^B, u^k)`. -/
def openClosedQuot (B_eps k : ℕ) :
    OpenClosedRing B_eps (k + 1) →ₐ[ℂ] OpenClosedRing B_eps k :=
  quotFactor (openClosedIdeal_le_succ B_eps k)

/-- The reduction of couplings. -/
def openClosedReduce (A : TracedSuperAlg) (B_eps k d : ℕ)
    (g : (doubledPairing A).SpaceAt (openClosedParameters B_eps (k + 1)) d) :
    (doubledPairing A).SpaceAt (openClosedParameters B_eps k) d :=
  (doubledPairing A).mapCoupling
    (openClosedParameters B_eps (k + 1)) (openClosedParameters B_eps k)
    (openClosedQuot B_eps k)
    (quotFactor_maps_ideal (augIdeal (Fin 2)) (openClosedIdeal_le_succ B_eps k))
    (fun _ => rfl) g

/-- The reduction preserves the functionals of the embedded theory. -/
theorem openClosedReduce_inSub (A : TracedSuperAlg) (B_eps k d : ℕ)
    (g : (doubledPairing A).SpaceAt (openClosedParameters B_eps (k + 1)) d)
    (hg : (bcovMCSystem A).InSub (OpenClosedRing B_eps (k + 1)) g.val) :
    (bcovMCSystem A).InSub (OpenClosedRing B_eps k) (openClosedReduce A B_eps k d g).val := by
  obtain ⟨y, hy⟩ := hg
  refine ⟨((openClosedQuot B_eps k).toLinearMap.lTensor (bcovMCSystem A).subspace) y, ?_⟩
  change ((bcovMCSystem A).subspace.subtype.rTensor (OpenClosedRing B_eps k))
      (((openClosedQuot B_eps k).toLinearMap.lTensor (bcovMCSystem A).subspace) y) =
    ((openClosedQuot B_eps k).toLinearMap.lTensor (In (doubledPairing A).odd 3)) g.val
  rw [← hy]
  clear hy g
  induction y using TensorProduct.inductionOn with
  | tmul v r => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

end OpenClosedStep

section AdmissibleObstruction

open TracedSuperAlg

/-- The reduction commutes with the restriction of the rank. -/
theorem glRestrictSpaceAt_openClosedReduce (K m B_eps k d : ℕ)
    (g : (doubledPairing (glSuper (K + m))).SpaceAt (openClosedParameters B_eps (k + 1)) d) :
    glRestrictSpaceAt K m (openClosedParameters B_eps k) d
        (openClosedReduce (glSuper (K + m)) B_eps k d g) =
      openClosedReduce (glSuper K) B_eps k d
        (glRestrictSpaceAt K m (openClosedParameters B_eps (k + 1)) d g) := by
  apply Subtype.ext
  change (glRestrictDoubledInP K m).rTensor (OpenClosedRing B_eps k)
      (((openClosedQuot B_eps k).toLinearMap.lTensor _) g.val) =
    ((openClosedQuot B_eps k).toLinearMap.lTensor _)
      ((glRestrictDoubledInP K m).rTensor (OpenClosedRing B_eps (k + 1)) g.val)
  generalize g.val = z
  induction z using TensorProduct.inductionOn with
  | tmul v r => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The reduction of an admissible family. -/
def AdmissibleFamily.reduceOpenClosed {B_eps k d : ℕ}
    (F : AdmissibleFamily (openClosedParameters B_eps (k + 1)) d) :
    AdmissibleFamily (openClosedParameters B_eps k) d where
  atRank K := openClosedReduce (glSuper K) B_eps k d (F.atRank K)
  inPhysical K := openClosedReduce_inSub (glSuper K) B_eps k d (F.atRank K) (F.inPhysical K)
  compatible K m := by
    rw [glRestrictSpaceAt_openClosedReduce, F.compatible K m]

/-- **A tower of solutions**: admissible families which solve the master equation modulo `u^(k₀ + n)` for all `n`, compatible with the
reduction from `n + 1` to `n`. -/
structure AdmissibleQuantizationTower (B_eps k₀ : ℕ) where
  atLevel : ∀ n : ℕ, AdmissibleFamily (openClosedParameters B_eps (k₀ + n)) (3 + 0)
  solvesQME : ∀ n : ℕ, (atLevel n).SolvesQME
  compat : ∀ n : ℕ, (atLevel (n + 1)).reduceOpenClosed = atLevel n

end AdmissibleObstruction

end BCOV
end

module

public import BCOV.UniversalBase
public import BCOV.LinearizedOperator
public import BCOV.ExchangeNonzero

/-!
# The disk coupling of a quantization is critical

Suppose that a series differs from the classical action with disk coupling `lam` by terms of level
at least 3, and solves the master equation. Then `lam ^ 2 = 6 * squareGraphWeight`
(`critical_of_solution`), and this number is 1 (`criticalCouplingSq_eq_one`).

Corrections of level at least 3 change the defect at level at least 3 only. So the part of level 2
of the defect of the classical action has to vanish. Without closed letters it is
`(lam ^ 2 - 6 * squareGraphWeight)` times the exchange of closed fields between two disks
(`bcov_etaTot_disk1Action3_openProj`), and the exchange is not zero
(`closedTreeAnnulusExchange_ne_zero`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-- The critical value of the square of the disk coupling is 1. -/
theorem criticalCouplingSq_eq_one : criticalCouplingSq = 1 := by
  rw [criticalCouplingSq, squareGraphWeight_eq]
  norm_num

/-- The disk coupling of a solution that extends the classical action is critical. -/
theorem critical_of_solution {lam : ℂ} {F : USeries} (hF : (F - baseSeries lam).Typed 3 3)
    (hd : F.Defect 0) : lam ^ 2 = criticalCouplingSq := by
  obtain ⟨O, -, hOd⟩ := defect_exists (baseSeries lam) (base_type lam).1 (base_type lam).2.2
  have hself : (baseSeries lam - baseSeries lam).Typed 3 3 := by
    rw [sub_self]; exact USeries.Typed.zero 3 3
  have hd' : (baseSeries lam + (F - baseSeries lam)).Defect 0 := by rwa [add_sub_cancel]
  have hst := defect_step lam 3 le_rfl (baseSeries lam) (F - baseSeries lam) O 0 hself hF hOd hd'
  have hO3 : O.Typed 4 3 := by
    have h1 := ((hst.mono (Nat.le_succ 3)).add
      (dSeries_typed lam 3 3 (F - baseSeries lam) hF)).neg
    rwa [sub_add_cancel, zero_sub, neg_neg] at h1
  obtain ⟨K, hK⟩ := closedTreeAnnulusExchange_ne_zero
  have h1 := hOd K 5 3 _ (baseSeries_presents lam K 5)
  have h2 := bcov_etaTot_disk1Action3_openProj K 5 lam
  have h3 : ((openProjIn (glSuper K)).comp (evalUnivIn K)).rTensor (OpenClosedRing 5 3)
      (O.trunc 5 3) = 0 := by
    unfold USeries.trunc
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb3 : b + 1 ≤ 3 := Finset.mem_range.mp hb
    rw [LinearMap.rTensor_tmul, LinearMap.comp_apply,
      openProjIn_of_mem_TL K (TL_mono hb3 (hO3 a b)), TensorProduct.zero_tmul]
  have h4 : ((lam ^ 2 - 6 * squareGraphWeight) • closedTreeAnnulusExchange (glSuper K)) ⊗ₜ[ℂ]
      epsu 5 3 4 2 = 0 := by
    rw [← h3, ← openProj_phys, ← h1]
    exact h2.symm
  let f : OpenClosedRing 5 3 →ₗ[ℂ] ℂ :=
    epsuCoeff (a := 4) (b := 2) (by norm_num : 4 < 5) (by norm_num : 2 < 3)
  have hf : f (epsu 5 3 4 2) ≠ 0 := by
    rw [show f (epsu 5 3 4 2) = _ from epsuCoeff_epsu _ _ 4 2]
    norm_num
  have h5 := congrArg (fun y => (TensorProduct.rid ℂ _) (f.lTensor _ y)) h4
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero, smul_smul] at h5
  have h6 := (smul_eq_zero.mp h5).resolve_right hK
  have h7 : lam ^ 2 - 6 * squareGraphWeight = 0 := (mul_eq_zero.mp h6).resolve_left hf
  rw [criticalCouplingSq]
  exact sub_eq_zero.mp h7

end BCOV
end

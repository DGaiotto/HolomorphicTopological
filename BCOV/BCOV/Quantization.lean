module

public import BCOV.UniversalBase
public import BCOV.AnnulusCounterterm
public import BCOV.LinearizedOperator
public import BCOV.SeriesExactness

/-!
# The recursion for the interactions

The master equation is solved level by level, by an explicit recursion. Let `F` be a series which extends the classical action, and whose
defect in the master equation has the level at least `M ≥ 3`. By the Bianchi identity the part `R` of the level `M` of the defect is closed
for the leading differential `D` (`defect_closed`). It is invariant under `SL(3)` and it has the scaling weight `-3 M`. So

  `D (- S R / (3 (M - 2) M)) = - R`,

where `S = ∑ I(v_k) L(v^k)` is the contraction with the Casimir element of `sl(4)`, see `BCOV.Recursion.Primitive`. If we add this term to
`F`, then the defect has the level at least `M + 1` (`defect_step`).

* `recursion` is the sequence of series which starts with the classical action, `recursion_succ` is the formula for one step.
* A functional with the factor `ε^a` has the level at most `a + 2`, so the coefficient of `ε^a` does not change after `a` steps
  (`recursion_stable`). The limit is `recursiveSolution`.
* If the disk coupling has the critical value, the limit is a quantization (`recursiveSolution_isQuantization`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Quantizations -/

/-- There is no local counterterm for the annulus: a quantization differs from the classical action
by terms of level at least 3. -/
theorem IsQuantization.ext {lam : ℂ} {F : USeries} (h : IsQuantization lam F) :
    (F - baseSeries lam).Typed 3 3 := typed_of_annulus h.inv h.classical

theorem IsQuantization.of_ext {lam : ℂ} {F : USeries} (h : (F - baseSeries lam).Typed 3 3)
    (hF : F.Inv) (hd : F.Defect 0) : IsQuantization lam F where
  classical a b := TL_mono (by split_ifs <;> omega) (h a b)
  inv := hF
  defect := hd

theorem USeries.Inv.add {F G : USeries} (hF : F.Inv) (hG : G.Inv) : (F + G).Inv := by
  constructor
  · intro a b N hN
    change univSl3In N (F a b + G a b) = F a b + G a b
    rw [map_add, hF.1 a b N hN, hG.1 a b N hN]
  · intro a b s
    change univScaleIn s (F a b + G a b) = _ • (F a b + G a b)
    rw [map_add, hF.2 a b s, hG.2 a b s, smul_add]

/-! ### The recursion -/

/-- **The defect** of a series in the master equation, that is the value of the master operator `D_{t∂} + η`. -/
def USeries.defectSeries (F : USeries) : USeries :=
  if h : F.Typed 3 0 ∧ F 0 0 = 0 then Classical.choose (defect_exists F h.1 h.2) else 0

theorem USeries.defect_defectSeries {F : USeries} (hF : F.Typed 3 0) (hF0 : F 0 0 = 0) : F.Defect F.defectSeries := by
  rw [USeries.defectSeries, dite_eq_left ⟨hF, hF0⟩]
  exact (Classical.choose_spec (defect_exists F hF hF0)).2

theorem USeries.Defect.eq {F O : USeries} (h : F.Defect O) (hF : F.Typed 3 0) (hF0 : F 0 0 = 0) : F.defectSeries = O :=
  defect_unique F _ _ hF hF0 (USeries.defect_defectSeries hF hF0) h

/-- **The recursion.** The first series is the classical action. The step `n` adds the explicit primitive for the part of the level
`n + 3` of the defect. -/
def recursion {lam : ℂ} (hlam : lam ≠ 0) : ℕ → USeries
  | 0 => baseSeries lam
  | n + 1 => recursion hlam n + Recursion.primSeries hlam (n + 1) (recursion hlam n).defectSeries

/-- **The formula for one step.** Let `R_p` be the part of the level `M = n + 3` with `p` open letters of the defect (`leadComp`). The
coefficient of `ε^a u^b` changes by the part with `M - b` closed letters and `q = a + 2 - M` open letters of `- S R / (3 (M - 2) M)`. Here
`S = casimirIn hlam`, and only the parts `R_p` with `p ≤ q + 3` contribute. -/
theorem recursion_succ {lam : ℂ} (hlam : lam ≠ 0) (n a b : ℕ) : recursion hlam (n + 1) a b = recursion hlam n a b +
    if n + 1 ≤ a ∧ b ≤ n + 3 then univClosedDegProjIn (n + 3 - b) (-(3 * ((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ) + 2))⁻¹ •
      univOpenDegProjIn (a - (n + 1)) (Recursion.casimirIn hlam
        (∑ p ∈ Finset.range (a - (n + 1) + 4), leadComp (n + 1) p (recursion hlam n).defectSeries))) else 0 := by
  change recursion hlam n a b + Recursion.primSeries hlam (n + 1) (recursion hlam n).defectSeries a b = _
  rw [Recursion.primSeries_apply, homSeries]
  simp only [Recursion.primComp_apply, Recursion.levelNumber]

/-- `F` is invariant, it extends the classical action, and it solves the master equation up to terms of the level at least `M`. -/
structure IsApproximation (lam : ℂ) (M : ℕ) (F : USeries) : Prop where
  inv : F.Inv
  ext : (F - baseSeries lam).Typed 3 3
  level : F.defectSeries.Typed 4 M

/-- At the critical value of the disk coupling the classical action is a solution up to terms of the level 3. -/
theorem isApproximation_base {lam : ℂ} (hlam : lam ^ 2 = criticalCouplingSq) : IsApproximation lam 3 (baseSeries lam) where
  inv := (base_type lam).2.1
  ext := by rw [sub_self]; exact USeries.Typed.zero 3 3
  level := by
    obtain ⟨O, hO, hdef⟩ := defect_exists (baseSeries lam) (base_type lam).1 (base_type lam).2.2
    rw [hdef.eq (base_type lam).1 (base_type lam).2.2]
    exact base_defect lam hlam O hO hdef

/-- **One step of the recursion** removes the part of the lowest level of the defect. -/
theorem IsApproximation.step {lam : ℂ} (hlam : lam ≠ 0) {n : ℕ} {F : USeries} (hF : IsApproximation lam (n + 3) F) :
    IsApproximation lam (n + 4) (F + Recursion.primSeries hlam (n + 1) F.defectSeries) ∧
      (Recursion.primSeries hlam (n + 1) F.defectSeries).Typed 3 (n + 3) := by
  obtain ⟨hF3, hF0⟩ := typed_of_sub hF.ext
  have hdef := USeries.defect_defectSeries hF3 hF0
  have hOinv : F.defectSeries.Inv := defect_inv F _ hF3 hF0 hF.inv hdef
  have hcl := defect_closed lam (n + 3) (by omega) F _ hF.ext hF.level hdef
  have hX := Recursion.primSeries_typed hlam (n + 1) (g := 3) hF.level
  have hXO := Recursion.primSeries_exact hlam (Nat.le_add_left 1 n) hF.level hOinv hcl
  have hext : (F + Recursion.primSeries hlam (n + 1) F.defectSeries - baseSeries lam).Typed 3 3 := by
    have h := hF.ext.add (hX.mono (show 3 ≤ n + 1 + 2 by omega))
    rwa [sub_add_eq_add_sub] at h
  obtain ⟨hF3', hF0'⟩ := typed_of_sub hext
  refine ⟨⟨hF.inv.add (Recursion.primSeries_inv hlam (n + 1) hOinv), hext, ?_⟩, hX⟩
  have h := (defect_step lam (n + 3) (by omega) F _ _ _ hF.ext hX hdef (USeries.defect_defectSeries hF3' hF0')).add hXO
  rwa [sub_sub, sub_add_cancel] at h

section Limit

variable {lam : ℂ} (hlam : lam ≠ 0) (hcrit : lam ^ 2 = criticalCouplingSq)
include hcrit

theorem recursion_isApproximation (n : ℕ) : IsApproximation lam (n + 3) (recursion hlam n) := by
  induction n with
  | zero => exact isApproximation_base hcrit
  | succ n ih => exact (ih.step hlam).1

/-- **The coefficients of** `ε^a` **do not change** after the step `a`. -/
theorem recursion_stable {a : ℕ} (b : ℕ) {n : ℕ} (h : a ≤ n) : recursion hlam n a b = recursion hlam a a b := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h0 := ((recursion_isApproximation hlam hcrit n).step hlam).2.eq_zero (a := a) (b := b) (by omega)
    change recursion hlam n a b + _ = _
    rw [h0, add_zero, ih]

omit hcrit in
/-- **The limit of the recursion.** -/
def recursiveSolution : USeries := fun a b => recursion hlam a a b

/-- **The recursion gives a quantization** if the disk coupling has the critical value. -/
theorem recursiveSolution_isQuantization : IsQuantization lam (recursiveSolution hlam) := by
  have hA := recursion_isApproximation hlam hcrit
  refine .of_ext (fun a b => (hA a).ext a b) ⟨fun a b N hN => (hA a).inv.1 a b N hN, fun a b s => (hA a).inv.2 a b s⟩ fun K B k g hg => ?_
  have htr : (recursiveSolution hlam).trunc B k = (recursion hlam B).trunc B k := USeries.trunc_congr fun a ha b _ =>
    (recursion_stable hlam hcrit b ha.le).symm
  have hO : (recursion hlam B).defectSeries.trunc B k = (0 : USeries).trunc B k := USeries.trunc_congr fun a ha b _ =>
    (hA B).level.eq_zero (by omega)
  obtain ⟨hF3, hF0⟩ := typed_of_sub (hA B).ext
  have hdef := USeries.defect_defectSeries hF3 hF0 K B k g (by rw [USeries.Presents, ← htr]; exact hg)
  rwa [USeries.Presents, hO] at hdef

end Limit

/-- At the critical value of the disk coupling the classical action extends to a solution of the
master equation at all orders, at every rank. -/
theorem exists_solution {lam : ℂ} (hlam : lam ^ 2 = criticalCouplingSq) :
    ∃ F : USeries, IsQuantization lam F := by
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    exact criticalCouplingSq_ne_zero (by rw [← hlam]; norm_num)
  exact ⟨recursiveSolution hlam0, recursiveSolution_isQuantization hlam0 hlam⟩

end BCOV
end

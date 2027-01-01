module

public import BCOV.OneLoopAnnulus
public import BCOV.UniversalDefect

/-!
# The defect of the classical action

`baseSeries lam` is the classical action with disk coupling `lam`, written as a series. Its defect
in the master equation has level at least `3` when `lam ^ 2 = criticalCouplingSq`
(`base_defect`).

* The series presents the coupling `disk1Action3` of `BCOV.OneLoopAnnulus`, over the open-closed
  parameter ring with `u ^ 3 = 0` (`baseSeries_presents`). So a defect `O` of the series presents
  the curvature of that coupling.
* The curvature vanishes modulo `u ^ 2`, so `O a b = 0` for `b < 2` (`baseSeries_defect_low`).
* The part of the curvature without closed letters vanishes at this value of `lam`. The projection
  to that part fixes the monomials without closed letters and kills the others
  (`openProjAlg_evalMono`). So `O a b` is, for `b < 3`, a combination of monomials with at least one
  closed letter (`baseSeries_defect_level`).
* For `b ≥ 3` every monomial has level at least `3`.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### The part of a functional without closed letters -/

private theorem openProjAlg_evalTraceAlgFun (A : TracedSuperAlg) (w : List DIdx) :
    openProjAlg A (evalTraceAlgFun A w) = evalTraceAlgFun A w := by
  have h := algHom_evalTraceAlgFun (f := id) (openProjAlg_reflect A) (openProjAlg_jet_open A) w
  rwa [List.map_id] at h

/-- Setting the closed letters to zero fixes the monomials without closed letters and kills the
others. -/
theorem openProjAlg_evalMono {α : Type} (K : ℕ) (q : α → DIdx) (L : Mono α) :
    openProjAlg (glSuper K) (evalMono K q L) = if L.nC = 0 then evalMono K q L else 0 := by
  induction L with
  | nil => exact (map_one _).trans (ite_eq_left rfl).symm
  | cons f L ih =>
    have hn : Mono.nC (f :: L) = f.nC + Mono.nC L := by simp [Mono.nC]
    rw [evalMono_cons, hn, map_mul, ih]
    cases f with
    | closed I k x =>
      have h0 : openProjAlg (glSuper K) (evalFac K q (.closed I k x)) = 0 :=
        openProjAlg_jet_closed (glSuper K) I k (q x)
      rw [h0, zero_mul, ite_eq_right (by simp [Fac.nC])]
    | trace w =>
      have h0 : openProjAlg (glSuper K) (evalFac K q (.trace w)) = evalFac K q (.trace w) :=
        openProjAlg_evalTraceAlgFun (glSuper K) (w.map q)
      rw [h0]
      simp [Fac.nC]

/-- The projection `openProjIn` on the local functional of a monomial. -/
theorem openProjIn_evalUnivIn_monoIn (K : ℕ) (L : Mono DIdx) :
    openProjIn (glSuper K) (evalUnivIn K (monoIn L)) =
      if L.nC = 0 then evalUnivIn K (monoIn L) else 0 := by
  rw [evalUnivIn_monoIn, openProjIn_algToIn, openProjAlg_evalMono]
  split_ifs
  · rfl
  · exact map_zero _

/-- The span of the monomials without closed letters. -/
private def openSpan : Submodule ℂ UnivIn :=
  Submodule.span ℂ {x | ∃ L : Mono DIdx, L.nC = 0 ∧ x = monoIn L}

private theorem openProjIn_of_mem_openSpan (K : ℕ) {y : UnivIn} (hy : y ∈ openSpan) :
    openProjIn (glSuper K) (evalUnivIn K y) = evalUnivIn K y := by
  refine LinearMap.eqOn_span (f := (openProjIn (glSuper K)).comp (evalUnivIn K))
    (g := evalUnivIn K) ?_ hy
  rintro _ ⟨L, hL, rfl⟩
  rw [LinearMap.comp_apply, openProjIn_evalUnivIn_monoIn, ite_eq_left hL]

/-- A functional of level at least `b + 1` that comes with `u^b` contains a closed letter in every
term, so its part without closed letters vanishes. -/
theorem openProjIn_of_mem_TL (K : ℕ) {g : ℤ} {a b : ℕ} {y : UnivIn}
    (hy : y ∈ TL g (b + 1) a b) : openProjIn (glSuper K) (evalUnivIn K y) = 0 :=
  TL_ext (f := (openProjIn (glSuper K)).comp (evalUnivIn K)) (f' := 0) (fun L _ _ _ hL => by
    rw [LinearMap.comp_apply, openProjIn_evalUnivIn_monoIn, ite_eq_right (by omega),
      LinearMap.zero_apply]) hy

/-- Split a typed functional into its parts without and with closed letters. -/
private theorem TL_split {g : ℤ} {a b : ℕ} {y : UnivIn} (hy : y ∈ TL g 0 a b) :
    ∃ y₀ ∈ openSpan, ∃ y₁ ∈ TL g (b + 1) a b, y₀ + y₁ = y := by
  have hle : TL g 0 a b ≤ openSpan ⊔ TL g (b + 1) a b := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L, h1, h2, h3, h4, -, rfl⟩
    by_cases h : L.nC = 0
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨L, h, rfl⟩)
    · exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨L, h1, h2, h3, h4, by omega, rfl⟩)
  exact Submodule.mem_sup.mp (hle hy)

/-! ### The classical action as a series -/

private theorem phys_eq_rTensor (K : ℕ) (R : Type) [Ring R] [Algebra ℂ R] (x : UnivIn ⊗[ℂ] R) :
    phys K R x = (bcovEmb (glSuper K)).inMap.rTensor R ((evalUnivIn K).rTensor R x) := by
  unfold phys
  rw [LinearMap.rTensor_comp]
  rfl

private theorem evalUnivIn_baseSeries_zero (lam : ℂ) (K a : ℕ) :
    evalUnivIn K (baseSeries lam a 0) = if a = 1 then hcsIn (glSuper K) else 0 := by
  change evalUnivIn K (if a = 1 then combIn (Finsupp.single hcsMono (3 : ℂ)⁻¹) else 0) = _
  split_ifs
  · exact disk_eval.1 K
  · exact map_zero _

private theorem evalUnivIn_baseSeries_one (lam : ℂ) (K : ℕ) {a B : ℕ}
    (h : a ≤ B) :
    evalUnivIn K (baseSeries lam a 1) = lam • ∑ r : Fin 4, ∑ k ∈ Finset.range B,
      if 2 * k + r.val + 1 = a then disk1Term (glSuper K) r k else 0 := by
  change evalUnivIn K (lam • ∑ r : Fin 4, ∑ k ∈ Finset.range a,
    (if 2 * k + r.val + 1 = a then combIn (diskMono r k) else 0)) = _
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]
  have h1 : ∀ k, evalUnivIn K (if 2 * k + r.val + 1 = a then combIn (diskMono r k) else 0) =
      if 2 * k + r.val + 1 = a then disk1Term (glSuper K) r k else 0 := fun k => by
    split_ifs
    · exact disk_eval.2 K r k
    · exact map_zero _
  rw [Finset.sum_congr rfl fun k _ => h1 k]
  refine Finset.sum_subset (Finset.range_mono h) fun k _ hk => ?_
  rw [Finset.mem_range] at hk
  exact ite_eq_right (by omega)

private theorem evalUnivIn_baseSeries_two (lam : ℂ) (K a : ℕ) :
    evalUnivIn K (baseSeries lam a 2) = 0 := map_zero _

/-- The series `baseSeries lam` presents the classical action with disk coupling `lam`, at every
rank, modulo `ε ^ B` and `u ^ 3`. -/
theorem baseSeries_presents (lam : ℂ) (K B : ℕ) :
    (baseSeries lam).Presents (disk1Action3 (glSuper K) B lam) := by
  have hA : (disk1Action3 (glSuper K) B lam).val =
      (bcovEmb (glSuper K)).inMap.rTensor (OpenClosedRing B 3)
        (hcsIn (glSuper K) ⊗ₜ[ℂ] epsu B 3 1 0 + lam • ∑ r : Fin 4, ∑ k ∈ Finset.range B,
          disk1Term (glSuper K) r k ⊗ₜ[ℂ] epsu B 3 (2 * k + r.val + 1) 1) := by
    simp only [epsu_eq, pow_one, pow_zero, mul_one]
    rfl
  rw [USeries.Presents, hA, phys_eq_rTensor]
  refine congrArg _ (Eq.symm ?_)
  unfold USeries.trunc
  simp only [map_sum, LinearMap.rTensor_tmul]
  have hrow : ∀ a ∈ Finset.range B,
      ∑ b ∈ Finset.range 3, evalUnivIn K (baseSeries lam a b) ⊗ₜ[ℂ] epsu B 3 a b =
        (if a = 1 then hcsIn (glSuper K) ⊗ₜ[ℂ] epsu B 3 1 0 else 0) +
        lam • ∑ r : Fin 4, ∑ k ∈ Finset.range B,
          if 2 * k + r.val + 1 = a then
            disk1Term (glSuper K) r k ⊗ₜ[ℂ] epsu B 3 (2 * k + r.val + 1) 1 else 0 := by
    intro a ha
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      evalUnivIn_baseSeries_two, TensorProduct.zero_tmul, add_zero,
      evalUnivIn_baseSeries_zero,
      evalUnivIn_baseSeries_one lam K (Finset.mem_range.mp ha).le]
    congr 1
    · split_ifs with h
      · rw [h]
      · exact TensorProduct.zero_tmul _ _
    · rw [← TensorProduct.smul_tmul', TensorProduct.sum_tmul]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h
      · rw [h]
      · exact TensorProduct.zero_tmul _ _
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.smul_sum]
  congr 1
  · rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [epsu_zero_left (by simpa using h), TensorProduct.tmul_zero]
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (Finset.sum_ite_eq (Finset.range B) (2 * k + r.val + 1) fun _ =>
      disk1Term (glSuper K) r k ⊗ₜ[ℂ] epsu B 3 (2 * k + r.val + 1) 1).trans ?_
    split_ifs with h
    · rfl
    · rw [epsu_zero_left (by simpa using h), TensorProduct.tmul_zero]

/-! ### The defect -/

/-- Reduction modulo `u ^ 2` truncates a series. -/
private theorem lTensor_phys_trunc (K B : ℕ) (F : USeries) :
    (openClosedQuot32 B).toLinearMap.lTensor (In (doubledPairing (glSuper K)).odd 3)
        (phys K _ (F.trunc B 3)) = phys K _ (F.trunc B 2) := by
  rw [phys_lTensor]
  exact congrArg _ (trunc_quot F le_rfl (Nat.le_succ 2))

/-- The defect of the classical action vanishes modulo `u ^ 2`, for every value of the disk
coupling. -/
theorem baseSeries_defect_low {lam : ℂ} {O : USeries}
    (h : (baseSeries lam).Defect O) (a : ℕ) {b : ℕ} (hb : b < 2) : O a b = 0 := by
  refine trunc_faithful O (a + 1) 2 (fun K => ?_) a (Nat.lt_succ_self a) b hb
  have h1 := h K (a + 1) 3 _ (baseSeries_presents lam K (a + 1))
  have h2 := congrArg Subtype.val (bcov_etaTot_disk1Action3_mod_u2 (glSuper K) (a + 1) lam)
  rw [← lTensor_phys_trunc, ← h1]
  exact h2

/-- The open projection of a coupling at rank `K` is computed on the universal functional. -/
theorem openProj_phys (K : ℕ) (R : Type) [Ring R] [Algebra ℂ R] (x : UnivIn ⊗[ℂ] R) :
    let p : In (doubledPairing (glSuper K)).odd 3 →ₗ[ℂ] In (bcovOdd (glSuper K)) 3 :=
      (openProjIn (glSuper K)).comp (bcovProjIn (glSuper K))
    p.rTensor R (phys K R x) = ((openProjIn (glSuper K)).comp (evalUnivIn K)).rTensor R x := by
  intro p
  induction x using TensorProduct.inductionOn with
  | tmul x r =>
    exact congrArg (· ⊗ₜ[ℂ] r) (congrArg (openProjIn (glSuper K))
      (bcovProjIn_comp_inMap (glSuper K) (evalUnivIn K x)))
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- At the critical disk coupling the defect of the classical action has no part without closed
letters modulo `u ^ 3`. -/
theorem baseSeries_defect_open {lam : ℂ}
    (hlam : lam ^ 2 = criticalCouplingSq) {O : USeries} (h : (baseSeries lam).Defect O)
    (K B : ℕ) :
    ((openProjIn (glSuper K)).comp (evalUnivIn K)).rTensor (OpenClosedRing B 3)
      (O.trunc B 3) = 0 := by
  have h1 := h K B 3 _ (baseSeries_presents lam K B)
  have h2 := bcov_etaTot_disk1Action3_openProj K B lam
  rw [← openProj_phys, ← h1]
  refine h2.trans ?_
  rw [hlam, criticalCouplingSq, sub_self, zero_smul, TensorProduct.zero_tmul]

/-- At the critical disk coupling, and for `b < 3`, the coefficient of `u ^ b` in the defect of the
classical action is a combination of monomials with at least one closed letter. -/
theorem baseSeries_defect_level {lam : ℂ}
    (hlam : lam ^ 2 = criticalCouplingSq) {O : USeries} (hO : O.Typed 4 0)
    (h : (baseSeries lam).Defect O) (a : ℕ) {b : ℕ} (hb : b < 3) : O a b ∈ TL 4 (b + 1) a b := by
  choose y₀ h₀ y₁ h₁ hy using fun a b => TL_split (hO a b)
  have hz : y₀ a b = 0 := by
    refine trunc_faithful y₀ (a + 1) 3 (fun K => ?_) a (Nat.lt_succ_self a) b hb
    have h2 := baseSeries_defect_open hlam h K (a + 1)
    have h3 : (evalUnivIn K).rTensor (OpenClosedRing (a + 1) 3) (USeries.trunc y₀ (a + 1) 3) =
        ((openProjIn (glSuper K)).comp (evalUnivIn K)).rTensor (OpenClosedRing (a + 1) 3)
          (O.trunc (a + 1) 3) := by
      unfold USeries.trunc
      simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [← hy a' b', map_add, map_add, openProjIn_of_mem_openSpan K (h₀ a' b'),
        openProjIn_of_mem_TL K (h₁ a' b'), add_zero]
    rw [phys_eq_rTensor, h3, h2, map_zero]
  rw [← hy a b, hz, zero_add]
  exact h₁ a b

/-- At the critical disk coupling the defect of the classical action has level at least `3`. -/
theorem base_defect :
  ∀ lam : ℂ, lam ^ 2 = criticalCouplingSq → ∀ O : USeries, O.Typed 4 0 →
    (baseSeries lam).Defect O → O.Typed 4 3 := by
  intro lam hlam O hO h a b
  rcases Nat.lt_trichotomy b 2 with hb | rfl | hb
  · rw [baseSeries_defect_low h a hb]
    exact Submodule.zero_mem _
  · exact baseSeries_defect_level hlam hO h a (by decide)
  · refine Submodule.span_mono ?_ (hO a b)
    rintro x ⟨L, h1, h2, h3, h4, -, h6⟩
    exact ⟨L, h1, h2, h3, h4, by omega, h6⟩

end BCOV
end

module

public import BCOV.SeriesExpansion

/-!
# The defect of a formal series in the master equation

A formal series `F` of universal local functionals of ghost number 3, typed and without constant
term, presents a coupling `g` at every rank `K` and over every ring `ℂ[ε, u] / (ε^B, u^k)`
(`coupling_exists`). The defect of `F` is the left-hand side `D_{t∂} g + η(g)` of the master
equation at these couplings. This file derives its properties from two theorems about `η`, for
families of series with coefficients in a graded ring: `eta_family` says that `η` of a typed family
is a typed family, and `eta_family_step` computes the change of `η` to first order in the level.

* The monomials `ε^a u^b` with `a < B` and `b < k` are linearly independent, and a universal local
  functional is determined by its evaluations at all ranks. So a series is determined by its
  truncations at all ranks (`trunc_faithful`).
* `D_{t∂}` raises the ghost number by one and preserves the numbers of letters and traces, so the
  defect of `F` over one of the truncated rings is a typed series. The quotient maps between these
  rings are compatible with the master equation. Therefore all these series are truncations of one
  series (`defect_exists`), which is unique (`defect_unique`) and has the symmetries of `F`
  (`defect_inv`).
* Suppose that `F` differs from the classical action by terms of level at least 3, and let `X` have
  level at least `M ≥ 3`. Then the defects of `F` and `F + X` differ by `dSeries lam X`, up to terms
  of level at least `M + 1` (`defect_step`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### A series is determined by its truncations at all ranks -/

/-- The coefficients of a universal functional that vanishes at every rank are zero. -/
private theorem coeff_eq_zero {R : Type} [Ring R] [Algebra ℂ R]
    (f : R →ₗ[ℂ] ℂ) {x : UnivIn ⊗[ℂ] R} (hx : ∀ K, phys K R x = 0) :
    TensorProduct.rid ℂ UnivIn (f.lTensor UnivIn x) = 0 := by
  apply eval_faithful
  intro K
  apply bcovEmbedding_inMap_injective (glSuper K)
  have h : ∀ y : UnivIn ⊗[ℂ] R,
      (bcovEmbedding (glSuper K)).inMap
          (evalUnivIn K (TensorProduct.rid ℂ UnivIn (f.lTensor UnivIn y))) =
        TensorProduct.rid ℂ (In (doubledPairing (glSuper K)).odd 3)
          (f.lTensor (In (doubledPairing (glSuper K)).odd 3) (phys K R y)) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul y r =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, map_smul, phys_tmul,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      rfl
    | add y z hy hz =>
      simp only [map_add] at hy hz ⊢
      rw [hy, hz]
      rfl
  rw [h, hx K, map_zero, map_zero, map_zero]
  rfl

/-- A series is determined by its truncations at all ranks. -/
theorem trunc_faithful :
  ∀ (F : USeries) (B k : ℕ), (∀ K, phys K _ (F.trunc B k) = 0) → ∀ a < B, ∀ b < k, F a b = 0 := by
  intro F B k hF a ha b hb
  rw [← coeff_trunc F ha hb]
  exact coeff_eq_zero _ hF

/-- Two series whose truncations agree at every rank have the same coefficients. -/
theorem eq_of_phys_trunc_eq {F G : USeries} {B k : ℕ}
    (h : ∀ K, phys K _ (F.trunc B k) = phys K _ (G.trunc B k)) :
    ∀ a < B, ∀ b < k, F a b = G a b := by
  intro a ha b hb
  apply sub_eq_zero.mp
  refine trunc_faithful (F - G) B k (fun K => ?_) a ha b hb
  rw [USeries.trunc_sub, map_sub, h K, sub_self]

/-- The case of the smallest truncation that contains the coefficient of `ε^a u^b`. -/
theorem coeff_eq_of_phys {F G : USeries} {a b : ℕ}
    (h : ∀ K, phys K _ (F.trunc (a + 1) (b + 1)) = phys K _ (G.trunc (a + 1) (b + 1))) :
    F a b = G a b :=
  eq_of_phys_trunc_eq h a (Nat.lt_succ_self a) b (Nat.lt_succ_self b)

/-- Two series that agree at every rank and every truncation are equal. -/
theorem eq_of_phys {F G : USeries}
    (h : ∀ K B k, phys K _ (F.trunc B k) = phys K _ (G.trunc B k)) : F = G :=
  funext fun a => funext fun b => coeff_eq_of_phys fun K => h K (a + 1) (b + 1)

/-! ### Couplings -/

/-- A series that differs from the classical action by terms of level at least 3 is typed and has no
constant term. -/
theorem typed_of_sub {lam : ℂ} {F : USeries}
    (h : (F - baseSeries lam).Typed 3 3) : F.Typed 3 0 ∧ F 0 0 = 0 := by
  constructor
  · have h2 := (h.mono (Nat.zero_le 3)).add (base_type lam).1
    rwa [sub_add_cancel] at h2
  · have h2 := h.eq_zero (a := 0) (b := 0) (by norm_num)
    change F 0 0 - baseSeries lam 0 0 = 0 at h2
    rwa [(base_type lam).2.2, sub_zero] at h2

/-- A finite typed family without constant terms presents a coupling at every rank. -/
theorem sum_trunc_mem_couplings {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ}
    {J : Type} (ρ : CoeffSystem P B k J) (s : Finset J) (F : J → USeries)
    (hF : ∀ j ∈ s, (F j).Typed (3 + ρ.sh j) 0) (hF0 : ∀ j ∈ s, F j 0 0 = 0) (K : ℕ) :
    phys K S (∑ j ∈ s, ρ.trunc j (F j)) ∈
      couplings P.parity (doubledPairing (glSuper K)).odd 3 P.ideal (3 + 0) := by
  unfold CoeffSystem.trunc
  simp only [map_sum]
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => ?_
  by_cases h : a = 0 ∧ b = 0
  · rw [h.1, h.2, hF0 j hj, TensorProduct.zero_tmul, map_zero]
    exact Submodule.zero_mem _
  · have hm : ρ.ρ a b j ∈ P.ideal := ρ.mem a b j (by omega)
    rw [couplings, Submodule.mem_inf]
    constructor
    · exact ⟨(bcovEmb (glSuper K)).inMap (evalUnivIn K (F j a b)) ⊗ₜ[ℂ] ⟨ρ.ρ a b j, hm⟩, rfl⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
        LinearMap.id_apply, reflect_phys (hF j hj a b) (ρ.parity a b j)]
      congr 1
      have h3 : ¬Even (3 : ℤ) := by decide
      by_cases he : Even (ρ.sh j) <;> simp [Int.even_add, he, h3] <;> norm_num

/-- A typed series of ghost number 3 without constant term presents a coupling at every rank. -/
theorem coupling_exists :
  ∀ (F : USeries), F.Typed 3 0 → F 0 0 = 0 → ∀ K B k,
    ∃ g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0),
      F.Presents g := by
  intro F hF hF0 K B k
  have h := sum_trunc_mem_couplings (epsuSystem B k) {()} (fun _ => F)
    (fun _ _ => by rw [epsuSystem_sh, add_zero]; exact hF) (fun _ _ => hF0) K
  rw [Finset.sum_singleton] at h
  exact ⟨⟨_, h⟩, rfl⟩

/-! ### Existence and uniqueness of the defect -/

/-- `O` presents the defect of `F` over the ring `ℂ[ε, u] / (ε^B, u^k)`, at every rank. -/
private def DefectAt (F O : USeries) (B k : ℕ) : Prop :=
  ∀ (K : ℕ) (g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0)),
    F.Presents g → O.Presents ((glKKBCOVMCSystem K).etaTot (openClosedParameters B k) g)

private theorem etaTot_val (K B k : ℕ)
    (g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0)) :
    ((glKKBCOVMCSystem K).etaTot (openClosedParameters B k) g).val =
      (bcovMCSystem (glSuper K)).DR _ g.val +
        ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
          (openClosedParameters B k) g).val := rfl

/-- Over one of the truncated rings the defect of a typed series is a typed series. -/
private theorem defectAt_exists {F : USeries} (hF : F.Typed 3 0)
    (hF0 : F 0 0 = 0) (B k : ℕ) : ∃ O : USeries, O.Typed 4 0 ∧ DefectAt F O B k := by
  obtain ⟨s', O, hO, h⟩ := eta_family (openClosedParameters B k) B k Unit (epsuSystem B k) {()}
    (fun _ => F) (fun _ _ => by rw [epsuSystem_sh, add_zero]; exact hF) (fun _ _ => hF0)
  refine ⟨(fun a b => univTDivIn (F a b)) + ∑ j ∈ s', O j, USeries.Typed.add (fun a b => ?_) ?_,
    fun K g hg => ?_⟩
  · have h1 := univTDivIn_mem_TL (hF a b)
    rwa [show (3 : ℤ) + 1 = 4 by norm_num] at h1
  · refine USeries.Typed.sum s' fun j hj => ?_
    have h1 := hO j hj
    rwa [epsuSystem_sh, add_zero] at h1
  · have hη := h K g (by rw [Finset.sum_singleton]; exact hg)
    rw [USeries.Presents] at hg ⊢
    rw [etaTot_val, hη, hg, DR_phys, rTensor_trunc, USeries.trunc_add, map_add,
      ← epsuSystem_trunc (∑ j ∈ s', O j), CoeffSystem.trunc_sum]

/-- The defect over a truncated ring determines the defect over its quotients. -/
private theorem defectAt_restrict {F O : USeries} (hF : F.Typed 3 0)
    (hF0 : F 0 0 = 0) {B B' k k' : ℕ} (hB : B' ≤ B) (hk : k' ≤ k) (h : DefectAt F O B k) :
    DefectAt F O B' k' := by
  intro K g' hg'
  obtain ⟨g, hg⟩ := coupling_exists F hF hF0 K B k
  have hO := h K g hg
  rw [USeries.Presents] at hg hg' hO ⊢
  have hid := quotFactor_maps_ideal (augIdeal (Fin 2)) (ocIdeal_mono hB hk)
  have hnat := bcov_etaTot_natural (glSuper K) (openClosedParameters B k)
    (openClosedParameters B' k') (quotFactor (ocIdeal_mono hB hk)) hid (fun _ => rfl) rfl g
  have hmap : (doubledPairing (glSuper K)).mapCoupling (openClosedParameters B k)
      (openClosedParameters B' k') (quotFactor (ocIdeal_mono hB hk)) hid (fun _ => rfl) g = g' := by
    apply Subtype.ext
    change (quotFactor (ocIdeal_mono hB hk)).toLinearMap.lTensor _ g.val = _
    rw [hg, phys_lTensor, trunc_quot F hB hk, hg']
  rw [hmap] at hnat
  refine (congrArg Subtype.val hnat).symm.trans ?_
  change (quotFactor (ocIdeal_mono hB hk)).toLinearMap.lTensor _
    ((glKKBCOVMCSystem K).etaTot (openClosedParameters B k) g).val = _
  rw [hO, phys_lTensor, trunc_quot O hB hk]

private theorem defectAt_unique {F O O' : USeries}
    (hF : F.Typed 3 0) (hF0 : F 0 0 = 0) {B k : ℕ} (h : DefectAt F O B k)
    (h' : DefectAt F O' B k) : ∀ a < B, ∀ b < k, O a b = O' a b := by
  refine eq_of_phys_trunc_eq fun K => ?_
  obtain ⟨g, hg⟩ := coupling_exists F hF hF0 K B k
  exact (h K g hg).symm.trans (h' K g hg)

/-- The defect of a typed series of ghost number 3 without constant term is a typed series of ghost
number 4. -/
theorem defect_exists :
  ∀ F : USeries, F.Typed 3 0 → F 0 0 = 0 → ∃ O : USeries, O.Typed 4 0 ∧ F.Defect O := by
  intro F hF hF0
  choose O hO hdef using defectAt_exists hF hF0
  refine ⟨fun a b => O (a + 1) (b + 1) a b, fun a b => hO (a + 1) (b + 1) a b, fun K B k g hg => ?_⟩
  have h1 := hdef B k K g hg
  rw [USeries.Presents] at h1 ⊢
  rw [h1]
  exact congrArg (phys K _) (USeries.trunc_congr fun a ha b hb => defectAt_unique hF hF0
    (defectAt_restrict hF hF0 (Nat.succ_le_of_lt ha) (Nat.succ_le_of_lt hb) (hdef B k))
    (hdef (a + 1) (b + 1)) a (Nat.lt_succ_self a) b (Nat.lt_succ_self b))

/-- The defect of a series is unique. -/
theorem defect_unique :
  ∀ F O O' : USeries, F.Typed 3 0 → F 0 0 = 0 → F.Defect O → F.Defect O' → O = O' := by
  intro F O O' hF hF0 h h'
  refine eq_of_phys fun K B k => ?_
  obtain ⟨g, hg⟩ := coupling_exists F hF hF0 K B k
  exact (h K B k g hg).symm.trans (h' K B k g hg)

/-! ### Symmetries -/

/-- Apply the linear operator `T b` to the coefficients of `u^b` in a series. -/
private def coeffwise (T : ℕ → UnivIn →ₗ[ℂ] UnivIn) (F : USeries) : USeries :=
  fun a b => T b (F a b)

private theorem sl3_emb (N : Matrix (Fin 3) (Fin 3) ℂ) (hN : N.det = 1) (K : ℕ) (x : UnivIn) :
    (sl3FieldSymmetry (glSuper K) N hN).symIn ((bcovEmb (glSuper K)).inMap (evalUnivIn K x)) =
      (bcovEmb (glSuper K)).inMap (evalUnivIn K (univSl3In N x)) := by
  rw [evalUnivIn_univSl3In]
  exact sl3Sym_inMap (glSuper K) N hN (evalUnivIn K x)

private theorem scale_emb (s : ℂˣ) (K : ℕ) (x : UnivIn) :
    (scaleFieldSymmetry (glSuper K) s).symIn ((bcovEmb (glSuper K)).inMap (evalUnivIn K x)) =
      (bcovEmb (glSuper K)).inMap (evalUnivIn K (univScaleIn s x)) := by
  rw [evalUnivIn_univScaleIn]
  exact scaleSym_inMap (glSuper K) s (evalUnivIn K x)

/-- The action of `N ∈ SL(3)` on a truncated series at rank `K`. -/
private theorem sl3_phys_trunc (N : Matrix (Fin 3) (Fin 3) ℂ) (hN : N.det = 1) (K B k : ℕ)
    (F : USeries) :
    TensorProduct.map (sl3FieldSymmetry (glSuper K) N hN).symIn
        (AlgHom.id ℂ (OpenClosedRing B k)).toLinearMap (phys K _ (F.trunc B k)) =
      phys K _ ((coeffwise (fun _ => univSl3In N) F).trunc B k) := by
  unfold USeries.trunc
  simp only [map_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg (· ⊗ₜ[ℂ] epsu B k a b) (sl3_emb N hN K (F a b))

/-- The scaling of the parameters multiplies `ε^a u^b` by `s^{3b}`. -/
theorem openClosedScaleHom_epsu (B k a b : ℕ) (s : ℂˣ) :
    openClosedScaleHom B k s (epsu B k a b) =
      ((s ^ (3 * (b : ℤ)) : ℂˣ) : ℂ) • epsu B k a b := by
  unfold epsu
  rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, openClosedScaleHom_eps,
    openClosedScaleHom_u, smul_pow, mul_smul_comm, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The action of the scaling by `s` on a truncated series at rank `K`. -/
private theorem scale_phys_trunc (s : ℂˣ) (K B k : ℕ) (F : USeries) :
    TensorProduct.map (scaleFieldSymmetry (glSuper K) s).symIn
        (openClosedScaleHom B k s).toLinearMap (phys K _ (F.trunc B k)) =
      phys K _ ((coeffwise (fun b => ((s ^ (3 * (b : ℤ)) : ℂˣ) : ℂ) • univScaleIn s) F).trunc
        B k) := by
  unfold USeries.trunc
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (scaleFieldSymmetry (glSuper K) s).symIn
      ((bcovEmb (glSuper K)).inMap (evalUnivIn K (F a b))) ⊗ₜ[ℂ]
        openClosedScaleHom B k s (epsu B k a b) =
    (bcovEmb (glSuper K)).inMap (evalUnivIn K
      (((s ^ (3 * (b : ℤ)) : ℂˣ) : ℂ) • univScaleIn s (F a b))) ⊗ₜ[ℂ] epsu B k a b
  rw [scale_emb, openClosedScaleHom_epsu, map_smul, map_smul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

/-- At every rank and truncation an invariant series is fixed by `SL(3)`. -/
theorem USeries.Inv.sl3_phys {F : USeries} (hF : F.Inv) (N : Matrix (Fin 3) (Fin 3) ℂ)
    (hN : N.det = 1) (K B k : ℕ) :
    TensorProduct.map (sl3FieldSymmetry (glSuper K) N hN).symIn
        (AlgHom.id ℂ (OpenClosedRing B k)).toLinearMap (phys K _ (F.trunc B k)) =
      phys K _ (F.trunc B k) := by
  have h : coeffwise (fun _ => univSl3In N) F = F := by
    funext a b
    exact hF.1 a b N hN
  rw [sl3_phys_trunc, h]

/-- At every rank and truncation an invariant series is fixed by the scalings, which act on the
parameters by `ε ↦ ε` and `u ↦ s³ u`. -/
theorem USeries.Inv.scale_phys {F : USeries} (hF : F.Inv) (s : ℂˣ) (K B k : ℕ) :
    TensorProduct.map (scaleFieldSymmetry (glSuper K) s).symIn
        (openClosedScaleHom B k s).toLinearMap (phys K _ (F.trunc B k)) =
      phys K _ (F.trunc B k) := by
  have h : coeffwise (fun b => ((s ^ (3 * (b : ℤ)) : ℂˣ) : ℂ) • univScaleIn s) F = F := by
    funext a b
    change ((s ^ (3 * (b : ℤ)) : ℂˣ) : ℂ) • univScaleIn s (F a b) = F a b
    rw [hF.2 a b s, smul_smul, ← Units.val_mul, ← zpow_add,
      show 3 * (b : ℤ) + -3 * (b : ℤ) = 0 by ring, zpow_zero, Units.val_one, one_smul]
  rw [scale_phys_trunc, h]

/-- A series that is fixed by `SL(3)` and by the scalings at every rank and truncation is
invariant. -/
theorem USeries.Inv.of_phys {W : USeries}
    (h1 : ∀ (N : Matrix (Fin 3) (Fin 3) ℂ) (hN : N.det = 1) (K B k : ℕ),
      TensorProduct.map (sl3FieldSymmetry (glSuper K) N hN).symIn
        (AlgHom.id ℂ (OpenClosedRing B k)).toLinearMap (phys K _ (W.trunc B k)) =
      phys K _ (W.trunc B k))
    (h2 : ∀ (s : ℂˣ) (K B k : ℕ),
      TensorProduct.map (scaleFieldSymmetry (glSuper K) s).symIn
        (openClosedScaleHom B k s).toLinearMap (phys K _ (W.trunc B k)) =
      phys K _ (W.trunc B k)) : W.Inv := by
  constructor
  · intro a b N hN
    have h : coeffwise (fun _ => univSl3In N) W = W :=
      eq_of_phys fun K B k => by rw [← sl3_phys_trunc N hN, h1 N hN K B k]
    exact congrFun (congrFun h a) b
  · intro a b s
    have h : coeffwise (fun b => ((s ^ (3 * (b : ℤ)) : ℂˣ) : ℂ) • univScaleIn s) W = W :=
      eq_of_phys fun K B k => by rw [← scale_phys_trunc s, h2 s K B k]
    have hab : ((s ^ (3 * (b : ℤ)) : ℂˣ) : ℂ) • univScaleIn s (W a b) = W a b :=
      congrFun (congrFun h a) b
    have hc := congrArg (((s ^ (-3 * (b : ℤ)) : ℂˣ) : ℂ) • ·) hab
    simp only [smul_smul] at hc
    rwa [← Units.val_mul, ← zpow_add, show -3 * (b : ℤ) + 3 * (b : ℤ) = 0 by ring, zpow_zero,
      Units.val_one, one_smul] at hc

/-- The defect of an invariant series is invariant. -/
theorem defect_inv :
  ∀ F O : USeries, F.Typed 3 0 → F 0 0 = 0 → F.Inv → F.Defect O → O.Inv := by
  intro F O hF hF0 hinv hdef
  refine USeries.Inv.of_phys (fun N hN K B k => ?_) (fun s K B k => ?_)
  · obtain ⟨g, hg⟩ := coupling_exists F hF hF0 K B k
    have hgi : sl3ActSpace (glSuper K) (openClosedParameters B k) N hN g = g := by
      apply Subtype.ext
      refine (FieldSymmetry.actSpace_val _ _ _ _ _ _).trans ?_
      rw [show g.val = _ from hg]
      exact hinv.sl3_phys N hN K B k
    rw [← show _ = phys K _ (O.trunc B k) from hdef K B k g hg]
    exact bcov_etaTot_sl3_invariant (glSuper K) (openClosedParameters B k) N hN g hgi
  · obtain ⟨g, hg⟩ := coupling_exists F hF hF0 K B k
    have hgi : scaleActSpace (glSuper K) B k s g = g := by
      apply Subtype.ext
      refine (FieldSymmetry.actSpace_val _ _ _ _ _ _).trans ?_
      rw [show g.val = _ from hg]
      exact hinv.scale_phys s K B k
    rw [← show _ = phys K _ (O.trunc B k) from hdef K B k g hg]
    exact bcov_etaTot_scale_invariant (glSuper K) B k s g hgi

/-! ### First order variation of the defect -/

/-- If `X` has level at least `M`, the defects of `F` and `F + X` differ by `dSeries lam X`, up to
level `M + 1`. -/
theorem defect_step :
  ∀ (lam : ℂ) (M : ℕ), 3 ≤ M → ∀ F X O O' : USeries, (F - baseSeries lam).Typed 3 3 →
    X.Typed 3 M → F.Defect O → (F + X).Defect O' →
    (O' - O - dSeries lam X).Typed 4 (M + 1) := by
  intro lam M hM F X O O' hF hX hdef hdef' a b
  obtain ⟨hF3, hF0⟩ := typed_of_sub hF
  have hFX3 : (F + X).Typed 3 0 := hF3.add (hX.mono (Nat.zero_le M))
  have hFX0 : (F + X) 0 0 = 0 := by
    change F 0 0 + X 0 0 = 0
    rw [hF0, hX.eq_zero (by omega), add_zero]
  obtain ⟨s', Z, hZ, h⟩ := eta_family_step (openClosedParameters (a + 1) (b + 1)) (a + 1) (b + 1)
    Unit (epsuSystem (a + 1) (b + 1)) lam M hM {()} (fun _ => F) (fun _ => X)
    (Finset.mem_singleton_self _) hF (fun j _ hj => (hj rfl).elim)
    (fun _ _ => by rw [epsuSystem_sh, add_zero]; exact hX)
  have hW : (∑ j ∈ s', Z j).Typed 4 (M + 1) := USeries.Typed.sum s' fun j hj => by
    have := hZ j hj
    rwa [epsuSystem_sh, add_zero] at this
  have key : O' a b = (O + dSeries lam X + ∑ j ∈ s', Z j) a b := by
    refine coeff_eq_of_phys fun K => ?_
    obtain ⟨g, hg⟩ := coupling_exists F hF3 hF0 K (a + 1) (b + 1)
    obtain ⟨g', hg'⟩ := coupling_exists (F + X) hFX3 hFX0 K (a + 1) (b + 1)
    have hO := hdef K _ _ g hg
    have hO' := hdef' K _ _ g' hg'
    have he := h K g g' (by rw [Finset.sum_singleton]; exact hg)
      (by rw [Finset.sum_singleton]; exact hg')
    rw [USeries.Presents] at hg hg' hO hO'
    rw [etaTot_val, hg, DR_phys, rTensor_trunc] at hO
    rw [← hO', etaTot_val, he, hg', DR_phys, rTensor_trunc, Finset.sum_singleton, dSeries_eq,
      USeries.trunc_add, USeries.trunc_add, USeries.trunc_add,
      ← epsuSystem_trunc (∑ j ∈ s', Z j), CoeffSystem.trunc_sum, epsuSystem_trunc]
    simp only [map_add]
    rw [← hO]
    have hX' : USeries.trunc (fun a b => univTDivIn ((F + X) a b)) (a + 1) (b + 1) =
        USeries.trunc (fun a b => univTDivIn (F a b)) (a + 1) (b + 1) +
          USeries.trunc (fun a b => univTDivIn (X a b)) (a + 1) (b + 1) := by
      rw [← USeries.trunc_add]
      congr 1
      funext a b
      exact map_add univTDivIn (F a b) (X a b)
    rw [hX', map_add]
    abel
  have he : (O' - O - dSeries lam X) a b = (∑ j ∈ s', Z j) a b := by
    change O' a b - O a b - dSeries lam X a b = _
    rw [key]
    change O a b + dSeries lam X a b + (∑ j ∈ s', Z j) a b - O a b - dSeries lam X a b = _
    abel
  rw [he]
  exact hW a b

end BCOV
end

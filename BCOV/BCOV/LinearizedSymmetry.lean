module

public import BCOV.UniversalDefect
public import BCOV.OddParameter

/-!
# Symmetry of the linearized master operator

`Q_F = D_{t∂} + d_F` is the master operator linearized at `F`. If `F` and `Y` are invariant under
the symmetries `SL(3)` and `ℂˣ` of flat space, then so is `Q_F Y` (`USeries.Var.inv`).

A field symmetry, combined with a suitable endomorphism `φ` of the parameters, commutes with `eta`
over every parameter ring (`FieldSymmetry.eta_sym`). The differential `d_g` of `eta` at a coupling
`g` is the coefficient of `θ` in `eta (g + h θ)` if `h` has the parity opposite to couplings, and
the coefficient of `θ₁ θ₂` in `eta (g + h θ₁ θ₂)` if `h` has the parity of couplings; here the `θ`
are additional odd parameters. We extend `φ` by `θ ↦ θ` (`extendHom`) and compare these
coefficients. The result is `differential_sym`, for every pairing with `T = 0`.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Endomorphisms of the parameters and an additional odd parameter -/

section ExtendHom

open OddExtension

variable {R : Type} [Ring R] [Algebra ℂ R] {τ : R →ₐ[ℂ] R} (φ : R →ₐ[ℂ] R)
  (hφ : ∀ r, τ (φ r) = φ (τ r)) {M : Type} [AddCommGroup M] [Module ℂ M] (f : M →ₗ[ℂ] M)

private theorem extendHom_base_tensor (x : M ⊗[ℂ] R) :
    TensorProduct.map f (extendHom φ hφ).toLinearMap ((base τ).toLinearMap.lTensor M x) =
      (base τ).toLinearMap.lTensor M (TensorProduct.map f φ.toLinearMap x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v r => exact congrArg (f v ⊗ₜ[ℂ] ·) (extendHom_base φ hφ r)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem extendHom_mark_tensor (x : M ⊗[ℂ] R) :
    TensorProduct.map f (extendHom φ hφ).toLinearMap ((mark τ).lTensor M x) =
      (mark τ).lTensor M (TensorProduct.map f φ.toLinearMap x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v r => exact congrArg (f v ⊗ₜ[ℂ] ·) (extendHom_mark φ hφ r)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end ExtendHom

/-! ### The differential of `eta` commutes with field symmetries -/

section Differential

open OddExtension

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H : ℕ} {G : PairingData ι H 0} (S : FieldSymmetry G)
  (hd : 0 < H + 0) (hG : G.fields.Compatible) (P : Parameters R) (φ : R →ₐ[ℂ] R)
  (hi : ∀ r ∈ P.ideal, φ r ∈ P.ideal) (hp : ∀ r, P.parity (φ r) = φ (P.parity r))

/-- Field symmetries preserve the parity of local functionals. -/
theorem symIn_reflect (x : In G.odd H) :
    reflectIn G.odd H (S.symIn x) = S.symIn (reflectIn G.odd H x) := by
  change reflectIn G.odd H (glIn G.odd S.A (S.E.inMap x)) =
    glIn G.odd S.A (S.E.inMap (reflectIn G.odd H x))
  rw [glIn_reflect, JetEmbedding.inMap_reflect]

include hp in
private theorem homogeneous_sym {d : ℕ} {h : In G.odd H ⊗[ℂ] R} (hh : G.homogeneous P d h) :
    G.homogeneous P d (TensorProduct.map S.symIn φ.toLinearMap h) := by
  have hr : ∀ x : In G.odd H ⊗[ℂ] R,
      TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap
          (TensorProduct.map S.symIn φ.toLinearMap x) =
        TensorProduct.map S.symIn φ.toLinearMap
          (TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul v r => simp only [TensorProduct.map_tmul, symIn_reflect, AlgHom.toLinearMap_apply, hp]
    | add x y hx hy => simp only [map_add, hx, hy]
  unfold PairingData.homogeneous at hh ⊢
  rw [hr, hh, map_smul]

private theorem extendHom_parity (r : Ext P.parity) :
    P.extend.parity (extendHom φ hp r) = extendHom φ hp (P.extend.parity r) :=
  parity_extendHom φ hp r

private theorem extendHom_hbar {c : ℂ} (hh : φ P.hbar = c • P.hbar) :
    extendHom φ hp P.extend.hbar = c • P.extend.hbar := by
  change extendHom φ hp (base P.parity P.hbar) = c • base P.parity P.hbar
  rw [extendHom_base, hh, map_smul]

/-- The symmetry on couplings with an additional odd parameter. -/
private def extendSpace {d : ℕ} (x : G.SpaceAt P.extend d) : G.SpaceAt P.extend d :=
  S.actSpace P.extend (extendHom φ hp) (extendHom_ideal φ hp hi) (extendHom_parity P φ hp) x

private theorem extendSpace_val {d : ℕ} (x : G.SpaceAt P.extend d) :
    (extendSpace S P φ hi hp x).val =
      TensorProduct.map S.symIn (extendHom φ hp).toLinearMap x.val :=
  S.actSpace_val P.extend (extendHom φ hp) (extendHom_ideal φ hp hi) (extendHom_parity P φ hp) x

variable (hh : φ P.hbar = (S.detUnit.unit⁻¹ : ℂ) • P.hbar) (g : G.SpaceAt P (H + 0))

include hh in
private theorem eta_extendSpace (x : G.SpaceAt P.extend (H + 0)) :
    (G.eta hd hG P.extend (extendSpace S P φ hi hp x)).val =
      TensorProduct.map S.symIn (extendHom φ hp).toLinearMap (G.eta hd hG P.extend x).val :=
  S.eta_sym hd hG P.extend (extendHom φ hp) (extendHom_ideal φ hp hi) (extendHom_parity P φ hp)
    (extendHom_hbar P φ hp hh) x

include hh in
/-- Directions of the parity opposite to couplings: the coefficient of `θ` in `eta (g + h θ)`. -/
private theorem differential_sym_odd {h : In G.odd H ⊗[ℂ] R}
    (hh1 : G.homogeneous P (H + 0 + 1) h) :
    G.differential hd hG (S.actSpace P φ hi hp g) (TensorProduct.map S.symIn φ.toLinearMap h) =
      TensorProduct.map S.symIn φ.toLinearMap (G.differential hd hG g h) := by
  have h1 := eta_extendSpace S hd hG P φ hi hp hh (G.oddPerturb P g h hh1)
  have h2 : extendSpace S P φ hi hp (G.oddPerturb P g h hh1) =
      G.oddPerturb P (S.actSpace P φ hi hp g) (TensorProduct.map S.symIn φ.toLinearMap h)
        (homogeneous_sym S P φ hp hh1) := by
    apply Subtype.ext
    rw [extendSpace_val, PairingData.oddPerturb_val, PairingData.oddPerturb_val,
      PairingData.over_val, PairingData.over_val, FieldSymmetry.actSpace_val, map_add,
      extendHom_base_tensor, extendHom_mark_tensor]
  rw [h2, PairingData.eta_oddPerturb, PairingData.eta_oddPerturb, PairingData.over_val,
    PairingData.over_val, map_add, extendHom_base_tensor, extendHom_mark_tensor] at h1
  have h3 := congrArg ((coeff P.parity).lTensor _) h1
  rwa [map_add, map_add, coeff_base_tensor, coeff_base_tensor, zero_add, zero_add,
    coeff_mark_tensor, coeff_mark_tensor] at h3

include hh in
/-- Directions of the parity of couplings: the coefficient of `θ₁ θ₂` in `eta (g + h θ₁ θ₂)`. -/
private theorem differential_sym_even {h : In G.odd H ⊗[ℂ] R}
    (hh0 : G.homogeneous P (H + 0) h) :
    G.differential hd hG (S.actSpace P φ hi hp g) (TensorProduct.map S.symIn φ.toLinearMap h) =
      TensorProduct.map S.symIn φ.toLinearMap (G.differential hd hG g h) := by
  have h1 := eta_extendSpace S hd hG P.extend (extendHom φ hp) (extendHom_ideal φ hp hi)
    (extendHom_parity P φ hp) (extendHom_hbar P φ hp hh) (G.dualPerturb P g h hh0)
  have h2 : extendSpace S P.extend (extendHom φ hp) (extendHom_ideal φ hp hi)
      (extendHom_parity P φ hp) (G.dualPerturb P g h hh0) =
      G.dualPerturb P (S.actSpace P φ hi hp g) (TensorProduct.map S.symIn φ.toLinearMap h)
        (homogeneous_sym S P φ hp hh0) := by
    apply Subtype.ext
    rw [extendSpace_val, PairingData.dualPerturb_val, PairingData.dualPerturb_val,
      PairingData.over_val, PairingData.over_val, PairingData.over_val, PairingData.over_val,
      FieldSymmetry.actSpace_val, map_add]
    simp only [PairingData.timesDual, LinearMap.comp_apply]
    rw [extendHom_base_tensor, extendHom_base_tensor, extendHom_mark_tensor, extendHom_mark_tensor]
  rw [h2, PairingData.eta_dualPerturb, PairingData.eta_dualPerturb, PairingData.over_val,
    PairingData.over_val, PairingData.over_val, PairingData.over_val, map_add] at h1
  simp only [PairingData.timesDual, LinearMap.comp_apply] at h1
  rw [extendHom_base_tensor, extendHom_base_tensor, extendHom_mark_tensor,
    extendHom_mark_tensor] at h1
  have h3 := congrArg (fun z => (coeff P.parity).lTensor (In G.odd H)
    ((coeff P.extend.parity).lTensor _ z)) h1
  simpa only [map_add, coeff_base_tensor, zero_add, coeff_mark_tensor] using h3

/-- The values of `paritySum` in degree `d` have total parity `d`. -/
theorem paritySum_homogeneous (d : ℕ) (x : In G.odd H ⊗[ℂ] R) :
    G.homogeneous P d (G.paritySum P.parity d x) := by
  have h2 : ∀ y : In G.odd H ⊗[ℂ] R,
      TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap
        (TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap y) = y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul v r =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, reflectIn_twice,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, P.invol r]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  unfold PairingData.homogeneous
  simp only [PairingData.paritySum, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
    map_add, map_smul, h2, smul_add, smul_smul, negOne_sq, one_smul]
  exact add_comm _ _

/-- Every class is the sum of its components of the two total parities. -/
theorem paritySum_split (d : ℕ) (x : In G.odd H ⊗[ℂ] R) :
    (2 : ℂ)⁻¹ • G.paritySum P.parity d x + (2 : ℂ)⁻¹ • G.paritySum P.parity (d + 1) x = x := by
  have h : G.paritySum P.parity d x + G.paritySum P.parity (d + 1) x = (2 : ℂ) • x := by
    simp only [PairingData.paritySum, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply]
    rw [pow_succ, mul_neg_one, neg_smul, add_add_add_comm, add_neg_cancel, add_zero, two_smul]
  rw [← smul_add, h, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

include hh in
/-- **The differential of `eta` commutes with field symmetries**, which act on the coupling and on
the direction. The endomorphism `φ` of the parameters rescales `hbar` by the inverse determinant of
the symmetry. -/
theorem differential_sym (h : In G.odd H ⊗[ℂ] R) :
    G.differential hd hG (S.actSpace P φ hi hp g) (TensorProduct.map S.symIn φ.toLinearMap h) =
      TensorProduct.map S.symIn φ.toLinearMap (G.differential hd hG g h) := by
  rw [← paritySum_split P (H + 0) h]
  simp only [map_add, map_smul]
  rw [differential_sym_even S hd hG P φ hi hp hh g (paritySum_homogeneous P (H + 0) h),
    differential_sym_odd S hd hG P φ hi hp hh g (paritySum_homogeneous P (H + 0 + 1) h)]

variable (sys : ShiftedMCSystem G hd hG) (hD : ∀ x, S.symIn (sys.D x) = sys.D (S.symIn x))

include hh hD in
/-- A field symmetry that commutes with `D` carries the master operator linearized at `g` to the one
linearized at the image of `g`. -/
theorem diffTot_sym (h : In G.odd H ⊗[ℂ] R) :
    sys.diffTot P (S.actSpace P φ hi hp g) (TensorProduct.map S.symIn φ.toLinearMap h) =
      TensorProduct.map S.symIn φ.toLinearMap (sys.diffTot P g h) := by
  have hDR : ∀ x : In G.odd H ⊗[ℂ] R, sys.DR R (TensorProduct.map S.symIn φ.toLinearMap x) =
      TensorProduct.map S.symIn φ.toLinearMap (sys.DR R x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul v r => exact congrArg (· ⊗ₜ[ℂ] φ r) (hD v).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  change sys.DR R (TensorProduct.map S.symIn φ.toLinearMap h) +
      G.differential hd hG (S.actSpace P φ hi hp g) (TensorProduct.map S.symIn φ.toLinearMap h) =
    TensorProduct.map S.symIn φ.toLinearMap (sys.DR R h + G.differential hd hG g h)
  rw [hDR, differential_sym S hd hG P φ hi hp hh g h, map_add]

include hi hp hh hD in
/-- The master operator linearized at an invariant coupling preserves invariance. -/
theorem diffTot_invariant {h : In G.odd H ⊗[ℂ] R}
    (hg : TensorProduct.map S.symIn φ.toLinearMap g.val = g.val)
    (hinv : TensorProduct.map S.symIn φ.toLinearMap h = h) :
    TensorProduct.map S.symIn φ.toLinearMap (sys.diffTot P g h) = sys.diffTot P g h := by
  have hact : S.actSpace P φ hi hp g = g :=
    Subtype.ext ((S.actSpace_val P φ hi hp g).trans hg)
  rw [← diffTot_sym S hd hG P φ hi hp hh g sys hD h, hact, hinv]

end Differential

/-! ### The symmetries of flat space on series -/

/-- If `F` and `Y` are invariant under `SL(3)` and the scalings, so is `Q_F Y`. Nothing is assumed
about the ghost number and the level of `Y`. -/
theorem USeries.Var.inv {F Y W : USeries}
    (hF : F.Typed 3 0) (hF0 : F 0 0 = 0) (hFi : F.Inv) (hYi : Y.Inv) (hW : F.Var Y W) :
    W.Inv := by
  refine USeries.Inv.of_phys (fun N hN K B k => ?_) (fun s K B k => ?_)
  · obtain ⟨g, hg⟩ := coupling_exists F hF hF0 K B k
    have hh : (AlgHom.id ℂ (OpenClosedRing B k)) (openClosedParameters B k).hbar =
        ((sl3FieldSymmetry (glSuper K) N hN).detUnit.unit⁻¹ : ℂ) •
          (openClosedParameters B k).hbar := by
      have h1 : (sl3FieldSymmetry (glSuper K) N hN).detUnit.unit = 1 :=
        Units.ext (by change N.det = 1; exact hN)
      rw [h1, Units.val_one, inv_one, one_smul]
      rfl
    rw [← hW K B k g hg]
    refine diffTot_invariant (sl3FieldSymmetry (glSuper K) N hN) bcov_dim_pos
      (doubledPairing_compatible (glSuper K)) (openClosedParameters B k) (AlgHom.id ℂ _)
      (fun _ h => h) (fun _ => rfl) hh g (glKKBCOVMCSystem K) (sl3Sym_D (glSuper K) N hN) ?_
      (hYi.sl3_phys N hN K B k)
    rw [show g.val = phys K _ (F.trunc B k) from hg]
    exact hFi.sl3_phys N hN K B k
  · obtain ⟨g, hg⟩ := coupling_exists F hF hF0 K B k
    rw [← hW K B k g hg]
    refine diffTot_invariant (scaleFieldSymmetry (glSuper K) s) bcov_dim_pos
      (doubledPairing_compatible (glSuper K)) (openClosedParameters B k)
      (openClosedScaleHom B k s) (openClosedScaleHom_ideal B k s) (fun _ => rfl)
      (openClosedScaleHom_hbar B k s) g (glKKBCOVMCSystem K) (scaleSym_D (glSuper K) s) ?_
      (hYi.scale_phys s K B k)
    rw [show g.val = phys K _ (F.trunc B k) from hg]
    exact hFi.scale_phys s K B k

end BCOV
end

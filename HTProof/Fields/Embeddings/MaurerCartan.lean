module

public import HTProof.Fields.DualConsistency
public import HTProof.Fields.EtaNatural

/-!
# Maurer–Cartan equations with a linear differential

Layer D. Let `G` be a theory, and let `D` be an odd linear differential on its local functionals. Let `S` be a subspace which is preserved by
`D` and by the brackets, such that `D (η g) + d_g (D g) = 0` for the couplings `g` in `S` (`ShiftedMCSystem`). Here `η g` is the sum of the
brackets and `d_g` is its linear part. Then the operator `etaTot g = D g + η g` satisfies the Bianchi identity `(D + d_g) (etaTot g) = 0`
(`ShiftedMCSystem.bianchi`), and it is natural in the parameters (`ShiftedMCSystem.etaTot_natural`).

Let `J` be an ideal of square zero. Then `etaTot (g + x) = etaTot g + linTot g J x` for `x` with coefficients in `J`. So the solutions modulo `J`
which extend to solutions, and the differences of two extensions, are given by the linear map `linTot g J`
(`ShiftedMCSystem.exists_lift_iff`, `ShiftedMCSystem.lift_diff_mem_ker`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator OddExtension TensorProduct

open scoped Classical

section AutonomousBianchi

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}
  (G : PairingData ι H T) (hd : 0 < H + T) (hG : G.fields.Compatible)
  (P : Parameters R)

/-- The linear part of the brackets at `g` annihilates their value at `g`. -/
theorem pairingData_differential_eta (g : G.SpaceAt P (H + T)) :
    G.differential hd hG g (G.eta hd hG P g).val = 0 := by
  have he := G.eta_square hd hG P g
  change (coeff P.parity).lTensor _
    (G.eta hd hG P.extend (G.shiftCoupling P g (G.eta hd hG P g))).val = 0 at he
  let v := (-1 : ℂ) ^ (H + T + 1) • (G.eta hd hG P g).val
  have hv : G.homogeneous P (H + T + 1) v := by
    have h0 : G.homogeneous P (H + T + 1) (G.eta hd hG P g).val :=
      sub_eq_zero.mp (G.eta hd hG P g).prop.2
    unfold PairingData.homogeneous at h0 ⊢
    unfold v
    rw [map_smul, h0]
  have hs : G.shiftCoupling P g (G.eta hd hG P g) = G.oddPerturb P g v hv := by
    apply Subtype.ext
    rw [PairingData.oddPerturb_val, PairingData.over_val]
    simp only [PairingData.shiftCoupling, PairingData.moveTheta_val, v, map_smul]
  have hb : ∀ y : In G.odd H ⊗[ℂ] R,
      (coeff P.parity).lTensor _ ((base P.parity).toLinearMap.lTensor _ y) = 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a b => simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, coeff_base, tmul_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, zero_add]
  rw [hs, G.eta_oddPerturb hd hG P g v hv, PairingData.over_val, map_add, hb,
    coeff_mark_tensor, zero_add, map_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))

/-- The differential `d_g` is the linear part of the brackets for directions with coefficients in an ideal of square zero. -/
theorem differential_eq_linearPart (g : G.SpaceAt P (H + T)) (J : Infinitesimals P)
    (x : G.Direction J (H + T)) :
    G.differential hd hG g x.val = (G.linearPart hd hG g J x).val := by
  have hx_hom : G.homogeneous P (H + T) x.val := sub_eq_zero.mp x.prop.2
  let g₀ := G.over (G.over g)
  let v := G.over (G.over (G.perturb g J x))
  let w := G.dualPerturb P g x.val hx_hom
  have hv_sub : v.val - g₀.val =
      (base P.extend.parity).toLinearMap.lTensor _ ((base P.parity).toLinearMap.lTensor _ x.val) := by
    change (base P.extend.parity).toLinearMap.lTensor _
      ((base P.parity).toLinearMap.lTensor _ (g.val + x.val)) -
      (base P.extend.parity).toLinearMap.lTensor _
      ((base P.parity).toLinearMap.lTensor _ g.val) = _
    rw [map_add, map_add, add_sub_cancel_left]
  have hv_mem : v.val - g₀.val ∈ couplings P.extend.extend.parity G.odd H J.lift.lift.ideal (H + T) := by
    rw [hv_sub]
    exact (G.liftDir J.lift (H + T) (G.liftDir J (H + T) x)).prop
  have hw_eq : w.val = g₀.val + (LinearMap.mulLeft ℂ P.dual).lTensor _ (v.val - g₀.val) := by
    rw [hv_sub, ← G.timesDual_eq P x.val]
    exact G.dualPerturb_val P g x.val hx_hom
  have haff := (G.eta_affine hd hG J.lift.lift g₀ g₀ v w (by simp) hv_mem P.dual
    (P.extend.extend.commute_even P.dual_even) P.dual_even hw_eq).2
  have hlhs : (G.eta hd hG P.extend.extend w).val - (G.eta hd hG P.extend.extend g₀).val =
      G.timesDual P (G.differential hd hG g x.val) := by
    rw [G.eta_dualPerturb hd hG P g x.val hx_hom]
    have h0 : G.eta hd hG P.extend.extend g₀ = G.over (G.over (G.eta hd hG P g)) := by
      rw [PairingData.eta_over, PairingData.eta_over]
    rw [h0, add_sub_cancel_left]
  have hrhs : (LinearMap.mulLeft ℂ P.dual).lTensor _
      ((G.eta hd hG P.extend.extend v).val - (G.eta hd hG P.extend.extend g₀).val) =
      G.timesDual P (G.linearPart hd hG g J x).val := by
    have hv' : G.eta hd hG P.extend.extend v = G.over (G.over (G.eta hd hG P (G.perturb g J x))) := by
      rw [PairingData.eta_over, PairingData.eta_over]
    have h0 : G.eta hd hG P.extend.extend g₀ = G.over (G.over (G.eta hd hG P g)) := by
      rw [PairingData.eta_over, PairingData.eta_over]
    rw [hv', h0, PairingData.over_val, PairingData.over_val, PairingData.over_val,
      PairingData.over_val, ← map_sub, ← map_sub, ← G.timesDual_eq P]
    rfl
  have hdiff : G.timesDual P (G.differential hd hG g x.val - (G.linearPart hd hG g J x).val) = 0 := by
    rw [map_sub, ← hlhs, ← hrhs, haff, add_sub_cancel_left, sub_self]
  exact sub_eq_zero.mp ((G.timesDual_zero P _).mp hdiff)

end AutonomousBianchi

/-- **A theory with a linear differential** `D`, which is a derivation of the brackets on the subspace `S` of the local functionals. -/
structure ShiftedMCSystem {ι : Type} {H T : ℕ} (G : PairingData ι H T)
    (hd : 0 < H + T) (hG : G.fields.Compatible) where
  /-- The subspace `S`. -/
  subspace : Submodule ℂ (In G.odd H)
  /-- It contains the even and the odd part of its elements. -/
  reflect_stable : ∀ x ∈ subspace, reflectIn G.odd H x ∈ subspace
  /-- The differential. -/
  D : In G.odd H →ₗ[ℂ] In G.odd H
  /-- It preserves `S`. -/
  D_stable : ∀ x ∈ subspace, D x ∈ subspace
  /-- It is odd. -/
  D_reflect : ∀ x, reflectIn G.odd H (D x) = -D (reflectIn G.odd H x)
  /-- Its square is zero on `S`. -/
  D_sq : ∀ x ∈ subspace, D (D x) = 0
  /-- The brackets preserve `S`. -/
  eta_closed : ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (g : G.SpaceAt P (H + T)),
    g.val ∈ LinearMap.range (subspace.subtype.rTensor R) →
    (G.eta hd hG P g).val ∈ LinearMap.range (subspace.subtype.rTensor R)
  /-- The differential is a derivation of the brackets: `D (η g) + d_g (D g) = 0`. -/
  D_eta_compat : ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (g : G.SpaceAt P (H + T)),
    g.val ∈ LinearMap.range (subspace.subtype.rTensor R) →
    D.rTensor R (G.eta hd hG P g).val + G.differential hd hG g (D.rTensor R g.val) = 0

namespace ShiftedMCSystem

variable {ι R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S] {H T : ℕ}
  {G : PairingData ι H T} {hd : 0 < H + T} {hG : G.fields.Compatible}
  (sys : ShiftedMCSystem G hd hG)

/-- The differential with coefficients in the ring of parameters. -/
def DR (R : Type) [Ring R] [Algebra ℂ R] : In G.odd H ⊗[ℂ] R →ₗ[ℂ] In G.odd H ⊗[ℂ] R :=
  sys.D.rTensor R

/-- The coupling belongs to the subspace `S`, with coefficients in the ring of parameters. -/
def InSub (R : Type) [Ring R] [Algebra ℂ R] (x : In G.odd H ⊗[ℂ] R) : Prop :=
  x ∈ LinearMap.range (sys.subspace.subtype.rTensor R)

theorem DR_inSub {x : In G.odd H ⊗[ℂ] R} (hx : sys.InSub R x) :
    sys.InSub R (sys.DR R x) := by
  obtain ⟨y, rfl⟩ := hx
  let Dsub : sys.subspace →ₗ[ℂ] sys.subspace :=
    LinearMap.codRestrict sys.subspace (sys.D.comp sys.subspace.subtype)
      (fun v => sys.D_stable v.val v.prop)
  refine ⟨Dsub.rTensor R y, ?_⟩
  induction y using TensorProduct.inductionOn with
  | tmul v r => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem DR_sq {x : In G.odd H ⊗[ℂ] R} (hx : sys.InSub R x) :
    sys.DR R (sys.DR R x) = 0 := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.inductionOn with
  | tmul v r =>
    simp only [DR, LinearMap.rTensor_tmul, Submodule.coe_subtype, sys.D_sq v.val v.prop,
      TensorProduct.zero_tmul]
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]

theorem DR_mem_couplings (P : Parameters R) (I : Ideal R)
    (d : ℕ) {x : In G.odd H ⊗[ℂ] R} (hx : x ∈ couplings P.parity G.odd H I d) :
    sys.DR R x ∈ couplings P.parity G.odd H I (d + 1) := by
  rw [couplings, Submodule.mem_inf] at hx ⊢
  constructor
  · obtain ⟨y, hy⟩ := hx.1
    refine ⟨sys.D.rTensor _ y, ?_⟩
    rw [← hy, DR]
    clear hy hx
    induction y using TensorProduct.inductionOn with
    | tmul v r => simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    | add a b ha hb => simp [map_add, ha, hb]
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hx ⊢
    have hcomm : ∀ z : In G.odd H ⊗[ℂ] R,
        TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap (sys.DR R z) =
          -(sys.DR R (TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul v r =>
        simp only [DR, LinearMap.rTensor_tmul, TensorProduct.map_tmul, sys.D_reflect,
          TensorProduct.neg_tmul]
      | add a b ha hb => simp only [map_add, ha, hb, neg_add]
    rw [hcomm x, hx.2, map_smul, pow_succ, mul_neg_one, neg_smul]

theorem DR_natural (φ : R →ₐ[ℂ] S) (x : In G.odd H ⊗[ℂ] R) :
    φ.toLinearMap.lTensor _ (sys.DR R x) = sys.DR S (φ.toLinearMap.lTensor _ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v r => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **The Maurer–Cartan operator** `D g + η g`. -/
def etaTot (P : Parameters R) (g : G.SpaceAt P (H + T)) : G.SpaceAt P (H + T + 1) :=
  ⟨sys.DR R g.val + (G.eta hd hG P g).val,
    add_mem (sys.DR_mem_couplings P P.ideal (H + T) g.prop) (G.eta hd hG P g).prop⟩

/-- The linear part `D + d_g` of this operator at `g`. -/
def diffTot (P : Parameters R) (g : G.SpaceAt P (H + T)) :
    Module.End ℂ (In G.odd H ⊗[ℂ] R) :=
  sys.DR R + G.differential hd hG g

/-- The linear part for directions with coefficients in an ideal of square zero. -/
def linTot (P : Parameters R) (g : G.SpaceAt P (H + T)) (J : Infinitesimals P) :
    G.Direction J (H + T) →ₗ[ℂ] G.Direction J (H + T + 1) where
  toFun x := ⟨sys.DR R x.val + (G.linearPart hd hG g J x).val,
    add_mem (sys.DR_mem_couplings P J.ideal (H + T) x.prop) (G.linearPart hd hG g J x).prop⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add]
    abel
  map_smul' c x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_add]

theorem linTot_val (P : Parameters R) (g : G.SpaceAt P (H + T)) (J : Infinitesimals P)
    (x : G.Direction J (H + T)) : (sys.linTot P g J x).val = sys.diffTot P g x.val := by
  rw [diffTot, LinearMap.add_apply, differential_eq_linearPart]
  rfl

theorem linTot_sub (P : Parameters R) (g : G.SpaceAt P (H + T)) (J : Infinitesimals P)
    (x y : G.Direction J (H + T)) :
    (sys.linTot P g J (x - y)).val = (sys.linTot P g J x).val - (sys.linTot P g J y).val := by
  rw [linTot_val, linTot_val, linTot_val, ← map_sub]
  rfl

theorem linTot_neg (P : Parameters R) (g : G.SpaceAt P (H + T)) (J : Infinitesimals P)
    (x : G.Direction J (H + T)) : (sys.linTot P g J (-x)).val = -(sys.linTot P g J x).val := by
  rw [linTot_val, linTot_val, ← map_neg]
  rfl

/-- The operator is natural in the ring of parameters. -/
theorem etaTot_natural (P : Parameters R) (Q : Parameters S) (φ : R →ₐ[ℂ] S)
    (hi : ∀ r ∈ P.ideal, φ r ∈ Q.ideal)
    (ht : ∀ r, Q.parity (φ r) = φ (P.parity r))
    (hh : φ P.hbar = Q.hbar)
    (g : G.SpaceAt P (H + T)) :
    G.mapCoupling P Q φ hi ht (sys.etaTot P g) =
      sys.etaTot Q (G.mapCoupling P Q φ hi ht g) := by
  apply Subtype.ext
  change φ.toLinearMap.lTensor _ (sys.DR R g.val + (G.eta hd hG P g).val) =
    sys.DR S (φ.toLinearMap.lTensor _ g.val) + (G.eta hd hG Q (G.mapCoupling P Q φ hi ht g)).val
  rw [map_add, sys.DR_natural]
  congr 1
  exact congrArg Subtype.val (G.eta_natural hd hG P Q φ hi ht hh g)

/-- **The Bianchi identity** `(D + d_g) (D g + η g) = 0`. -/
theorem bianchi (P : Parameters R) (g : G.SpaceAt P (H + T)) (hg : sys.InSub R g.val) :
    sys.diffTot P g (sys.etaTot P g).val = 0 := by
  simp only [diffTot, etaTot, LinearMap.add_apply, map_add]
  rw [sys.DR_sq hg, zero_add, pairingData_differential_eta G hd hG P g, add_zero, add_comm]
  exact sys.D_eta_compat P g hg

/-- The change of the operator in a direction with coefficients in an ideal of square zero. -/
theorem etaTot_perturb (P : Parameters R) (g : G.SpaceAt P (H + T)) (J : Infinitesimals P)
    (x : G.Direction J (H + T)) :
    (sys.etaTot P (G.perturb g J x)).val =
      (sys.etaTot P g).val + (sys.linTot P g J x).val := by
  simp only [etaTot, linTot, LinearMap.coe_mk, AddHom.coe_mk, PairingData.perturb,
    PairingData.linearPart_val, map_add]
  abel

/-- A solution modulo an ideal of square zero extends if and only if `etaTot g` is in the image of the linear part. -/
theorem exists_lift_iff (P : Parameters R) (g : G.SpaceAt P (H + T)) (J : Infinitesimals P)
    (hobs : (sys.etaTot P g).val ∈ couplings P.parity G.odd H J.ideal (H + T + 1)) :
    (∃ x : G.Direction J (H + T), sys.etaTot P (G.perturb g J x) = 0) ↔
      (⟨(sys.etaTot P g).val, hobs⟩ : G.Direction J (H + T + 1)) ∈
        LinearMap.range (sys.linTot P g J) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    apply Subtype.ext
    have h0 : (sys.etaTot P (G.perturb g J x)).val = 0 := congrArg Subtype.val hx
    rw [sys.etaTot_perturb] at h0
    change (sys.linTot P g J (-x)).val = (sys.etaTot P g).val
    rw [sys.linTot_neg]
    calc
      -(sys.linTot P g J x).val = (sys.etaTot P g).val + (sys.linTot P g J x).val -
          (sys.linTot P g J x).val := by rw [h0]; abel
      _ = (sys.etaTot P g).val := by abel
  · rintro ⟨x, hx⟩
    refine ⟨-x, Subtype.ext ?_⟩
    rw [sys.etaTot_perturb, sys.linTot_neg, congrArg Subtype.val hx, add_neg_cancel]
    rfl

/-- The difference of two such extensions is in the kernel of the linear part. -/
theorem lift_diff_mem_ker (P : Parameters R) (g : G.SpaceAt P (H + T)) (J : Infinitesimals P)
    {x y : G.Direction J (H + T)}
    (hx : sys.etaTot P (G.perturb g J x) = 0)
    (hy : sys.etaTot P (G.perturb g J y) = 0) :
    x - y ∈ LinearMap.ker (sys.linTot P g J) := by
  refine LinearMap.mem_ker.mpr (Subtype.ext ((sys.linTot_sub P g J x y).trans ?_))
  have hx' : (sys.etaTot P g).val + (sys.linTot P g J x).val = 0 := by
    rw [← sys.etaTot_perturb]; exact congrArg Subtype.val hx
  have hy' : (sys.etaTot P g).val + (sys.linTot P g J y).val = 0 := by
    rw [← sys.etaTot_perturb]; exact congrArg Subtype.val hy
  change (sys.linTot P g J x).val - (sys.linTot P g J y).val = 0
  have heq : (sys.linTot P g J x).val = (sys.linTot P g J y).val :=
    add_left_cancel (hx'.trans hy'.symm)
  rw [heq, sub_self]

end ShiftedMCSystem

/-- **A theory without a linear differential.** -/
def pureSystem {ι : Type} {H T : ℕ} (G : PairingData ι H T)
    (hd : 0 < H + T) (hG : G.fields.Compatible) : ShiftedMCSystem G hd hG where
  subspace := ⊤
  reflect_stable _ _ := trivial
  D := 0
  D_stable _ _ := trivial
  D_reflect _ := by simp
  D_sq _ _ := rfl
  eta_closed P g _ := by
    let x := (G.eta hd hG P g).val
    change x ∈ LinearMap.range ((⊤ : Submodule ℂ (In G.odd H)).subtype.rTensor _)
    induction x using TensorProduct.inductionOn with
    | tmul v r => exact ⟨(⟨v, trivial⟩ : (⊤ : Submodule ℂ (In G.odd H))) ⊗ₜ[ℂ] r, rfl⟩
    | add a b ha hb => exact add_mem ha hb
  D_eta_compat _ _ _ := by simp

end HTProof.Pairing
end

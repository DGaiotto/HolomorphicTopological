module

public import BCOV.SeriesBasics

/-!
# Adjoining an odd parameter

The linearization `d_g` of `eta` at a coupling `g` is computed with additional odd parameters: for
`h` of the parity opposite to couplings `d_g h` is the coefficient of `θ` in `eta (g + h θ)`
(`coeff_eta_oddPerturb`), and for `h` of the parity of couplings it is the coefficient of `θ ζ` in
`eta (g + h θ ζ)` (`coeff_eta_dualPerturb`). This file prepares the use of this fact for couplings
that are presented by series.

* A coefficient system over a ring gives one over its extension by an odd parameter
  (`CoeffSystem.extend`).
* The parity of the element presented by a typed series is that of its ghost number
  (`CoeffSystem.homogeneous_phys`).
* `oddPerturb_val_phys` and `dualPerturb_val_phys` write the couplings `g + h θ` and `g + h θ ζ` in
  terms of the functionals that present `g` and `h`.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Coefficients with an additional odd parameter -/

/-- A coefficient system over the extension by an odd parameter `θ`: the old coefficients at
`(j, false)` and their right multiples by `θ` at `(j, true)`. Here `θ` has ghost number `-s`. -/
def CoeffSystem.extend {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ}
    {J : Type} (ρ : CoeffSystem P B k J) (s : ℤ) (hs : Odd s) :
    CoeffSystem P.extend B k (J × Bool) where
  ρ a b
    | (j, false) => OddExtension.base P.parity (ρ.ρ a b j)
    | (j, true) => OddExtension.mark P.parity (ρ.ρ a b j)
  one := (ρ.one, false)
  sh
    | (j, false) => ρ.sh j
    | (j, true) => ρ.sh j + s
  sh_one := ρ.sh_one
  one_mul := by
    rintro a b a' b' ⟨j, _ | _⟩
    · change OddExtension.base P.parity _ * OddExtension.base P.parity _ =
        OddExtension.base P.parity _
      rw [← map_mul, ρ.one_mul]
    · change OddExtension.base P.parity _ * OddExtension.mark P.parity _ =
        OddExtension.mark P.parity _
      rw [base_mul_mark, ρ.one_mul]
  mul_one := by
    rintro a b a' b' ⟨j, _ | _⟩
    · change OddExtension.base P.parity _ * OddExtension.base P.parity _ =
        OddExtension.base P.parity _
      rw [← map_mul, ρ.mul_one]
    · change OddExtension.mark P.parity _ * OddExtension.base P.parity _ =
        OddExtension.mark P.parity _
      rw [mark_mul_base, ρ.parity, ρ.sh_one, ite_eq_left (Even.zero (α := ℤ)), one_smul, ρ.mul_one]
  mul := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩
    · rcases ρ.mul i j with h | ⟨c, l, hl, h⟩
      · refine Or.inl fun a b a' b' => ?_
        change OddExtension.base P.parity _ * OddExtension.base P.parity _ = 0
        rw [← map_mul, h, map_zero]
      · refine Or.inr ⟨c, (l, false), hl, fun a b a' b' => ?_⟩
        change OddExtension.base P.parity _ * OddExtension.base P.parity _ =
          c • OddExtension.base P.parity _
        rw [← map_mul, h, map_smul]
    · rcases ρ.mul i j with h | ⟨c, l, hl, h⟩
      · refine Or.inl fun a b a' b' => ?_
        change OddExtension.base P.parity _ * OddExtension.mark P.parity _ = 0
        rw [base_mul_mark, h, map_zero]
      · refine Or.inr ⟨c, (l, true), ?_, fun a b a' b' => ?_⟩
        · change ρ.sh l + s = ρ.sh i + (ρ.sh j + s)
          rw [hl, add_assoc]
        · change OddExtension.base P.parity _ * OddExtension.mark P.parity _ =
            c • OddExtension.mark P.parity _
          rw [base_mul_mark, h, map_smul]
    · rcases ρ.mul i j with h | ⟨c, l, hl, h⟩
      · refine Or.inl fun a b a' b' => ?_
        change OddExtension.mark P.parity _ * OddExtension.base P.parity _ = 0
        rw [mark_mul_base, ρ.parity, mul_smul_comm, h, smul_zero, map_zero]
      · refine Or.inr ⟨(if Even (ρ.sh j) then (1 : ℂ) else -1) * c, (l, true), ?_,
          fun a b a' b' => ?_⟩
        · change ρ.sh l + s = ρ.sh i + s + ρ.sh j
          rw [hl]
          ring
        · change OddExtension.mark P.parity _ * OddExtension.base P.parity _ =
            _ • OddExtension.mark P.parity _
          rw [mark_mul_base, ρ.parity, mul_smul_comm, h, smul_smul, map_smul]
    · exact Or.inl fun a b a' b' => mark_mul_mark P.parity _ _
  hbar := by
    rintro a b ⟨j, _ | _⟩
    · change OddExtension.base P.parity _ * OddExtension.base P.parity _ =
        OddExtension.base P.parity _
      rw [← map_mul, ρ.hbar]
    · change OddExtension.base P.parity _ * OddExtension.mark P.parity _ =
        OddExtension.mark P.parity _
      rw [base_mul_mark, ρ.hbar]
  parity := by
    rintro a b ⟨j, _ | _⟩
    · change OddExtension.parity P.parity (OddExtension.base P.parity _) =
        _ • OddExtension.base P.parity _
      rw [OddExtension.parity_base, ρ.parity, map_smul]
    · change OddExtension.parity P.parity (OddExtension.mark P.parity _) =
        (if Even (ρ.sh j + s) then (1 : ℂ) else -1) • OddExtension.mark P.parity _
      rw [OddExtension.parity_mark, ρ.parity, map_smul, ← neg_smul]
      congr 1
      have h : Even (ρ.sh j + s) ↔ ¬Even (ρ.sh j) := by
        rw [Int.even_add]
        simp [Int.not_even_iff_odd.mpr hs]
      by_cases h1 : Even (ρ.sh j) <;> simp [h, h1]
  mem := by
    rintro a b ⟨j, _ | _⟩ h
    · change OddExtension.body P.parity (OddExtension.base P.parity _) ∈ P.ideal
      rw [OddExtension.body_base]
      exact ρ.mem a b j h
    · change OddExtension.body P.parity (OddExtension.mark P.parity _) ∈ P.ideal
      rw [OddExtension.body_mark]
      exact P.ideal.zero_mem
  eps_zero := by
    rintro a b ⟨j, _ | _⟩ h
    · change OddExtension.base P.parity _ = 0
      rw [ρ.eps_zero a b j h, map_zero]
    · change OddExtension.mark P.parity _ = 0
      rw [ρ.eps_zero a b j h, map_zero]
  u_zero := by
    rintro a b ⟨j, _ | _⟩ h
    · change OddExtension.base P.parity _ = 0
      rw [ρ.u_zero a b j h, map_zero]
    · change OddExtension.mark P.parity _ = 0
      rw [ρ.u_zero a b j h, map_zero]

section Extend

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J) (s : ℤ) (hs : Odd s)

/-- A family over the extension is a family over the old ring and `θ` times another one. -/
theorem CoeffSystem.sum_extend [Fintype J] (F : J × Bool → USeries) :
    ∑ j, (ρ.extend s hs).trunc j (F j) =
      (OddExtension.base P.parity).toLinearMap.lTensor UnivIn (∑ j, ρ.trunc j (F (j, false))) +
        (OddExtension.mark P.parity).lTensor UnivIn (∑ j, ρ.trunc j (F (j, true))) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, map_sum]
  rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> unfold CoeffSystem.trunc <;>
    simp only [map_sum, LinearMap.lTensor_tmul] <;> rfl

/-- The coefficient of `θ` in a family over the extension. -/
theorem CoeffSystem.coeff_sum_extend [Fintype J] (F : J × Bool → USeries) :
    (OddExtension.coeff P.parity).lTensor UnivIn (∑ j, (ρ.extend s hs).trunc j (F j)) =
      ∑ j, ρ.trunc j (F (j, true)) := by
  rw [ρ.sum_extend, map_add, coeff_base_tensor, OddExtension.coeff_mark_tensor, zero_add]

end Extend

/-! ### Systems with one coefficient for every `ε^a u^b` -/

section Unit

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ}
  (ρ : CoeffSystem P B k Unit)

theorem CoeffSystem.sum_unit (F : Unit → USeries) : ∑ j, ρ.trunc j (F j) = ρ.trunc () (F ()) := by
  rw [Finset.univ_unique, Finset.sum_singleton]

theorem CoeffSystem.sh_unit (j : Unit) : ρ.sh j = 0 := ρ.sh_one

/-- A typed series of ghost number `g` presents an element of parity `(-1)^g`. -/
theorem CoeffSystem.homogeneous_phys {g : ℤ} {M : ℕ} {X : USeries} (hX : X.Typed g M) (K : ℕ)
    {d : ℕ} (hd : (if Even g then (1 : ℂ) else -1) = (-1 : ℂ) ^ d) :
    (doubledPairing (glSuper K)).homogeneous P d (phys K S (ρ.trunc () X)) := by
  unfold PairingData.homogeneous CoeffSystem.trunc
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [reflect_phys (hX a b) (ρ.parity a b ()), ρ.sh_unit, ite_eq_left (Even.zero (α := ℤ)),
    _root_.mul_one, hd]

end Unit

/-! ### The differential as a coefficient of `eta` -/

section Differential

open OddExtension Operator.PairingData

/-- The extension of a homomorphism of rings of parameters preserves the ideals. -/
theorem extendHom_ideal {R R' : Type} [Ring R] [Algebra ℂ R] [Ring R'] [Algebra ℂ R']
    {P : Parameters R} {Q : Parameters R'} (φ : R →ₐ[ℂ] R')
    (hφ : ∀ r, Q.parity (φ r) = φ (P.parity r)) (hi : ∀ r ∈ P.ideal, φ r ∈ Q.ideal) :
    ∀ r ∈ P.extend.ideal, extendHom φ hφ r ∈ Q.extend.ideal := by
  intro r hr
  change body Q.parity (extendHom φ hφ r) ∈ Q.ideal
  rw [body_extendHom]
  exact hi _ hr

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H + T)
  (hG : G.fields.Compatible) (P : Parameters R) (g : G.SpaceAt P (H + T))

/-- For `h` of the parity opposite to couplings, the differential of `h` at `g` is the coefficient
of `θ` in `eta (g + h θ)`. -/
theorem coeff_eta_oddPerturb (h : In G.odd H ⊗[ℂ] R) (hh : G.homogeneous P (H + T + 1) h) :
    (coeff P.parity).lTensor _ (G.eta hd hG P.extend (G.oddPerturb P g h hh)).val =
      G.differential hd hG g h := by
  rw [G.eta_oddPerturb, over_val, map_add, coeff_base_tensor, coeff_mark_tensor, zero_add]

/-- For `h` of the parity of couplings, the differential of `h` at `g` is the coefficient of `θ ζ`
in `eta (g + h θ ζ)`. -/
theorem coeff_eta_dualPerturb (h : In G.odd H ⊗[ℂ] R) (hh : G.homogeneous P (H + T) h) :
    (coeff P.parity).lTensor _ ((coeff P.extend.parity).lTensor _
      (G.eta hd hG P.extend.extend (G.dualPerturb P g h hh)).val) = G.differential hd hG g h := by
  have h1 : (coeff P.extend.parity).lTensor _ (G.eta hd hG P.extend.extend
      (G.dualPerturb P g h hh)).val = (mark P.parity).lTensor _ (G.differential hd hG g h) := by
    rw [G.eta_dualPerturb, map_add]
    exact (congrArg₂ (· + ·) (coeff_base_tensor _) (coeff_mark_tensor _ _)).trans (zero_add _)
  rw [h1, coeff_mark_tensor]

end Differential

/-! ### Perturbed couplings at rank `K` -/

section Values

variable {K : ℕ} {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S}
  (g : (doubledPairing (glSuper K)).SpaceAt P (3 + 0)) {x y : UnivIn ⊗[ℂ] S}
  (hg : g.val = phys K S x)

include hg
theorem over_val_phys : ((doubledPairing (glSuper K)).over g).val =
    phys K _ ((OddExtension.base P.parity).toLinearMap.lTensor _ x) := by
  rw [PairingData.over_val, hg, phys_lTensor]

theorem oddPerturb_val_phys
    (hy : (doubledPairing (glSuper K)).homogeneous P (3 + 0 + 1) (phys K S y)) :
    ((doubledPairing (glSuper K)).oddPerturb P g (phys K S y) hy).val =
      phys K _ ((OddExtension.base P.parity).toLinearMap.lTensor _ x +
        (OddExtension.mark P.parity).lTensor _ y) := by
  rw [PairingData.oddPerturb_val, over_val_phys g hg, phys_lTensor, map_add]

theorem dualPerturb_val_phys
    (hy : (doubledPairing (glSuper K)).homogeneous P (3 + 0) (phys K S y)) :
    ((doubledPairing (glSuper K)).dualPerturb P g (phys K S y) hy).val =
      phys K _ ((OddExtension.base P.extend.parity).toLinearMap.lTensor _
          ((OddExtension.base P.parity).toLinearMap.lTensor _ x) +
        (OddExtension.mark P.extend.parity).lTensor _
          ((OddExtension.mark P.parity).lTensor _ y)) := by
  rw [PairingData.dualPerturb_val, over_val_phys _ (over_val_phys g hg), PairingData.timesDual,
    LinearMap.comp_apply, phys_lTensor, phys_lTensor, map_add]

end Values

end BCOV
end

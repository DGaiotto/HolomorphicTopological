module

public import BCOV.UniversalDefect
public import BCOV.OddParameter

/-!
# The linearized master operator

`Q_F = D_{t∂} + d_F` is the master operator linearized at a series `F`. Here `F` extends the
classical action by terms of level at least 3. The leading part of `Q_F` is the operator `dSeries`,
the sum of `D_{t∂}`, the Chern-Simons differential, and the closed contraction with the disks.

* `dSeries` raises the ghost number by one and preserves the level (`dSeries_typed`).
* If `X` has level at least `M ≥ 3`, then `Q_F X` and `dSeries lam X` differ by terms of level at
  least `M + 1` (`var_lead`).
* If `F` changes by terms of level at least `M ≥ 3` and `Y` has level at least 3, then `Q_F Y`
  changes by terms of level at least `M + 1` (`var_base`).
* If the defect of `F` has level at least `M ≥ 3` and `Y` has level at least 3, then `Q_F (Q_F Y)`
  has level at least `M + 1` (`var_square`).
* The defect `O` of `F` satisfies `Q_F O = 0`, by the Bianchi identity. So if `O` has level at least
  `M ≥ 3`, then `dSeries lam O` has level at least `M + 1` (`defect_closed`).

The statements about `Q_F` follow from `eta_family_step`, which computes the change of `eta` for
families of series over a graded coefficient ring. We adjoin odd parameters to
`ℂ[ε, u] / (ε^B, u^k)` (`CoeffSystem.extend`). The differential `d_g h` is the coefficient of `θ` in
`eta (g + h θ)`, or of `θ ζ` in `eta (g + h θ ζ)`, according to the parity of `h`.

For `var_square` we use the Bianchi identity at `F + Y θ`. Its coefficient of `θ` is the sum of
`Q_F (Q_F Y)` and of the coefficient of `θ` in the differential of the defect of `F`, taken at
`F + Y θ`. A second odd parameter `ζ` computes this differential.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### The leading operator -/

/-- `dSeries` raises the ghost number by one and preserves the level. -/
theorem dSeries_typed :
  ∀ (lam : ℂ) (g : ℤ) (M : ℕ) (X : USeries), X.Typed g M → (dSeries lam X).Typed (g + 1) M := by
  intro lam g M X hX a b
  refine Submodule.add_mem _ (univTDivIn_mem_TL (hX a b)) (Submodule.add_mem _ ?_ ?_)
  · split_ifs with ha
    · have h := univHcsDerivIn_mem_TL (hX (a - 1) b)
      rwa [Nat.sub_add_cancel ha] at h
    · exact Submodule.zero_mem _
  · split_ifs with hb
    · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a' ha' => ?_)
      have h := totProjIn_univDisk1ClosedDerivIn_mem_TL (Finset.mem_range.mp ha') (hX a' (b - 1))
      rwa [Nat.sub_add_cancel hb] at h
    · exact Submodule.zero_mem _

/-! ### The change of `eta` for families over a coefficient system -/

/-- `eta_family_step` for families indexed by a finite type. -/
private theorem step_family {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S}
    {B k : ℕ} {J : Type} [Fintype J] (ρ : CoeffSystem P B k J) {lam : ℂ} {M : ℕ} (hM : 3 ≤ M)
    (F X : J → USeries) (h1 : (F ρ.one - baseSeries lam).Typed 3 3)
    (hF : ∀ j, j ≠ ρ.one → (F j).Typed (3 + ρ.sh j) 3)
    (hX : ∀ j, (X j).Typed (3 + ρ.sh j) M) :
    ∃ Z : J → USeries, (∀ j, (Z j).Typed (4 + ρ.sh j) (M + 1)) ∧
      ∀ (K : ℕ) (g g' : (doubledPairing (glSuper K)).SpaceAt P (3 + 0)),
        g.val = phys K S (∑ j, ρ.trunc j (F j)) →
        g'.val = phys K S (∑ j, ρ.trunc j (F j + X j)) →
        ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
          P g').val =
        ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
          P g).val + phys K S (∑ j, ρ.trunc j (dSeries₀ lam (X j) + Z j)) := by
  obtain ⟨s', Z, hZ, h⟩ := eta_family_step P B k J ρ lam M hM Finset.univ F X (Finset.mem_univ _) h1
    (fun j _ hj => hF j hj) (fun j _ => hX j)
  refine ⟨fun j => if j ∈ s' then Z j else 0, fun j => ?_, fun K g g' hg hg' => ?_⟩
  · by_cases hj : j ∈ s'
    · simp only [hj, ite_true]
      exact hZ j hj
    · simp only [hj, ite_false]
      exact USeries.Typed.zero _ _
  · rw [h K g g' hg hg']
    congr 2
    simp only [ρ.trunc_add, Finset.sum_add_distrib]
    congr 1
    have h2 : ∀ j, ρ.trunc j (if j ∈ s' then Z j else 0) =
        if j ∈ s' then ρ.trunc j (Z j) else 0 := fun j => by
      split_ifs
      · rfl
      · exact ρ.trunc_zero j
    simp only [h2, Finset.sum_ite_mem, Finset.univ_inter]

/-! ### The differential at `g + y θ` -/

section Differential

open OddExtension Operator.PairingData Infinitesimals

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} (G : PairingData ι H T) (hd : 0 < H + T)
  (hG : G.fields.Compatible) (P : Parameters R) (g : G.SpaceAt P (H + T))

private theorem homogeneous_base {d : ℕ} {h : In G.odd H ⊗[ℂ] R} (hh : G.homogeneous P d h) :
    G.homogeneous P.extend d ((base P.parity).toLinearMap.lTensor _ h) := by
  have h1 : ∀ x : In G.odd H ⊗[ℂ] R,
      TensorProduct.map (reflectIn G.odd H) P.extend.parity.toLinearMap
        ((base P.parity).toLinearMap.lTensor _ x) =
      (base P.parity).toLinearMap.lTensor _
        (TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul v r =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
      exact congrArg (reflectIn G.odd H v ⊗ₜ[ℂ] ·) (parity_base P.parity r)
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  unfold homogeneous at hh ⊢
  rw [h1, hh, map_smul]

private theorem homogeneous_mark {d e : ℕ} (he : -(-1 : ℂ) ^ d = (-1 : ℂ) ^ e)
    {h : In G.odd H ⊗[ℂ] R} (hh : G.homogeneous P d h) :
    G.homogeneous P.extend e ((mark P.parity).lTensor _ h) :=
  sub_eq_zero.mp (G.markedClass P h he hh).prop.2

/-- On a square-zero ideal the increments of `eta` add up. -/
private theorem eta_perturb_add (J : Infinitesimals P) (x₁ x₂ : G.Direction J (H + T)) :
    (G.eta hd hG P (G.perturb g J (x₁ + x₂))).val =
      (G.eta hd hG P (G.perturb g J x₁)).val +
        ((G.eta hd hG P (G.perturb g J x₂)).val - (G.eta hd hG P g).val) := by
  have h := congrArg Subtype.val (map_add (G.linearPart hd hG g J) x₁ x₂)
  rw [Submodule.coe_add, G.linearPart_val, G.linearPart_val, G.linearPart_val, sub_add_eq_add_sub,
    sub_left_inj] at h
  exact h

private theorem perturb_add_val (J : Infinitesimals P) (x₁ x₂ : G.Direction J (H + T)) :
    (G.perturb g J (x₁ + x₂)).val = (G.perturb g J x₁).val + x₂.val := (add_assoc _ _ _).symm

/-- Since `θ² = 0`, adding a multiple of `θ` to `g` does not change the differential on multiples
of `θ`. -/
private theorem differential_mark {y w : In G.odd H ⊗[ℂ] R} (hy : G.homogeneous P (H + T + 1) y)
    (hw : G.homogeneous P (H + T) w) :
    G.differential hd hG (G.oddPerturb P g y hy) ((mark P.parity).lTensor _ w) =
      (mark P.parity).lTensor _ (G.differential hd hG g w) := by
  have hw' : G.homogeneous P.extend (H + T + 1) ((mark P.parity).lTensor _ w) :=
    homogeneous_mark G P (flip_next _) hw
  let x₁ := G.liftDir (fresh P) _ (G.markedClass P y (flip_prev _) hy)
  let x₂ := G.markDir (fresh P) _ _ (flip_prev _) (G.markedClass P w (flip_next _) hw)
  have h := eta_perturb_add G hd hG _ (G.over (G.over g)) (fresh P).lift x₁ x₂
  have e2 : G.perturb (G.over (G.over g)) (fresh P).lift x₁ = G.over (G.oddPerturb P g y hy) :=
    (G.over_perturb (G.over g) (fresh P) (G.markedClass P y (flip_prev _) hy)).symm
  have e1 : G.perturb (G.over (G.over g)) (fresh P).lift (x₁ + x₂) =
      G.oddPerturb P.extend (G.oddPerturb P g y hy) _ hw' :=
    Subtype.ext ((perturb_add_val G _ _ _ x₁ x₂).trans (congrArg (·.val + x₂.val) e2))
  have e3 := G.eta_dualPerturb hd hG P g w hw
  change (G.eta hd hG P.extend.extend (G.perturb (G.over (G.over g)) (fresh P).lift x₂)).val = _
    at e3
  rw [e1, e2, e3, G.eta_oddPerturb, G.eta_over, G.eta_over, G.eta_over, add_sub_cancel_left] at h
  have h1 := congrArg ((coeff P.extend.parity).lTensor (In G.odd H)) (add_left_cancel h)
  exact ((coeff_mark_tensor _ _).symm.trans h1).trans (coeff_mark_tensor _ _)

end Differential

/-! ### Changing a coupling with one or two odd parameters -/

/-- The family `F + G θ` over an extension by an odd parameter `θ`. -/
private def famPair {J : Type} (F G : J → USeries) : J × Bool → USeries
  | (j, false) => F j
  | (j, true) => G j

private theorem sum_famPair {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ}
    {J : Type} [Fintype J] (ρ : CoeffSystem P B k J) (s : ℤ) (hs : Odd s) (F G : J → USeries) :
    ∑ j, (ρ.extend s hs).trunc j (famPair F G j) =
      (OddExtension.base P.parity).toLinearMap.lTensor UnivIn (∑ j, ρ.trunc j (F j)) +
        (OddExtension.mark P.parity).lTensor UnivIn (∑ j, ρ.trunc j (G j)) :=
  ρ.sum_extend s hs (famPair F G)

private theorem famPair_add {J : Type} (F G X Y : J → USeries) (j : J × Bool) :
    famPair F G j + famPair X Y j = famPair (F + X) (G + Y) j := by
  rcases j with ⟨j, _ | _⟩ <;> rfl

section Steps

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ}
  (ρ : CoeffSystem P B k Unit)

/-- `eta_family_step` over the extension of a coefficient system by an odd parameter `θ`: the
coefficient of `θ` in the change of `eta` when the family `X + Y θ` is added to `F + G θ`. -/
private theorem step_extend {J : Type} [Fintype J] (ρ : CoeffSystem P B k J)
    {lam : ℂ} {M : ℕ} (hM : 3 ≤ M) {s : ℤ} (hs : Odd s) {F G X Y : J → USeries}
    (hF : (F ρ.one - baseSeries lam).Typed 3 3)
    (hF' : ∀ j, j ≠ ρ.one → (F j).Typed (3 + ρ.sh j) 3)
    (hGs : ∀ j, (G j).Typed (3 + (ρ.sh j + s)) 3) (hX : ∀ j, (X j).Typed (3 + ρ.sh j) M)
    (hY : ∀ j, (Y j).Typed (3 + (ρ.sh j + s)) M) :
    ∃ Z : J → USeries, (∀ j, (Z j).Typed (4 + (ρ.sh j + s)) (M + 1)) ∧ ∀ (K : ℕ)
      (g g' : (doubledPairing (glSuper K)).SpaceAt P.extend (3 + 0)),
      g.val = phys K _ ((OddExtension.base P.parity).toLinearMap.lTensor _
          (∑ j, ρ.trunc j (F j)) +
        (OddExtension.mark P.parity).lTensor _ (∑ j, ρ.trunc j (G j))) →
      g'.val = phys K _ ((OddExtension.base P.parity).toLinearMap.lTensor _
          (∑ j, ρ.trunc j (F j + X j)) +
        (OddExtension.mark P.parity).lTensor _ (∑ j, ρ.trunc j (G j + Y j))) →
      (OddExtension.coeff P.parity).lTensor _
        ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
          P.extend g').val =
      (OddExtension.coeff P.parity).lTensor _
        ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
          P.extend g).val + phys K _ (∑ j, ρ.trunc j (dSeries₀ lam (Y j) + Z j)) := by
  obtain ⟨Z, hZ, h⟩ := step_family (ρ.extend s hs) (lam := lam) hM (famPair F G) (famPair X Y) hF
    (by
      rintro ⟨j, _ | _⟩ hj
      · exact hF' j fun e => hj (by rw [e]; rfl)
      · exact hGs j)
    (by
      rintro ⟨j, _ | _⟩
      · exact hX j
      · exact hY j)
  refine ⟨fun j => Z (j, true), fun j => hZ (j, true), fun K g g' hg hg' => ?_⟩
  rw [h K g g' (by rw [sum_famPair]; exact hg)
    (by simp only [famPair_add]; rw [sum_famPair]; exact hg'), map_add, phys_lTensor,
    CoeffSystem.coeff_sum_extend]
  rfl

/-- `eta_family_step` over `S[θ]`, for series: the coefficient of `θ` in the change of `eta` when
`X + Y θ` is added to `F + G θ`. -/
private theorem step_one {lam : ℂ} {M : ℕ} (hM : 3 ≤ M) {s : ℤ} (hs : Odd s)
    {F G X Y : USeries} (hF : (F - baseSeries lam).Typed 3 3) (hGs : G.Typed (3 + s) 3)
    (hX : X.Typed 3 M) (hY : Y.Typed (3 + s) M) :
    ∃ Z : USeries, Z.Typed (4 + s) (M + 1) ∧ ∀ (K : ℕ)
      (g g' : (doubledPairing (glSuper K)).SpaceAt P.extend (3 + 0)),
      g.val = phys K _ ((OddExtension.base P.parity).toLinearMap.lTensor _ (ρ.trunc () F) +
        (OddExtension.mark P.parity).lTensor _ (ρ.trunc () G)) →
      g'.val = phys K _ ((OddExtension.base P.parity).toLinearMap.lTensor _ (ρ.trunc () (F + X)) +
        (OddExtension.mark P.parity).lTensor _ (ρ.trunc () (G + Y))) →
      (OddExtension.coeff P.parity).lTensor _
        ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
          P.extend g').val =
      (OddExtension.coeff P.parity).lTensor _
        ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
          P.extend g).val + phys K _ (ρ.trunc () (dSeries₀ lam Y + Z)) := by
  obtain ⟨Z, hZ, h⟩ := step_extend ρ hM hs (F := fun _ => F) (G := fun _ => G)
    (X := fun _ => X) (Y := fun _ => Y) hF (fun j hj => absurd (Subsingleton.elim j _) hj)
    (fun j => by rwa [ρ.sh_unit, zero_add]) (fun j => by rwa [ρ.sh_unit, add_zero])
    (fun j => by rwa [ρ.sh_unit, zero_add])
  refine ⟨Z (), by simpa only [ρ.sh_unit, zero_add] using hZ (), fun K g g' hg hg' => ?_⟩
  rw [h K g g' (by simpa only [ρ.sum_unit] using hg) (by simpa only [ρ.sum_unit] using hg'),
    ρ.sum_unit]

/-- `eta_family_step` over `S[θ, ζ]`, for series: the coefficient of `θ ζ` in the change of `eta`
when `X ζ + Y θ ζ` is added to `F + G θ`. -/
private theorem step_two {lam : ℂ} {M : ℕ} (hM : 3 ≤ M) {s t : ℤ} (hs : Odd s)
    (ht : Odd t) {F G X Y : USeries} (hF : (F - baseSeries lam).Typed 3 3)
    (hGs : G.Typed (3 + s) 3) (hX : X.Typed (3 + t) M) (hY : Y.Typed (3 + (s + t)) M) :
    ∃ Z : USeries, Z.Typed (4 + (s + t)) (M + 1) ∧ ∀ (K : ℕ)
      (g g' : (doubledPairing (glSuper K)).SpaceAt P.extend.extend (3 + 0)),
      g.val = phys K _ ((OddExtension.base P.extend.parity).toLinearMap.lTensor _
        ((OddExtension.base P.parity).toLinearMap.lTensor _ (ρ.trunc () F) +
          (OddExtension.mark P.parity).lTensor _ (ρ.trunc () G))) →
      g'.val = phys K _ ((OddExtension.base P.extend.parity).toLinearMap.lTensor _
          ((OddExtension.base P.parity).toLinearMap.lTensor _ (ρ.trunc () F) +
            (OddExtension.mark P.parity).lTensor _ (ρ.trunc () G)) +
        (OddExtension.mark P.extend.parity).lTensor _
          ((OddExtension.base P.parity).toLinearMap.lTensor _ (ρ.trunc () X) +
            (OddExtension.mark P.parity).lTensor _ (ρ.trunc () Y))) →
      (OddExtension.coeff P.parity).lTensor _ ((OddExtension.coeff P.extend.parity).lTensor _
          ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
            P.extend.extend g').val) =
      (OddExtension.coeff P.parity).lTensor _ ((OddExtension.coeff P.extend.parity).lTensor _
          ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
            P.extend.extend g).val) + phys K _ (ρ.trunc () (dSeries₀ lam Y + Z)) := by
  obtain ⟨Z, hZ, h⟩ := step_extend (ρ.extend s hs) (lam := lam) hM ht
    (F := famPair (fun _ => F) (fun _ => G)) (G := 0) (X := 0)
    (Y := famPair (fun _ => X) (fun _ => Y)) hF
    (by
      rintro ⟨⟨⟩, _ | _⟩ hj
      · exact absurd rfl hj
      · change G.Typed (3 + (ρ.sh () + s)) 3
        rwa [ρ.sh_unit, zero_add])
    (fun _ => USeries.Typed.zero _ _) (fun _ => USeries.Typed.zero _ _)
    (by
      rintro ⟨⟨⟩, _ | _⟩
      · change X.Typed (3 + (ρ.sh () + t)) M
        rwa [ρ.sh_unit, zero_add]
      · change Y.Typed (3 + (ρ.sh () + s + t)) M
        rwa [ρ.sh_unit, zero_add])
  have h0 : ∑ j, (ρ.extend s hs).trunc j ((0 : Unit × Bool → USeries) j) = 0 :=
    Finset.sum_eq_zero fun j _ => CoeffSystem.trunc_zero _ j
  have hsum : ∀ F G : USeries,
      ∑ j, (ρ.extend s hs).trunc j (famPair (fun _ => F) (fun _ => G) j) =
        (OddExtension.base P.parity).toLinearMap.lTensor _ (ρ.trunc () F) +
          (OddExtension.mark P.parity).lTensor _ (ρ.trunc () G) := fun F G => by
    rw [sum_famPair, ρ.sum_unit, ρ.sum_unit]
  refine ⟨Z ((), true), ?_, fun K g g' hg hg' => ?_⟩
  · have h1 : (Z ((), true)).Typed (4 + (ρ.sh () + s + t)) (M + 1) := hZ ((), true)
    rwa [ρ.sh_unit, zero_add] at h1
  · have h1 := h K g g'
      (by rw [h0, map_zero, hsum]; exact hg.trans (by rw [add_zero (M := _ ⊗[ℂ] _)]))
      (by
        have e1 : ∀ j, famPair (fun _ => F) (fun _ => G) j + (0 : Unit × Bool → USeries) j =
            famPair (fun _ => F) (fun _ => G) j := fun j => add_zero (M := USeries) _
        have e2 : ∀ j, (0 : Unit × Bool → USeries) j + famPair (fun _ => X) (fun _ => Y) j =
            famPair (fun _ => X) (fun _ => Y) j := fun j => zero_add (M := USeries) _
        simp only [e1, e2]
        rw [hsum, hsum]
        exact hg')
    rw [h1, map_add, phys_lTensor, CoeffSystem.coeff_sum_extend, ρ.sum_unit]
    rfl

end Steps

/-! ### The differential over a general parameter ring -/

private theorem dSeries₀_zero (lam : ℂ) : dSeries₀ lam 0 = 0 := by
  funext a b
  simp [dSeries₀]

private theorem DR_lTensor {ι : Type} {H T : ℕ} {G : PairingData ι H T} {hd : 0 < H + T}
    {hG : G.fields.Compatible} (sys : ShiftedMCSystem G hd hG) {R S : Type} [Ring R] [Algebra ℂ R]
    [Ring S] [Algebra ℂ S] (f : R →ₗ[ℂ] S) (x : In G.odd H ⊗[ℂ] R) :
    sys.DR S (f.lTensor _ x) = f.lTensor _ (sys.DR R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v r => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

section Bianchi

open OddExtension Operator.PairingData

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ} {G : PairingData ι H T} {hd : 0 < H + T}
  {hG : G.fields.Compatible} (sys : ShiftedMCSystem G hd hG) (P : Parameters R)
  (g : G.SpaceAt P (H + T))

/-- The coefficient of `θ` in the Bianchi identity at `g + y θ`. -/
private theorem bianchi_coeff {o y w : In G.odd H ⊗[ℂ] R} (hy : G.homogeneous P (H + T + 1) y)
    (hw : G.homogeneous P (H + T) w) (ho : (sys.etaTot P g).val = o)
    (hyw : sys.diffTot P g y = w) (hb : sys.InSub _ (G.oddPerturb P g y hy).val) :
    sys.diffTot P g w + (coeff P.parity).lTensor _ (G.differential hd hG (G.oddPerturb P g y hy)
      ((base P.parity).toLinearMap.lTensor _ o)) = 0 := by
  have h1 := sys.bianchi P.extend (G.oddPerturb P g y hy) hb
  have h2 : (sys.etaTot P.extend (G.oddPerturb P g y hy)).val =
      (base P.parity).toLinearMap.lTensor _ o + (mark P.parity).lTensor _ w := by
    change sys.DR _ (G.oddPerturb P g y hy).val + (G.eta hd hG P.extend _).val = _
    rw [G.eta_oddPerturb, oddPerturb_val, map_add, over_val, over_val, DR_lTensor, DR_lTensor,
      ← ho, ← hyw]
    change _ = (base P.parity).toLinearMap.lTensor _ (sys.DR R g.val + (G.eta hd hG P g).val) +
      (mark P.parity).lTensor _ (sys.DR R y + G.differential hd hG g y)
    rw [map_add, map_add]
    abel
  rw [h2] at h1
  change sys.DR _ ((base P.parity).toLinearMap.lTensor _ o + (mark P.parity).lTensor _ w) +
    G.differential hd hG (G.oddPerturb P g y hy)
      ((base P.parity).toLinearMap.lTensor _ o + (mark P.parity).lTensor _ w) = 0 at h1
  rw [map_add, map_add, differential_mark G hd hG P g hy hw, DR_lTensor, DR_lTensor] at h1
  have h3 := congrArg ((coeff P.parity).lTensor (In G.odd H)) h1
  rw [map_add, map_add, map_add, coeff_base_tensor, coeff_mark_tensor, coeff_mark_tensor, map_zero,
    zero_add] at h3
  change sys.DR R w + G.differential hd hG g w + _ = 0
  rw [← h3]
  abel

end Bianchi

section Statements

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ}
  (ρ : CoeffSystem P B k Unit)

/-- The differential at a coupling that extends the classical action is `dSeries₀`, up to terms of
higher level. -/
private theorem differential_lead {lam : ℂ} {g : ℤ} {M : ℕ} (hM : 3 ≤ M)
    {F X : USeries} (hF : (F - baseSeries lam).Typed 3 3) (hX : X.Typed g M) :
    ∃ Z : USeries, Z.Typed (g + 1) (M + 1) ∧ ∀ (K : ℕ)
      (g₀ : (doubledPairing (glSuper K)).SpaceAt P (3 + 0)), g₀.val = phys K S (ρ.trunc () F) →
      (doubledPairing (glSuper K)).differential bcov_dim_pos
        (doubledPairing_compatible (glSuper K)) g₀ (phys K S (ρ.trunc () X)) =
          phys K S (ρ.trunc () (dSeries₀ lam X + Z)) := by
  rcases Int.even_or_odd g with hg | hg
  · obtain ⟨Z, hZ, h⟩ := step_one ρ hM (s := g - 3) (hg.sub_odd (by decide)) hF
      (USeries.Typed.zero _ _) (USeries.Typed.zero _ _) (Y := X)
      (by rwa [show 3 + (g - 3) = g by ring])
    refine ⟨Z, by rwa [show 4 + (g - 3) = g + 1 by ring] at hZ, fun K g₀ hg₀ => ?_⟩
    have hy := ρ.homogeneous_phys hX K (d := 3 + 0 + 1) (by rw [ite_eq_left hg]; norm_num)
    have h1 := h K ((doubledPairing (glSuper K)).over g₀)
      ((doubledPairing (glSuper K)).oddPerturb P g₀ _ hy)
      (by rw [over_val_phys g₀ hg₀, CoeffSystem.trunc_zero, map_zero, add_zero (M := _ ⊗[ℂ] _)])
      (by rw [oddPerturb_val_phys g₀ hg₀, add_zero (M := USeries), zero_add])
    rwa [coeff_eta_oddPerturb, PairingData.eta_over, PairingData.over_val, coeff_base_tensor,
      zero_add] at h1
  · obtain ⟨Z, hZ, h⟩ := step_two ρ hM (s := 1) (t := g - 4) (by decide)
      (hg.sub_even (by decide)) hF (USeries.Typed.zero _ _) (USeries.Typed.zero _ _) (Y := X)
      (by rwa [show 3 + (1 + (g - 4)) = g by ring])
    refine ⟨Z, by rwa [show 4 + (1 + (g - 4)) = g + 1 by ring] at hZ, fun K g₀ hg₀ => ?_⟩
    have hy := ρ.homogeneous_phys hX K (d := 3 + 0)
      (by rw [ite_eq_right (Int.not_even_iff_odd.mpr hg)]; norm_num)
    have h1 := h K ((doubledPairing (glSuper K)).over ((doubledPairing (glSuper K)).over g₀))
      ((doubledPairing (glSuper K)).dualPerturb P g₀ _ hy)
      (by rw [over_val_phys _ (over_val_phys g₀ hg₀), CoeffSystem.trunc_zero, map_zero,
        add_zero (M := _ ⊗[ℂ] _)])
      (by rw [dualPerturb_val_phys g₀ hg₀, CoeffSystem.trunc_zero, map_zero, map_zero, zero_add,
        add_zero (M := _ ⊗[ℂ] _)])
    rwa [coeff_eta_dualPerturb, PairingData.eta_over, PairingData.over_val, coeff_base_tensor,
      map_zero, zero_add] at h1

/-- If the coupling changes at level `M`, then the differential changes at level `M + 1`. -/
private theorem differential_base {lam : ℂ} {M : ℕ} (hM : 3 ≤ M)
    {F X Y : USeries} (hF : (F - baseSeries lam).Typed 3 3) (hX : X.Typed 3 M)
    (hY : Y.Typed 2 3) :
    ∃ Z : USeries, Z.Typed 3 (M + 1) ∧ ∀ (K : ℕ)
      (g₁ g₂ : (doubledPairing (glSuper K)).SpaceAt P (3 + 0)),
      g₁.val = phys K S (ρ.trunc () F) → g₂.val = phys K S (ρ.trunc () (F + X)) →
      (doubledPairing (glSuper K)).differential bcov_dim_pos
        (doubledPairing_compatible (glSuper K)) g₂ (phys K S (ρ.trunc () Y)) =
      (doubledPairing (glSuper K)).differential bcov_dim_pos
        (doubledPairing_compatible (glSuper K)) g₁ (phys K S (ρ.trunc () Y)) +
          phys K S (ρ.trunc () Z) := by
  obtain ⟨Z, hZ, h⟩ := step_one ρ hM (s := -1) (by decide) hF (G := Y)
    (by rwa [show (3 : ℤ) + -1 = 2 by norm_num]) hX (USeries.Typed.zero _ _)
  refine ⟨Z, by rwa [show (4 : ℤ) + -1 = 3 by norm_num] at hZ, fun K g₁ g₂ h₁ h₂ => ?_⟩
  have hy := ρ.homogeneous_phys hY K (d := 3 + 0 + 1) (by rw [ite_eq_left (by decide)]; norm_num)
  have h1 := h K ((doubledPairing (glSuper K)).oddPerturb P g₁ _ hy)
    ((doubledPairing (glSuper K)).oddPerturb P g₂ _ hy) (oddPerturb_val_phys g₁ h₁ hy)
    (by rw [oddPerturb_val_phys g₂ h₂, add_zero (M := USeries)])
  rwa [coeff_eta_oddPerturb, coeff_eta_oddPerturb, dSeries₀_zero, zero_add] at h1

/-- For a coupling with defect `O` of level `M`, the square of the linearized master operator is
presented by a series of level `M + 1`. This follows from the Bianchi identity at `F + Y θ`. -/
private theorem square_lead {lam : ℂ} {M : ℕ} (hM : 3 ≤ M) {F O Y W : USeries}
    (hF : (F - baseSeries lam).Typed 3 3) (hO : O.Typed 4 M) (hY : Y.Typed 2 3)
    (hW : W.Typed 3 3) :
    ∃ Z : USeries, Z.Typed 4 (M + 1) ∧ ∀ (K : ℕ)
      (g₀ : (doubledPairing (glSuper K)).SpaceAt P (3 + 0)), g₀.val = phys K S (ρ.trunc () F) →
      ((bcovMCSystem (glSuper K)).etaTot P g₀).val = phys K S (ρ.trunc () O) →
      (bcovMCSystem (glSuper K)).diffTot P g₀ (phys K S (ρ.trunc () Y)) =
        phys K S (ρ.trunc () W) →
      (bcovMCSystem (glSuper K)).diffTot P g₀ (phys K S (ρ.trunc () W)) +
        phys K S (ρ.trunc () Z) = 0 := by
  obtain ⟨Z, hZ, h⟩ := step_two ρ hM (s := -1) (t := 1) (by decide) (by decide) hF (G := Y)
    (X := O) (Y := 0) (by rwa [show (3 : ℤ) + -1 = 2 by norm_num])
    (by rwa [show (3 : ℤ) + 1 = 4 by norm_num]) (USeries.Typed.zero _ _)
  refine ⟨Z, by rwa [show (4 : ℤ) + (-1 + 1) = 4 by norm_num] at hZ,
    fun K g₀ hg₀ hO' hW' => ?_⟩
  have hy := ρ.homogeneous_phys hY K (d := 3 + 0 + 1) (by rw [ite_eq_left (by decide)]; norm_num)
  have hw := ρ.homogeneous_phys hW K (d := 3 + 0) (by rw [ite_eq_right (by decide)]; norm_num)
  have ho := ρ.homogeneous_phys hO K (d := 3 + 0 + 1) (by rw [ite_eq_left (by decide)]; norm_num)
  have ho' : (doubledPairing (glSuper K)).homogeneous P.extend (3 + 0 + 1)
      (phys K _ ((OddExtension.base P.parity).toLinearMap.lTensor _ (ρ.trunc () O))) := by
    rw [← phys_lTensor]
    exact homogeneous_base _ _ ho
  have hv := oddPerturb_val_phys g₀ hg₀ hy
  have h1 := bianchi_coeff (bcovMCSystem (glSuper K)) P g₀ hy hw hO' hW'
    (by rw [hv]; exact phys_inSub _ _ _)
  have h2 := h K _ ((doubledPairing (glSuper K)).oddPerturb P.extend
      ((doubledPairing (glSuper K)).oddPerturb P g₀ _ hy) _ ho') (over_val_phys _ hv)
    (by rw [oddPerturb_val_phys _ hv, CoeffSystem.trunc_zero, map_zero, add_zero (M := _ ⊗[ℂ] _)])
  rw [coeff_eta_oddPerturb, PairingData.eta_over, PairingData.over_val, coeff_base_tensor, map_zero,
    zero_add, dSeries₀_zero, zero_add, ← phys_lTensor] at h2
  rwa [h2] at h1

end Statements

/-! ### The statements about series -/

/-- If `X` has level at least `M ≥ 3`, then `Q_F X` and `dSeries lam X` differ by terms of level at
least `M + 1`. -/
theorem var_lead :
  ∀ (lam : ℂ) (g : ℤ) (M : ℕ), 3 ≤ M → ∀ F X W : USeries, (F - baseSeries lam).Typed 3 3 →
    X.Typed g M → F.Var X W → (W - dSeries lam X).Typed (g + 1) (M + 1) := by
  intro lam g M hM F X W hF hX hW a b
  obtain ⟨hF3, hF0⟩ := typed_of_sub hF
  obtain ⟨Z, hZ, h⟩ := differential_lead (epsuSystem (a + 1) (b + 1)) hM hF hX
  have h1 : W a b = (dSeries lam X + Z) a b := by
    refine coeff_eq_of_phys fun K => ?_
    obtain ⟨g₀, hg₀⟩ := coupling_exists F hF3 hF0 K (a + 1) (b + 1)
    have h2 := hW K _ _ g₀ hg₀
    change (bcovMCSystem (glSuper K)).DR _ (phys K _ (X.trunc (a + 1) (b + 1))) +
      (doubledPairing (glSuper K)).differential bcov_dim_pos
        (doubledPairing_compatible (glSuper K)) g₀ (phys K _ (X.trunc (a + 1) (b + 1))) = _ at h2
    have h3 := h K g₀ hg₀
    rw [epsuSystem_trunc, epsuSystem_trunc] at h3
    rw [h3, DR_phys, rTensor_trunc, ← map_add, ← USeries.trunc_add, ← add_assoc,
      ← dSeries_eq] at h2
    exact h2.symm
  have h2 : (W - dSeries lam X) a b = Z a b := by
    change W a b - dSeries lam X a b = Z a b
    rw [h1]
    exact add_sub_cancel_left _ _
  rw [h2]
  exact hZ a b

/-- If `F` changes by terms of level at least `M ≥ 3` and `Y` has level at least 3, then `Q_F Y`
changes by terms of level at least `M + 1`. -/
theorem var_base :
  ∀ (lam : ℂ) (M : ℕ), 3 ≤ M → ∀ F X Y W W' : USeries, (F - baseSeries lam).Typed 3 3 →
    X.Typed 3 M → Y.Typed 2 3 → F.Var Y W → (F + X).Var Y W' → (W' - W).Typed 3 (M + 1) := by
  intro lam M hM F X Y W W' hF hX hY hW hW' a b
  obtain ⟨hF3, hF0⟩ := typed_of_sub hF
  have hFX : (F + X - baseSeries lam).Typed 3 3 := by
    have h := hF.add (hX.mono hM)
    rwa [sub_add_eq_add_sub] at h
  obtain ⟨hFX3, hFX0⟩ := typed_of_sub hFX
  obtain ⟨Z, hZ, h⟩ := differential_base (epsuSystem (a + 1) (b + 1)) hM hF hX hY
  have h1 : W' a b = (W + Z) a b := by
    refine coeff_eq_of_phys fun K => ?_
    obtain ⟨g₁, hg₁⟩ := coupling_exists F hF3 hF0 K (a + 1) (b + 1)
    obtain ⟨g₂, hg₂⟩ := coupling_exists (F + X) hFX3 hFX0 K (a + 1) (b + 1)
    have h2 := hW K _ _ g₁ hg₁
    have h3 := hW' K _ _ g₂ hg₂
    have h4 := h K g₁ g₂ hg₁ hg₂
    rw [epsuSystem_trunc, epsuSystem_trunc] at h4
    rw [USeries.trunc_add, map_add, ← h2, ← h3]
    change (bcovMCSystem (glSuper K)).DR _ _ + (doubledPairing (glSuper K)).differential _ _ g₂ _ =
      (bcovMCSystem (glSuper K)).DR _ _ + (doubledPairing (glSuper K)).differential _ _ g₁ _ + _
    rw [h4, add_assoc]
  have h2 : (W' - W) a b = Z a b := by
    change W' a b - W a b = Z a b
    rw [h1]
    exact add_sub_cancel_left _ _
  rw [h2]
  exact hZ a b

/-- If the defect of `F` has level at least `M ≥ 3` and `Y` has level at least 3, then `Q_F (Q_F Y)`
has level at least `M + 1`. -/
theorem var_square :
  ∀ (lam : ℂ) (M : ℕ), 3 ≤ M → ∀ F O Y W V : USeries, (F - baseSeries lam).Typed 3 3 →
    F.Defect O → O.Typed 4 M → Y.Typed 2 3 → W.Typed 3 3 → F.Var Y W → F.Var W V →
    V.Typed 4 (M + 1) := by
  intro lam M hM F O Y W V hF hdef hO hY hW hYW hWV a b
  obtain ⟨hF3, hF0⟩ := typed_of_sub hF
  obtain ⟨Z, hZ, h⟩ := square_lead (epsuSystem (a + 1) (b + 1)) hM hF hO hY hW
  have h1 : V a b = (0 - Z) a b := by
    refine coeff_eq_of_phys fun K => ?_
    obtain ⟨g₀, hg₀⟩ := coupling_exists F hF3 hF0 K (a + 1) (b + 1)
    have h2 := h K g₀ hg₀ (hdef K _ _ g₀ hg₀) (hYW K _ _ g₀ hg₀)
    rw [USeries.trunc_sub, USeries.trunc_zero, zero_sub, map_neg, ← hWV K _ _ g₀ hg₀]
    exact eq_neg_of_add_eq_zero_left h2
  rw [h1]
  exact ((USeries.Typed.zero _ _).sub hZ) a b

/-- The leading part of the defect is closed: if the defect `O` has level at least `M`, then
`dSeries lam O` has level at least `M + 1`. -/
theorem defect_closed :
  ∀ (lam : ℂ) (M : ℕ), 3 ≤ M → ∀ F O : USeries, (F - baseSeries lam).Typed 3 3 →
    O.Typed 4 M → F.Defect O → (dSeries lam O).Typed 5 (M + 1) := by
  intro lam M hM F O hF hO hdef
  have hvar : F.Var O 0 := by
    intro K B k g hg
    have hb := bcov_bianchi (glSuper K) (openClosedParameters B k) g
      (by rw [show g.val = _ from hg]; exact phys_inSub K _ _)
    rw [USeries.trunc_zero, map_zero, ← show _ = phys K _ (O.trunc B k) from hdef K B k g hg]
    exact hb
  have h := (var_lead lam 4 M hM F O 0 hF hO hvar).neg
  rwa [zero_sub, neg_neg] at h

end BCOV
end

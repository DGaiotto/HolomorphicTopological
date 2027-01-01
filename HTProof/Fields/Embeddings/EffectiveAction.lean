module

public import HTProof.Fields.Embeddings.VariedWords
public import HTProof.Fields.WickAction

/-!
# The effective action of a theory with a linear differential

Layer D. Let `E` be a linear map from the fields of one theory to derivatives of the fields of a theory `G`, as in
`HTProof.Fields.Embeddings.Brackets`. So the propagators between the fields of the first theory can contain derivatives. Let `Q` be an odd linear
map of the fields of `G`, with holomorphic derivatives, which annihilates the propagator at each of its ends (`OddFieldMap.Annihilates`), and let
`D` be the derivation of the functionals with the same coefficients. Let `g` be a coupling in the image of `E`, and `W^L(g)(φ)` its effective
action (`PairingData.wickAction`).

* **`D` commutes with the sum over graphs** (`wickAction_varyBy`): the variation of `W^L(g)(φ)` along `D g` is its variation under the change
  `φ + θ Q φ` of the test field, with a new odd parameter `θ`.
* **The master equation with a linear differential** (`master_differential_iff`): `D g + η(g) = 0` if and only if `W^L(g)` satisfies the master
  equation with the differential at one scale `L > 0`, on all test fields. The left side of this equation is that of the master equation without
  `Q`, which is a sum over graphs (`PairingData.wickDefect`), plus the coefficient of `θ` in `W^L(g)(φ + θ Q φ)`. So it holds at one scale if
  and only if it holds at every scale.

Without `Q` this is statement D4 of `SPEC.md`. As there, `ħ` is multiplied by `loopSign (H+T)` in `η`, which is `1` for odd `H+T`. The limits of
the regulated sums exist for every coupling `g`, see D2 and `PairingData.tendsto_wickAction`.

*Proof.* On the external legs `D` gives `Q φ`, and on the two ends of an edge it gives zero (`sum_letters`). By D3 the left side of the master
equation without `Q` is the variation of `W^L(g)` along `η(g)`. So the left side with `Q` is the variation along `η(g) + D g`, and a direction is
zero if the variation along it is zero. In `wickDefect_add_varyBy` there is a minus sign, because there the coefficient of `θ` in the variation
along a direction is written on the right.

The left side of the master equation without `Q` contains the coefficient of `θ` in `W^L(g)(φ + θ dφ)`, where `d` is the differential of the test
field (`value_insertion_split` in `WickUpper.lean`, `kinetic_wickAction` in `VariedKinetic.lean`). So the complete differential is `d + Q`. The sign
of `Q` is a convention: in a theory with fields of several kinds, such as the descendants in BCOV theory, it can be changed by a change of the
signs of the fields.
-/

@[expose] public section
noncomputable section

namespace HTProof
open TensorProduct Grassmann
open scoped Classical

namespace Pairing

section Expansion
open Operator Koszul MvPolynomial Graph JetWord OddExtension IntegralSum TestIntegral PairingData

variable {ι₁ ι σ J R K β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] [Fintype β] {H T : ℕ}
  {odd₁ : ι₁ → Bool} {G : PairingData ι H T} (Q : OddFieldMap G.odd H K) (E : JetEmbedding odd₁ G.odd H) (φ : TestField G.odd H T σ J)
  (L : ℝ) (P : Parameters R)

/-- The value of a word at a single vertex. -/
theorem value_vertexTerm {odd : ι → Bool} (ψ : TestField odd H T σ J) (r : R) (x : JetWord ι H) :
    value (TestIntegral.effective L) (ψ.vertexTerm r x) = ψ.integrateJets x.label (tensorJets x.jet) ⊗ₜ[ℂ] r := by
  rw [← TestField.integrateWord_eq, ← TestField.vertexTerm_bare]
  simp only [TestField.vertexTerm, TestField.vertexWord, map_sum, map_smul, value_single, TestIntegral.effective, TestIntegral.bare]

/-- **The terms with one word**: the coefficient of `θ` is that of the variation of the test field, with a minus sign. -/
theorem vertex_variation (Y : β → JetWord ι H) (u : β → ℕ) (r : β → R)
    (hp : ∀ i, (-1 : ℂ) ^ (degree G.odd (Y i) + u i) = (-1 : ℂ) ^ (H+T)) (ht : ∀ i, P.parity (r i) = (-1 : ℂ) ^ u i • r i) :
    (coeff P.parity).lTensor _ (value (TestIntegral.effective L) (∑ i, φ.vertexTerm
        (G.extendCoeff P r (derivWords G Q Y) (derivCoeffs G Y r) i) (Sum.elim Y (derivWords G Q Y) i))) =
      -firstPart σ R (value (TestIntegral.effective L) (∑ i, (φ.varyBy Q).vertexTerm (r i) (Y i))) := by
  simp only [map_sum, value_vertexTerm, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  rw [Fintype.sum_sum_type]
  have h1 : ∑ i : β, φ.integrateJets (Sum.elim Y (derivWords G Q Y) (Sum.inl i)).label
      (tensorJets (Sum.elim Y (derivWords G Q Y) (Sum.inl i)).jet) ⊗ₜ[ℂ]
        coeff P.parity (G.extendCoeff P r (derivWords G Q Y) (derivCoeffs G Y r) (Sum.inl i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    change _ ⊗ₜ[ℂ] coeff P.parity (base P.parity (r i)) = 0
    rw [coeff_base, TensorProduct.tmul_zero]
  rw [h1, zero_add, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [TestField.integrateJets_varyBy Q φ (Y b).label (Y b).pos, ← TensorProduct.neg_tmul, ← neg_one_smul ℂ, smul_smul, Finset.smul_sum,
    TensorProduct.sum_tmul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pos _ => ?_
  rw [Finset.smul_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [extendCoeff_deriv G P Q Y u r hp ht, map_smul, coeff_mark, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
  have h2 : tensorJets (Sum.elim Y (derivWords G Q Y) (Sum.inr ⟨b, pos, κ⟩)).jet =
      placeJet pos (Q.poly ((Y b).label pos) κ) * tensorJets (Y b).jet := tensorJets_update _ _ _
  refine congrArg₂ (fun (a : ℂ) (z : Grassmann σ) => (a • z) ⊗ₜ[ℂ] r b) (by rw [pow_succ]; ring) ?_
  exact congrArg (φ.integrateJets (Function.update (Y b).label pos (Q.target ((Y b).label pos) κ))) h2

/-- **The sum over graphs**: let `g` be given by words of the first theory, which are embedded by `E`, and let `Q` annihilate the propagator.
The coefficient of `θ`, written on the right, in the sum for the coupling `g + θ D g` is minus the coefficient of `θ`, written on the left, in
the sum for the test field `φ + θ Q φ`. -/
theorem expansion_varyBy (hQ : Q.Annihilates E) (hd : 0 < H + T) (X : β → JetWord ι₁ H) (v : β → ℕ) (c : β → R)
    (hp : ∀ i, (-1 : ℂ) ^ (degree odd₁ (X i) + v i) = (-1 : ℂ) ^ (H+T)) (ht : ∀ i, P.parity (c i) = (-1 : ℂ) ^ v i • c i)
    (s : ℕ → ℂ) (b : ℕ) :
    let Y : (Σ i, E.EmbedChoice (X i)) → JetWord ι H := fun q => E.embedWord (X q.1) q.2
    (coeff P.parity).lTensor _ (value (TestIntegral.effective L) (G.weightedExpansion φ P.extend.hbar (Sum.elim Y (derivWords G Q Y))
        (shiftedDegree (fun q => v q.1) fun q => v q.1.1) (G.extendCoeff P (fun q => c q.1) (derivWords G Q Y)
          (derivCoeffs G Y fun q => c q.1)) s b)) =
      -firstPart σ R (value (TestIntegral.effective L) (G.weightedExpansion (φ.varyBy Q) P.hbar Y (fun q => v q.1) (fun q => c q.1) s b)) := by
  intro Y
  have hp' (q : Σ i, E.EmbedChoice (X i)) : (-1 : ℂ) ^ (degree G.odd (Y q) + v q.1) = (-1 : ℂ) ^ (H+T) := by
    rw [E.embedWord_degree]; exact hp q.1
  have h1 := vertex_variation Q φ L P Y (fun q => v q.1) (fun q => c q.1) hp' fun q => ht q.1
  unfold weightedExpansion
  rw [map_add, map_add, map_add, map_add, neg_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [map_smul, map_smul, map_smul, map_smul, h1, smul_neg]
  · rw [map_sum, map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, ← smul_neg]
    refine congrArg _ ?_
    let u : (Σ i, E.EmbedChoice (X i)) → ℕ := fun q => v q.1
    let r : (Σ i, E.EmbedChoice (X i)) → R := fun q => c q.1
    -- the sum for the coupling `g + θ D g`
    have h2 := order_variation G φ L P Q (k := k) Y u r hp' (fun q => ht q.1) s
    have h3 : (coeff P.parity).lTensor (Grassmann σ) (value (TestIntegral.effective L) (∑ e : Fin (k+2) → _, ∑ p, s p.val.card •
        G.connectedTerm φ P.extend.hbar (Sum.elim Y (derivWords G Q Y) ∘ e) (shiftedDegree u (fun q => u q.1) ∘ e)
          (G.extendCoeff P r (derivWords G Q Y) (derivCoeffs G Y r) ∘ e) p)) =
        ∑ z : Fin (k+2) → (Σ i, E.EmbedChoice (X i)) ⊕ (Σ b, Fin (Y b).len × K), thetaSum G φ L P s (Sum.elim Y (derivWords G Q Y) ∘ z)
          (shiftedDegree u (fun q : Σ b, Fin (Y b).len × K => u q.1) ∘ z)
          (G.extendCoeff P r (derivWords G Q Y) (derivCoeffs G Y r) ∘ z) := by
      simp only [map_sum, map_smul]
      rfl
    -- the sum for the test field `φ + θ Q φ`
    have h4 (e : Fin (k+2) → (Σ i, E.EmbedChoice (X i))) : firstPart σ R (value (TestIntegral.effective L) (∑ p, s p.val.card •
        G.connectedTerm (φ.varyBy Q) P.hbar (Y ∘ e) (u ∘ e) (r ∘ e) p)) =
        connectedSum P s (Y ∘ e) (collect (degree G.odd ∘ (Y ∘ e)) (u ∘ e) (r ∘ e) Finset.univ) fun p =>
          firstCoeff σ (jetMatchingValue G (φ.varyBy Q) L (labels (Y ∘ e)) p (tensorJets (jets (Y ∘ e)))) := by
      simp only [map_sum, map_smul, value_connectedTerm_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [LinearMap.rTensor_tmul]
      · rw [map_zero, smul_zero]
    refine (h3.trans h2).trans ?_
    rw [map_sum, map_sum, Finset.sum_congr rfl fun e _ => h4 e]
    -- a tuple of embedded words is a tuple of words with a choice of the terms of `E`
    let pairs : (Fin (k+2) → (Σ i, E.EmbedChoice (X i))) ≃ (Σ e : Fin (k+2) → β, (j : Fin (k+2)) → E.EmbedChoice (X (e j))) :=
      { toFun := fun f => ⟨fun j => (f j).1, fun j => (f j).2⟩
        invFun := fun q j => ⟨q.1 j, q.2 j⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h5 (e : Fin (k+2) → β) (α : (j : Fin (k+2)) → E.EmbedChoice (X (e j))) :
        degree G.odd ∘ (fun j => E.embedWord (X (e j)) (α j)) = degree odd₁ ∘ (X ∘ e) := funext fun j => E.embedWord_degree _ _
    have h6 (F : ∀ x : Fin (k+2) → JetWord ι H, Matching (JetWord.owner x) → Grassmann σ) :
        ∑ e : Fin (k+2) → (Σ i, E.EmbedChoice (X i)),
          connectedSum P s (Y ∘ e) (collect (degree G.odd ∘ (Y ∘ e)) (u ∘ e) (r ∘ e) Finset.univ) (F (Y ∘ e)) =
        ∑ e : Fin (k+2) → β, ∑ α : (j : Fin (k+2)) → E.EmbedChoice (X (e j)), connectedSum P s (fun j => E.embedWord (X (e j)) (α j))
          (collect (degree odd₁ ∘ (X ∘ e)) (v ∘ e) (c ∘ e) Finset.univ) (F fun j => E.embedWord (X (e j)) (α j)) := by
      rw [← Fintype.sum_sigma (fun q : (Σ e : Fin (k+2) → β, (j : Fin (k+2)) → E.EmbedChoice (X (e j))) =>
        connectedSum P s (fun j => E.embedWord (X (q.1 j)) (q.2 j))
          (collect (degree odd₁ ∘ (X ∘ q.1)) (v ∘ q.1) (c ∘ q.1) Finset.univ) (F fun j => E.embedWord (X (q.1 j)) (q.2 j)))]
      refine Fintype.sum_equiv pairs _ _ fun e => ?_
      rw [← h5]
      rfl
    rw [h6 fun x p => ∑ q, ∑ κ, (wordPrefixSign G.odd (labels x) q * (-1 : ℂ) ^ ((k+1) * (H+T))) •
        markedValue G Q φ L (labels x) p (tensorJets (jets x)) q κ,
      h6 fun x p => firstCoeff σ (jetMatchingValue G (φ.varyBy Q) L (labels x) p (tensorJets (jets x)))]
    refine (congrArg ((-1 : ℂ) ^ (H+T+1) • ·) ((Finset.sum_congr rfl fun e _ =>
      sum_embedded Q E φ L P hQ hd s (fun j => X (e j)) (collect (degree odd₁ ∘ (X ∘ e)) (v ∘ e) (c ∘ e) Finset.univ)).trans
        Finset.smul_sum.symm)).trans ?_
    rw [smul_smul, ← pow_add, show H + T + 1 + (H + T) = 2 * (H + T) + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
      neg_one_smul]

end Expansion

section Action
open Operator Koszul MvPolynomial Graph JetWord OddExtension IntegralSum TestIntegral PairingData

variable {ι₁ ι σ J R K : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] {H T : ℕ}
  {odd₁ : ι₁ → Bool} {G : PairingData ι H T}

/-- A coupling in the image of `E` is given by words of the first theory, if `E` has a left inverse which preserves the parity. -/
theorem JetEmbedding.exists_words (E : JetEmbedding odd₁ G.odd H) (projIn : In G.odd H →ₗ[ℂ] In odd₁ H)
    (hproj_left : ∀ x, projIn (E.inMap x) = x) (hproj_refl : ∀ x, reflectIn odd₁ H (projIn x) = projIn (reflectIn G.odd H x))
    (P : Parameters R) (g : G.SpaceAt P (H + T)) (hg : g.val ∈ LinearMap.range (E.inMap.rTensor R)) :
    ∃ (β : Type) (_ : Fintype β) (X : β → JetWord ι₁ H) (v : β → ℕ) (c : β → R),
      (∀ i, (-1 : ℂ) ^ (degree odd₁ (X i) + v i) = (-1 : ℂ) ^ (H+T)) ∧ (∀ i, c i ∈ P.ideal) ∧
      (∀ i, P.parity (c i) = (-1 : ℂ) ^ v i • c i) ∧ (E.inMap.rTensor R) ((trivialPairing odd₁ H T).present X c) = g.val := by
  obtain ⟨g₁, hg₁⟩ := hg
  have hg₁_eq : (projIn.rTensor R) g.val = g₁ := by
    rw [← hg₁, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, show projIn.comp E.inMap = LinearMap.id from LinearMap.ext hproj_left,
      LinearMap.rTensor_id, LinearMap.id_apply]
  have hg₁_mem : g₁ ∈ couplings P.parity odd₁ H P.ideal (H + T) := by
    rw [← hg₁_eq]
    have hgp := g.prop
    unfold couplings at hgp ⊢
    rw [Submodule.mem_inf] at hgp ⊢
    constructor
    · obtain ⟨y, hy⟩ := hgp.1
      refine ⟨(projIn.rTensor _) y, ?_⟩
      rw [← hy]; clear hy
      induction y using TensorProduct.inductionOn with
      | tmul a r => simp
      | add x y hx hy => simp [map_add, hx, hy]
    · have hpar := hgp.2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, LinearMap.id_apply] at hpar ⊢
      have hcomm : ∀ z : In G.odd H ⊗[ℂ] R,
          TensorProduct.map (reflectIn odd₁ H) P.parity.toLinearMap ((projIn.rTensor R) z) =
            (projIn.rTensor R) (TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a r => simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, hproj_refl]
        | add x y hx hy => simp [map_add, hx, hy]
      rw [hcomm, hpar, map_smul]
  obtain ⟨β, hβ, X, v, c, hp, hc, ht, hpres⟩ :=
    (trivialPairing odd₁ H T).coupling_presentation P.parity P.ideal (H + T) P.invol P.stable hg₁_mem
  exact ⟨β, hβ, X, v, c, hp, hc, ht, by rw [hpres, hg₁]⟩

variable (Q : OddFieldMap G.odd H K) (E : JetEmbedding odd₁ G.odd H) (projIn : In G.odd H →ₗ[ℂ] In odd₁ H)
  (hproj_left : ∀ x, projIn (E.inMap x) = x) (hproj_refl : ∀ x, reflectIn odd₁ H (projIn x) = projIn (reflectIn G.odd H x))
  (hQ : Q.Annihilates E) (hd : 0 < H + T) (hG : G.fields.Compatible) (P : Parameters R) (g : G.SpaceAt P (H + T))
  (hg : g.val ∈ LinearMap.range (E.inMap.rTensor R))

include hproj_left hproj_refl hQ hg in
/-- **A linear differential and the effective action.** Let `g` be a coupling in the image of `E`, and let the odd linear map `Q` of the
fields annihilate the propagator. Then the variation of the effective action of `g` along `D g`, where `D` is the derivation given by `Q`, is
its variation under the change `φ + θ Q φ` of the test field. (The coefficient of `θ` is written on the right in the first expression, and on
the left in the second one. This gives the sign.) -/
theorem wickAction_varyBy (z : G.SpaceAt P (H + T + 1)) (hz : z.val = (Q.deriv.toIn.rTensor R) g.val) (φ : TestField G.odd H T σ J)
    {L : ℝ} (hL : 0 < L) : (coeff P.parity).lTensor _ (G.wickAction φ P.extend (G.shiftCoupling P g z) hG hd L) =
      -firstPart σ R (G.wickAction (φ.varyBy Q) P g hG hd L) := by
  obtain ⟨β, _, X, v, c, hp, hc, ht, hX⟩ := E.exists_words projIn hproj_left hproj_refl P g hg
  let Y : (Σ i, E.EmbedChoice (X i)) → JetWord ι H := fun q => E.embedWord (X q.1) q.2
  let u : (Σ i, E.EmbedChoice (X i)) → ℕ := fun q => v q.1
  let r : (Σ i, E.EmbedChoice (X i)) → R := fun q => c q.1
  have hpY (q) : (-1 : ℂ) ^ (degree G.odd (Y q) + u q) = (-1 : ℂ) ^ (H+T) := by rw [E.embedWord_degree]; exact hp q.1
  have hY : G.present Y r = g.val := by
    rw [← hX]
    change ∑ s : (Σ i, E.EmbedChoice (X i)), G.wordClass (Y s) ⊗ₜ[ℂ] r s =
      (LinearMap.rTensor R E.inMap) (∑ i : β, ((trivialPairing odd₁ H T).wordClass (X i) : In odd₁ H) ⊗ₜ[ℂ] c i)
    rw [map_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, E.inMap_wordClass G (X i), TensorProduct.sum_tmul]
  have hZ : G.present (derivWords G Q Y) (derivCoeffs G Y r) = z.val := by rw [present_deriv, hY, hz]
  have hq := derivWords_parity G Q Y u hpY
  have hs := derivCoeffs_parity (K := K) G P Y u r fun q => ht q.1
  have hS : G.present (Sum.elim Y (derivWords G Q Y)) (G.extendCoeff P r (derivWords G Q Y) (derivCoeffs G Y r)) =
      (G.shiftCoupling P g z).val := by
    rw [present_extend, hY, hZ]
    rfl
  have hb : P.ideal ^ P.extend.bound = ⊥ := P.nil_of_le P.bound.le_succ
  rw [G.wickAction_eq φ P.extend _ hG hd _ (shiftedDegree u fun q => u q.1) _ P.extend.nil (G.shift_parity Y u _ _ hpY hq)
      (G.extendCoeff_mem P r _ _ fun q => hc q.1) (G.extendCoeff_eigen P u r _ _ _ (fun q => ht q.1) hs) hS hL,
    G.wickAction_eq (φ.varyBy Q) P g hG hd Y u r hb hpY (fun q => hc q.1) (fun q => ht q.1) hY hL]
  exact expansion_varyBy Q E φ L P hQ hd X v c hp ht (wickOrder (H+T)) P.extend.bound

end Action

section Direction
open Operator Koszul MvPolynomial JetWord OddExtension IntegralSum TestIntegral PairingData
open Complex (I)

variable {ι σ J R : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J] {H T : ℕ}
  (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (P : Parameters R) (g : G.SpaceAt P (H + T))
  (hG : G.fields.Compatible) (hd : 0 < H + T) {L : ℝ}

/-- The variation of the effective action of `g` along the direction `z`: the coefficient of `θ`, written on the right, in the effective action
of `g + θ z`. -/
def actionAlong (z : G.SpaceAt P (H + T + 1)) (L : ℝ) : Response σ R :=
  (coeff P.parity).lTensor _ (G.wickAction φ P.extend (G.shiftCoupling P g z) hG hd L)

/-- It is a combination of the variations of the sums without the signs of Wick's theorem. -/
theorem actionAlong_eq (z : G.SpaceAt P (H + T + 1)) : actionAlong G φ P g hG hd z L =
    if Even (H + T) then -(((1 - I) / 2) • (G.scale I).actionVariation φ P g (G.scale_compatible I hG) hd z L +
      ((1 + I) / 2) • (G.scale (-I)).actionVariation φ P g (G.scale_compatible (-I) hG) hd z L)
    else G.actionVariation φ P g hG hd z L := by
  unfold actionAlong wickAction
  split_ifs with hT
  · have h (κ : ℂ) : (coeff P.parity).lTensor _ ((G.scale κ).effectiveAction φ P.extend (G.shiftCoupling P g z)
        (G.scale_compatible κ hG) hd L) = -(G.scale κ).actionVariation φ P g (G.scale_compatible κ hG) hd z L := by
      rw [actionVariation, hT.add_one.neg_one_pow, neg_one_smul, neg_neg]
      rfl
    rw [map_add, map_smul, map_smul, h, h, smul_neg, smul_neg, ← neg_add]
  · rw [actionVariation, (Nat.not_even_iff_odd.mp hT).add_one.neg_one_pow, one_smul]

/-- The variation of the sum without the signs of Wick's theorem is additive in the direction. -/
theorem variation_additive (z z' : G.SpaceAt P (H + T + 1)) (hL : 0 < L) : G.actionVariation φ P g hG hd (z + z') L =
    G.actionVariation φ P g hG hd z L + G.actionVariation φ P g hG hd z' L := by
  obtain ⟨β, _, X, v, c, hp, hc, ht, hx⟩ := G.coupling_presentation P.parity P.ideal _ P.invol P.stable g.prop
  obtain ⟨γ, _, Y, u, r, hq, _, hs, hy⟩ := G.coupling_presentation P.parity P.ideal _ P.invol P.stable z.prop
  obtain ⟨γ', _, Y', u', r', hq', _, hs', hy'⟩ := G.coupling_presentation P.parity P.ideal _ P.invol P.stable z'.prop
  have hsum : G.present (Sum.elim Y Y') (Sum.elim r r') = (z + z').val := by
    rw [Submodule.coe_add, ← hy, ← hy', present, Fintype.sum_sum_type]
    rfl
  rw [G.actionVariation_sum φ P g hG hd z L hL X v c Y u r hp hc ht hx hq hs hy,
    G.actionVariation_sum φ P g hG hd z' L hL X v c Y' u' r' hp hc ht hx hq' hs' hy',
    G.actionVariation_sum φ P g hG hd (z + z') L hL X v c (Sum.elim Y Y') (Sum.elim u u') (Sum.elim r r') hp hc ht hx
      (Sum.forall.mpr ⟨hq, hq'⟩) (Sum.forall.mpr ⟨hs, hs'⟩) hsum, Submodule.coe_add, map_add, add_add_add_comm, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [Fintype.sum_sum_type]
  rfl

/-- The variation of the effective action is additive in the direction. -/
theorem actionAlong_add (z z' : G.SpaceAt P (H + T + 1)) (hL : 0 < L) :
    actionAlong G φ P g hG hd (z + z') L = actionAlong G φ P g hG hd z L + actionAlong G φ P g hG hd z' L := by
  rw [actionAlong_eq, actionAlong_eq, actionAlong_eq]
  split_ifs with hT
  · rw [variation_additive (G.scale I) φ P g _ hd z z' hL, variation_additive (G.scale (-I)) φ P g _ hd z z' hL]
    module
  · rw [variation_additive G φ P g hG hd z z' hL]

/-- The variation along zero. -/
theorem actionAlong_zero (hL : 0 < L) : actionAlong G φ P g hG hd 0 L = 0 := by
  have h := actionAlong_add G φ P g hG hd 0 0 hL
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- The leading part of the variation is the integral of the direction, up to a sign. -/
theorem actionAlong_mod (z : G.SpaceAt P (H + T + 1)) (hL : 0 < L) {m : ℕ} (hm : 0 < m)
    (hz : z.val ∈ couplings P.parity G.odd H (P.ideal ^ m) (H + T + 1)) (p : R →ₗ[ℂ] ℂ) (hp : ∀ y ∈ P.ideal ^ (m + 1), p y = 0) :
    p.lTensor _ (actionAlong G φ P g hG hd z L) = (-1 : ℂ) ^ (H + T + 1) • p.lTensor _ ((G.integratedClass φ).rTensor R z.val) := by
  rw [actionAlong_eq]
  split_ifs with hT
  · rw [map_neg, map_add, map_smul, map_smul, (G.scale I).actionVariation_mod φ P g _ hd z L hL hm hz p hp,
      (G.scale (-I)).actionVariation_mod φ P g _ hd z L hL hm hz p hp, hT.add_one.neg_one_pow]
    change -(((1 - I) / 2) • p.lTensor _ ((G.integratedClass φ).rTensor R z.val) +
      ((1 + I) / 2) • p.lTensor _ ((G.integratedClass φ).rTensor R z.val)) =
      (-1 : ℂ) • p.lTensor _ ((G.integratedClass φ).rTensor R z.val)
    module
  · rw [G.actionVariation_mod φ P g hG hd z L hL hm hz p hp, (Nat.not_even_iff_odd.mp hT).add_one.neg_one_pow, one_smul]

/-- **A direction is zero if the variation of the effective action along it is zero**, at one scale and for all test fields. -/
theorem zero_of_actionAlong (z : G.SpaceAt P (H + T + 1)) (hL : 0 < L)
    (h : ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd H T σ J), actionAlong G φ P g hG hd z L = 0) :
    z = 0 := by
  refine G.zero_of_leading P z fun m hm hz p hp σ J _ _ _ φ => ?_
  have h1 := actionAlong_mod G φ P g hG hd z hL hm hz p hp
  rw [h φ, map_zero] at h1
  exact (smul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

end Direction

section MasterEquation
open Operator Koszul MvPolynomial JetWord OddExtension PairingData

variable {ι₁ ι R K : Type} [Ring R] [Algebra ℂ R] [Fintype K] {H T : ℕ} {odd₁ : ι₁ → Bool}

/-- An odd derivation changes the total parity of a coupling. -/
theorem OddJetDeriv.mem_couplings {odd : ι → Bool} (D : OddJetDeriv odd H) (P : Parameters R) (d : ℕ) {x : In odd H ⊗[ℂ] R}
    (hx : x ∈ couplings P.parity odd H P.ideal d) : (D.toIn.rTensor R) x ∈ couplings P.parity odd H P.ideal (d + 1) := by
  rw [couplings, Submodule.mem_inf] at hx ⊢
  constructor
  · obtain ⟨y, hy⟩ := hx.1
    refine ⟨D.toIn.rTensor _ y, ?_⟩
    rw [← hy]
    clear hy hx
    induction y using TensorProduct.inductionOn with
    | tmul v r => simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    | add a b ha hb => simp [map_add, ha, hb]
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
    have hcomm : ∀ z : In odd H ⊗[ℂ] R, TensorProduct.map (reflectIn odd H) P.parity.toLinearMap ((D.toIn.rTensor R) z) =
        -((D.toIn.rTensor R) (TensorProduct.map (reflectIn odd H) P.parity.toLinearMap z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul v r => simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, D.toIn_reflect, TensorProduct.neg_tmul]
      | add a b ha hb => simp only [map_add, ha, hb, neg_add]
    rw [hcomm x, hx.2, map_smul, pow_succ, mul_neg_one, neg_smul]

variable {G : PairingData ι H T} (Q : OddFieldMap G.odd H K) (E : JetEmbedding odd₁ G.odd H) (projIn : In G.odd H →ₗ[ℂ] In odd₁ H)
  (hproj_left : ∀ x, projIn (E.inMap x) = x) (hproj_refl : ∀ x, reflectIn odd₁ H (projIn x) = projIn (reflectIn G.odd H x))
  (hQ : Q.Annihilates E) (hd : 0 < H + T) (hG : G.fields.Compatible) (P : Parameters R) (g : G.SpaceAt P (H + T))
  (hg : g.val ∈ LinearMap.range (E.inMap.rTensor R))

/-- `D g` as a direction in the space of couplings. -/
def OddFieldMap.direction : G.SpaceAt P (H + T + 1) := ⟨(Q.deriv.toIn.rTensor R) g.val, Q.deriv.mem_couplings P _ g.prop⟩

include hproj_left hproj_refl hQ hg

/-- The left side of the master equation with the differential is the variation of the effective action along `η(g) + D g`. (In `actionAlong` the
coefficient of `θ` is written on the right. This gives the sign.) -/
theorem wickDefect_add_varyBy {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd H T σ J) {L : ℝ} (hL : 0 < L) :
    G.wickDefect φ P g hG hd L + firstPart σ R (G.wickAction (φ.varyBy Q) P g hG hd L) =
      -actionAlong G φ P g hG hd (G.eta hd hG (P.withLoop (loopSign (H + T))) g + Q.direction P g) L := by
  have h1 := wickAction_varyBy Q E projIn hproj_left hproj_refl hQ hd hG P g hg (Q.direction P g) rfl φ hL
  rw [G.wickDefect_variation φ P g hG hd hL, actionAlong_add G φ P g hG hd _ _ hL, neg_add]
  refine congrArg₂ (· + ·) rfl ?_
  rw [actionAlong, h1, neg_neg]

/-- **The master equation with a linear differential.** Let `g` be a coupling in the image of `E`, and let the odd linear map `Q` of the
fields annihilate the propagator. Let `D` be the derivation given by `Q`. Then `D g + η(g) = 0` if and only if the effective action of `g`
satisfies the master equation with the differential at one scale `L > 0`, on all test fields: the left side of the master equation without `Q`
plus the coefficient of `θ` in the effective action for the test field `φ + θ Q φ` is zero. -/
theorem master_differential_iff {L : ℝ} (hL : 0 < L) :
    (Q.deriv.toIn.rTensor R) g.val + (G.eta hd hG (P.withLoop (loopSign (H + T))) g).val = 0 ↔
      ∀ {σ J : Type} [LinearOrder σ] [Fintype σ] [Fintype J] (φ : TestField G.odd H T σ J),
        G.wickDefect φ P g hG hd L + firstPart σ R (G.wickAction (φ.varyBy Q) P g hG hd L) = 0 := by
  let w : G.SpaceAt P (H + T + 1) := G.eta hd hG (P.withLoop (loopSign (H + T))) g + Q.direction P g
  have hw : (Q.deriv.toIn.rTensor R) g.val + (G.eta hd hG (P.withLoop (loopSign (H + T))) g).val = w.val := add_comm _ _
  constructor
  · intro h σ J _ _ _ φ
    have h1 : w = 0 := Subtype.ext (hw.symm.trans h)
    rw [wickDefect_add_varyBy Q E projIn hproj_left hproj_refl hQ hd hG P g hg φ hL]
    change -actionAlong G φ P g hG hd w L = 0
    rw [h1, actionAlong_zero G φ P g hG hd hL, neg_zero]
  · intro h
    rw [hw, show w = 0 from zero_of_actionAlong G P g hG hd w hL fun φ => neg_eq_zero.mp
      ((wickDefect_add_varyBy Q E projIn hproj_left hproj_refl hQ hd hG P g hg φ hL).symm.trans (h φ))]
    rfl

end MasterEquation

end Pairing
end HTProof
end

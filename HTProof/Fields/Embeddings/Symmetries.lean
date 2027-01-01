module

public import HTProof.Fields.Embeddings.Brackets
public import HTProof.Fields.CoordinateChanges

/-!
# Linear symmetries of a theory

Layer F. The sum of the brackets commutes with the linear maps of the fields which preserve the propagator (`JetEmbedding.eta_equivariant`). Let
there be holomorphic directions only. A `FieldSymmetry` combines such a map with a linear change `A` of the coordinates, which multiplies the
propagator by `det A`. Then the sum of the brackets commutes with it (`FieldSymmetry.eta_sym`), and its value at an invariant coupling is
invariant (`FieldSymmetry.eta_invariant`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Koszul LoopPolynomial Graph MvPolynomial TensorProduct

open scoped Classical

/-! ### Linear maps of the fields -/

section LabelSymmetry

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H T : ℕ}

/-- A linear map of the fields without derivatives. -/
def labelMixEmbedding (odd : ι → Bool) (H : ℕ) (M : ι → ι →₀ ℂ)
    (hpar : ∀ i j, M i j ≠ 0 → odd j = odd i) : JetEmbedding odd odd H where
  coeff i := (M i).mapRange MvPolynomial.C (map_zero MvPolynomial.C)
  parity_eq i j h := by
    apply hpar i j
    intro h0
    apply h
    simp [Finsupp.mapRange_apply, h0]

theorem labelMixEmbedding_effPair (G : PairingData ι H T) (M : ι → ι →₀ ℂ)
    (hpar : ∀ i j, M i j ≠ 0 → G.odd j = G.odd i)
    (hpair : ∀ i j, (M i).sum (fun i' ci => (M j).sum fun j' cj => ci * cj * G.pair i' j') =
      G.pair i j) (i j : ι) :
    (labelMixEmbedding G.odd H M hpar).effPair G rfl i j = MvPolynomial.C (G.pair i j) := by
  unfold JetEmbedding.effPair labelMixEmbedding
  rw [Finsupp.sum_mapRange_index (by intro _; simp)]
  have hinner : ∀ i' : ι, ∀ ci : ℂ,
      ((M j).mapRange MvPolynomial.C (map_zero MvPolynomial.C)).sum
          (fun j' Q => G.pair i' j' • (MvPolynomial.C ci * substNeg H Q)) =
        MvPolynomial.C ((M j).sum fun j' cj => ci * cj * G.pair i' j') := by
    intro i' ci
    rw [Finsupp.sum_mapRange_index (by intro _; simp)]
    conv_rhs => rw [Finsupp.sum, map_sum]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have hsub : substNeg H (MvPolynomial.C ((M j) j')) = MvPolynomial.C ((M j) j') :=
      MvPolynomial.aeval_C _ _
    rw [hsub, MvPolynomial.smul_eq_C_mul, ← map_mul, ← map_mul]
    congr 1; ring
  rw [← hpair i j, Finsupp.sum]
  conv_rhs => rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i' _ => hinner i' ((M i) i')

/-- The map preserves the couplings. -/
theorem JetEmbedding.inMap_mem_couplings {ι₁ ι₂ : Type} {odd₁ : ι₁ → Bool} {odd₂ : ι₂ → Bool}
    (E : JetEmbedding odd₁ odd₂ H) (P : Parameters R) {d : ℕ}
    {g : In odd₁ H ⊗[ℂ] R} (hg : g ∈ couplings P.parity odd₁ H P.ideal d) :
    (E.inMap.rTensor R) g ∈ couplings P.parity odd₂ H P.ideal d := by
  rw [couplings, Submodule.mem_inf] at hg ⊢
  constructor
  · obtain ⟨y, hy⟩ := hg.1
    rw [← hy]
    clear hy
    induction y using TensorProduct.inductionOn with
    | tmul a r =>
      refine ⟨E.inMap a ⊗ₜ[ℂ] r, ?_⟩
      simp
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
  · have hpar := hg.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
      LinearMap.id_apply] at hpar ⊢
    have hcomm : ∀ z : In odd₁ H ⊗[ℂ] R,
        TensorProduct.map (reflectIn odd₂ H) P.parity.toLinearMap ((E.inMap.rTensor R) z) =
          (E.inMap.rTensor R) (TensorProduct.map (reflectIn odd₁ H) P.parity.toLinearMap z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a r =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, E.inMap_reflect]
      | add x y hx hy => simp [map_add, hx, hy]
    rw [hcomm, hpar, map_smul]

/-- The action on couplings. -/
def JetEmbedding.actSpace (G : PairingData ι H T) (E : JetEmbedding G.odd G.odd H)
    (P : Parameters R) {d : ℕ} (g : G.SpaceAt P d) : G.SpaceAt P d :=
  ⟨(E.inMap.rTensor R) g.val, E.inMap_mem_couplings P g.prop⟩

/-- The polynomial of a matching does not change under a linear map which preserves the propagator. -/
theorem JetEmbedding.effOutputPoly_eq_output {n l : ℕ} {w : Fin l → Fin (n + 1)}
    (G : PairingData ι H T) (E : JetEmbedding G.odd G.odd H)
    (hpair : ∀ i j, E.effPair G rfl i j = MvPolynomial.C (G.pair i j))
    (a : Fin l → ι) (p : Matching w) (Q : Jets (Fin l) H) :
    jetClass _ _ (E.effOutputPoly G a p Q) = G.output a 1 p Q := by
  unfold JetEmbedding.effOutputPoly PairingData.output
  by_cases hcond : p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty
  · rw [ite_eq_left hcond, ite_eq_left hcond, one_pow, one_smul]
    have hprod_coeff : (∏ ed ∈ p.val, G.fields.coeff a ed) =
        ∏ ed : Fin p.val.card,
          G.pair (a (ofLex (label p ed)).1) (a (ofLex (label p ed)).2) := by
      rw [← Finset.prod_coe_sort p.val]
      refine Fintype.prod_equiv (p.val.orderIsoOfFin rfl).toEquiv.symm _ _ fun ed => ?_
      have hlt : (ofLex ed.val).1 < (ofLex ed.val).2 := p.prop.ordered _ ed.prop
      have heq : label p ((p.val.orderIsoOfFin rfl).toEquiv.symm ed) = ed.val :=
        congrArg Subtype.val ((p.val.orderIsoOfFin rfl).toEquiv.apply_symm_apply ed)
      rw [heq]
      unfold Fields.coeff
      rw [ite_eq_right hlt.ne]
      rfl
    have hsrc_prod : (∏ ed : Fin p.val.card,
        srcLift (k := (unused p).card) ed
          (E.effPair G rfl (a (ofLex (label p ed)).1) (a (ofLex (label p ed)).2))) =
        MvPolynomial.C (∏ ed ∈ p.val, G.fields.coeff a ed) := by
      have h1 : ∀ ed : Fin p.val.card,
          srcLift (k := (unused p).card) ed
              (E.effPair G rfl (a (ofLex (label p ed)).1) (a (ofLex (label p ed)).2)) =
            MvPolynomial.C (G.pair (a (ofLex (label p ed)).1) (a (ofLex (label p ed)).2)) := fun ed => by
        rw [hpair, srcLift, MvPolynomial.rename_C]
      simp_rw [h1, ← map_prod, hprod_coeff]
    rw [hsrc_prod, ← MvPolynomial.smul_eq_C_mul]
    change jetClass _ _ ((diagonal (H + T) (n + 1) *
        signs (oddPlaces G.odd a) (grouped w) (grouped (rankOf p))) •
      linearI (graph p) T (freeOwner p) ((∏ ed ∈ p.val, G.fields.coeff a ed) • arrange p Q)) = _
    rw [map_smul, map_smul, map_smul, smul_smul, show diagonal (H + T) (n + 1) *
        signs (oddPlaces G.odd a) (grouped w) (grouped (rankOf p)) *
        (∏ ed ∈ p.val, G.fields.coeff a ed) =
        diagonal (H + T) (n + 1) * wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p by
      unfold wickFactor; ring]
    rfl
  · rw [ite_eq_right hcond, ite_eq_right hcond, map_zero]

theorem trivialPairing_realizeClass {l : ℕ} (G : PairingData ι H T) (a : Fin l → ι) :
    (trivialPairing G.odd H T).realizeClass a = G.realizeClass a := rfl

theorem JetEmbedding.effWordBracket_eq_wordBracket {n : ℕ} (G : PairingData ι H T)
    (E : JetEmbedding G.odd G.odd H) (hd : 0 < H + T)
    (hpair : ∀ i j, E.effPair G rfl i j = MvPolynomial.C (G.pair i j))
    (x : Fin (n + 1) → JetWord ι H) (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R) (h : R) :
    E.effWordBracket G x t r h = G.wordBracket hd x t r h := by
  unfold JetEmbedding.effWordBracket
  rw [PairingData.wordBracket, PairingData.gradedBracket_word]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PairingData.gradedOutput, PairingData.loopOutput, times_tmul, LinearMap.rTensor_tmul,
    trivialPairing_realizeClass, E.effOutputPoly_eq_output G hpair]

theorem JetEmbedding.effFiniteEta_eq_finiteEta {β : Type} [Fintype β] (G : PairingData ι H T)
    (E : JetEmbedding G.odd G.odd H) (hd : 0 < H + T)
    (hpair : ∀ i j, E.effPair G rfl i j = MvPolynomial.C (G.pair i j))
    (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (h : R) (b : ℕ) :
    E.effFiniteEta G X v c h b = G.finiteEta hd h X v c b := by
  rw [JetEmbedding.effFiniteEta, PairingData.finiteEta]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [JetEmbedding.effEtaOrder, PairingData.etaOrder]
  refine congrArg ((Nat.factorial (k + 2) : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun e _ => ?_)
  exact E.effWordBracket_eq_wordBracket G hd hpair (X ∘ e) (v ∘ e) (c ∘ e) h

/-- **The sum of the brackets commutes with the linear maps of the fields which preserve the propagator.** -/
theorem JetEmbedding.eta_equivariant (G : PairingData ι H T)
    (E : JetEmbedding G.odd G.odd H) (hd : 0 < H + T) (hG : G.fields.Compatible)
    (hpair : ∀ i j, E.effPair G rfl i j = MvPolynomial.C (G.pair i j))
    (P : Parameters R) (g : G.SpaceAt P (H + T)) :
    (G.eta hd hG P (E.actSpace G P g)).val = (E.inMap.rTensor R) (G.eta hd hG P g).val := by
  obtain ⟨β, _, X, v, c, hp, hc, ht, hpres⟩ :=
    G.coupling_presentation P.parity P.ideal (H + T) P.invol P.stable g.prop
  have hpres_triv : (trivialPairing G.odd H T).present X c = g.val := hpres
  have he : (E.inMap.rTensor R) ((trivialPairing G.odd H T).present X c) =
      (E.actSpace G P g).val := by
    rw [hpres_triv]; rfl
  rw [E.eta_embedded_eq G hd hG P (E.actSpace G P g) X v c hp hc ht he,
    G.eta_eq hd hG P g X v c P.nil hp hc ht hpres]
  exact congrArg (E.inMap.rTensor R) (E.effFiniteEta_eq_finiteEta G hd hpair X v c P.hbar P.bound)

end LabelSymmetry

/-! ### Symmetries -/

section CombinedSymmetry

variable {ι R : Type} [Ring R] [Algebra ℂ R] {H : ℕ}

/-- **A symmetry**: a linear change of the coordinates and a linear map of the fields which preserves the propagator. -/
structure FieldSymmetry (G : PairingData ι H 0) where
  A : Matrix (Fin H) (Fin H) ℂ
  detUnit : IsUnit A.det
  E : JetEmbedding G.odd G.odd H
  pair_pres : ∀ i j, E.effPair G rfl i j = MvPolynomial.C (G.pair i j)

/-- The action of a symmetry on local functionals. -/
def FieldSymmetry.symIn {G : PairingData ι H 0} (S : FieldSymmetry G) :
    In G.odd H →ₗ[ℂ] In G.odd H :=
  (glIn G.odd S.A).comp S.E.inMap

/-- The action on couplings. -/
def FieldSymmetry.actSpace {G : PairingData ι H 0} (S : FieldSymmetry G)
    (P : Parameters R) (φ : R →ₐ[ℂ] R)
    (hφ_ideal : ∀ r ∈ P.ideal, φ r ∈ P.ideal)
    (hφ_par : ∀ r, P.parity (φ r) = φ (P.parity r))
    {d : ℕ} (g : G.SpaceAt P d) : G.SpaceAt P d :=
  glActSpace G S.A P φ hφ_ideal hφ_par (S.E.actSpace G P g)

theorem FieldSymmetry.actSpace_val {G : PairingData ι H 0} (S : FieldSymmetry G)
    (P : Parameters R) (φ : R →ₐ[ℂ] R)
    (hφ_ideal : ∀ r ∈ P.ideal, φ r ∈ P.ideal)
    (hφ_par : ∀ r, P.parity (φ r) = φ (P.parity r))
    {d : ℕ} (g : G.SpaceAt P d) :
    (S.actSpace P φ hφ_ideal hφ_par g).val =
      TensorProduct.map S.symIn φ.toLinearMap g.val := by
  change TensorProduct.map (glIn G.odd S.A) φ.toLinearMap ((S.E.inMap.rTensor R) g.val) = _
  rw [← LinearMap.comp_apply, show (S.E.inMap.rTensor R) = TensorProduct.map S.E.inMap LinearMap.id from rfl,
    ← TensorProduct.map_comp, LinearMap.comp_id]
  rfl

/-- **The sum of the brackets commutes with symmetries**, if the loop parameter is multiplied by `(det A)⁻¹`. -/
theorem FieldSymmetry.eta_sym {G : PairingData ι H 0} (S : FieldSymmetry G)
    (hd : 0 < H + 0) (hG : G.fields.Compatible) (P : Parameters R) (φ : R →ₐ[ℂ] R)
    (hφ_ideal : ∀ r ∈ P.ideal, φ r ∈ P.ideal)
    (hφ_par : ∀ r, P.parity (φ r) = φ (P.parity r))
    (hφ_hbar : φ P.hbar = (S.detUnit.unit⁻¹ : ℂ) • P.hbar)
    (g : G.SpaceAt P (H + 0)) :
    (G.eta hd hG P (S.actSpace P φ hφ_ideal hφ_par g)).val =
      TensorProduct.map S.symIn φ.toLinearMap (G.eta hd hG P g).val := by
  rw [FieldSymmetry.actSpace,
    eta_gl G hd hG P S.A S.detUnit φ hφ_ideal hφ_par hφ_hbar (S.E.actSpace G P g),
    S.E.eta_equivariant G hd hG S.pair_pres P g]
  rw [← LinearMap.comp_apply, show (S.E.inMap.rTensor R) = TensorProduct.map S.E.inMap LinearMap.id from rfl,
    ← TensorProduct.map_comp, LinearMap.comp_id]
  rfl

/-- The sum of the brackets of an invariant coupling is invariant. -/
theorem FieldSymmetry.eta_invariant {G : PairingData ι H 0} (S : FieldSymmetry G)
    (hd : 0 < H + 0) (hG : G.fields.Compatible) (P : Parameters R) (φ : R →ₐ[ℂ] R)
    (hφ_ideal : ∀ r ∈ P.ideal, φ r ∈ P.ideal)
    (hφ_par : ∀ r, P.parity (φ r) = φ (P.parity r))
    (hφ_hbar : φ P.hbar = (S.detUnit.unit⁻¹ : ℂ) • P.hbar)
    (g : G.SpaceAt P (H + 0))
    (hinv : TensorProduct.map S.symIn φ.toLinearMap g.val = g.val) :
    TensorProduct.map S.symIn φ.toLinearMap (G.eta hd hG P g).val = (G.eta hd hG P g).val := by
  rw [← S.eta_sym hd hG P φ hφ_ideal hφ_par hφ_hbar g]
  congr 2
  exact Subtype.ext ((S.actSpace_val P φ hφ_ideal hφ_par g).trans hinv)

end CombinedSymmetry

end HTProof.Pairing
end

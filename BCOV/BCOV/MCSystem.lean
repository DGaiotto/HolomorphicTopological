module

public import HTProof.Fields.Embeddings.Differential
public import BCOV.TDiv

/-!
# The master operator

`bcovMCSystem A` consists of the doubled theory, of the embedding of the functionals of BCOV theory with holomorphic Chern–Simons theory for
the gauge algebra `A`, and of the differential `D_{t∂}`. The master operator is `etaTot g = D_{t∂} g + η g`. Here `η g` is the sum of the
brackets (`PairingData.eta`), that is of the integrals of all Laman graphs with any number of loops.

* The brackets preserve the functionals of BCOV theory (`bcov_eta_closed`).
* The master operator satisfies the Bianchi identity (`bcov_bianchi`), and it is natural in the parameters (`bcov_etaTot_natural`).
* `glKKBCOVMCSystem K` is the theory for `gl(K|K)`, and `closedBCOVMCSystem` the theory of the closed fields alone.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing HTProof.Pairing.Operator TensorProduct
open scoped Classical

/-- The dimension is positive. -/
theorem bcov_dim_pos : 0 < 3 + 0 := by decide

/-- **BCOV theory on** `ℂ³` **with holomorphic Chern–Simons theory** for the gauge algebra `A`, as a Maurer–Cartan system with the differential
`D_{t∂}`. -/
def bcovMCSystem (A : TracedSuperAlg) :
    ShiftedMCSystem (doubledPairing A) bcov_dim_pos (doubledPairing_compatible A) :=
  (bcovEmbedding A).toShiftedMCSystem
    (doubledPairing A) bcov_dim_pos (doubledPairing_compatible A)
    (bcovProjIn A) (bcovProjIn_comp_inMap A) (bcovProjIn_reflect A)
    (tDivCoeff A) (tDivCoeff_parity_flip A) (tDivIn_sq_zero A)
    (tDiv_annihilates_effPair A)

/-- The theory of the closed fields alone. -/
def closedBCOVMCSystem :
    ShiftedMCSystem (doubledPairing TracedSuperAlg.zero) bcov_dim_pos
      (doubledPairing_compatible TracedSuperAlg.zero) :=
  bcovMCSystem TracedSuperAlg.zero

/-- The theory for `gl(1|1)`. -/
def gl11BCOVMCSystem :
    ShiftedMCSystem (doubledPairing (TracedSuperAlg.glSuper 1)) bcov_dim_pos
      (doubledPairing_compatible (TracedSuperAlg.glSuper 1)) :=
  bcovMCSystem (TracedSuperAlg.glSuper 1)

/-- The theory for `gl(K|K)`. -/
def glKKBCOVMCSystem (K : ℕ) :
    ShiftedMCSystem (doubledPairing (TracedSuperAlg.glSuper K)) bcov_dim_pos
      (doubledPairing_compatible (TracedSuperAlg.glSuper K)) :=
  bcovMCSystem (TracedSuperAlg.glSuper K)

section Properties

variable (A : TracedSuperAlg) {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]

/-- The differential of the system acts on the embedded functionals as `D_{t∂}`. -/
theorem bcovMCSystem_D_inMap (x : In (bcovOdd A) 3) :
    (bcovMCSystem A).D ((bcovEmbedding A).inMap x) = (bcovEmbedding A).inMap (tDivIn A x) := by
  change (bcovEmbedding A).inMap
      ((OddJetDeriv.ofCoeff (tDivCoeff A) (tDivCoeff_parity_flip A)).toIn
        (bcovProjIn A ((bcovEmbedding A).inMap x))) = _
  rw [bcovProjIn_comp_inMap A]
  rfl

/-- The brackets preserve the functionals of BCOV theory. -/
theorem bcov_eta_closed (P : Parameters R) (g : (doubledPairing A).SpaceAt P (3 + 0))
    (hg : (bcovMCSystem A).InSub R g.val) :
    (bcovMCSystem A).InSub R ((doubledPairing A).eta bcov_dim_pos
      (doubledPairing_compatible A) P g).val :=
  (bcovMCSystem A).eta_closed P g hg

/-- The differential is a derivation of the brackets. -/
theorem bcov_D_eta_compat (P : Parameters R) (g : (doubledPairing A).SpaceAt P (3 + 0))
    (hg : (bcovMCSystem A).InSub R g.val) :
    (bcovMCSystem A).DR R ((doubledPairing A).eta bcov_dim_pos
        (doubledPairing_compatible A) P g).val +
      (doubledPairing A).differential bcov_dim_pos (doubledPairing_compatible A) g
        ((bcovMCSystem A).DR R g.val) = 0 :=
  (bcovMCSystem A).D_eta_compat P g hg

/-- **The Bianchi identity**: the linear part of the master operator at `g` annihilates its value at `g`. -/
theorem bcov_bianchi (P : Parameters R) (g : (doubledPairing A).SpaceAt P (3 + 0))
    (hg : (bcovMCSystem A).InSub R g.val) :
    (bcovMCSystem A).diffTot P g ((bcovMCSystem A).etaTot P g).val = 0 :=
  (bcovMCSystem A).bianchi P g hg

/-- The master operator is natural in the ring of parameters. -/
theorem bcov_etaTot_natural (P : Parameters R) (Q : Parameters S) (φ : R →ₐ[ℂ] S)
    (hi : ∀ r ∈ P.ideal, φ r ∈ Q.ideal)
    (ht : ∀ r, Q.parity (φ r) = φ (P.parity r))
    (hh : φ P.hbar = Q.hbar)
    (g : (doubledPairing A).SpaceAt P (3 + 0)) :
    (doubledPairing A).mapCoupling P Q φ hi ht ((bcovMCSystem A).etaTot P g) =
      (bcovMCSystem A).etaTot Q ((doubledPairing A).mapCoupling P Q φ hi ht g) :=
  (bcovMCSystem A).etaTot_natural P Q φ hi ht hh g

/-- The change of the master operator to first order. -/
theorem bcov_etaTot_perturb (P : Parameters R) (g : (doubledPairing A).SpaceAt P (3 + 0))
    (J : Infinitesimals P) (x : (doubledPairing A).Direction J (3 + 0)) :
    ((bcovMCSystem A).etaTot P ((doubledPairing A).perturb g J x)).val =
      ((bcovMCSystem A).etaTot P g).val + ((bcovMCSystem A).linTot P g J x).val :=
  (bcovMCSystem A).etaTot_perturb P g J x

/-- A solution modulo an ideal of square zero extends if and only if the value of the master operator is in the image of its linear part. -/
theorem bcov_exists_lift_iff (P : Parameters R) (g : (doubledPairing A).SpaceAt P (3 + 0))
    (J : Infinitesimals P)
    (hobs : ((bcovMCSystem A).etaTot P g).val ∈
      couplings P.parity (doubledPairing A).odd 3 J.ideal (3 + 0 + 1)) :
    (∃ x : (doubledPairing A).Direction J (3 + 0),
        (bcovMCSystem A).etaTot P ((doubledPairing A).perturb g J x) = 0) ↔
      (⟨((bcovMCSystem A).etaTot P g).val, hobs⟩ :
          (doubledPairing A).Direction J (3 + 0 + 1)) ∈
        LinearMap.range ((bcovMCSystem A).linTot P g J) :=
  (bcovMCSystem A).exists_lift_iff P g J hobs

/-- The difference of two such extensions is in the kernel of the linear part. -/
theorem bcov_lift_diff_mem_ker (P : Parameters R) (g : (doubledPairing A).SpaceAt P (3 + 0))
    (J : Infinitesimals P) {x y : (doubledPairing A).Direction J (3 + 0)}
    (hx : (bcovMCSystem A).etaTot P ((doubledPairing A).perturb g J x) = 0)
    (hy : (bcovMCSystem A).etaTot P ((doubledPairing A).perturb g J y) = 0) :
    x - y ∈ LinearMap.ker ((bcovMCSystem A).linTot P g J) :=
  (bcovMCSystem A).lift_diff_mem_ker P g J hx hy

end Properties

end BCOV
end

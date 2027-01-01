module

public import HTProof.Fields.Embeddings.Derivations

/-!
# Linear maps of the fields with derivatives

Layer F. A `JetEmbedding` maps each field of one theory to a linear combination of derivatives of the fields of another theory. It gives a
homomorphism of the algebras (`JetEmbedding.algMap`) and a map of the local functionals (`JetEmbedding.inMap`).

The propagator of the second theory gives for each two fields of the first one a polynomial in the derivatives (`JetEmbedding.effPair`). In this
way one obtains theories whose propagators contain derivatives of the basic propagator.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator MvPolynomial TensorProduct

open scoped Classical

section JetEmbedding

variable {ι₁ ι₂ : Type} {odd₁ : ι₁ → Bool} {odd₂ : ι₂ → Bool} {H T : ℕ}

/-- **A linear map of fields**, which sends each field to a combination of derivatives of other fields and preserves the parity. -/
structure JetEmbedding (odd₁ : ι₁ → Bool) (odd₂ : ι₂ → Bool) (H : ℕ) where
  coeff : ι₁ → ι₂ →₀ MvPolynomial (Fin H) ℂ
  parity_eq : ∀ i α, coeff i α ≠ 0 → odd₂ α = odd₁ i

namespace JetEmbedding

variable (E : JetEmbedding odd₁ odd₂ H)

/-- The image of a field. -/
def genImg (i : ι₁) : Alg odd₂ H :=
  (E.coeff i).sum fun α P => polyDeriv odd₂ P (jet odd₂ α 0)

theorem genImg_reflect (i : ι₁) :
    reflectFields odd₂ H (E.genImg i) = fieldSign odd₁ i • E.genImg i := by
  unfold genImg
  rw [Finsupp.sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [polyDeriv_reflect, reflect_jet, map_smul, fieldSign, fieldSign,
    E.parity_eq i α (Finsupp.mem_support_iff.mp hα)]

theorem genImg_constant (i : ι₁) : constant odd₂ H (E.genImg i) = 0 := by
  unfold genImg
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun α _ => polyDeriv_constant odd₂ _ (constant_jet odd₂ α 0)

/-- The image of the derivative `∂^p φ_i` of a field. -/
def jetImg (i : ι₁) (p : Fin H → ℕ) : Alg odd₂ H :=
  polyDeriv odd₂ (orders p) (E.genImg i)

theorem jetImg_reflect (i : ι₁) (p : Fin H → ℕ) :
    reflectFields odd₂ H (E.jetImg i p) = fieldSign odd₁ i • E.jetImg i p := by
  rw [jetImg, polyDeriv_reflect, E.genImg_reflect, map_smul]

/-- The homomorphism of the algebras of polynomials. -/
def algMap : Alg odd₁ H →ₐ[ℂ] Alg odd₂ H :=
  lift odd₁ E.jetImg (by
    intro i j p q
    have hi := E.jetImg_reflect i p
    have hj := E.jetImg_reflect j q
    have h := alg_supercommute (a := odd₁ i) (b := odd₁ j)
      (by cases h1 : odd₁ i <;> simpa [fieldSign, h1] using hi)
      (by cases h2 : odd₁ j <;> simpa [fieldSign, h2] using hj)
    simpa [exchange] using h)

theorem algMap_jet (i : ι₁) (p : Fin H → ℕ) :
    E.algMap (jet odd₁ i p) = E.jetImg i p :=
  lift_jet _ _ _ i p

theorem algMap_jet_zero (i : ι₁) :
    E.algMap (jet odd₁ i 0) = E.genImg i := by
  rw [algMap_jet, jetImg]
  simp [orders, polyDeriv]

theorem algMap_deriv (a : Fin H) (x : Alg odd₁ H) :
    E.algMap ((derivatives odd₁ H).D a x) = (derivatives odd₂ H).D a (E.algMap x) := by
  induction x using Operator.induction odd₁ with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i p =>
    rw [step, E.algMap_jet, E.algMap_jet, jetImg, jetImg, ← polyDeriv_X odd₂ a,
      ← mul_apply_eq_comp, ← map_mul]
    have hmp : MvPolynomial.X a * orders p = orders (p + Pi.single a 1) := by
      unfold orders
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), ← mul_assoc]
      congr 1
      · simp [pow_succ']
      · refine Finset.prod_congr rfl fun b hb => ?_
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        simp [hba]
    rw [hmp]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, map_mul, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem algMap_reflect (x : Alg odd₁ H) :
    reflectFields odd₂ H (E.algMap x) = E.algMap (reflectFields odd₁ H x) := by
  induction x using Operator.induction odd₁ with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p => rw [E.algMap_jet, E.jetImg_reflect, reflect_jet, map_smul, E.algMap_jet]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem algMap_constant (x : Alg odd₁ H) :
    constant odd₂ H (E.algMap x) = constant odd₁ H x := by
  induction x using Operator.induction odd₁ with
  | c z => simp [AlgHom.commutes]
  | j i p =>
    rw [E.algMap_jet, jetImg, constant_jet, polyDeriv_constant odd₂ _ (E.genImg_constant i)]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The map of elements without constant term. -/
def opMap : Op odd₁ H →ₗ[ℂ] Op odd₂ H :=
  LinearMap.codRestrict (positive odd₂ H) (E.algMap.toLinearMap.comp (positive odd₁ H).subtype)
    (fun x => by
      change constant odd₂ H (E.algMap x.val) = 0
      rw [E.algMap_constant]
      exact x.prop)

/-- The map of local functionals. -/
def inMap : In odd₁ H →ₗ[ℂ] In odd₂ H :=
  (totalsOp odd₁ H).mapQ (totalsOp odd₂ H) E.opMap (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : E.opMap (partialOp odd₁ a x) = partialOp odd₂ a (E.opMap x) := by
      apply Subtype.ext
      exact E.algMap_deriv a x.val
    rw [h]
    exact Submodule.mem_iSup_of_mem a ⟨E.opMap x, rfl⟩)

theorem inMap_mk (x : Op odd₁ H) :
    E.inMap ((totalsOp odd₁ H).mkQ x) = (totalsOp odd₂ H).mkQ (E.opMap x) := rfl

theorem inMap_reflect (x : In odd₁ H) :
    reflectIn odd₂ H (E.inMap x) = E.inMap (reflectIn odd₁ H x) := by
  obtain ⟨y, rfl⟩ := (totalsOp odd₁ H).mkQ_surjective x
  rw [inMap_mk, reflectIn_mk, reflectIn_mk, inMap_mk]
  congr 1
  apply Subtype.ext
  change (remove odd₂ H (reflectFields odd₂ H (E.algMap y.val))).val =
    E.algMap (remove odd₁ H (reflectFields odd₁ H y.val)).val
  rw [remove_val, remove_val, map_sub, AlgHom.commutes, E.algMap_reflect, E.algMap_constant]

/-- **The polynomial propagator** of two fields: the contraction of their images. The momentum is `+X` at the first field and `-X` at the
second one. -/
def effPair (G : PairingData ι₂ H T) (_hodd : G.odd = odd₂) (i j : ι₁) :
    MvPolynomial (Fin H) ℂ :=
  (E.coeff i).sum fun α P =>
    (E.coeff j).sum fun β Q =>
      G.pair α β • (P * substNeg H Q)

/-- The derivation with these coefficients annihilates the polynomial propagator at both ends. -/
def AnnihilatesEffPair (G : PairingData ι₂ H T) (hodd : G.odd = odd₂)
    (dCoeff : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ) : Prop :=
  (∀ i j : ι₁, (dCoeff i).sum (fun k P => P * E.effPair G hodd k j) = 0) ∧
  (∀ i j : ι₁, (dCoeff j).sum (fun k Q => E.effPair G hodd i k * substNeg H Q) = 0)

end JetEmbedding

end JetEmbedding

end HTProof.Pairing
end

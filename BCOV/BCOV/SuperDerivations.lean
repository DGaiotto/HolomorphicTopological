module

public import HTProof.Fields.Embeddings.Maps

/-!
# Derivations of the algebra of operators

An even or odd derivation of the algebra `Alg odd H`, that is of the polynomials in fields and their derivatives, is determined by its
values on the letters. `superDerivAlg` is the derivation of `HTProof.Fields.OperatorDerivations` with the parity as a value of `Bool`.

An example is the partial derivative `diffJet odd H i q` in the letter `∂^q φ_i`. Two of them commute up to the sign of the letters
(`diffJet_comm_super`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing HTProof.Pairing.Operator
open scoped Classical

section GeneralSuperDeriv

variable {ι : Type} {odd : ι → Bool} {H : ℕ}

/-- The identity for even derivations, and the sign of the parity for odd ones. -/
def parityTwist (isOdd : Bool) (x : Alg odd H) : Alg odd H :=
  if isOdd = true then reflectFields odd H x else x

@[simp] theorem parityTwist_zero (isOdd : Bool) :
    parityTwist (odd := odd) (H := H) isOdd 0 = 0 := by
  unfold parityTwist; split_ifs <;> simp

theorem parityTwist_mul (isOdd : Bool) (x y : Alg odd H) :
    parityTwist isOdd (x * y) = parityTwist isOdd x * parityTwist isOdd y := by
  unfold parityTwist; split_ifs <;> simp [map_mul]

theorem parityTwist_jet (isOdd : Bool) (i : ι) (p : Fin H → ℕ) :
    parityTwist (odd := odd) (H := H) isOdd (jet odd i p) =
      (if isOdd = true then fieldSign odd i else 1) • jet odd i p := by
  unfold parityTwist
  split_ifs
  · exact reflect_jet odd i p
  · simp

theorem parityTwist_eq (isOdd : Bool) (x : Alg odd H) :
    parityTwist isOdd x = twist odd isOdd.toNat x := by
  cases isOdd
  · exact (twist_zero odd x).symm
  · exact (twist_odd odd odd_one x).symm

theorem superDeriv_homogeneous (isOdd : Bool) {g : ι → (Fin H → ℕ) → Alg odd H}
    (hpar : ∀ i p, reflectFields odd H (g i p) =
      (if isOdd = true then -fieldSign odd i else fieldSign odd i) • g i p)
    (i : ι) (p : Fin H → ℕ) : Homogeneous odd ((odd i).toNat + isOdd.toNat) (g i p) := by
  rw [Homogeneous, hpar, fieldSign_eq]
  cases isOdd <;> simp [pow_succ]

/-- **The derivation with given values** `g` **on the letters.** -/
def superDerivAlg (isOdd : Bool) (g : ι → (Fin H → ℕ) → Alg odd H)
    (hpar : ∀ i p, reflectFields odd H (g i p) =
      (if isOdd = true then -fieldSign odd i else fieldSign odd i) • g i p) :
    Alg odd H →ₗ[ℂ] Alg odd H :=
  derivation odd isOdd.toNat g (superDeriv_homogeneous isOdd hpar)

theorem superDerivAlg_jet (isOdd : Bool) (g : ι → (Fin H → ℕ) → Alg odd H)
    (hpar : ∀ i p, reflectFields odd H (g i p) =
      (if isOdd = true then -fieldSign odd i else fieldSign odd i) • g i p)
    (i : ι) (p : Fin H → ℕ) :
    superDerivAlg isOdd g hpar (jet odd i p) = g i p :=
  derivation_jet odd _ g _ i p

theorem superDerivAlg_scalar (isOdd : Bool) (g : ι → (Fin H → ℕ) → Alg odd H)
    (hpar : ∀ i p, reflectFields odd H (g i p) =
      (if isOdd = true then -fieldSign odd i else fieldSign odd i) • g i p)
    (z : ℂ) :
    superDerivAlg isOdd g hpar (algebraMap ℂ (Alg odd H) z) = 0 :=
  derivation_scalar odd _ g _ z

theorem superDerivAlg_one (isOdd : Bool) (g : ι → (Fin H → ℕ) → Alg odd H)
    (hpar : ∀ i p, reflectFields odd H (g i p) =
      (if isOdd = true then -fieldSign odd i else fieldSign odd i) • g i p) :
    superDerivAlg isOdd g hpar 1 = 0 := by
  have h := superDerivAlg_scalar isOdd g hpar 1
  rwa [map_one] at h

/-- The Leibniz rule. -/
theorem superDerivAlg_mul (isOdd : Bool) (g : ι → (Fin H → ℕ) → Alg odd H)
    (hpar : ∀ i p, reflectFields odd H (g i p) =
      (if isOdd = true then -fieldSign odd i else fieldSign odd i) • g i p)
    (x y : Alg odd H) :
    superDerivAlg isOdd g hpar (x * y) =
      superDerivAlg isOdd g hpar x * y +
        parityTwist isOdd x * superDerivAlg isOdd g hpar y := by
  rw [superDerivAlg, derivation_mul, parityTwist_eq]

theorem superDerivAlg_reflect (isOdd : Bool) (g : ι → (Fin H → ℕ) → Alg odd H)
    (hpar : ∀ i p, reflectFields odd H (g i p) =
      (if isOdd = true then -fieldSign odd i else fieldSign odd i) • g i p)
    (x : Alg odd H) :
    reflectFields odd H (superDerivAlg isOdd g hpar x) =
      (if isOdd = true then (-1 : ℂ) else 1) •
        superDerivAlg isOdd g hpar (reflectFields odd H x) := by
  rw [superDerivAlg, reflect_derivation]
  cases isOdd <;> simp

/-- The partial derivative in the letter `∂^q φ_i`. -/
def diffJet (odd : ι → Bool) (H : ℕ) (i : ι) (q : Fin H → ℕ) :
    Alg odd H →ₗ[ℂ] Alg odd H :=
  superDerivAlg (odd i)
    (fun i' q' => if i' = i ∧ q' = q then 1 else 0)
    (by
      intro i' q'
      by_cases h : i' = i ∧ q' = q
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, map_one]
        cases hi : odd i' <;> simp [fieldSign, hi]
      · simp [h])

theorem diffJet_jet (i i' : ι) (q q' : Fin H → ℕ) :
    diffJet odd H i q (jet odd i' q') = if i' = i ∧ q' = q then 1 else 0 :=
  superDerivAlg_jet _ _ _ i' q'

theorem diffJet_scalar (i : ι) (q : Fin H → ℕ) (z : ℂ) :
    diffJet odd H i q (algebraMap ℂ (Alg odd H) z) = 0 :=
  superDerivAlg_scalar _ _ _ z

theorem diffJet_one (i : ι) (q : Fin H → ℕ) :
    diffJet odd H i q 1 = 0 :=
  superDerivAlg_one _ _ _

theorem diffJet_mul (i : ι) (q : Fin H → ℕ) (x y : Alg odd H) :
    diffJet odd H i q (x * y) =
      diffJet odd H i q x * y + parityTwist (odd i) x * diffJet odd H i q y :=
  superDerivAlg_mul _ _ _ x y

theorem diffJet_reflect (i : ι) (q : Fin H → ℕ) (x : Alg odd H) :
    reflectFields odd H (diffJet odd H i q x) =
      (if odd i = true then (-1 : ℂ) else 1) • diffJet odd H i q (reflectFields odd H x) :=
  superDerivAlg_reflect _ _ _ x

end GeneralSuperDeriv

section PermutationTraces

/-! ### Partial derivatives supercommute -/

theorem diffJet_comm_super {ι : Type} {odd : ι → Bool} {H : ℕ}
    (i₁ i₂ : ι) (q₁ q₂ : Fin H → ℕ) (x : Alg odd H) :
    diffJet odd H i₁ q₁ (diffJet odd H i₂ q₂ x) =
      exchange odd i₁ i₂ • diffJet odd H i₂ q₂ (diffJet odd H i₁ q₁ x) := by
  induction x using Operator.induction odd with
  | c z => simp [diffJet_scalar]
  | j i q =>
    rw [diffJet_jet, diffJet_jet]
    split_ifs <;> simp [diffJet_one]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, smul_add]
  | mul a b ha hb =>
    have htw : ∀ (k₁ k₂ : ι) (r : Fin H → ℕ) (u : Alg odd H),
        parityTwist (odd k₁) (diffJet odd H k₂ r u) =
          exchange odd k₁ k₂ • diffJet odd H k₂ r (parityTwist (odd k₁) u) := by
      intro k₁ k₂ r u
      unfold parityTwist exchange
      by_cases h1 : odd k₁ = true <;> by_cases h2 : odd k₂ = true <;>
        simp [h1, h2, diffJet_reflect]
    have htw_comm : parityTwist (odd i₁) (parityTwist (odd i₂) a) =
        parityTwist (odd i₂) (parityTwist (odd i₁) a) := by
      unfold parityTwist; split_ifs <;> rfl
    have hex_symm : exchange odd i₂ i₁ = exchange odd i₁ i₂ := by
      unfold exchange; cases odd i₁ <;> cases odd i₂ <;> rfl
    have hex_sq : exchange odd i₁ i₂ * exchange odd i₁ i₂ = 1 := by
      unfold exchange; cases odd i₁ <;> cases odd i₂ <;> norm_num
    rw [diffJet_mul, diffJet_mul, map_add, map_add, diffJet_mul, diffJet_mul,
      diffJet_mul, diffJet_mul, ha, hb, htw, htw, htw_comm, hex_symm]
    simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hex_sq, one_smul]
    abel

end PermutationTraces

end BCOV
end

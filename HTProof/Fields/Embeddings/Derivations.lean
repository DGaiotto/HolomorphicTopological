module

public import HTProof.Fields.Embeddings.Derivatives

/-!
# Odd derivations which are linear in the fields

Layer F. An `OddJetDeriv` is an odd derivation of the algebra of the polynomials in the fields and their derivatives, which commutes with the
derivatives `∂_a`. It is given by its values on the fields (`OddJetDeriv.gen`), which have no constant term. It also acts on local functionals
(`OddJetDeriv.toIn`). Its square is zero if this is true on the fields (`OddJetDeriv.toAlg_sq_eq_zero`, `OddJetDeriv.toIn_sq_eq_zero`).

This is a special case of the graded derivations in `HTProof.Fields.OperatorDerivations`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator MvPolynomial TensorProduct

open scoped Classical

variable {ι : Type} {odd : ι → Bool} {H : ℕ}

/-- **An odd derivation which commutes with the derivatives**, given by its values on the fields. -/
structure OddJetDeriv (odd : ι → Bool) (H : ℕ) where
  gen : ι → Alg odd H
  const_zero : ∀ i, constant odd H (gen i) = 0
  parity_flip : ∀ i, reflectFields odd H (gen i) = (-fieldSign odd i) • gen i

namespace OddJetDeriv

variable (D : OddJetDeriv odd H)

/-- The value on the derivative `∂^p φ_i` of a field. -/
def onJet (i : ι) (p : Fin H → ℕ) : Alg odd H :=
  polyDeriv odd (orders p) (D.gen i)

theorem onJet_zero (i : ι) : D.onJet i 0 = D.gen i := by
  simp [onJet, orders, polyDeriv]

theorem onJet_reflect (i : ι) (p : Fin H → ℕ) :
    reflectFields odd H (D.onJet i p) = (-fieldSign odd i) • D.onJet i p := by
  rw [onJet, polyDeriv_reflect, D.parity_flip, map_smul]

theorem onJet_constant (i : ι) (p : Fin H → ℕ) :
    constant odd H (D.onJet i p) = 0 :=
  polyDeriv_constant odd _ (D.const_zero i)

theorem onJet_homogeneous (i : ι) (p : Fin H → ℕ) :
    Homogeneous odd ((odd i).toNat + 1) (D.onJet i p) := by
  rw [Homogeneous, onJet_reflect, fieldSign_eq, pow_succ, mul_neg_one]

/-- The derivation of the algebra of polynomials. -/
def toAlg : Alg odd H →ₗ[ℂ] Alg odd H := derivation odd 1 D.onJet D.onJet_homogeneous

theorem toAlg_jet (i : ι) (p : Fin H → ℕ) : D.toAlg (jet odd i p) = D.onJet i p :=
  derivation_jet odd 1 D.onJet D.onJet_homogeneous i p

theorem toAlg_jet_zero (i : ι) : D.toAlg (jet odd i 0) = D.gen i := by
  rw [toAlg_jet, onJet_zero]

theorem toAlg_scalar (z : ℂ) : D.toAlg (algebraMap ℂ (Alg odd H) z) = 0 :=
  derivation_scalar odd 1 D.onJet D.onJet_homogeneous z

/-- The Leibniz rule. -/
theorem toAlg_mul (x y : Alg odd H) :
    D.toAlg (x * y) = D.toAlg x * y + reflectFields odd H x * D.toAlg y := by
  rw [toAlg, derivation_mul, twist_odd odd odd_one]

theorem toAlg_deriv (a : Fin H) (x : Alg odd H) :
    D.toAlg ((derivatives odd H).D a x) = (derivatives odd H).D a (D.toAlg x) :=
  derivation_derivative odd 1 D.onJet D.onJet_homogeneous (fun i p a => by
    rw [onJet, orders_add_single, map_mul, mul_apply_eq_comp, polyDeriv_X, onJet]) a x

theorem toAlg_polyDeriv (P : MvPolynomial (Fin H) ℂ) (x : Alg odd H) :
    D.toAlg (polyDeriv odd P x) = polyDeriv odd P (D.toAlg x) := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C c => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P a hP =>
    simp only [map_mul, mul_apply_eq_comp, polyDeriv_X]
    rw [hP, D.toAlg_deriv]

theorem toAlg_reflect (x : Alg odd H) :
    reflectFields odd H (D.toAlg x) = -D.toAlg (reflectFields odd H x) := by
  rw [toAlg, reflect_derivation, pow_one, neg_one_smul]

theorem toAlg_constant (x : Alg odd H) : constant odd H (D.toAlg x) = 0 := by
  induction x using Operator.induction odd with
  | c z => rw [D.toAlg_scalar, map_zero]
  | j i p => rw [D.toAlg_jet, D.onJet_constant]
  | mul x y hx hy =>
    rw [D.toAlg_mul, map_add, map_mul, map_mul, hx, hy, zero_mul, mul_zero, add_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The derivation squares to zero if this is so on the fields. -/
theorem toAlg_sq_eq_zero (hsq : ∀ i, D.toAlg (D.gen i) = 0) (x : Alg odd H) :
    D.toAlg (D.toAlg x) = 0 :=
  derivation_square odd 1 D.onJet D.onJet_homogeneous odd_one (fun i p => by
    change D.toAlg (D.onJet i p) = 0
    rw [onJet, D.toAlg_polyDeriv, hsq i, map_zero]) x

/-- The derivation on elements without constant term. -/
def toOp : Op odd H →ₗ[ℂ] Op odd H :=
  LinearMap.codRestrict (positive odd H) (D.toAlg.comp (positive odd H).subtype)
    (fun x => D.toAlg_constant x.val)

theorem toOp_remove (x : Alg odd H) :
    D.toOp (remove odd H x) = remove odd H (D.toAlg x) := by
  apply Subtype.ext
  change D.toAlg (remove odd H x).val = (remove odd H (D.toAlg x)).val
  rw [remove_val, remove_val, map_sub, D.toAlg_scalar, sub_zero, D.toAlg_constant, map_zero, sub_zero]

/-- The derivation on local functionals. -/
def toIn : In odd H →ₗ[ℂ] In odd H :=
  (totalsOp odd H).mapQ (totalsOp odd H) D.toOp (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : D.toOp (partialOp odd a x) = partialOp odd a (D.toOp x) := by
      apply Subtype.ext
      exact D.toAlg_deriv a x.val
    rw [h]
    exact Submodule.mem_iSup_of_mem a ⟨D.toOp x, rfl⟩)

theorem toIn_mk (x : Op odd H) :
    D.toIn ((totalsOp odd H).mkQ x) = (totalsOp odd H).mkQ (D.toOp x) := rfl

theorem toIn_reflect (x : In odd H) :
    reflectIn odd H (D.toIn x) = -D.toIn (reflectIn odd H x) := by
  obtain ⟨y, rfl⟩ := (totalsOp odd H).mkQ_surjective x
  rw [toIn_mk, reflectIn_mk, reflectIn_mk, toIn_mk, ← map_neg]
  congr 1
  apply Subtype.ext
  change (remove odd H (reflectFields odd H (D.toAlg y.val))).val =
    -(D.toAlg (remove odd H (reflectFields odd H y.val)).val)
  rw [remove_val, remove_val, D.toAlg_reflect, map_neg, D.toAlg_constant, neg_zero, map_zero,
    sub_zero, map_sub, D.toAlg_scalar, sub_zero]

theorem toIn_sq_eq_zero (hsq : ∀ i, D.toAlg (D.gen i) = 0) (x : In odd H) :
    D.toIn (D.toIn x) = 0 := by
  obtain ⟨y, rfl⟩ := (totalsOp odd H).mkQ_surjective x
  rw [toIn_mk, toIn_mk]
  have h0 : D.toOp (D.toOp y) = 0 := Subtype.ext (D.toAlg_sq_eq_zero hsq y.val)
  rw [h0, map_zero]

end OddJetDeriv

theorem oddJetDeriv_toIn_algToIn (D : OddJetDeriv odd H) (x : Alg odd H) :
    D.toIn (algToIn odd H x) = algToIn odd H (D.toAlg x) :=
  congrArg (totalsOp odd H).mkQ (D.toOp_remove x)

end HTProof.Pairing
end

module

public import BCOV.Pairing
public import HTProof.Fields.Embeddings.Maps

/-!
# The fields of BCOV theory in the doubled theory

The functionals of the fields `μ_{I,k}` and `A_a` become functionals of the doubled theory (`BCOV.Pairing`) by

* `μ_{I, 0} ↦ α̃_I + ½ ∑_{a ∉ I} ε(a, I) ∂_a α_{I ∪ {a}}`,
* `μ_{I, k+1} ↦ μ_{I, k+1}`,
* `A_a ↦ A_a`.

If we set `α = 0`, we get a left inverse (`bcovProjAlg_comp_algMap`, `bcovProjIn_comp_inMap`). The contraction of two images gives the
propagators of BCOV theory: two closed fields without descendants have a propagator with one derivative (`bcov_effPair_closed_zero`), two
open fields have the inverse of the trace pairing (`bcov_effPair_open`), and the other propagators are zero.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing HTProof.Pairing.Operator MvPolynomial
open scoped Classical

variable (A : TracedSuperAlg)

/-- The coefficients of the embedding. -/
def bcovEmbedCoeff : BCOVField A → DoubledField A →₀ MvPolynomial (Fin 3) ℂ
  | .closed I 0 =>
      Finsupp.single (.alphaTilde I) 1 +
        ∑ a : Fin 3,
          Finsupp.single (.alpha (insert a I))
            (MvPolynomial.C ((2 : ℂ)⁻¹ * insertSign a I) * MvPolynomial.X a)
  | .closed I (k + 1) => Finsupp.single (.higher I k) 1
  | .openF a => Finsupp.single (.openF a) 1

theorem bcovEmbedCoeff_parity (i : BCOVField A) (α : DoubledField A)
    (h : bcovEmbedCoeff A i α ≠ 0) : doubledOdd A α = bcovOdd A i := by
  cases i with
  | closed I k =>
    cases k with
    | zero =>
      simp only [bcovEmbedCoeff, Finsupp.add_apply, Finsupp.finsetSum_apply] at h
      cases α with
      | alphaTilde J =>
        have hJ : J = I := by
          by_contra hne
          apply h
          simp [hne]
        subst hJ
        rfl
      | alpha J =>
        have hex : ∃ a : Fin 3,
            (Finsupp.single (DoubledField.alpha (insert a I) : DoubledField A)
              (MvPolynomial.C ((2 : ℂ)⁻¹ * insertSign a I) * MvPolynomial.X a)) (.alpha J) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply h
          simp only [hall, Finset.sum_const_zero, add_zero]
          simp
        obtain ⟨a, ha⟩ := hex
        have hJ : insert a I = J := by
          by_contra hne
          apply ha
          simp [hne]
        have haI : a ∉ I := by
          intro hmem
          apply ha
          simp [insertSign, hmem]
        subst hJ
        simp only [doubledOdd, bcovOdd, Finset.card_insert_of_notMem haI]
        have hmod : (I.card + 1 + 1) % 2 = I.card % 2 := by omega
        rw [hmod]
      | higher J k =>
        exfalso; apply h; simp
      | openF a =>
        exfalso; apply h; simp
    | succ k =>
      simp only [bcovEmbedCoeff, Finsupp.single_apply] at h
      split_ifs at h with heq
      · subst heq; rfl
      · exact (h rfl).elim
  | openF a =>
    simp only [bcovEmbedCoeff, Finsupp.single_apply] at h
    split_ifs at h with heq
    · subst heq; rfl
    · exact (h rfl).elim

/-- **The embedding** of the fields of BCOV theory with holomorphic Chern–Simons theory into the doubled theory. -/
def bcovEmbedding : JetEmbedding (bcovOdd A) (doubledOdd A) 3 where
  coeff := bcovEmbedCoeff A
  parity_eq := bcovEmbedCoeff_parity A

/-- The left inverse: `α ↦ 0`, and `α̃_I ↦ μ_{I,0}`. -/
def bcovProjAlg : Alg (doubledOdd A) 3 →ₐ[ℂ] Alg (bcovOdd A) 3 :=
  lift (doubledOdd A)
    (fun i p =>
      match i with
      | .alphaTilde I => jet (bcovOdd A) (.closed I 0) p
      | .alpha _ => 0
      | .higher I k => jet (bcovOdd A) (.closed I (k + 1)) p
      | .openF a => jet (bcovOdd A) (.openF a) p)
    (by
      intro i j p q
      cases i <;> cases j <;>
        first | (simp; done) | (rw [commute (bcovOdd A)]; rfl))

theorem bcovProjAlg_deriv (a : Fin 3) (x : Alg (doubledOdd A) 3) :
    bcovProjAlg A ((derivatives (doubledOdd A) 3).D a x) =
      (derivatives (bcovOdd A) 3).D a (bcovProjAlg A x) := by
  induction x using Operator.induction (doubledOdd A) with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i p =>
    rw [step]
    cases i <;> simp [bcovProjAlg, lift_jet, step]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, map_mul, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem bcovProjAlg_constant (x : Alg (doubledOdd A) 3) :
    constant (bcovOdd A) 3 (bcovProjAlg A x) = constant (doubledOdd A) 3 x := by
  induction x using Operator.induction (doubledOdd A) with
  | c z => simp [AlgHom.commutes]
  | j i p =>
    cases i <;> simp [bcovProjAlg, lift_jet, constant_jet]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem bcovProjAlg_polyDeriv (P : MvPolynomial (Fin 3) ℂ) (x : Alg (doubledOdd A) 3) :
    bcovProjAlg A (polyDeriv (doubledOdd A) P x) = polyDeriv (bcovOdd A) P (bcovProjAlg A x) := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C c => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P a hP =>
    simp only [map_mul, mul_apply_eq_comp, polyDeriv_X]
    rw [hP, bcovProjAlg_deriv]

private theorem finset_sum_finsupp_sum {α β γ M : Type*} [AddCommMonoid β] [AddCommMonoid M]
    (s : Finset γ) (f : γ → α →₀ β) (h : α → β → M)
    (h0 : ∀ a, h a 0 = 0) (hadd : ∀ a b₁ b₂, h a (b₁ + b₂) = h a b₁ + h a b₂) :
    (∑ c ∈ s, f c).sum h = ∑ c ∈ s, (f c).sum h := by
  induction s using Finset.induction_on with
  | empty => simp [Finsupp.sum_zero_index]
  | insert c s hc ih =>
    rw [Finset.sum_insert hc, Finsupp.sum_add_index' h0 hadd, ih, Finset.sum_insert hc]

/-- This homomorphism is a left inverse of the embedding. -/
theorem bcovProjAlg_comp_algMap (x : Alg (bcovOdd A) 3) :
    bcovProjAlg A ((bcovEmbedding A).algMap x) = x := by
  induction x using Operator.induction (bcovOdd A) with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, bcovProjAlg_polyDeriv]
    have hgen : bcovProjAlg A ((bcovEmbedding A).genImg i) = jet (bcovOdd A) i 0 := by
      unfold JetEmbedding.genImg bcovEmbedding
      cases i with
      | closed I k =>
        cases k with
        | zero =>
          dsimp only [bcovEmbedCoeff]
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add]),
            Finsupp.sum_single_index (by simp), map_add]
          have h1 : bcovProjAlg A (polyDeriv (doubledOdd A) 1 (jet (doubledOdd A) (.alphaTilde I) 0)) =
              jet (bcovOdd A) (.closed I 0) 0 := by
            rw [bcovProjAlg_polyDeriv, map_one, one_apply_eq_self]
            simp [bcovProjAlg, lift_jet]
          have h2 : bcovProjAlg A
              ((∑ a : Fin 3, Finsupp.single (DoubledField.alpha (insert a I) : DoubledField A)
                (MvPolynomial.C ((2 : ℂ)⁻¹ * insertSign a I) * MvPolynomial.X a)).sum
                fun α P => polyDeriv (doubledOdd A) P (jet (doubledOdd A) α 0)) = 0 := by
            rw [finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add]),
              map_sum]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [Finsupp.sum_single_index (by simp), bcovProjAlg_polyDeriv]
            have h0 : bcovProjAlg A (jet (doubledOdd A) (.alpha (insert a I)) 0) = 0 := by
              simp [bcovProjAlg, lift_jet]
            rw [h0, map_zero]
          rw [h1, h2, add_zero]
        | succ k =>
          dsimp only [bcovEmbedCoeff]
          rw [Finsupp.sum_single_index (by simp), bcovProjAlg_polyDeriv, map_one,
            one_apply_eq_self]
          simp [bcovProjAlg, lift_jet]
      | openF a =>
        dsimp only [bcovEmbedCoeff]
        rw [Finsupp.sum_single_index (by simp), bcovProjAlg_polyDeriv, map_one,
          one_apply_eq_self]
        simp [bcovProjAlg, lift_jet]
    rw [hgen, polyDeriv_orders_jet, zero_add]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The left inverse on local functionals. -/
def bcovProjOp : Op (doubledOdd A) 3 →ₗ[ℂ] Op (bcovOdd A) 3 :=
  LinearMap.codRestrict (positive (bcovOdd A) 3)
    ((bcovProjAlg A).toLinearMap.comp (positive (doubledOdd A) 3).subtype)
    (fun x => by
      change constant (bcovOdd A) 3 (bcovProjAlg A x.val) = 0
      rw [bcovProjAlg_constant]
      exact x.prop)

def bcovProjIn : In (doubledOdd A) 3 →ₗ[ℂ] In (bcovOdd A) 3 :=
  (totalsOp (doubledOdd A) 3).mapQ (totalsOp (bcovOdd A) 3) (bcovProjOp A) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : bcovProjOp A (partialOp (doubledOdd A) a x) =
        partialOp (bcovOdd A) a (bcovProjOp A x) := by
      apply Subtype.ext
      exact bcovProjAlg_deriv A a x.val
    rw [h]
    exact Submodule.mem_iSup_of_mem a ⟨bcovProjOp A x, rfl⟩)

theorem bcovProjIn_comp_inMap (x : In (bcovOdd A) 3) :
    bcovProjIn A ((bcovEmbedding A).inMap x) = x := by
  obtain ⟨y, rfl⟩ := (totalsOp (bcovOdd A) 3).mkQ_surjective x
  change (totalsOp (bcovOdd A) 3).mkQ (bcovProjOp A ((bcovEmbedding A).opMap y)) = _
  congr 1
  apply Subtype.ext
  exact bcovProjAlg_comp_algMap A y.val

theorem bcovEmbedding_inMap_injective : Function.Injective (bcovEmbedding A).inMap :=
  Function.LeftInverse.injective (bcovProjIn_comp_inMap A)

theorem bcovProjAlg_reflect (x : Alg (doubledOdd A) 3) :
    reflectFields (bcovOdd A) 3 (bcovProjAlg A x) =
      bcovProjAlg A (reflectFields (doubledOdd A) 3 x) := by
  induction x using Operator.induction (doubledOdd A) with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [reflect_jet, map_smul]
    cases i <;> simp [bcovProjAlg, lift_jet, reflect_jet, fieldSign, doubledOdd, bcovOdd]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem bcovProjIn_reflect (x : In (doubledOdd A) 3) :
    reflectIn (bcovOdd A) 3 (bcovProjIn A x) =
      bcovProjIn A (reflectIn (doubledOdd A) 3 x) := by
  obtain ⟨y, rfl⟩ := (totalsOp (doubledOdd A) 3).mkQ_surjective x
  change (totalsOp (bcovOdd A) 3).mkQ (reflectOp (bcovOdd A) 3 (bcovProjOp A y)) =
    (totalsOp (bcovOdd A) 3).mkQ (bcovProjOp A (reflectOp (doubledOdd A) 3 y))
  congr 1
  apply Subtype.ext
  change (remove (bcovOdd A) 3 (reflectFields (bcovOdd A) 3 (bcovProjAlg A y.val))).val =
    bcovProjAlg A (remove (doubledOdd A) 3 (reflectFields (doubledOdd A) 3 y.val)).val
  rw [remove_val, remove_val, map_sub, AlgHom.commutes, bcovProjAlg_reflect, bcovProjAlg_constant]

section EffectivePropagator

/-- **The propagator of the closed fields** without descendants: the two contractions of `α̃` with `½ ∂α` add up. -/
theorem bcov_effPair_closed_zero (I J : Finset (Fin 3)) :
    (bcovEmbedding A).effPair (doubledPairing A) rfl (.closed I 0) (.closed J 0) =
      -∑ a : Fin 3,
        MvPolynomial.C (insertSign a J * shuffleSign I (insert a J)) * MvPolynomial.X a := by
  unfold JetEmbedding.effPair bcovEmbedding
  dsimp only [bcovEmbedCoeff]
  have hsum_zero_r : ∀ (α : DoubledField A) (P : MvPolynomial (Fin 3) ℂ),
      (Finsupp.single (DoubledField.alphaTilde J : DoubledField A) (1 : MvPolynomial (Fin 3) ℂ) +
        ∑ b : Fin 3, Finsupp.single (DoubledField.alpha (insert b J) : DoubledField A)
          (MvPolynomial.C ((2 : ℂ)⁻¹ * insertSign b J) * MvPolynomial.X b)).sum
        (fun β Q => (doubledPairing A).pair α β • (P * substNeg 3 Q)) =
      (doubledPairing A).pair α (.alphaTilde J) • P +
        ∑ b : Fin 3, (doubledPairing A).pair α (.alpha (insert b J)) •
          (P * (-(MvPolynomial.C ((2 : ℂ)⁻¹ * insertSign b J) * MvPolynomial.X b))) := by
    intro α P
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [mul_add, smul_add]),
      Finsupp.sum_single_index (by simp),
      finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, smul_add])]
    simp only [map_one, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
    simp [map_mul, substNeg_X]
  rw [Finsupp.sum_add_index' (fun _ => by simp)
        (fun α P₁ P₂ => by
          simp_rw [hsum_zero_r]
          simp only [add_mul, smul_add, Finset.sum_add_distrib]
          abel),
    Finsupp.sum_single_index (by simp),
    finset_sum_finsupp_sum _ _ _ (fun _ => by simp)
      (fun α P₁ P₂ => by
        simp_rw [hsum_zero_r]
        simp only [add_mul, smul_add, Finset.sum_add_distrib]
        abel)]
  rw [hsum_zero_r]
  have hsum_left :
      ∑ a : Fin 3,
        (Finsupp.single (DoubledField.alpha (insert a I) : DoubledField A)
          (MvPolynomial.C ((2 : ℂ)⁻¹ * insertSign a I) * MvPolynomial.X a)).sum
          (fun α P =>
            (Finsupp.single (DoubledField.alphaTilde J : DoubledField A) 1 +
              ∑ b : Fin 3, Finsupp.single (DoubledField.alpha (insert b J) : DoubledField A)
                (MvPolynomial.C ((2 : ℂ)⁻¹ * insertSign b J) * MvPolynomial.X b)).sum
              (fun β Q => (doubledPairing A).pair α β • (P * substNeg 3 Q))) =
      ∑ a : Fin 3,
        (doubledPairing A).pair (.alpha (insert a I)) (.alphaTilde J) •
          (MvPolynomial.C ((2 : ℂ)⁻¹ * insertSign a I) * MvPolynomial.X a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_single_index (by simp), hsum_zero_r]
    have h02 : ∀ b : Fin 3,
        (doubledPairing A).pair (.alpha (insert a I)) (.alpha (insert b J)) = 0 := fun _ => rfl
    simp [h02]
  rw [hsum_left]
  have h01 : (doubledPairing A).pair (.alphaTilde I) (.alphaTilde J) = 0 := rfl
  simp only [h01, zero_smul, zero_add, one_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp1 : (doubledPairing A).pair (.alphaTilde I) (.alpha (insert a J)) =
      shuffleSign I (insert a J) := rfl
  have hp2 : (doubledPairing A).pair (.alpha (insert a I)) (.alphaTilde J) =
      -exchange (doubledOdd A) (.alphaTilde J) (.alpha (insert a I)) *
        shuffleSign J (insert a I) := rfl
  rw [hp1, hp2]
  have hcross := bcov_cross_sign I J a
  have hex : exchange (doubledOdd A) (.alphaTilde J) (.alpha (insert a I)) =
      if (J.card % 2 == 1) ∧ (((insert a I).card + 1) % 2 == 1) then (-1 : ℂ) else 1 := by
    simp [exchange, doubledOdd]
  rw [hex]
  rw [smul_neg, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  have hscalar :
      -(shuffleSign I (insert a J) * ((2 : ℂ)⁻¹ * insertSign a J)) +
        (-((if (J.card % 2 == 1) ∧ (((insert a I).card + 1) % 2 == 1) then (-1 : ℂ) else 1) *
          shuffleSign J (insert a I)) * ((2 : ℂ)⁻¹ * insertSign a I)) =
      -(insertSign a J * shuffleSign I (insert a J)) := by
    calc
      -(shuffleSign I (insert a J) * ((2 : ℂ)⁻¹ * insertSign a J)) +
          (-((if (J.card % 2 == 1) ∧ (((insert a I).card + 1) % 2 == 1) then (-1 : ℂ) else 1) *
            shuffleSign J (insert a I)) * ((2 : ℂ)⁻¹ * insertSign a I))
        = -(2 : ℂ)⁻¹ * (insertSign a J * shuffleSign I (insert a J)) -
          (2 : ℂ)⁻¹ * ((if (J.card % 2 == 1) ∧ (((insert a I).card + 1) % 2 == 1) then (-1 : ℂ) else 1) *
            (insertSign a I * shuffleSign J (insert a I))) := by ring
      _ = -(2 : ℂ)⁻¹ * (insertSign a J * shuffleSign I (insert a J)) -
          (2 : ℂ)⁻¹ * (insertSign a J * shuffleSign I (insert a J)) := by rw [← hcross]
      _ = -(insertSign a J * shuffleSign I (insert a J)) := by ring
  rw [← neg_mul, ← map_neg, ← add_mul, ← map_add]
  have hneg :
      -(MvPolynomial.C (insertSign a J * shuffleSign I (insert a J)) * MvPolynomial.X a) =
        MvPolynomial.C (-(insertSign a J * shuffleSign I (insert a J))) * MvPolynomial.X a := by
    rw [map_neg, neg_mul]
  rw [hneg]
  congr 1
  apply congrArg MvPolynomial.C
  linear_combination hscalar

/-- **The propagator of the open field.** -/
theorem bcov_effPair_open (a b : A.Index) :
    (bcovEmbedding A).effPair (doubledPairing A) rfl (.openF a) (.openF b) =
      MvPolynomial.C (A.invMetric a b) := by
  unfold JetEmbedding.effPair bcovEmbedding
  simp [bcovEmbedCoeff, doubledPairing, doubledPair, MvPolynomial.smul_eq_C_mul]

/-- The closed fields with descendants have no propagator. -/
theorem bcov_effPair_higher_left (I : Finset (Fin 3)) (k : ℕ) (j : BCOVField A) :
    (bcovEmbedding A).effPair (doubledPairing A) rfl (.closed I (k + 1)) j = 0 := by
  unfold JetEmbedding.effPair bcovEmbedding
  dsimp only [bcovEmbedCoeff]
  rw [Finsupp.sum_single_index (by simp)]
  refine Finset.sum_eq_zero fun β _ => ?_
  have hp : (doubledPairing A).pair (.higher I k) β = 0 := by cases β <;> rfl
  simp [hp]

theorem bcov_effPair_higher_right (i : BCOVField A) (J : Finset (Fin 3)) (k : ℕ) :
    (bcovEmbedding A).effPair (doubledPairing A) rfl i (.closed J (k + 1)) = 0 := by
  unfold JetEmbedding.effPair bcovEmbedding
  dsimp only [bcovEmbedCoeff]
  refine Finset.sum_eq_zero fun α _ => ?_
  dsimp only
  rw [Finsupp.sum_single_index (by simp)]
  have hp : (doubledPairing A).pair α (.higher J k) = 0 := by cases α <;> rfl
  simp [hp]

/-- There is no propagator between closed and open fields. -/
theorem bcov_effPair_closed_open (I : Finset (Fin 3)) (k : ℕ) (b : A.Index) :
    (bcovEmbedding A).effPair (doubledPairing A) rfl (.closed I k) (.openF b) = 0 := by
  unfold JetEmbedding.effPair bcovEmbedding
  cases k with
  | zero =>
    dsimp only [bcovEmbedCoeff]
    rw [Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [Finsupp.sum_single_index, add_mul, smul_add]),
      Finsupp.sum_single_index (by simp),
      finset_sum_finsupp_sum _ _ _ (fun _ => by simp)
          (fun _ _ _ => by simp [Finsupp.sum_single_index, add_mul, smul_add])]
    rw [Finsupp.sum_single_index (by simp)]
    have h1 : (doubledPairing A).pair (.alphaTilde I) (.openF b) = 0 := rfl
    rw [h1, zero_smul, zero_add]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    have h2 : (doubledPairing A).pair (.alpha (insert a I)) (.openF b) = 0 := rfl
    simp [h2]
  | succ k =>
    exact bcov_effPair_higher_left A I k (.openF b)

theorem bcov_effPair_open_closed (a : A.Index) (J : Finset (Fin 3)) (k : ℕ) :
    (bcovEmbedding A).effPair (doubledPairing A) rfl (.openF a) (.closed J k) = 0 := by
  unfold JetEmbedding.effPair bcovEmbedding
  cases k with
  | zero =>
    dsimp only [bcovEmbedCoeff]
    rw [Finsupp.sum_single_index (by simp),
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [mul_add, smul_add]),
      Finsupp.sum_single_index (by simp),
      finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [mul_add, smul_add])]
    have h1 : (doubledPairing A).pair (.openF a) (.alphaTilde J) = 0 := rfl
    rw [h1, zero_smul, zero_add]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
    have h2 : (doubledPairing A).pair (.openF a) (.alpha (insert b J)) = 0 := rfl
    simp [h2]
  | succ k =>
    exact bcov_effPair_higher_right A (.openF a) J k

end EffectivePropagator

end BCOV
end

module

public import BCOV.Embedding

/-!
# The differential `D_{t∂}` of BCOV theory

This is the odd derivation which commutes with the derivatives and has the values

* `D_{t∂}(μ_{I, 0}) = 0`,
* `D_{t∂}(μ_{I, k+1}) = ∑_{a ∉ I} ε(a, I) ∂_a μ_{I ∪ {a}, k}`,
* `D_{t∂}(A_a) = 0`.

It squares to zero (`tDivAlg_sq_zero`, `tDivIn_sq_zero`), and the propagator is closed at both ends (`tDiv_annihilates_effPair`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing HTProof.Pairing.Operator MvPolynomial
open scoped Classical

variable (A : TracedSuperAlg)

/-- The coefficients of `D_{t∂}`. -/
def tDivCoeff : BCOVField A → BCOVField A →₀ MvPolynomial (Fin 3) ℂ
  | .closed _ 0 => 0
  | .closed I (k + 1) =>
      ∑ a : Fin 3,
        Finsupp.single (.closed (insert a I) k)
          (MvPolynomial.C (insertSign a I) * MvPolynomial.X a)
  | .openF _ => 0

theorem tDivCoeff_parity_flip (i j : BCOVField A) (h : tDivCoeff A i j ≠ 0) :
    bcovOdd A j = !bcovOdd A i := by
  cases i with
  | closed I k =>
    cases k with
    | zero => exact (h rfl).elim
    | succ k =>
      simp only [tDivCoeff, Finsupp.finsetSum_apply] at h
      have hex : ∃ a : Fin 3,
          (Finsupp.single (BCOVField.closed (insert a I) k : BCOVField A)
            (MvPolynomial.C (insertSign a I) * MvPolynomial.X a)) j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h (Finset.sum_eq_zero fun a _ => hall a)
      obtain ⟨a, ha⟩ := hex
      have hj : BCOVField.closed (insert a I) k = j := by
        by_contra hne
        apply ha
        simp [hne]
      have haI : a ∉ I := by
        intro hmem
        apply ha
        simp [insertSign, hmem]
      subst hj
      simp only [bcovOdd, Finset.card_insert_of_notMem haI]
      have hmod : (I.card + 1) % 2 = 1 ↔ ¬ (I.card % 2 = 1) := by omega
      cases hI : decide (I.card % 2 = 1)
      · simp only [Bool.not_false]
        exact decide_eq_true (hmod.mpr (by simpa using hI))
      · simp only [Bool.not_true]
        exact decide_eq_false (mt hmod.mp (by simpa using hI))
  | openF a => exact (h rfl).elim

private theorem finset_sum_finsupp_sum {α β γ M : Type*} [AddCommMonoid β] [AddCommMonoid M]
    (s : Finset γ) (f : γ → α →₀ β) (h : α → β → M)
    (h0 : ∀ a, h a 0 = 0) (hadd : ∀ a b₁ b₂, h a (b₁ + b₂) = h a b₁ + h a b₂) :
    (∑ c ∈ s, f c).sum h = ∑ c ∈ s, (f c).sum h := by
  induction s using Finset.induction_on with
  | empty => simp [Finsupp.sum_zero_index]
  | insert c s hc ih =>
    rw [Finset.sum_insert hc, Finsupp.sum_add_index' h0 hadd, ih, Finset.sum_insert hc]

/-- The odd derivation `D_{t∂}`. -/
def tDivDeriv : OddJetDeriv (bcovOdd A) 3 where
  gen i := (tDivCoeff A i).sum fun k P => polyDeriv (bcovOdd A) P (jet (bcovOdd A) k 0)
  const_zero i := by
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun k _ => polyDeriv_constant (bcovOdd A) _ (constant_jet _ k 0)
  parity_flip i := by
    rw [Finsupp.sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [polyDeriv_reflect, reflect_jet, map_smul]
    have hflip := tDivCoeff_parity_flip A i k (Finsupp.mem_support_iff.mp hk)
    have hfs : fieldSign (bcovOdd A) k = -fieldSign (bcovOdd A) i := by
      simp only [fieldSign, hflip]
      cases bcovOdd A i <;> simp
    rw [hfs]

/-- The action of `D_{t∂}` on polynomials. -/
def tDivAlg : Alg (bcovOdd A) 3 →ₗ[ℂ] Alg (bcovOdd A) 3 := (tDivDeriv A).toAlg

/-- The action of `D_{t∂}` on local functionals. -/
def tDivIn : In (bcovOdd A) 3 →ₗ[ℂ] In (bcovOdd A) 3 := (tDivDeriv A).toIn

theorem tDivAlg_deriv (a : Fin 3) (x : Alg (bcovOdd A) 3) :
    tDivAlg A ((derivatives (bcovOdd A) 3).D a x) =
      (derivatives (bcovOdd A) 3).D a (tDivAlg A x) :=
  (tDivDeriv A).toAlg_deriv a x

theorem tDivAlg_closed_zero (I : Finset (Fin 3)) :
    tDivAlg A (jet (bcovOdd A) (.closed I 0) 0) = 0 := by
  change (tDivDeriv A).toAlg (jet (bcovOdd A) (.closed I 0) 0) = 0
  rw [OddJetDeriv.toAlg_jet_zero]
  simp [tDivDeriv, tDivCoeff]

theorem tDivAlg_open (a : A.Index) :
    tDivAlg A (jet (bcovOdd A) (.openF a) 0) = 0 := by
  change (tDivDeriv A).toAlg (jet (bcovOdd A) (.openF a) 0) = 0
  rw [OddJetDeriv.toAlg_jet_zero]
  simp [tDivDeriv, tDivCoeff]

theorem tDivAlg_closed_succ (I : Finset (Fin 3)) (k : ℕ) :
    tDivAlg A (jet (bcovOdd A) (.closed I (k + 1)) 0) =
      ∑ a : Fin 3, insertSign a I • (derivatives (bcovOdd A) 3).D a
        (jet (bcovOdd A) (.closed (insert a I) k) 0) := by
  change (tDivDeriv A).toAlg (jet (bcovOdd A) (.closed I (k + 1)) 0) = _
  rw [OddJetDeriv.toAlg_jet_zero]
  change (tDivCoeff A (.closed I (k + 1))).sum
    (fun j P => polyDeriv (bcovOdd A) P (jet (bcovOdd A) j 0)) = _
  dsimp only [tDivCoeff]
  rw [finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add])]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.sum_single_index (by simp), map_mul, mul_apply_eq_comp, polyDeriv_X, polyDeriv_C]

/-- The differential squares to zero. -/
theorem tDivAlg_sq_zero (x : Alg (bcovOdd A) 3) :
    tDivAlg A (tDivAlg A x) = 0 := by
  refine (tDivDeriv A).toAlg_sq_eq_zero (fun i => ?_) x
  change tDivAlg A ((tDivDeriv A).gen i) = 0
  rw [← (tDivDeriv A).toAlg_jet_zero i]
  change tDivAlg A (tDivAlg A (jet (bcovOdd A) i 0)) = 0
  cases i with
  | closed I k =>
    cases k with
    | zero => rw [tDivAlg_closed_zero, map_zero]
    | succ k =>
      rw [tDivAlg_closed_succ, map_sum]
      cases k with
      | zero =>
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [map_smul, tDivAlg_deriv, tDivAlg_closed_zero, map_zero, smul_zero]
      | succ k =>
        have hterm : ∀ a : Fin 3,
            tDivAlg A (insertSign a I • (derivatives (bcovOdd A) 3).D a
              (jet (bcovOdd A) (.closed (insert a I) (k + 1)) 0)) =
            ∑ b : Fin 3, (insertSign a I * insertSign b (insert a I)) •
              (derivatives (bcovOdd A) 3).D a
                ((derivatives (bcovOdd A) 3).D b
                  (jet (bcovOdd A) (.closed (insert b (insert a I)) k) 0)) := by
          intro a
          rw [map_smul, tDivAlg_deriv, tDivAlg_closed_succ, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_smul, smul_smul]
        simp_rw [hterm]
        -- Pair `(a, b)` with `(b, a)`.
        have hswap : ∑ a : Fin 3, ∑ b : Fin 3,
              (insertSign a I * insertSign b (insert a I)) •
                (derivatives (bcovOdd A) 3).D a
                  ((derivatives (bcovOdd A) 3).D b
                    (jet (bcovOdd A) (.closed (insert b (insert a I)) k) 0)) =
            ∑ a : Fin 3, ∑ b : Fin 3,
              (insertSign b I * insertSign a (insert b I)) •
                (derivatives (bcovOdd A) 3).D a
                  ((derivatives (bcovOdd A) 3).D b
                    (jet (bcovOdd A) (.closed (insert b (insert a I)) k) 0)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [derivatives_commute (bcovOdd A) b a, Finset.insert_comm a b I]
        have h2 : (2 : ℂ) • ∑ a : Fin 3, ∑ b : Fin 3,
              (insertSign a I * insertSign b (insert a I)) •
                (derivatives (bcovOdd A) 3).D a
                  ((derivatives (bcovOdd A) 3).D b
                    (jet (bcovOdd A) (.closed (insert b (insert a I)) k) 0)) = 0 := by
          rw [two_smul]
          conv_rhs => skip
          nth_rw 2 [hswap]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [← add_smul]
          have hanti := insertSign_anticomm a b I
          have h0 : insertSign a I * insertSign b (insert a I) +
              insertSign b I * insertSign a (insert b I) = 0 := by
            linear_combination hanti
          rw [h0, zero_smul]
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  | openF a => rw [tDivAlg_open, map_zero]

/-- The differential squares to zero on local functionals. -/
theorem tDivIn_sq_zero (x : In (bcovOdd A) 3) :
    tDivIn A (tDivIn A x) = 0 :=
  (tDivDeriv A).toIn_sq_eq_zero (fun i => by
    change tDivAlg A ((tDivDeriv A).gen i) = 0
    rw [← (tDivDeriv A).toAlg_jet_zero i]
    exact tDivAlg_sq_zero A (jet (bcovOdd A) i 0)) x

/-- **The propagator is closed** at both ends. -/
theorem tDiv_annihilates_effPair :
    (bcovEmbedding A).AnnihilatesEffPair (doubledPairing A) rfl (tDivCoeff A) := by
  constructor
  · -- Left endpoint: `∑_k d(i, k)(+X) * P_eff(k, j)(X) = 0`
    intro i j
    cases i with
    | closed I k =>
      cases k with
      | zero => simp [tDivCoeff]
      | succ k =>
        dsimp only [tDivCoeff]
        rw [finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
        cases k with
        | zero =>
          cases j with
          | closed J m =>
            cases m with
            | zero =>
              -- The critical `(μ_{I,1}, μ_{J,0})` case: `⟨∂μ_0, μ_0⟩ = 0`.
              have hterm : ∀ a : Fin 3,
                  (Finsupp.single (BCOVField.closed (insert a I) 0 : BCOVField A)
                    (MvPolynomial.C (insertSign a I) * MvPolynomial.X a)).sum
                    (fun k P => P * (bcovEmbedding A).effPair (doubledPairing A) rfl k (.closed J 0)) =
                  -∑ b : Fin 3,
                    MvPolynomial.C (insertSign a I * insertSign b J *
                      shuffleSign (insert a I) (insert b J)) *
                    (MvPolynomial.X a * MvPolynomial.X b) := by
                intro a
                rw [Finsupp.sum_single_index (by simp), bcov_effPair_closed_zero,
                  mul_neg, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun b _ => ?_
                simp only [map_mul]
                ring
              simp_rw [hterm, Finset.sum_neg_distrib]
              rw [neg_eq_zero]
              have hswap : ∑ a : Fin 3, ∑ b : Fin 3,
                    MvPolynomial.C (insertSign a I * insertSign b J *
                      shuffleSign (insert a I) (insert b J)) *
                    (MvPolynomial.X a * MvPolynomial.X b) =
                  ∑ a : Fin 3, ∑ b : Fin 3,
                    MvPolynomial.C (insertSign b I * insertSign a J *
                      shuffleSign (insert b I) (insert a J)) *
                    (MvPolynomial.X a * MvPolynomial.X b) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [mul_comm (MvPolynomial.X b) (MvPolynomial.X a)]
              have h2 : (2 : ℂ) • ∑ a : Fin 3, ∑ b : Fin 3,
                    MvPolynomial.C (insertSign a I * insertSign b J *
                      shuffleSign (insert a I) (insert b J)) *
                    (MvPolynomial.X a * MvPolynomial.X b) = 0 := by
                rw [two_smul]
                nth_rw 2 [hswap]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_eq_zero fun a _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_eq_zero fun b _ => ?_
                rw [← add_mul, ← map_add, insertSign_shuffleSign_add I J a b, map_zero, zero_mul]
              exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
            | succ m =>
              refine Finset.sum_eq_zero fun a _ => ?_
              rw [Finsupp.sum_single_index (by simp), bcov_effPair_higher_right, mul_zero]
          | openF b =>
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [Finsupp.sum_single_index (by simp), bcov_effPair_closed_open, mul_zero]
        | succ k =>
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [Finsupp.sum_single_index (by simp), bcov_effPair_higher_left, mul_zero]
    | openF a => simp [tDivCoeff]
  · -- Right endpoint: `∑_k P_eff(i, k)(X) * d(j, k)(-X) = 0`
    intro i j
    cases j with
    | closed J m =>
      cases m with
      | zero => simp [tDivCoeff]
      | succ m =>
        dsimp only [tDivCoeff]
        rw [finset_sum_finsupp_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add, mul_add])]
        cases m with
        | zero =>
          cases i with
          | closed I k =>
            cases k with
            | zero =>
              -- The critical `(μ_{I,0}, μ_{J,1})` case: `⟨μ_0, ∂μ_0⟩ = 0`.
              have hterm : ∀ b : Fin 3,
                  (Finsupp.single (BCOVField.closed (insert b J) 0 : BCOVField A)
                    (MvPolynomial.C (insertSign b J) * MvPolynomial.X b)).sum
                    (fun l Q => (bcovEmbedding A).effPair (doubledPairing A) rfl (.closed I 0) l *
                      substNeg 3 Q) =
                  ∑ a : Fin 3,
                    MvPolynomial.C (insertSign a (insert b J) * insertSign b J *
                      shuffleSign I (insert a (insert b J))) *
                    (MvPolynomial.X a * MvPolynomial.X b) := by
                intro b
                rw [Finsupp.sum_single_index (by simp), bcov_effPair_closed_zero]
                have hsc : substNeg 3 (MvPolynomial.C (insertSign b J)) =
                    MvPolynomial.C (insertSign b J) := by
                  simp [substNeg]
                simp only [map_mul, substNeg_X, hsc, mul_neg, neg_mul, neg_neg, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                ring
              simp_rw [hterm]
              have hswap : ∑ b : Fin 3, ∑ a : Fin 3,
                    MvPolynomial.C (insertSign a (insert b J) * insertSign b J *
                      shuffleSign I (insert a (insert b J))) *
                    (MvPolynomial.X a * MvPolynomial.X b) =
                  ∑ b : Fin 3, ∑ a : Fin 3,
                    MvPolynomial.C (insertSign b (insert a J) * insertSign a J *
                      shuffleSign I (insert a (insert b J))) *
                    (MvPolynomial.X a * MvPolynomial.X b) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.insert_comm b a J, mul_comm (MvPolynomial.X b) (MvPolynomial.X a)]
              have h2 : (2 : ℂ) • ∑ b : Fin 3, ∑ a : Fin 3,
                    MvPolynomial.C (insertSign a (insert b J) * insertSign b J *
                      shuffleSign I (insert a (insert b J))) *
                    (MvPolynomial.X a * MvPolynomial.X b) = 0 := by
                rw [two_smul]
                nth_rw 2 [hswap]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_eq_zero fun b _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_eq_zero fun a _ => ?_
                rw [← add_mul, ← map_add, ← add_mul, insertSign_anticomm a b J, zero_mul,
                  map_zero, zero_mul]
              exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
            | succ k =>
              refine Finset.sum_eq_zero fun b _ => ?_
              rw [Finsupp.sum_single_index (by simp), bcov_effPair_higher_left, zero_mul]
          | openF a =>
            refine Finset.sum_eq_zero fun b _ => ?_
            rw [Finsupp.sum_single_index (by simp), bcov_effPair_open_closed, zero_mul]
        | succ m =>
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [Finsupp.sum_single_index (by simp), bcov_effPair_higher_right, zero_mul]
    | openF b => simp [tDivCoeff]

end BCOV
end

module

public import BCOV.AnnulusFunctionals

/-!
# The two terms of the anomaly of the annulus

Two terms without closed fields occur at the first order in `ħ`. This file computes both for `gl(K|K)`, in terms of the functionals
`annulus13In` and `annulus22In`.

* **The exchange of a closed field between two disks.** The couplings of a closed field to the disk are `disk0In`, `disk10In` and `disk20In`, for the
  components `|I| = 0, 1, 2`. The contraction of two such couplings with the propagator of the closed fields gives
  `closedTreeAnnulusExchange A = -(1/6) annulus13In A + (1/8) annulus22In A` (`closedTreeAnnulusExchange_eq`).
* **The loop of open fields.** The trace of four operators on the adjoint representation of `gl(K|K)` is a sum of products of two supertraces,
  because `STr 1 = 0` (`adjQuadTrace_eq_doubleTrace`). So the loop with four vertices gives
  `openOneLoop4GonAnomaly K = w (-8 annulus13In + 6 annulus22In)`, where `w` is the weight of the square graph
  (`openOneLoop4GonAnomaly_eq`). The master equation contains `-1/8` times this functional (`hcs_oneLoop_4gon_eq`).

The two functionals are proportional, with a factor which does not depend on the rank (`open_closed_annulus_proportional`). This is the reason
for the cancellation of the anomaly, see `BCOV.OneLoopAnnulus`.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord MvPolynomial
open scoped Classical

/-! ### The third coupling to the disk -/

section Disk20Coupling

/-- The antisymmetric sign of a pair of indices. -/
def pairSign (j k : Fin 3) : ℂ :=
  if j < k then 1 else if k < j then -1 else 0

theorem pairSign_self (j : Fin 3) : pairSign j j = 0 := by
  simp [pairSign]

theorem pairSign_swap (j k : Fin 3) : pairSign k j = -pairSign j k := by
  fin_cases j <;> fin_cases k <;> norm_num [pairSign]

theorem card_pair_of_pairSign_ne_zero {j k : Fin 3} (h : pairSign j k ≠ 0) :
    ({j, k} : Finset (Fin 3)).card = 2 := by
  have hne : j ≠ k := by
    intro heq; subst heq; exact h (pairSign_self j)
  exact Finset.card_pair hne

private theorem finset_eq_univ_fin3 (s : Finset (Fin 3)) :
    s = Finset.univ ↔ (0 : Fin 3) ∈ s ∧ (1 : Fin 3) ∈ s ∧ (2 : Fin 3) ∈ s := by
  simp [Finset.ext_iff, Fin.forall_fin_succ]

/-- The signs in the propagator for `|I| = |J| = 1`. -/
theorem insertSign_mul_shuffleSign_11 (i j k : Fin 3) :
    insertSign j ({k} : Finset (Fin 3)) * shuffleSign {i} (insert j {k}) = leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [insertSign, shuffleSign, inversions, leviCivita, finset_eq_univ_fin3,
      Finset.filter_insert, Finset.filter_singleton]

/-- The signs in the propagator for `|I| = 0` and `|J| = 2`. -/
theorem pairSign_mul_insertSign_shuffleSign_02 (i j k : Fin 3) :
    pairSign j k * (insertSign i ({j, k} : Finset (Fin 3)) * shuffleSign ∅ (insert i {j, k})) =
      leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [pairSign, insertSign, shuffleSign, inversions, leviCivita, finset_eq_univ_fin3,
      Finset.filter_insert, Finset.filter_singleton]

/-- The signs in the propagator for `|I| = 2` and `|J| = 0`. -/
theorem pairSign_mul_insertSign_shuffleSign_20 (i j k : Fin 3) :
    pairSign j k * (insertSign i (∅ : Finset (Fin 3)) * shuffleSign {j, k} (insert i ∅)) =
      leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [pairSign, insertSign, shuffleSign, inversions, leviCivita, finset_eq_univ_fin3,
      Finset.filter_insert, Finset.filter_singleton]

variable (A : TracedSuperAlg)

/-- The coupling `∑_{j,k} ± ∫ μ_{jk} STr(A ∂_j A ∂_k A)` of a closed field to the disk. -/
def disk20In : In (bcovOdd A) 3 :=
  ∑ j : Fin 3, ∑ k : Fin 3,
    pairSign j k • algToIn (bcovOdd A) 3
      (closedJet A {j, k} 0 *
        matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (derivA A k)))

/-- The differential `D_{t∂}` of the coupling is zero. -/
theorem tDivIn_disk20In : tDivIn A (disk20In A) = 0 := by
  have hMat : ∀ M : MatAlg A, (∀ a, tDivAlg A (M a) = 0) → tDivAlg A (matStr A M) = 0 := by
    intro M hM
    unfold matStr
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => by rw [map_smul, hM a, smul_zero]
  have hMul : ∀ M₁ M₂ : MatAlg A, (∀ a, tDivAlg A (M₁ a) = 0) → (∀ a, tDivAlg A (M₂ a) = 0) →
      ∀ c, tDivAlg A (matMul A M₁ M₂ c) = 0 := by
    intro M₁ M₂ h₁ h₂ c
    unfold matMul
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_smul]
    have hleib : tDivAlg A (matAct A b (M₁ a) * M₂ b) =
        tDivAlg A (matAct A b (M₁ a)) * M₂ b +
          reflectFields (bcovOdd A) 3 (matAct A b (M₁ a)) * tDivAlg A (M₂ b) :=
      (tDivDeriv A).toAlg_mul _ _
    rw [hleib, tDivAlg_matAct A b (h₁ a), h₂ b, zero_mul, mul_zero, add_zero, smul_zero]
  have hA : ∀ a, tDivAlg A (fieldA A a) = 0 := fun a => tDivAlg_open A a
  have hdA : ∀ k a, tDivAlg A (derivA A k a) = 0 := fun k a => by
    change tDivAlg A ((derivatives (bcovOdd A) 3).D k (jet (bcovOdd A) (.openF a) 0)) = 0
    rw [tDivAlg_deriv, tDivAlg_open, map_zero]
  unfold disk20In
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, tDivIn_algToIn]
  have h0 : tDivAlg A (closedJet A {j, k} 0 *
      matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (derivA A k))) = 0 := by
    change (tDivDeriv A).toAlg _ = 0
    rw [(tDivDeriv A).toAlg_mul]
    change tDivAlg A (jet (bcovOdd A) (.closed {j, k} 0) 0) * _ +
      _ * tDivAlg A (matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (derivA A k))) = 0
    rw [tDivAlg_closed_zero, hMat _ (hMul _ _ (hMul _ _ hA (hdA j)) (hdA k)),
      zero_mul, mul_zero, add_zero]
  rw [h0, map_zero, smul_zero]

/-- The supertrace `STr(A ∂_j A ∂_k A)` in terms of components. -/
theorem matStr_fieldA_derivA_derivA (j k : Fin 3) :
    matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (derivA A k)) =
      ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index,
        superCubic A a b c • (openJet A a * openDerivJet A j b * openDerivJet A k c) := by
  rw [matStr_matMul]
  unfold matMul
  have hinner : ∀ a b c : A.Index,
      matAct A c (matAct A b (fieldA A a) * derivA A j b) * derivA A k c =
        (superSign2 A a b * superSign2 A a c * superSign2 A b c) •
          (openJet A a * openDerivJet A j b * openDerivJet A k c) := by
    intro a b c
    have h1 : matAct A b (fieldA A a) = superSign2 A a b • openJet A a := by
      unfold matAct superSign2 fieldA
      split_ifs <;> simp [reflect_openJet]
    have h2 : matAct A c (openJet A a) = superSign2 A a c • openJet A a := by
      unfold matAct superSign2
      split_ifs <;> simp [reflect_openJet]
    have h3 : matAct A c (derivA A j b) = superSign2 A b c • openDerivJet A j b := by
      unfold matAct superSign2 derivA
      split_ifs <;> simp [reflect_openDerivJet]
    change matAct A c (matAct A b (fieldA A a) * derivA A j b) * openDerivJet A k c = _
    rw [h1, smul_mul_assoc, matAct_smul, matAct_mul, h2, h3, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]
    congr 1; ring
  have hstep : ∀ c : A.Index,
      ∑ d : A.Index, A.metric d c •
          (matAct A c (∑ a : A.Index, ∑ b : A.Index,
            A.basis.repr (A.basis a * A.basis b) d •
              (matAct A b (fieldA A a) * derivA A j b)) * derivA A k c) =
      ∑ a : A.Index, ∑ b : A.Index,
        superCubic A a b c • (openJet A a * openDerivJet A j b * openDerivJet A k c) := by
    intro c
    have hact_sum : ∀ (S : Finset A.Index) (f : A.Index → Alg (bcovOdd A) 3),
        matAct A c (∑ x ∈ S, f x) = ∑ x ∈ S, matAct A c (f x) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => unfold matAct; split_ifs <;> simp
      | insert x s hx ih => rw [Finset.sum_insert hx, matAct_add, ih, Finset.sum_insert hx]
    have hinner_d : ∀ d : A.Index,
        A.metric d c • (matAct A c (∑ a : A.Index, ∑ b : A.Index,
          A.basis.repr (A.basis a * A.basis b) d •
            (matAct A b (fieldA A a) * derivA A j b)) * derivA A k c) =
        ∑ a : A.Index, ∑ b : A.Index,
          (A.metric d c * A.basis.repr (A.basis a * A.basis b) d) •
            (matAct A c (matAct A b (fieldA A a) * derivA A j b) * derivA A k c) := by
      intro d
      rw [hact_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hact_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [matAct_smul, smul_mul_assoc, smul_smul]
    simp_rw [hinner_d]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul, hinner a b c, smul_smul]
    congr 1
    have hcub : ∑ d : A.Index, A.metric d c * A.basis.repr (A.basis a * A.basis b) d =
        A.cubic a b c := by
      unfold TracedSuperAlg.cubic TracedSuperAlg.metric
      have hdecomp := (A.basis.sum_repr (A.basis a * A.basis b)).symm
      calc
        ∑ d : A.Index, A.str (A.basis d * A.basis c) * A.basis.repr (A.basis a * A.basis b) d
          = ∑ d : A.Index, A.basis.repr (A.basis a * A.basis b) d * A.str (A.basis d * A.basis c) :=
            Finset.sum_congr rfl fun d _ => mul_comm _ _
        _ = A.str ((∑ d : A.Index, A.basis.repr (A.basis a * A.basis b) d • A.basis d) * A.basis c) := by
            rw [Finset.sum_mul, map_sum]
            refine Finset.sum_congr rfl fun d _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul]
        _ = A.str (A.basis a * A.basis b * A.basis c) := by rw [← hdecomp]
    rw [hcub, superCubic]; ring
  rw [Finset.sum_comm]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The monomial `μ_{jk} A_a ∂_j A_b ∂_k A_c`. -/
abbrev disk20Word (p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index) :
    JetWord (BCOVField A) 3 where
  len := 4
  pos := by decide
  label := ![.closed {p.1, p.2.1} 0, .openF p.2.2.1, .openF p.2.2.2.1, .openF p.2.2.2.2]
  jet := ![1, 1, MvPolynomial.X p.1, MvPolynomial.X p.2.1]

theorem disk20Word_wordClass (p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index) :
    (trivialPairing (bcovOdd A) 3 0).wordClass (disk20Word A p) =
      algToIn (bcovOdd A) 3
        (closedJet A {p.1, p.2.1} 0 * openJet A p.2.2.1 *
          openDerivJet A p.1 p.2.2.2.1 * openDerivJet A p.2.1 p.2.2.2.2) := by
  rw [wordClass_eq_algToIn]
  congr 1
  simp [orderedProduct, closedJet, openJet, openDerivJet, polyDeriv_X, mul_one, mul_assoc]

end Disk20Coupling

/-! ### The exchange of a closed field -/

section ClosedTreeExchange

variable (A : TracedSuperAlg)

/-- The field is closed. -/
def isClosedField : BCOVField A → Bool
  | .closed _ _ => true
  | .openF _ => false

/-- The part of the binary contraction of two words in which two closed fields are contracted. -/
def closedChannelContraction (y₀ y₁ : JetWord (BCOVField A) 3) : In (bcovOdd A) 3 :=
  if 2 < y₀.len + y₁.len then
    ∑ i : Fin y₀.len, ∑ j : Fin y₁.len,
      if isClosedField A (y₀.label i) = true ∧ isClosedField A (y₁.label j) = true then
        (diagonal (3 + 0) 2 * binarySign (bcovOdd A) y₀ y₁ i j) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A)
              (substNeg 3 ((bcovEmb A).effPair (doubledPairing A) rfl (y₀.label i) (y₁.label j) *
                  y₀.jet i) * y₁.jet j)
              (wordRest (bcovOdd A) y₀ i) * wordRest (bcovOdd A) y₁ j)
      else 0
  else 0

/-- The part of the binary contraction of two words in which two open fields are contracted. -/
def openChannelContraction (y₀ y₁ : JetWord (BCOVField A) 3) : In (bcovOdd A) 3 :=
  if 2 < y₀.len + y₁.len then
    ∑ i : Fin y₀.len, ∑ j : Fin y₁.len,
      if isClosedField A (y₀.label i) = false ∧ isClosedField A (y₁.label j) = false then
        (diagonal (3 + 0) 2 * binarySign (bcovOdd A) y₀ y₁ i j) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A)
              (substNeg 3 ((bcovEmb A).effPair (doubledPairing A) rfl (y₀.label i) (y₁.label j) *
                  y₀.jet i) * y₁.jet j)
              (wordRest (bcovOdd A) y₀ i) * wordRest (bcovOdd A) y₁ j)
      else 0
  else 0

/-- The binary contraction is the sum of these two parts. -/
theorem effBinaryContraction_eq_closed_add_open (y₀ y₁ : JetWord (BCOVField A) 3) :
    (bcovEmb A).effBinaryContraction (doubledPairing A) y₀ y₁ =
      closedChannelContraction A y₀ y₁ + openChannelContraction A y₀ y₁ := by
  unfold JetEmbedding.effBinaryContraction closedChannelContraction openChannelContraction
  split_ifs with hlen
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hi : y₀.label i with
    | closed I k =>
      cases hj : y₁.label j with
      | closed J l => simp [isClosedField]
      | openF b =>
        simp only [isClosedField, Bool.false_eq_true, and_false, and_true, ↓reduceIte, add_zero]
        have h0 : @JetEmbedding.effPair (BCOVField A) (DoubledField A) (bcovOdd A)
            (doubledPairing A).odd 3 0 (bcovEmb A) (doubledPairing A) rfl
            (BCOVField.closed I k) (BCOVField.openF b) = 0 := bcov_effPair_closed_open A I k b
        rw [h0, zero_mul, map_zero, zero_mul, map_zero, LinearMap.zero_apply, zero_mul,
          map_zero, smul_zero]
        simp
    | openF a =>
      cases hj : y₁.label j with
      | closed J l =>
        simp only [isClosedField, Bool.false_eq_true, false_and, true_and, ↓reduceIte, add_zero]
        have h0 : @JetEmbedding.effPair (BCOVField A) (DoubledField A) (bcovOdd A)
            (doubledPairing A).odd 3 0 (bcovEmb A) (doubledPairing A) rfl
            (BCOVField.openF a) (BCOVField.closed J l) = 0 := bcov_effPair_open_closed A a J l
        rw [h0, zero_mul, map_zero, zero_mul, map_zero, LinearMap.zero_apply, zero_mul,
          map_zero, smul_zero]
        simp
      | openF b => simp [isClosedField]
  · simp

private theorem substNeg_C_apply (z : ℂ) :
    substNeg 3 (MvPolynomial.C z : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C z := by
  unfold substNeg
  rw [MvPolynomial.aeval_C]
  rfl

/-- The contraction of the closed fields of two words of `disk10In`. -/
theorem disk10_disk10_closed_word
    (i k : Fin 3) (a b c d : A.Index)
    (hab : A.metric a b ≠ 0) :
    closedChannelContraction A (disk10Word A (i, a, b)) (disk10Word A (k, c, d)) =
      ∑ j : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3
          ((openJet A a * openDerivJet A i b) *
            (derivatives (bcovOdd A) 3).D j (openJet A c * openDerivJet A k d)) := by
  unfold closedChannelContraction
  have hlen : 2 < (disk10Word A (i, a, b)).len + (disk10Word A (k, c, d)).len := by simp
  rw [ite_eq_left hlen]
  rw [Finset.sum_eq_single (0 : Fin 3)]
  · rw [Finset.sum_eq_single (0 : Fin 3)]
    · have hcl0 : isClosedField A ((disk10Word A (i, a, b)).label 0) = true ∧
          isClosedField A ((disk10Word A (k, c, d)).label 0) = true := by
        simp [isClosedField]
      rw [ite_eq_left hcl0]
      have hdiag : diagonal (3 + 0) 2 = -1 := by unfold diagonal; norm_num
      have hbs : binarySign (bcovOdd A) (disk10Word A (i, a, b)) (disk10Word A (k, c, d)) 0 0 = 1 := by
        have hpar : bcovOdd A ((disk10Word A (i, a, b)).label 0) =
            bcovOdd A ((disk10Word A (k, c, d)).label 0) := by
          simp [bcovOdd]
        rw [binarySign_odd_same (bcovOdd A) _ _ 0 0 (disk10Word_degree_odd A hab) hpar]
        have hsp : ∀ (l : Fin 3 → BCOVField A), wordPrefixSign (bcovOdd A) l 0 = 1 := by
          intro l
          unfold wordPrefixSign oddPlaces
          have hemp : (Finset.univ.filter (fun r : Fin 3 => bcovOdd A (l r) = true)).filter
              (· < (0 : Fin 3)) = ∅ := by
            ext r; simp
          rw [hemp]; simp
        rw [hsp, hsp]
        simp [bcovOdd]
      have hrestL : wordRest (bcovOdd A) (disk10Word A (i, a, b)) 0 =
          openJet A a * openDerivJet A i b := by
        have hf : (List.finRange 3).filter (fun r : Fin 3 => !decide (r = 0)) = [1, 2] := by decide
        simp [wordRest, hf, openJet, openDerivJet, polyDeriv_X, mul_one]
      have hrestR : wordRest (bcovOdd A) (disk10Word A (k, c, d)) 0 =
          openJet A c * openDerivJet A k d := by
        have hf : (List.finRange 3).filter (fun r : Fin 3 => !decide (r = 0)) = [1, 2] := by decide
        simp [wordRest, hf, openJet, openDerivJet, polyDeriv_X, mul_one]
      have heff : @JetEmbedding.effPair (BCOVField A) (DoubledField A) (bcovOdd A)
          (doubledPairing A).odd 3 0 (bcovEmb A) (doubledPairing A) rfl
          ((disk10Word A (i, a, b)).label 0) ((disk10Word A (k, c, d)).label 0) =
          -∑ j : Fin 3, MvPolynomial.C (leviCivita i j k) * MvPolynomial.X j := by
        change (bcovEmbedding A).effPair (doubledPairing A) rfl (.closed {i} 0) (.closed {k} 0) = _
        rw [bcov_effPair_closed_zero]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [insertSign_mul_shuffleSign_11]
      have hsub : substNeg 3
          ((@JetEmbedding.effPair (BCOVField A) (DoubledField A) (bcovOdd A)
              (doubledPairing A).odd 3 0 (bcovEmb A) (doubledPairing A) rfl
              ((disk10Word A (i, a, b)).label 0) ((disk10Word A (k, c, d)).label 0)) *
            (disk10Word A (i, a, b)).jet 0) * (disk10Word A (k, c, d)).jet 0 =
          ∑ j : Fin 3, MvPolynomial.C (leviCivita i j k) * MvPolynomial.X j := by
        change substNeg 3 (_ * 1) * 1 = _
        rw [heff, mul_one, mul_one, map_neg, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, substNeg_C_apply, substNeg_X, mul_neg, neg_neg]
      rw [hdiag, hbs, hrestL, hrestR, hsub, mul_one, neg_one_smul, map_sum, LinearMap.sum_apply,
        Finset.sum_mul, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, polyDeriv_C, polyDeriv_X,
        smul_mul_assoc, map_smul, algToIn_deriv_mul, smul_neg, neg_neg]
    · intro r _ hr
      have hf : ¬(isClosedField A ((disk10Word A (i, a, b)).label 0) = true ∧
          isClosedField A ((disk10Word A (k, c, d)).label r) = true) := by
        fin_cases r
        · exact absurd rfl hr
        · simp [isClosedField]
        · simp [isClosedField]
      exact ite_eq_right hf
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro r _ hr
    refine Finset.sum_eq_zero fun s _ => ?_
    have hf : ¬(isClosedField A ((disk10Word A (i, a, b)).label r) = true ∧
        isClosedField A ((disk10Word A (k, c, d)).label s) = true) := by
      fin_cases r
      · exact absurd rfl hr
      · simp [isClosedField]
      · simp [isClosedField]
    exact ite_eq_right hf
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **The exchange between** `disk10In` **and** `disk10In` is `annulus22In`. -/
theorem disk10_disk10_closed_eq :
    ∑ p : Fin 3 × A.Index × A.Index, ∑ q : Fin 3 × A.Index × A.Index,
      (A.metric p.2.1 p.2.2 * A.metric q.2.1 q.2.2) •
        closedChannelContraction A (disk10Word A p) (disk10Word A q) =
      annulus22In A := by
  rw [← annulus22In_ibp A]
  have hterm : ∀ (p q : Fin 3 × A.Index × A.Index),
      (A.metric p.2.1 p.2.2 * A.metric q.2.1 q.2.2) •
        closedChannelContraction A (disk10Word A p) (disk10Word A q) =
      ∑ j : Fin 3, leviCivita p.1 j q.1 •
        algToIn (bcovOdd A) 3
          ((A.metric p.2.1 p.2.2 • (openJet A p.2.1 * openDerivJet A p.1 p.2.2)) *
            (derivatives (bcovOdd A) 3).D j
              (A.metric q.2.1 q.2.2 • (openJet A q.2.1 * openDerivJet A q.1 q.2.2))) := by
    intro p q
    by_cases hp : A.metric p.2.1 p.2.2 = 0
    · simp [hp]
    · rw [disk10_disk10_closed_word A p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2 hp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
        smul_smul, smul_smul, smul_smul]
      congr 1; ring
  simp_rw [hterm]
  have hcollapse : ∀ i k : Fin 3,
      ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index, ∑ d : A.Index, ∑ j : Fin 3,
        leviCivita i j k •
          algToIn (bcovOdd A) 3
            ((A.metric a b • (openJet A a * openDerivJet A i b)) *
              (derivatives (bcovOdd A) 3).D j
                (A.metric c d • (openJet A c * openDerivJet A k d))) =
      ∑ j : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3
          (matStr A (matMul A (fieldA A) (derivA A i)) *
            (derivatives (bcovOdd A) 3).D j (matStr A (matMul A (fieldA A) (derivA A k)))) := by
    intro i k
    simp_rw [matStr_fieldA_derivA, map_sum, Finset.sum_mul, Finset.mul_sum, map_sum,
      Finset.smul_sum]
    trans ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index, ∑ j : Fin 3, ∑ d : A.Index,
        leviCivita i j k • algToIn (bcovOdd A) 3
          (A.metric a b • (openJet A a * openDerivJet A i b) *
            ((derivatives (bcovOdd A) 3).D j) (A.metric c d • (openJet A c * openDerivJet A k d)))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    trans ∑ a : A.Index, ∑ b : A.Index, ∑ j : Fin 3, ∑ c : A.Index, ∑ d : A.Index,
        leviCivita i j k • algToIn (bcovOdd A) 3
          (A.metric a b • (openJet A a * openDerivJet A i b) *
            ((derivatives (bcovOdd A) 3).D j) (A.metric c d • (openJet A c * openDerivJet A k d)))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    trans ∑ a : A.Index, ∑ j : Fin 3, ∑ b : A.Index, ∑ c : A.Index, ∑ d : A.Index,
        leviCivita i j k • algToIn (bcovOdd A) 3
          (A.metric a b • (openJet A a * openDerivJet A i b) *
            ((derivatives (bcovOdd A) 3).D j) (A.metric c d • (openJet A c * openDerivJet A k d)))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  trans ∑ a : A.Index, ∑ k : Fin 3, ∑ b : A.Index, ∑ c : A.Index, ∑ d : A.Index, ∑ j : Fin 3,
      leviCivita i j k • algToIn (bcovOdd A) 3
        (A.metric a b • (openJet A a * openDerivJet A i b) *
          ((derivatives (bcovOdd A) 3).D j) (A.metric c d • (openJet A c * openDerivJet A k d)))
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  trans ∑ k : Fin 3, ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index, ∑ d : A.Index, ∑ j : Fin 3,
      leviCivita i j k • algToIn (bcovOdd A) 3
        (A.metric a b • (openJet A a * openDerivJet A i b) *
          ((derivatives (bcovOdd A) 3).D j) (A.metric c d • (openJet A c * openDerivJet A k d)))
  · exact Finset.sum_comm
  · simp_rw [hcollapse]
    exact Finset.sum_comm

/-- The contraction of the closed fields of a word of `disk0In` and a word of `disk20In`. -/
theorem disk0_disk20_closed_word
    (a : A.Index) (j k : Fin 3) (b c d : A.Index) :
    pairSign j k • closedChannelContraction A (disk0Word A a) (disk20Word A (j, k, b, c, d)) =
      -∑ i : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3
          (openDerivJet A i a * (openJet A b * openDerivJet A j c * openDerivJet A k d)) := by
  by_cases hjk : pairSign j k = 0
  · have hzero : ∀ i : Fin 3, leviCivita i j k = 0 := by
      intro i
      rw [← pairSign_mul_insertSign_shuffleSign_02, hjk, zero_mul]
    simp [hjk, hzero]
  · have hcard : ({j, k} : Finset (Fin 3)).card = 2 := card_pair_of_pairSign_ne_zero hjk
    unfold closedChannelContraction
    have hlen : 2 < (disk0Word A a).len + (disk20Word A (j, k, b, c, d)).len := by simp
    rw [ite_eq_left hlen, Finset.smul_sum]
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · rw [Finset.smul_sum, Finset.sum_eq_single (0 : Fin 4)]
      · have hcl0 : isClosedField A ((disk0Word A a).label 0) = true ∧
            isClosedField A ((disk20Word A (j, k, b, c, d)).label 0) = true := by
          simp [isClosedField]
        rw [ite_eq_left hcl0]
        have hdiag : diagonal (3 + 0) 2 = -1 := by unfold diagonal; norm_num
        have hbs : binarySign (bcovOdd A) (disk0Word A a) (disk20Word A (j, k, b, c, d)) 0 0 = 1 := by
          unfold binarySign
          change (if bcovOdd A (.closed ∅ 0) = true then _ else 1) *
            (if bcovOdd A (.closed {j, k} 0) = true then _ else 1) = 1
          simp [bcovOdd, hcard]
        have hrestL : wordRest (bcovOdd A) (disk0Word A a) 0 = openJet A a := by
          have hf : (List.finRange 2).filter (fun r : Fin 2 => !decide (r = 0)) = [1] := by decide
          simp [wordRest, hf, openJet]
        have hrestR : wordRest (bcovOdd A) (disk20Word A (j, k, b, c, d)) 0 =
            openJet A b * openDerivJet A j c * openDerivJet A k d := by
          have hf : (List.finRange 4).filter (fun r : Fin 4 => !decide (r = 0)) = [1, 2, 3] := by
            decide
          simp [wordRest, hf, openJet, openDerivJet, polyDeriv_X, mul_one, mul_assoc]
        have heff : @JetEmbedding.effPair (BCOVField A) (DoubledField A) (bcovOdd A)
            (doubledPairing A).odd 3 0 (bcovEmb A) (doubledPairing A) rfl
            ((disk0Word A a).label 0) ((disk20Word A (j, k, b, c, d)).label 0) =
            -∑ i : Fin 3, MvPolynomial.C (insertSign i {j, k} * shuffleSign ∅ (insert i {j, k})) *
              MvPolynomial.X i := by
          change (bcovEmbedding A).effPair (doubledPairing A) rfl (.closed ∅ 0) (.closed {j, k} 0) = _
          exact bcov_effPair_closed_zero A ∅ {j, k}
        have hsub : substNeg 3
            ((@JetEmbedding.effPair (BCOVField A) (DoubledField A) (bcovOdd A)
                (doubledPairing A).odd 3 0 (bcovEmb A) (doubledPairing A) rfl
                ((disk0Word A a).label 0) ((disk20Word A (j, k, b, c, d)).label 0)) *
              (disk0Word A a).jet 0) * (disk20Word A (j, k, b, c, d)).jet 0 =
            ∑ i : Fin 3, MvPolynomial.C (insertSign i {j, k} * shuffleSign ∅ (insert i {j, k})) *
              MvPolynomial.X i := by
          change substNeg 3 (_ * 1) * 1 = _
          rw [heff, mul_one, mul_one, map_neg, map_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, substNeg_C_apply, substNeg_X, mul_neg, neg_neg]
        rw [hdiag, hbs, hrestL, hrestR, hsub, mul_one, neg_one_smul, map_sum, LinearMap.sum_apply,
          Finset.sum_mul, map_sum, smul_neg, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, polyDeriv_C, polyDeriv_X,
          smul_mul_assoc, map_smul, smul_smul, pairSign_mul_insertSign_shuffleSign_02]
        rfl
      · intro s _ hs
        have hf : ¬(isClosedField A ((disk0Word A a).label 0) = true ∧
            isClosedField A ((disk20Word A (j, k, b, c, d)).label s) = true) := by
          fin_cases s
          · exact absurd rfl hs
          · simp [isClosedField]
          · simp [isClosedField]
          · simp [isClosedField]
        rw [ite_eq_right hf, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hr
      rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hf : ¬(isClosedField A ((disk0Word A a).label r) = true ∧
          isClosedField A ((disk20Word A (j, k, b, c, d)).label s) = true) := by
        fin_cases r
        · exact absurd rfl hr
        · simp [isClosedField]
      rw [ite_eq_right hf, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- **The exchange between** `disk0In` **and** `disk20In` is `annulus13In`. -/
theorem disk0_disk20_closed_eq :
    ∑ a : A.Index, ∑ p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index,
      (A.str (A.basis a) * pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
        closedChannelContraction A (disk0Word A a) (disk20Word A p) =
      annulus13In A := by
  have hterm : ∀ (a : A.Index) (p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index),
      (A.str (A.basis a) * pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
        closedChannelContraction A (disk0Word A a) (disk20Word A p) =
      -∑ i : Fin 3, leviCivita i p.1 p.2.1 •
        algToIn (bcovOdd A) 3
          ((A.str (A.basis a) • openDerivJet A i a) *
            (superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2 •
              (openJet A p.2.2.1 * openDerivJet A p.1 p.2.2.2.1 *
                openDerivJet A p.2.1 p.2.2.2.2))) := by
    intro a p
    have hsm : (A.str (A.basis a) * pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
        closedChannelContraction A (disk0Word A a) (disk20Word A p) =
        (A.str (A.basis a) * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
          (pairSign p.1 p.2.1 • closedChannelContraction A (disk0Word A a) (disk20Word A p)) := by
      rw [smul_smul]; congr 1; ring
    rw [hsm, disk0_disk20_closed_word A a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
      smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  simp_rw [hterm, Finset.sum_neg_distrib]
  rw [← neg_neg (annulus13In A), ← annulus13In_ibp A]
  congr 1
  have hinner : ∀ (j k : Fin 3),
      ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index, ∑ d : A.Index, ∑ i : Fin 3,
        leviCivita i j k •
          algToIn (bcovOdd A) 3
            ((A.str (A.basis a) • openDerivJet A i a) *
              (superCubic A b c d • (openJet A b * openDerivJet A j c * openDerivJet A k d))) =
      ∑ i : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3
          (matStr A (derivA A i) *
            matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (derivA A k))) := by
    intro j k
    simp_rw [matStr_fieldA_derivA_derivA, matStr, derivA, Finset.sum_mul, Finset.mul_sum,
      map_sum, Finset.smul_sum]
    trans ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index, ∑ i : Fin 3, ∑ d : A.Index,
        leviCivita i j k • algToIn (bcovOdd A) 3
          (A.str (A.basis a) • openDerivJet A i a *
            superCubic A b c d • (openJet A b * openDerivJet A j c * openDerivJet A k d))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    trans ∑ a : A.Index, ∑ b : A.Index, ∑ i : Fin 3, ∑ c : A.Index, ∑ d : A.Index,
        leviCivita i j k • algToIn (bcovOdd A) 3
          (A.str (A.basis a) • openDerivJet A i a *
            superCubic A b c d • (openJet A b * openDerivJet A j c * openDerivJet A k d))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    trans ∑ a : A.Index, ∑ i : Fin 3, ∑ b : A.Index, ∑ c : A.Index, ∑ d : A.Index,
        leviCivita i j k • algToIn (bcovOdd A) 3
          (A.str (A.basis a) • openDerivJet A i a *
            superCubic A b c d • (openJet A b * openDerivJet A j c * openDerivJet A k d))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · exact Finset.sum_comm
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  trans ∑ j : Fin 3, ∑ k : Fin 3, ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index, ∑ d : A.Index,
      ∑ i : Fin 3, leviCivita i j k • algToIn (bcovOdd A) 3
        (A.str (A.basis a) • openDerivJet A i a *
          superCubic A b c d • (openJet A b * openDerivJet A j c * openDerivJet A k d))
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  · simp_rw [hinner]
    trans ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
        leviCivita i j k • algToIn (bcovOdd A) 3
          (matStr A (derivA A i) *
            matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (derivA A k)))
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    · exact Finset.sum_comm

/-- The contraction in the other order. -/
theorem disk20_disk0_closed_word
    (j k : Fin 3) (b c d a : A.Index)
    (ha : A.str (A.basis a) ≠ 0) (hbcd : A.cubic b c d ≠ 0) :
    pairSign j k • closedChannelContraction A (disk20Word A (j, k, b, c, d)) (disk0Word A a) =
      -∑ i : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3
          (openDerivJet A i a * (openJet A b * openDerivJet A j c * openDerivJet A k d)) := by
  by_cases hjk : pairSign j k = 0
  · have hzero : ∀ i : Fin 3, leviCivita i j k = 0 := by
      intro i
      rw [← pairSign_mul_insertSign_shuffleSign_20, hjk, zero_mul]
    simp [hjk, hzero]
  · have hcard : ({j, k} : Finset (Fin 3)).card = 2 := card_pair_of_pairSign_ne_zero hjk
    have haf : A.isOdd a = false := by
      by_contra h
      have ht : A.isOdd a = true := by cases hm : A.isOdd a <;> simp_all
      have hp : A.parity (A.basis a) = -A.basis a := by
        rw [A.parity_basis a]; simp [gradeSign, ht]
      have hsp := A.str_parity (A.basis a)
      rw [hp, map_neg] at hsp
      have h2 : (2 : ℂ) * A.str (A.basis a) = 0 := by linear_combination -hsp
      exact ha ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    have hpar_bcd : Bool.xor (Bool.xor (A.isOdd b) (A.isOdd c)) (A.isOdd d) = false := by
      by_contra hne
      have ht : Bool.xor (Bool.xor (A.isOdd b) (A.isOdd c)) (A.isOdd d) = true := by
        cases h1 : A.isOdd b <;> cases h2 : A.isOdd c <;> cases h3 : A.isOdd d <;> simp_all
      have hstr := A.str_parity (A.basis b * A.basis c * A.basis d)
      rw [map_mul A.parity, map_mul A.parity, A.parity_basis b, A.parity_basis c, A.parity_basis d]
        at hstr
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, map_smul] at hstr
      have hgs : gradeSign (A.isOdd d) * (gradeSign (A.isOdd c) * gradeSign (A.isOdd b)) = -1 := by
        cases h1 : A.isOdd b <;> cases h2 : A.isOdd c <;> cases h3 : A.isOdd d <;>
          simp_all [gradeSign]
      have hstr' : (-1 : ℂ) * A.str (A.basis b * A.basis c * A.basis d) =
          A.str (A.basis b * A.basis c * A.basis d) := by
        rw [← hgs]; simpa [smul_eq_mul, mul_assoc] using hstr
      have h0 : A.cubic b c d = 0 := by
        unfold TracedSuperAlg.cubic
        have h2 : (2 : ℂ) * A.str (A.basis b * A.basis c * A.basis d) = 0 := by
          linear_combination -hstr'
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      exact hbcd h0
    have hodd_prod : reflectFields (bcovOdd A) 3
        (openJet A b * openDerivJet A j c * openDerivJet A k d) =
        -(openJet A b * openDerivJet A j c * openDerivJet A k d) := by
      rw [map_mul, map_mul, reflect_openJet, reflect_openDerivJet, reflect_openDerivJet]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      have hgs : (-gradeSign (A.isOdd d)) * ((-gradeSign (A.isOdd c)) * (-gradeSign (A.isOdd b))) =
          -1 := by
        cases h1 : A.isOdd b <;> cases h2 : A.isOdd c <;> cases h3 : A.isOdd d <;>
          simp_all [gradeSign]
      rw [hgs, neg_one_smul]
    have hodd_da : ∀ i : Fin 3, reflectFields (bcovOdd A) 3 (openDerivJet A i a) =
        -openDerivJet A i a := by
      intro i
      rw [reflect_openDerivJet, haf]; simp [gradeSign]
    unfold closedChannelContraction
    have hlen : 2 < (disk20Word A (j, k, b, c, d)).len + (disk0Word A a).len := by simp
    rw [ite_eq_left hlen, Finset.smul_sum]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · rw [Finset.smul_sum, Finset.sum_eq_single (0 : Fin 2)]
      · have hcl0 : isClosedField A ((disk20Word A (j, k, b, c, d)).label 0) = true ∧
            isClosedField A ((disk0Word A a).label 0) = true := by
          simp [isClosedField]
        rw [ite_eq_left hcl0]
        have hdiag : diagonal (3 + 0) 2 = -1 := by unfold diagonal; norm_num
        have hbs : binarySign (bcovOdd A) (disk20Word A (j, k, b, c, d)) (disk0Word A a) 0 0 = 1 := by
          unfold binarySign
          change (if bcovOdd A (.closed {j, k} 0) = true then _ else 1) *
            (if bcovOdd A (.closed ∅ 0) = true then _ else 1) = 1
          simp [bcovOdd, hcard]
        have hrestL : wordRest (bcovOdd A) (disk20Word A (j, k, b, c, d)) 0 =
            openJet A b * openDerivJet A j c * openDerivJet A k d := by
          have hf : (List.finRange 4).filter (fun r : Fin 4 => !decide (r = 0)) = [1, 2, 3] := by
            decide
          simp [wordRest, hf, openJet, openDerivJet, polyDeriv_X, mul_one, mul_assoc]
        have hrestR : wordRest (bcovOdd A) (disk0Word A a) 0 = openJet A a := by
          have hf : (List.finRange 2).filter (fun r : Fin 2 => !decide (r = 0)) = [1] := by decide
          simp [wordRest, hf, openJet]
        have heff : @JetEmbedding.effPair (BCOVField A) (DoubledField A) (bcovOdd A)
            (doubledPairing A).odd 3 0 (bcovEmb A) (doubledPairing A) rfl
            ((disk20Word A (j, k, b, c, d)).label 0) ((disk0Word A a).label 0) =
            -∑ i : Fin 3, MvPolynomial.C (insertSign i ∅ * shuffleSign {j, k} (insert i ∅)) *
              MvPolynomial.X i := by
          change (bcovEmbedding A).effPair (doubledPairing A) rfl (.closed {j, k} 0) (.closed ∅ 0) = _
          exact bcov_effPair_closed_zero A {j, k} ∅
        have hsub : substNeg 3
            ((@JetEmbedding.effPair (BCOVField A) (DoubledField A) (bcovOdd A)
                (doubledPairing A).odd 3 0 (bcovEmb A) (doubledPairing A) rfl
                ((disk20Word A (j, k, b, c, d)).label 0) ((disk0Word A a).label 0)) *
              (disk20Word A (j, k, b, c, d)).jet 0) * (disk0Word A a).jet 0 =
            ∑ i : Fin 3, MvPolynomial.C (insertSign i ∅ * shuffleSign {j, k} (insert i ∅)) *
              MvPolynomial.X i := by
          change substNeg 3 (_ * 1) * 1 = _
          rw [heff, mul_one, mul_one, map_neg, map_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, substNeg_C_apply, substNeg_X, mul_neg, neg_neg]
        rw [hdiag, hbs, hrestL, hrestR, hsub, mul_one, neg_one_smul, map_sum, LinearMap.sum_apply,
          Finset.sum_mul, map_sum, smul_neg, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, polyDeriv_C, polyDeriv_X,
          smul_mul_assoc, map_smul, smul_smul, pairSign_mul_insertSign_shuffleSign_20]
        rw [algToIn_deriv_mul]
        have hswap : (openJet A b * openDerivJet A j c * openDerivJet A k d) * openDerivJet A i a =
            -(openDerivJet A i a * (openJet A b * openDerivJet A j c * openDerivJet A k d)) := by
          have h := alg_odd_comm hodd_prod (openDerivJet A i a)
          rw [hodd_da i, mul_neg] at h
          exact neg_eq_iff_eq_neg.mp h
        change leviCivita i j k •
            -(algToIn (bcovOdd A) 3
              ((openJet A b * openDerivJet A j c * openDerivJet A k d) * openDerivJet A i a)) = _
        rw [hswap, map_neg, neg_neg]
      · intro s _ hs
        have hf : ¬(isClosedField A ((disk20Word A (j, k, b, c, d)).label 0) = true ∧
            isClosedField A ((disk0Word A a).label s) = true) := by
          fin_cases s
          · exact absurd rfl hs
          · simp [isClosedField]
        rw [ite_eq_right hf, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hr
      rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hf : ¬(isClosedField A ((disk20Word A (j, k, b, c, d)).label r) = true ∧
          isClosedField A ((disk0Word A a).label s) = true) := by
        fin_cases r
        · exact absurd rfl hr
        · simp [isClosedField]
        · simp [isClosedField]
        · simp [isClosedField]
      rw [ite_eq_right hf, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- The exchange in the other order. -/
theorem disk20_disk0_closed_eq :
    ∑ p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index, ∑ a : A.Index,
      (pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2 * A.str (A.basis a)) •
        closedChannelContraction A (disk20Word A p) (disk0Word A a) =
      annulus13In A := by
  rw [Finset.sum_comm, ← disk0_disk20_closed_eq A]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
  by_cases ha : A.str (A.basis a) = 0
  · simp [ha]
  · by_cases hbcd : A.cubic p.2.2.1 p.2.2.2.1 p.2.2.2.2 = 0
    · simp [superCubic, hbcd]
    · have h1 : (pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2 * A.str (A.basis a)) •
          closedChannelContraction A (disk20Word A p) (disk0Word A a) =
          (superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2 * A.str (A.basis a)) •
            (pairSign p.1 p.2.1 • closedChannelContraction A (disk20Word A p) (disk0Word A a)) := by
        rw [smul_smul]; congr 1; ring
      have h2 : (A.str (A.basis a) * pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
          closedChannelContraction A (disk0Word A a) (disk20Word A p) =
          (superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2 * A.str (A.basis a)) •
            (pairSign p.1 p.2.1 • closedChannelContraction A (disk0Word A a) (disk20Word A p)) := by
        rw [smul_smul]; congr 1; ring
      rw [h1, h2, disk20_disk0_closed_word A p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 a ha hbcd,
        disk0_disk20_closed_word A a p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2]

/-- **The exchange of a closed field between two disks**, with the coefficients `1`, `-1/2` and `-1/6` of the three couplings. -/
def closedTreeAnnulusExchange : In (bcovOdd A) 3 :=
  (2 : ℂ)⁻¹ •
    ((-(2 : ℂ)⁻¹ * -(2 : ℂ)⁻¹) •
      (∑ p : Fin 3 × A.Index × A.Index, ∑ q : Fin 3 × A.Index × A.Index,
        (A.metric p.2.1 p.2.2 * A.metric q.2.1 q.2.2) •
          closedChannelContraction A (disk10Word A p) (disk10Word A q)) +
    ((1 : ℂ) * -(6 : ℂ)⁻¹) •
      (∑ a : A.Index, ∑ p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index,
        (A.str (A.basis a) * pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
          closedChannelContraction A (disk0Word A a) (disk20Word A p)) +
    (-(6 : ℂ)⁻¹ * (1 : ℂ)) •
      (∑ p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index, ∑ a : A.Index,
        (pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2 * A.str (A.basis a)) •
          closedChannelContraction A (disk20Word A p) (disk0Word A a)))

/-- **The value of the exchange** in terms of the two functionals of the annulus. -/
theorem closedTreeAnnulusExchange_eq :
    closedTreeAnnulusExchange A =
      (24 : ℂ)⁻¹ • ((-4 : ℂ) • annulus13In A + (3 : ℂ) • annulus22In A) := by
  unfold closedTreeAnnulusExchange
  rw [disk10_disk10_closed_eq, disk0_disk20_closed_eq, disk20_disk0_closed_eq]
  rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
    add_assoc, ← add_smul, add_comm]
  congr 1
  · congr 1; norm_num
  · congr 1; norm_num

theorem glRestrictIn_closedTreeAnnulusExchange (K m : ℕ) :
    glRestrictIn K m (closedTreeAnnulusExchange (TracedSuperAlg.glSuper (K + m))) =
      closedTreeAnnulusExchange (TracedSuperAlg.glSuper K) := by
  rw [closedTreeAnnulusExchange_eq, closedTreeAnnulusExchange_eq, map_smul, map_add,
    map_smul, map_smul, glRestrictIn_annulus13In, glRestrictIn_annulus22In]

end ClosedTreeExchange

/-! ### The loop of open fields -/

section OpenOneLoop4Gon

variable (K : ℕ)

/-- A matrix unit as an element of `MatAlg`. -/
def glUnitMat (m n : Fin K ⊕ Fin K) : MatAlg (TracedSuperAlg.glSuper K) :=
  fun a => if a = (m, n) then 1 else 0

/-- The unit matrix as an element of `MatAlg`. -/
def glIdMat : MatAlg (TracedSuperAlg.glSuper K) :=
  fun a => if a.1 = a.2 then 1 else 0

theorem glBlockSign_sq (m : Fin K ⊕ Fin K) :
    TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K m = 1 := by
  cases m <;> simp [TracedSuperAlg.blockSign]

theorem glGradeSign_isOdd (m n : Fin K ⊕ Fin K) :
    gradeSign (TracedSuperAlg.glIsOdd K (m, n)) =
      TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n := by
  cases m <;> cases n <;> simp [TracedSuperAlg.glIsOdd, TracedSuperAlg.blockSign, gradeSign]

theorem glMatMul_apply (M N : MatAlg (TracedSuperAlg.glSuper K)) (p q : Fin K ⊕ Fin K) :
    matMul (TracedSuperAlg.glSuper K) M N (p, q) =
      ∑ r : Fin K ⊕ Fin K,
        matAct (TracedSuperAlg.glSuper K) (r, q) (M (p, r)) * N (r, q) := by
  change ∑ a : (Fin K ⊕ Fin K) × (Fin K ⊕ Fin K),
      ∑ b : (Fin K ⊕ Fin K) × (Fin K ⊕ Fin K),
        (TracedSuperAlg.glSuper K).basis.repr
          ((TracedSuperAlg.glSuper K).basis a * (TracedSuperAlg.glSuper K).basis b) (p, q) •
          (matAct (TracedSuperAlg.glSuper K) b (M a) * N b) = _
  have hrepr : ∀ (a b : (Fin K ⊕ Fin K) × (Fin K ⊕ Fin K)),
      (TracedSuperAlg.glSuper K).basis.repr
        ((TracedSuperAlg.glSuper K).basis a * (TracedSuperAlg.glSuper K).basis b) (p, q) =
      if a.1 = p ∧ a.2 = b.1 ∧ b.2 = q then 1 else 0 := by
    intro a b
    change ((TracedSuperAlg.glBasis K a * TracedSuperAlg.glBasis K b) p q) = _
    rw [Matrix.mul_apply]
    simp_rw [TracedSuperAlg.glBasis_apply]
    rw [Finset.sum_eq_single a.2]
    · by_cases h : a.1 = p ∧ a.2 = b.1 ∧ b.2 = q
      · rcases h with ⟨h1, h2, h3⟩; simp [h1, h2, h3]
      · split_ifs with h1 h2
        · exfalso; exact h ⟨h1.1, h2.1.symm, h2.2⟩
        · simp
        · simp
        · simp
    · intro r _ hra; simp [Ne.symm hra]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hrepr]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro s _ hsq; simp [hsq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro s _ hsr
      refine Finset.sum_eq_zero fun t _ => by simp [Ne.symm hsr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro s _ hsp
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun b _ => by simp [hsp]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem glMatStr_apply (M : MatAlg (TracedSuperAlg.glSuper K)) :
    matStr (TracedSuperAlg.glSuper K) M =
      ∑ m : Fin K ⊕ Fin K, TracedSuperAlg.blockSign K m • M (m, m) := by
  change ∑ a : (Fin K ⊕ Fin K) × (Fin K ⊕ Fin K),
      (TracedSuperAlg.glSuper K).str ((TracedSuperAlg.glSuper K).basis a) • M a = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single m]
  · have hs : (TracedSuperAlg.glSuper K).str ((TracedSuperAlg.glSuper K).basis (m, m)) =
        TracedSuperAlg.blockSign K m := by
      change ∑ i : Fin K ⊕ Fin K,
        TracedSuperAlg.blockSign K i * TracedSuperAlg.glBasis K (m, m) i i = _
      rw [Finset.sum_eq_single m]
      · simp [TracedSuperAlg.glBasis_apply]
      · intro i _ him; simp [TracedSuperAlg.glBasis_apply, Ne.symm him]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hs]
  · intro n _ hnm
    have hs : (TracedSuperAlg.glSuper K).str ((TracedSuperAlg.glSuper K).basis (m, n)) = 0 := by
      change ∑ i : Fin K ⊕ Fin K,
        TracedSuperAlg.blockSign K i * TracedSuperAlg.glBasis K (m, n) i i = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [TracedSuperAlg.glBasis_apply]
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) (Ne.symm hnm)
      · simp
    rw [hs, zero_smul]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem glMatStr_idMat :
    matStr (TracedSuperAlg.glSuper K) (glIdMat K) = 0 := by
  rw [glMatStr_apply]
  have h1 : ∀ m : Fin K ⊕ Fin K, glIdMat K (m, m) = 1 := fun m => by simp [glIdMat]
  simp_rw [h1, ← Finset.sum_smul]
  have hsum : ∑ m : Fin K ⊕ Fin K, TracedSuperAlg.blockSign K m = 0 := by
    rw [Fintype.sum_sum_type]
    simp [TracedSuperAlg.blockSign]
  rw [hsum, zero_smul]

theorem glIdMat_homog : MatHomog (TracedSuperAlg.glSuper K) false (glIdMat K) := by
  intro a
  unfold glIdMat
  by_cases h : a.1 = a.2
  · have ho : (TracedSuperAlg.glSuper K).isOdd a = false := by
      change (a.1.isLeft != a.2.isLeft) = false
      rw [h]; simp
    simp [h, ho, gradeSign]
  · simp [h]

theorem glMatMul_idMat_left (M : MatAlg (TracedSuperAlg.glSuper K)) :
    matMul (TracedSuperAlg.glSuper K) (glIdMat K) M = M := by
  funext ⟨p, q⟩
  rw [glMatMul_apply, Finset.sum_eq_single p]
  · have h1 : glIdMat K (p, p) = 1 := by simp [glIdMat]
    have hact : matAct (TracedSuperAlg.glSuper K) (p, q) 1 = 1 := by
      unfold matAct; split_ifs <;> simp
    rw [h1, hact, one_mul]
  · intro r _ hrp
    have h0 : glIdMat K (p, r) = 0 := by simp [glIdMat, Ne.symm hrp]
    have hact : matAct (TracedSuperAlg.glSuper K) (r, q) 0 = 0 := by
      unfold matAct; split_ifs <;> simp
    rw [h0, hact, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem glMatMul_idMat_right (M : MatAlg (TracedSuperAlg.glSuper K)) :
    matMul (TracedSuperAlg.glSuper K) M (glIdMat K) = M := by
  funext ⟨p, q⟩
  rw [glMatMul_apply, Finset.sum_eq_single q]
  · have h1 : glIdMat K (q, q) = 1 := by simp [glIdMat]
    have hact : matAct (TracedSuperAlg.glSuper K) (q, q) (M (p, q)) = M (p, q) := by
      unfold matAct
      have ho : (TracedSuperAlg.glSuper K).isOdd (q, q) = false := by
        change (q.isLeft != q.isLeft) = false; simp
      simp [ho]
    rw [h1, hact, mul_one]
  · intro r _ hrq
    have h0 : glIdMat K (r, q) = 0 := by simp [glIdMat, hrq]
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The supertrace of the operator `Y ↦ L Y R` is the product `STr(L) STr(R)`. -/
theorem glTwoSided_supertrace {p : Bool}
    (L R : MatAlg (TracedSuperAlg.glSuper K))
    (hL : MatHomog (TracedSuperAlg.glSuper K) p L) :
    ∑ m : Fin K ⊕ Fin K, ∑ n : Fin K ⊕ Fin K,
      ((TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n) *
        (if p = true then TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n else 1)) •
        matMul (TracedSuperAlg.glSuper K)
          (matMul (TracedSuperAlg.glSuper K) L (glUnitMat K m n)) R (m, n) =
      matStr (TracedSuperAlg.glSuper K) L * matStr (TracedSuperAlg.glSuper K) R := by
  have hentry : ∀ m n : Fin K ⊕ Fin K,
      matMul (TracedSuperAlg.glSuper K)
        (matMul (TracedSuperAlg.glSuper K) L (glUnitMat K m n)) R (m, n) =
      (if p = true then TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n else 1) •
        (L (m, m) * R (n, n)) := by
    intro m n
    rw [glMatMul_apply, Finset.sum_eq_single n]
    · have hact_nn : ∀ x, matAct (TracedSuperAlg.glSuper K) (n, n) x = x := by
        intro x
        unfold matAct
        have ho : (TracedSuperAlg.glSuper K).isOdd (n, n) = false := by
          change (n.isLeft != n.isLeft) = false; simp
        simp [ho]
      rw [hact_nn, glMatMul_apply, Finset.sum_eq_single m]
      · have hu : glUnitMat K m n (m, n) = 1 := by unfold glUnitMat; exact ite_eq_left rfl
        rw [hu, mul_one]
        have href : reflectFields (bcovOdd (TracedSuperAlg.glSuper K)) 3 (L (m, m)) =
            (if p = true then (-1 : ℂ) else 1) • L (m, m) := by
          have hm := hL (m, m)
          have ho : (TracedSuperAlg.glSuper K).isOdd (m, m) = false := by
            change (m.isLeft != m.isLeft) = false; simp
          cases p <;> simp [ho, gradeSign] at hm ⊢ <;> exact hm
        have hact_mn : matAct (TracedSuperAlg.glSuper K) (m, n) (L (m, m)) =
            (if p = true then TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n else 1) •
              L (m, m) := by
          unfold matAct
          by_cases ho : (TracedSuperAlg.glSuper K).isOdd (m, n) = true
          · rw [ite_eq_left ho, href]
            have hgs := glGradeSign_isOdd K m n
            change gradeSign ((TracedSuperAlg.glSuper K).isOdd (m, n)) = _ at hgs
            rw [ho] at hgs
            simp only [gradeSign, ↓reduceIte] at hgs
            cases p <;> simp [← hgs]
          · rw [ite_eq_right ho]
            have hof : (TracedSuperAlg.glSuper K).isOdd (m, n) = false := Bool.eq_false_iff.mpr ho
            have hgs := glGradeSign_isOdd K m n
            change gradeSign ((TracedSuperAlg.glSuper K).isOdd (m, n)) = _ at hgs
            rw [hof] at hgs
            simp only [gradeSign, Bool.false_eq_true, ↓reduceIte] at hgs
            cases p <;> simp [← hgs]
        rw [hact_mn, smul_mul_assoc]
      · intro r _ hrm
        have hu : glUnitMat K m n (r, n) = 0 := by
          unfold glUnitMat
          exact ite_eq_right (fun h => hrm (congrArg Prod.fst h))
        rw [hu, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hrn
      have h0 : matMul (TracedSuperAlg.glSuper K) L (glUnitMat K m n) (m, r) = 0 := by
        rw [glMatMul_apply]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hu : glUnitMat K m n (s, r) = 0 := by
          unfold glUnitMat
          exact ite_eq_right (fun h => hrn (congrArg Prod.snd h))
        rw [hu, mul_zero]
      have hact0 : matAct (TracedSuperAlg.glSuper K) (r, n) 0 = 0 := by
        unfold matAct; split_ifs <;> simp
      rw [h0, hact0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hentry, smul_smul]
  rw [glMatStr_apply, glMatStr_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  cases p
  · simp
  · simp only [↓reduceIte]
    have hms := glBlockSign_sq K m
    have hns := glBlockSign_sq K n
    calc
      TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n *
          (TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n) *
          (TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n)
        = (TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K m) *
          (TracedSuperAlg.blockSign K n * TracedSuperAlg.blockSign K n) *
          (TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n) := by ring
      _ = TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n := by
          rw [hms, hns, one_mul, one_mul]

/-- The supercommutator with an odd element `X`. -/
def matSuperAd (p : Bool) (X Y : MatAlg (TracedSuperAlg.glSuper K)) :
    MatAlg (TracedSuperAlg.glSuper K) :=
  fun a => matMul (TracedSuperAlg.glSuper K) X Y a -
    gradeSign p • matMul (TracedSuperAlg.glSuper K) Y X a

/-- The supertrace of a product of four such operators on `gl(K|K)`. -/
def adjQuadTrace (X₀ X₁ X₂ X₃ : MatAlg (TracedSuperAlg.glSuper K)) :
    Alg (bcovOdd (TracedSuperAlg.glSuper K)) 3 :=
  ∑ m : Fin K ⊕ Fin K, ∑ n : Fin K ⊕ Fin K,
    (TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n) •
      (let p₀ := TracedSuperAlg.glIsOdd K (m, n)
       matSuperAd K (!p₀) X₀
         (matSuperAd K p₀ X₁
           (matSuperAd K (!p₀) X₂
             (matSuperAd K p₀ X₃ (glUnitMat K m n)))) (m, n))

private theorem matMul_sub_right (A : TracedSuperAlg) (M₁ M₂ M₃ : MatAlg A) :
    matMul A M₁ (fun a => M₂ a - M₃ a) = fun a => matMul A M₁ M₂ a - matMul A M₁ M₃ a := by
  funext c
  change ∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a) * (M₂ b - M₃ b)) =
    (∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a) * M₂ b)) -
    (∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a) * M₃ b))
  simp_rw [mul_sub, smul_sub, Finset.sum_sub_distrib]

private theorem matMul_sub_left (A : TracedSuperAlg) (M₁ M₂ M₃ : MatAlg A) :
    matMul A (fun a => M₁ a - M₂ a) M₃ = fun a => matMul A M₁ M₃ a - matMul A M₂ M₃ a := by
  funext c
  have hact_sub : ∀ b x y, matAct A b (x - y) = matAct A b x - matAct A b y := by
    intro b x y; unfold matAct; split_ifs <;> simp [map_sub]
  change ∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a - M₂ a) * M₃ b) =
    (∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a) * M₃ b)) -
    (∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₂ a) * M₃ b))
  simp_rw [hact_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

private theorem matMul_add_right' (A : TracedSuperAlg) (M₁ M₂ M₃ : MatAlg A) :
    matMul A M₁ (fun a => M₂ a + M₃ a) = fun a => matMul A M₁ M₂ a + matMul A M₁ M₃ a := by
  funext c
  change ∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a) * (M₂ b + M₃ b)) =
    (∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a) * M₂ b)) +
    (∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a) * M₃ b))
  simp_rw [mul_add, smul_add, Finset.sum_add_distrib]

private theorem matMul_add_left' (A : TracedSuperAlg) (M₁ M₂ M₃ : MatAlg A) :
    matMul A (fun a => M₁ a + M₂ a) M₃ = fun a => matMul A M₁ M₃ a + matMul A M₂ M₃ a :=
  matMul_add_left A M₁ M₂ M₃

private theorem matMul_smul_left (A : TracedSuperAlg) (z : ℂ) (M₁ M₂ : MatAlg A) :
    matMul A (fun a => z • M₁ a) M₂ = fun a => z • matMul A M₁ M₂ a := by
  funext c
  change ∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (z • M₁ a) * M₂ b) =
    z • ∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a) * M₂ b)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [matAct_smul, smul_mul_assoc, smul_comm]

private theorem matMul_smul_right (A : TracedSuperAlg) (z : ℂ) (M₁ M₂ : MatAlg A) :
    matMul A M₁ (fun a => z • M₂ a) = fun a => z • matMul A M₁ M₂ a := by
  funext c
  change ∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a) * (z • M₂ b)) =
    z • ∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a) * M₂ b)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm, smul_comm]

/-- **This supertrace is a sum of products of two supertraces.** The terms with a single supertrace are zero because `STr 1 = 0`. -/
theorem adjQuadTrace_eq_doubleTrace
    (X₀ X₁ X₂ X₃ : MatAlg (TracedSuperAlg.glSuper K))
    (h0 : MatHomog (TracedSuperAlg.glSuper K) true X₀)
    (h1 : MatHomog (TracedSuperAlg.glSuper K) true X₁)
    (h2 : MatHomog (TracedSuperAlg.glSuper K) true X₂)
    (h3 : MatHomog (TracedSuperAlg.glSuper K) true X₃) :
    let A := TracedSuperAlg.glSuper K
    let mul := matMul A
    let tr := matStr A
    adjQuadTrace K X₀ X₁ X₂ X₃ =
      (tr X₀ * tr (mul (mul X₃ X₂) X₁) - tr X₁ * tr (mul (mul X₃ X₂) X₀) +
       tr X₂ * tr (mul (mul X₃ X₁) X₀) - tr X₃ * tr (mul (mul X₂ X₁) X₀) +
       tr (mul (mul X₁ X₂) X₃) * tr X₀ - tr (mul (mul X₀ X₂) X₃) * tr X₁ +
       tr (mul (mul X₀ X₁) X₃) * tr X₂ - tr (mul (mul X₀ X₁) X₂) * tr X₃) +
      (-tr (mul X₀ X₁) * tr (mul X₃ X₂) + tr (mul X₀ X₂) * tr (mul X₃ X₁) -
        tr (mul X₀ X₃) * tr (mul X₂ X₁) - tr (mul X₁ X₂) * tr (mul X₃ X₀) +
        tr (mul X₁ X₃) * tr (mul X₂ X₀) - tr (mul X₂ X₃) * tr (mul X₁ X₀)) := by
  intro A mul tr
  have hexp : ∀ (p₀ : Bool) (Y : MatAlg (TracedSuperAlg.glSuper K))
      (a : (TracedSuperAlg.glSuper K).Index),
      let s := gradeSign p₀
      let m := matMul (TracedSuperAlg.glSuper K)
      matSuperAd K (!p₀) X₀
        (matSuperAd K p₀ X₁
          (matSuperAd K (!p₀) X₂
            (matSuperAd K p₀ X₃ Y))) a =
      (m (m (m (m (m X₀ X₁) X₂) X₃) Y) (glIdMat K) a +
       m (m (glIdMat K) Y) (m (m (m X₃ X₂) X₁) X₀) a) +
      (s • m (m X₀ Y) (m (m X₃ X₂) X₁) a -
       s • m (m X₁ Y) (m (m X₃ X₂) X₀) a +
       s • m (m X₂ Y) (m (m X₃ X₁) X₀) a -
       s • m (m X₃ Y) (m (m X₂ X₁) X₀) a +
       s • m (m (m (m X₁ X₂) X₃) Y) X₀ a -
       s • m (m (m (m X₀ X₂) X₃) Y) X₁ a +
       s • m (m (m (m X₀ X₁) X₃) Y) X₂ a -
       s • m (m (m (m X₀ X₁) X₂) Y) X₃ a) +
      (-m (m (m X₀ X₁) Y) (m X₃ X₂) a +
        m (m (m X₀ X₂) Y) (m X₃ X₁) a -
        m (m (m X₀ X₃) Y) (m X₂ X₁) a -
        m (m (m X₁ X₂) Y) (m X₃ X₀) a +
        m (m (m X₁ X₃) Y) (m X₂ X₀) a -
        m (m (m X₂ X₃) Y) (m X₁ X₀) a) := by
    intro p₀ Y a
    dsimp only
    have hs_not : gradeSign (!p₀) = -gradeSign p₀ := by cases p₀ <;> simp [gradeSign]
    have hs_sq : gradeSign p₀ * gradeSign p₀ = 1 := by cases p₀ <;> simp [gradeSign]
    rw [glMatMul_idMat_right K, glMatMul_idMat_left K]
    unfold matSuperAd
    simp only [hs_not, neg_smul, sub_neg_eq_add]
    simp only [matMul_sub_right, matMul_sub_left, matMul_add_right', matMul_add_left',
      matMul_smul_right, matMul_smul_left]
    simp only [smul_add, smul_sub, smul_smul, hs_sq, one_smul, matMul_assoc]
    cases p₀ <;> simp only [gradeSign, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul] <;>
      abel
  unfold adjQuadTrace
  have hterm : ∀ m n : Fin K ⊕ Fin K,
      (TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n) •
        (let p₀ := TracedSuperAlg.glIsOdd K (m, n)
         matSuperAd K (!p₀) X₀
           (matSuperAd K p₀ X₁
             (matSuperAd K (!p₀) X₂
               (matSuperAd K p₀ X₃ (glUnitMat K m n)))) (m, n)) =
      let s := TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n
      ((s * 1) • mul (mul (mul (mul (mul X₀ X₁) X₂) X₃) (glUnitMat K m n)) (glIdMat K) (m, n) +
       (s * 1) • mul (mul (glIdMat K) (glUnitMat K m n)) (mul (mul (mul X₃ X₂) X₁) X₀) (m, n)) +
      ((s * s) • mul (mul X₀ (glUnitMat K m n)) (mul (mul X₃ X₂) X₁) (m, n) -
       (s * s) • mul (mul X₁ (glUnitMat K m n)) (mul (mul X₃ X₂) X₀) (m, n) +
       (s * s) • mul (mul X₂ (glUnitMat K m n)) (mul (mul X₃ X₁) X₀) (m, n) -
       (s * s) • mul (mul X₃ (glUnitMat K m n)) (mul (mul X₂ X₁) X₀) (m, n) +
       (s * s) • mul (mul (mul (mul X₁ X₂) X₃) (glUnitMat K m n)) X₀ (m, n) -
       (s * s) • mul (mul (mul (mul X₀ X₂) X₃) (glUnitMat K m n)) X₁ (m, n) +
       (s * s) • mul (mul (mul (mul X₀ X₁) X₃) (glUnitMat K m n)) X₂ (m, n) -
       (s * s) • mul (mul (mul (mul X₀ X₁) X₂) (glUnitMat K m n)) X₃ (m, n)) +
      (-((s * 1) • mul (mul (mul X₀ X₁) (glUnitMat K m n)) (mul X₃ X₂) (m, n)) +
        (s * 1) • mul (mul (mul X₀ X₂) (glUnitMat K m n)) (mul X₃ X₁) (m, n) -
        (s * 1) • mul (mul (mul X₀ X₃) (glUnitMat K m n)) (mul X₂ X₁) (m, n) -
        (s * 1) • mul (mul (mul X₁ X₂) (glUnitMat K m n)) (mul X₃ X₀) (m, n) +
        (s * 1) • mul (mul (mul X₁ X₃) (glUnitMat K m n)) (mul X₂ X₀) (m, n) -
        (s * 1) • mul (mul (mul X₂ X₃) (glUnitMat K m n)) (mul X₁ X₀) (m, n)) := by
    intro m n
    dsimp only
    rw [hexp (TracedSuperAlg.glIsOdd K (m, n)) (glUnitMat K m n) (m, n)]
    rw [glGradeSign_isOdd K m n]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, mul_one]
    rfl
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have heven : ∀ (L R : MatAlg A), MatHomog A false L →
      ∑ m : Fin K ⊕ Fin K, ∑ n : Fin K ⊕ Fin K,
        (TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n * 1) •
          mul (mul L (glUnitMat K m n)) R (m, n) = tr L * tr R := by
    intro L R hL
    simpa only [Bool.false_eq_true, ↓reduceIte] using glTwoSided_supertrace K (p := false) L R hL
  have hodd : ∀ (L R : MatAlg A), MatHomog A true L →
      ∑ m : Fin K ⊕ Fin K, ∑ n : Fin K ⊕ Fin K,
        (TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n *
          (TracedSuperAlg.blockSign K m * TracedSuperAlg.blockSign K n)) •
          mul (mul L (glUnitMat K m n)) R (m, n) = tr L * tr R := by
    intro L R hL
    simpa only [↓reduceIte] using glTwoSided_supertrace K (p := true) L R hL
  have h01 : MatHomog A false (mul X₀ X₁) := by simpa using matMul_homog A h0 h1
  have h02 : MatHomog A false (mul X₀ X₂) := by simpa using matMul_homog A h0 h2
  have h03 : MatHomog A false (mul X₀ X₃) := by simpa using matMul_homog A h0 h3
  have h12 : MatHomog A false (mul X₁ X₂) := by simpa using matMul_homog A h1 h2
  have h13 : MatHomog A false (mul X₁ X₃) := by simpa using matMul_homog A h1 h3
  have h23 : MatHomog A false (mul X₂ X₃) := by simpa using matMul_homog A h2 h3
  have h123 : MatHomog A true (mul (mul X₁ X₂) X₃) := by simpa using matMul_homog A h12 h3
  have h023 : MatHomog A true (mul (mul X₀ X₂) X₃) := by simpa using matMul_homog A h02 h3
  have h013 : MatHomog A true (mul (mul X₀ X₁) X₃) := by simpa using matMul_homog A h01 h3
  have h012 : MatHomog A true (mul (mul X₀ X₁) X₂) := by simpa using matMul_homog A h01 h2
  have h0123 : MatHomog A false (mul (mul (mul X₀ X₁) X₂) X₃) := by
    simpa using matMul_homog A h012 h3
  rw [heven _ _ h0123, heven _ _ (glIdMat_homog K),
    hodd _ _ h0, hodd _ _ h1, hodd _ _ h2, hodd _ _ h3,
    hodd _ _ h123, hodd _ _ h023, hodd _ _ h013, hodd _ _ h012,
    heven _ _ h01, heven _ _ h02, heven _ _ h03, heven _ _ h12, heven _ _ h13, heven _ _ h23]
  have hid0 : tr (glIdMat K) = 0 := glMatStr_idMat K
  rw [hid0, mul_zero, zero_mul, add_zero, zero_add, neg_mul]

/-- The weight `1/3!` of a closed loop with four vertices, for three holomorphic directions (`Graph.I_cycle`). -/
def squareGraphWeight : ℂ := ((3 : ℕ).factorial : ℂ)⁻¹

theorem squareGraphWeight_eq : squareGraphWeight = 1 / 6 := by
  norm_num [squareGraphWeight, Nat.factorial]

theorem squareGraphWeight_ne_zero : squareGraphWeight ≠ 0 := by
  rw [squareGraphWeight_eq]
  norm_num

/-- **The term of the loop with four vertices**: the weight of the square graph times the integral of this supertrace for `A` and its three
derivatives. -/
def openOneLoop4GonAnomaly : In (bcovOdd (TracedSuperAlg.glSuper K)) 3 :=
  squareGraphWeight •
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      leviCivita i j k • algToIn (bcovOdd (TracedSuperAlg.glSuper K)) 3
        (adjQuadTrace K (fieldA (TracedSuperAlg.glSuper K))
          (derivA (TracedSuperAlg.glSuper K) i)
          (derivA (TracedSuperAlg.glSuper K) j)
          (derivA (TracedSuperAlg.glSuper K) k))

private theorem leviCivita_sum_cyc {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Fin 3 → Fin 3 → Fin 3 → M) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i j k =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f k i j := by
  trans ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i j k
  · exact Finset.sum_comm
  trans ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, leviCivita i j k • f i j k
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [leviCivita_cyc i j k]

private theorem leviCivita_sum_swap12 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Fin 3 → Fin 3 → Fin 3 → M) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f j i k =
      -∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i j k := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [leviCivita_swap_12, neg_smul]

private theorem leviCivita_sum_swap23 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Fin 3 → Fin 3 → Fin 3 → M) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i k j =
      -∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i j k := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [leviCivita_swap_23, neg_smul]

private theorem leviCivita_sum_swap13 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Fin 3 → Fin 3 → Fin 3 → M) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f k j i =
      -∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i j k := by
  trans ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, leviCivita i j k • f k j i
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  trans ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j k • f k j i
  · exact Finset.sum_comm
  trans ∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3, leviCivita i j k • f k j i
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leviCivita_swap_13, neg_smul]

private theorem open4Gon_13_sum (A : TracedSuperAlg) :
    let mul := matMul A
    let tr := matStr A
    let fA := fieldA A
    let dA := derivA A
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • algToIn (bcovOdd A) 3
      (tr fA * tr (mul (mul (dA k) (dA j)) (dA i)) - tr (dA i) * tr (mul (mul (dA k) (dA j)) fA) +
       tr (dA j) * tr (mul (mul (dA k) (dA i)) fA) - tr (dA k) * tr (mul (mul (dA j) (dA i)) fA) +
       tr (mul (mul (dA i) (dA j)) (dA k)) * tr fA - tr (mul (mul fA (dA j)) (dA k)) * tr (dA i) +
       tr (mul (mul fA (dA i)) (dA k)) * tr (dA j) - tr (mul (mul fA (dA i)) (dA j)) * tr (dA k)) =
      (-8 : ℂ) • annulus13In A := by
  intro mul tr fA dA
  have hA := fieldA_homog A
  have hd := derivA_homog A
  have htr_odd_swap : ∀ (U V : MatAlg A), MatHomog A true U → MatHomog A true V →
      tr U * tr V = -(tr V * tr U) := by
    intro U V hU hV
    have hrU : reflectFields (bcovOdd A) 3 (tr U) = -tr U := by simpa [tr] using matStr_reflect A hU
    have hrV : reflectFields (bcovOdd A) 3 (tr V) = -tr V := by simpa [tr] using matStr_reflect A hV
    have h := alg_odd_comm hrU (tr V)
    rw [hrV, mul_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have htr3_cyc : ∀ (U V W : MatAlg A), MatHomog A true U → MatHomog A true V → MatHomog A true W →
      tr (mul (mul U V) W) = tr (mul (mul W U) V) := by
    intro U V W hU hV hW
    have hUV : MatHomog A false (mul U V) := by simpa [mul] using matMul_homog A hU hV
    simpa [tr, mul, superSign, matMul_assoc] using matStr_comm A hUV hW
  have hmul3 : ∀ (U V W : MatAlg A), MatHomog A true U → MatHomog A true V → MatHomog A true W →
      MatHomog A true (mul (mul U V) W) := fun U V W hU hV hW => by
    simpa [mul] using matMul_homog A (matMul_homog A hU hV) hW
  have hibp := annulus13In_ibp A
  simp only [map_add, map_sub, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr fA * tr (mul (mul (dA k) (dA j)) (dA i))) = -annulus13In A := by
    rw [leviCivita_sum_swap13 (fun i j k =>
      algToIn (bcovOdd A) 3 (tr fA * tr (mul (mul (dA i) (dA j)) (dA k))))]
    rfl
  have s2 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (dA i) * tr (mul (mul (dA k) (dA j)) fA)) = annulus13In A := by
    have heq : ∀ i j k : Fin 3,
        tr (dA i) * tr (mul (mul (dA k) (dA j)) fA) = tr (dA i) * tr (mul (mul fA (dA k)) (dA j)) :=
      fun i j k => by rw [htr3_cyc _ _ _ (hd k) (hd j) hA]
    simp_rw [heq]
    rw [leviCivita_sum_swap23 (fun i j k =>
      algToIn (bcovOdd A) 3 (tr (dA i) * tr (mul (mul fA (dA j)) (dA k)))), hibp, neg_neg]
  have s3 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (dA j) * tr (mul (mul (dA k) (dA i)) fA)) = -annulus13In A := by
    have heq : ∀ i j k : Fin 3,
        tr (dA j) * tr (mul (mul (dA k) (dA i)) fA) = tr (dA j) * tr (mul (mul fA (dA k)) (dA i)) :=
      fun i j k => by rw [htr3_cyc _ _ _ (hd k) (hd i) hA]
    simp_rw [heq]
    rw [leviCivita_sum_cyc (fun i j k =>
      algToIn (bcovOdd A) 3 (tr (dA j) * tr (mul (mul fA (dA k)) (dA i)))), hibp]
  have s4 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (dA k) * tr (mul (mul (dA j) (dA i)) fA)) = annulus13In A := by
    have heq : ∀ i j k : Fin 3,
        tr (dA k) * tr (mul (mul (dA j) (dA i)) fA) = tr (dA k) * tr (mul (mul fA (dA j)) (dA i)) :=
      fun i j k => by rw [htr3_cyc _ _ _ (hd j) (hd i) hA]
    simp_rw [heq]
    rw [leviCivita_sum_swap12 (fun i j k =>
      algToIn (bcovOdd A) 3 (tr (dA k) * tr (mul (mul fA (dA i)) (dA j)))),
      leviCivita_sum_cyc, leviCivita_sum_cyc, hibp, neg_neg]
  have s5 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (mul (mul (dA i) (dA j)) (dA k)) * tr fA) = -annulus13In A := by
    have heq : ∀ i j k : Fin 3,
        tr (mul (mul (dA i) (dA j)) (dA k)) * tr fA = -(tr fA * tr (mul (mul (dA i) (dA j)) (dA k))) :=
      fun i j k => htr_odd_swap _ _ (hmul3 _ _ _ (hd i) (hd j) (hd k)) hA
    simp_rw [heq, map_neg, smul_neg, Finset.sum_neg_distrib]
    rfl
  have s6 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (mul (mul fA (dA j)) (dA k)) * tr (dA i)) = annulus13In A := by
    have heq : ∀ i j k : Fin 3,
        tr (mul (mul fA (dA j)) (dA k)) * tr (dA i) = -(tr (dA i) * tr (mul (mul fA (dA j)) (dA k))) :=
      fun i j k => htr_odd_swap _ _ (hmul3 _ _ _ hA (hd j) (hd k)) (hd i)
    simp_rw [heq, map_neg, smul_neg, Finset.sum_neg_distrib]
    rw [hibp, neg_neg]
  have s7 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (mul (mul fA (dA i)) (dA k)) * tr (dA j)) = -annulus13In A := by
    have heq : ∀ i j k : Fin 3,
        tr (mul (mul fA (dA i)) (dA k)) * tr (dA j) = -(tr (dA j) * tr (mul (mul fA (dA i)) (dA k))) :=
      fun i j k => htr_odd_swap _ _ (hmul3 _ _ _ hA (hd i) (hd k)) (hd j)
    simp_rw [heq, map_neg, smul_neg, Finset.sum_neg_distrib]
    rw [leviCivita_sum_swap12 (fun i j k =>
      algToIn (bcovOdd A) 3 (tr (dA i) * tr (mul (mul fA (dA j)) (dA k)))), hibp, neg_neg]
  have s8 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (mul (mul fA (dA i)) (dA j)) * tr (dA k)) = annulus13In A := by
    have heq : ∀ i j k : Fin 3,
        tr (mul (mul fA (dA i)) (dA j)) * tr (dA k) = -(tr (dA k) * tr (mul (mul fA (dA i)) (dA j))) :=
      fun i j k => htr_odd_swap _ _ (hmul3 _ _ _ hA (hd i) (hd j)) (hd k)
    simp_rw [heq, map_neg, smul_neg, Finset.sum_neg_distrib]
    rw [leviCivita_sum_cyc (fun i j k =>
      algToIn (bcovOdd A) 3 (tr (dA k) * tr (mul (mul fA (dA i)) (dA j)))),
      leviCivita_sum_cyc, hibp, neg_neg]
  rw [s1, s2, s3, s4, s5, s6, s7, s8]
  have h8 : (-8 : ℂ) = (-1) + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) := by norm_num
  rw [h8]
  simp only [add_smul, neg_one_smul]
  abel

private theorem open4Gon_22_sum (A : TracedSuperAlg) :
    let mul := matMul A
    let tr := matStr A
    let fA := fieldA A
    let dA := derivA A
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • algToIn (bcovOdd A) 3
      (-tr (mul fA (dA i)) * tr (mul (dA k) (dA j)) + tr (mul fA (dA j)) * tr (mul (dA k) (dA i)) -
       tr (mul fA (dA k)) * tr (mul (dA j) (dA i)) - tr (mul (dA i) (dA j)) * tr (mul (dA k) fA) +
       tr (mul (dA i) (dA k)) * tr (mul (dA j) fA) - tr (mul (dA j) (dA k)) * tr (mul (dA i) fA)) =
      (6 : ℂ) • annulus22In A := by
  intro mul tr fA dA
  have hA := fieldA_homog A
  have hd := derivA_homog A
  have htr_even_swap : ∀ (U V : MatAlg A), MatHomog A false U → MatHomog A false V →
      tr U * tr V = tr V * tr U := by
    intro U V hU _
    have hrU : reflectFields (bcovOdd A) 3 (tr U) = tr U := by simpa [tr] using matStr_reflect A hU
    exact alg_even_comm hrU (tr V)
  have htr2_swap : ∀ (U V : MatAlg A), MatHomog A true U → MatHomog A true V →
      tr (mul U V) = -tr (mul V U) := fun U V hU hV => by
    simpa [tr, mul, superSign] using matStr_comm A hU hV
  have hmul2 : ∀ (U V : MatAlg A), MatHomog A true U → MatHomog A true V →
      MatHomog A false (mul U V) := fun U V hU hV => by
    simpa [mul] using matMul_homog A hU hV
  simp only [neg_mul, map_add, map_sub, map_neg, smul_add, smul_sub, smul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have s9 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (mul fA (dA i)) * tr (mul (dA k) (dA j))) = -annulus22In A := by
    unfold annulus22In
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [htr2_swap _ _ (hd k) (hd j), mul_neg, map_neg, smul_neg]
  have s10 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (mul fA (dA j)) * tr (mul (dA k) (dA i))) = annulus22In A := by
    rw [leviCivita_sum_cyc (fun i j k =>
      algToIn (bcovOdd A) 3 (tr (mul fA (dA j)) * tr (mul (dA k) (dA i))))]; rfl
  have s11 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (mul fA (dA k)) * tr (mul (dA j) (dA i))) = -annulus22In A := by
    have hneg : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3 (tr (mul fA (dA k)) * tr (mul (dA j) (dA i))) =
      -∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3 (tr (mul fA (dA k)) * tr (mul (dA i) (dA j))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [htr2_swap _ _ (hd j) (hd i), mul_neg, map_neg, smul_neg]
    rw [hneg, leviCivita_sum_cyc (fun i j k =>
      algToIn (bcovOdd A) 3 (tr (mul fA (dA k)) * tr (mul (dA i) (dA j)))), leviCivita_sum_cyc]; rfl
  have s12 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (mul (dA i) (dA j)) * tr (mul (dA k) fA)) = -annulus22In A := by
    have heq : ∀ i j k : Fin 3,
        tr (mul (dA i) (dA j)) * tr (mul (dA k) fA) = -(tr (mul fA (dA k)) * tr (mul (dA i) (dA j))) :=
      fun i j k => by
        rw [htr2_swap _ _ (hd k) hA, mul_neg,
          htr_even_swap _ _ (hmul2 _ _ (hd i) (hd j)) (hmul2 _ _ hA (hd k))]
    simp_rw [heq, map_neg, smul_neg, Finset.sum_neg_distrib]
    rw [leviCivita_sum_cyc (fun i j k =>
      algToIn (bcovOdd A) 3 (tr (mul fA (dA k)) * tr (mul (dA i) (dA j)))), leviCivita_sum_cyc]; rfl
  have s13 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (mul (dA i) (dA k)) * tr (mul (dA j) fA)) = annulus22In A := by
    have heq : ∀ i j k : Fin 3,
        tr (mul (dA i) (dA k)) * tr (mul (dA j) fA) = -(tr (mul fA (dA j)) * tr (mul (dA i) (dA k))) :=
      fun i j k => by
        rw [htr2_swap _ _ (hd j) hA, mul_neg,
          htr_even_swap _ _ (hmul2 _ _ (hd i) (hd k)) (hmul2 _ _ hA (hd j))]
    simp_rw [heq, map_neg, smul_neg, Finset.sum_neg_distrib]
    rw [leviCivita_sum_swap12 (fun i j k =>
      algToIn (bcovOdd A) 3 (tr (mul fA (dA i)) * tr (mul (dA j) (dA k)))), neg_neg]; rfl
  have s14 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (tr (mul (dA j) (dA k)) * tr (mul (dA i) fA)) = -annulus22In A := by
    have heq : ∀ i j k : Fin 3,
        tr (mul (dA j) (dA k)) * tr (mul (dA i) fA) = -(tr (mul fA (dA i)) * tr (mul (dA j) (dA k))) :=
      fun i j k => by
        rw [htr2_swap _ _ (hd i) hA, mul_neg,
          htr_even_swap _ _ (hmul2 _ _ (hd j) (hd k)) (hmul2 _ _ hA (hd i))]
    simp_rw [heq, map_neg, smul_neg, Finset.sum_neg_distrib]; rfl
  rw [s9, s10, s11, s12, s13, s14]
  have h6 : (6 : ℂ) = 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
  rw [h6]
  simp only [add_smul, one_smul]
  abel

/-- **The value of this term** in terms of the two functionals of the annulus. -/
theorem openOneLoop4GonAnomaly_eq :
    openOneLoop4GonAnomaly K =
      squareGraphWeight •
        ((-8 : ℂ) • annulus13In (TracedSuperAlg.glSuper K) +
         (6 : ℂ) • annulus22In (TracedSuperAlg.glSuper K)) := by
  unfold openOneLoop4GonAnomaly
  congr 1
  have hexp : ∀ i j k : Fin 3,
      algToIn (bcovOdd (TracedSuperAlg.glSuper K)) 3
        (adjQuadTrace K (fieldA (TracedSuperAlg.glSuper K))
          (derivA (TracedSuperAlg.glSuper K) i)
          (derivA (TracedSuperAlg.glSuper K) j)
          (derivA (TracedSuperAlg.glSuper K) k)) =
      let A := TracedSuperAlg.glSuper K
      let mul := matMul A
      let tr := matStr A
      let fA := fieldA A
      let dA := derivA A
      algToIn (bcovOdd A) 3
        (tr fA * tr (mul (mul (dA k) (dA j)) (dA i)) - tr (dA i) * tr (mul (mul (dA k) (dA j)) fA) +
         tr (dA j) * tr (mul (mul (dA k) (dA i)) fA) - tr (dA k) * tr (mul (mul (dA j) (dA i)) fA) +
         tr (mul (mul (dA i) (dA j)) (dA k)) * tr fA - tr (mul (mul fA (dA j)) (dA k)) * tr (dA i) +
         tr (mul (mul fA (dA i)) (dA k)) * tr (dA j) - tr (mul (mul fA (dA i)) (dA j)) * tr (dA k)) +
      algToIn (bcovOdd A) 3
        (-tr (mul fA (dA i)) * tr (mul (dA k) (dA j)) + tr (mul fA (dA j)) * tr (mul (dA k) (dA i)) -
         tr (mul fA (dA k)) * tr (mul (dA j) (dA i)) - tr (mul (dA i) (dA j)) * tr (mul (dA k) fA) +
         tr (mul (dA i) (dA k)) * tr (mul (dA j) fA) - tr (mul (dA j) (dA k)) * tr (mul (dA i) fA)) := by
    intro i j k
    rw [adjQuadTrace_eq_doubleTrace K _ _ _ _
      (fieldA_homog _) (derivA_homog _ i) (derivA_homog _ j) (derivA_homog _ k), map_add]
  simp_rw [hexp, smul_add, Finset.sum_add_distrib]
  rw [open4Gon_13_sum (TracedSuperAlg.glSuper K), open4Gon_22_sum (TracedSuperAlg.glSuper K)]

end OpenOneLoop4Gon

/-! ### The two terms are proportional -/

section GreenSchwarzCancellation

/-- **The two terms are proportional**, and the factor does not depend on the rank. -/
theorem open_closed_annulus_proportional (K : ℕ) :
    openOneLoop4GonAnomaly K =
      (48 * squareGraphWeight) • closedTreeAnnulusExchange (TracedSuperAlg.glSuper K) := by
  rw [openOneLoop4GonAnomaly_eq, closedTreeAnnulusExchange_eq, smul_smul]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

end GreenSchwarzCancellation

end BCOV
end

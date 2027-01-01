module

public import BCOV.DiskCoupling

/-!
# The bracket with the first disc

The bracket with `∫ μ_{∅,0} STr(A)` is an odd derivation: it sends the open field `A` to `-μ_{∅,0}`
times the unit, and the field `μ_{J,0}` with `|J| = 2` to a derivative of `STr(A)`
(`disk0_binary`).
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

variable (A : TracedSuperAlg)

theorem isOdd_eq_false_of_str {a : A.Index} (h : A.str (A.basis a) ≠ 0) : A.isOdd a = false := by
  by_contra ho
  rw [Bool.not_eq_false] at ho
  have h1 := A.str_parity (A.basis a)
  rw [A.parity_basis, ho, map_smul] at h1
  simp only [gradeSign, ↓reduceIte, smul_eq_mul] at h1
  exact h (by linear_combination -(1 / 2 : ℂ) * h1)

/-- The coordinates of the unit of the gauge algebra. -/
def unitCoeff (b : A.Index) : ℂ := ∑ a, A.str (A.basis a) * A.invMetric a b

theorem unitCoeff_odd {b : A.Index} (hb : A.isOdd b = true) : unitCoeff A b = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : A.str (A.basis a) = 0
  · rw [ha, zero_mul]
  · rw [A.invMetric_eq_zero_of_ne_parity (by rw [isOdd_eq_false_of_str A ha, hb]; decide), mul_zero]

/-- The change of the fields under the bracket with the first disc. -/
def disk0Gen : BCOVField A → Alg (bcovOdd A) 3
  | .closed J 0 =>
      if J.card = 2 then
        -∑ c : Fin 3, (insertSign c J * shuffleSign ∅ (insert c J)) •
          (derivatives (bcovOdd A) 3).D c (matStr A (fieldA A))
      else 0
  | .closed _ (_ + 1) => 0
  | .openF b => -unitCoeff A b • closedJet A ∅ 0

/-- **The bracket with the first disc** as an odd derivation. -/
def disk0Deriv : OddJetDeriv (bcovOdd A) 3 where
  gen := disk0Gen A
  const_zero i := by
    cases i with
    | openF b => simp [disk0Gen, closedJet, constant_jet]
    | closed J k =>
      cases k with
      | succ _ => simp [disk0Gen]
      | zero =>
        dsimp only [disk0Gen]
        split_ifs
        · rw [map_neg, map_sum, neg_eq_zero]
          exact Finset.sum_eq_zero fun a _ => by rw [map_smul, constant_derivative, smul_zero]
        · simp
  parity_flip i := by
    cases i with
    | openF b =>
      dsimp only [disk0Gen]
      cases hb : A.isOdd b with
      | true => rw [unitCoeff_odd A hb]; simp
      | false => rw [map_smul, closedJet, reflect_jet]; simp [fieldSign, bcovOdd, hb]
    | closed J k =>
      cases k with
      | succ k => simp [disk0Gen]
      | zero =>
        dsimp only [disk0Gen]
        split_ifs with h2
        · rw [map_neg, map_sum, smul_neg, Finset.smul_sum]; congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, reflect_derivative, matStr_reflect A (fieldA_homog A)]
          simp [fieldSign, bcovOdd, h2, smul_comm]
        · simp

/-- The word of the first disc is odd. -/
theorem disk0Word_sign {a : A.Index} (ha : A.isOdd a = false) :
    (-1 : ℂ) ^ degree (bcovOdd A) (disk0Word A a) = -1 := by
  have h : oddPlaces (bcovOdd A) (disk0Word A a).label = ({1} : Finset (Fin 2)) := by
    unfold oddPlaces
    refine Finset.ext fun i => Finset.mem_filter.trans ?_
    change Fin 2 at i
    fin_cases i <;> simp [bcovOdd, ha]
  unfold degree
  rw [h, Finset.card_singleton, pow_one]

/-- The letter `A_a` of `μ_{∅,0} A_a` is contracted with a letter of `y`. -/
theorem openChannel_disk0Word (a : A.Index) (ha : A.str (A.basis a) ≠ 0)
    (y : JetWord (BCOVField A) 3) :
    openChannelContraction A (disk0Word A a) y = ∑ j : Fin y.len,
      (if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1) •
        algToIn (bcovOdd A) 3 (polyDeriv (bcovOdd A) (y.jet j)
          (match y.label j with
            | .openF b => -A.invMetric a b • closedJet A ∅ 0
            | _ => 0) * wordRest (bcovOdd A) y j) := by
  have hodd := isOdd_eq_false_of_str A ha
  have hlen : 2 < (disk0Word A a).len + y.len := by
    have := y.pos; change 2 < 2 + y.len; omega
  unfold openChannelContraction
  rw [ite_eq_left hlen, Finset.sum_eq_single (1 : Fin 2)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    cases hj : y.label j with
    | closed J l => simp [isClosedField]
    | openF b =>
      have hdiag : diagonal (3 + 0) 2 = -1 := by unfold diagonal; norm_num
      have hwr : wordRest (bcovOdd A) (disk0Word A a) 1 = closedJet A ∅ 0 := by
        unfold wordRest
        have hflt : (List.finRange 2).filter (· ≠ (1 : Fin 2)) = [0] := by decide
        rw [hflt]; simp [disk0Word, closedJet]
      have hpair : (bcovEmb A).effPair (doubledPairing A) rfl (.openF a) (.openF b) =
        MvPolynomial.C (A.invMetric a b) := bcov_effPair_open A a b
      rw [ite_eq_left (by simp [isClosedField])]
      change (diagonal (3 + 0) 2 * binarySign (bcovOdd A) (disk0Word A a) y 1 j) •
        algToIn (bcovOdd A) 3 (polyDeriv (bcovOdd A)
          (substNeg 3 ((bcovEmb A).effPair (doubledPairing A) rfl (.openF a) (.openF b) * 1) *
            y.jet j) (wordRest (bcovOdd A) (disk0Word A a) 1) * wordRest (bcovOdd A) y j) = _
      have hsub : substNeg 3 (MvPolynomial.C (A.invMetric a b)) = MvPolynomial.C (A.invMetric a b) := by
        unfold substNeg
        rw [MvPolynomial.aeval_C]
        rfl
      rw [hwr, hpair, mul_one, hsub, hdiag, map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp,
        polyDeriv_C]
      cases hb : A.isOdd b with
      | true =>
        have h0 : A.invMetric a b = 0 :=
          A.invMetric_eq_zero_of_ne_parity (by rw [hodd, hb]; decide)
        simp [h0]
      | false =>
        have hs : bcovOdd A ((disk0Word A a).label 1) = bcovOdd A (y.label j) := by
          rw [hj]
          simp [bcovOdd, hodd, hb]
        rw [binarySign_odd_same (bcovOdd A) (disk0Word A a) y 1 j (disk0Word_sign A hodd) hs]
        have h1 : bcovOdd A ((disk0Word A a).label 1) = true := by simp [bcovOdd, hodd]
        have h2 : bcovOdd A (.openF b) = true := by simp [bcovOdd, hb]
        have h3 : wordPrefixSign (bcovOdd A) (disk0Word A a).label 1 = 1 := by
          unfold wordPrefixSign
          have h4 : oddPlaces (bcovOdd A) (disk0Word A a).label = ({1} : Finset (Fin 2)) := by
            unfold oddPlaces
            refine Finset.ext fun i => Finset.mem_filter.trans ?_
            change Fin 2 at i
            fin_cases i <;> simp [bcovOdd, hodd]
          rw [h4]
          exact (congrArg ((-1 : ℂ) ^ ·)
            (by decide : (({1} : Finset (Fin 2)).filter (· < 1)).card = 0)).trans (pow_zero _)
        rw [ite_eq_left h1, h3, one_mul, h2, ite_eq_left rfl]
        simp only [map_smul, smul_mul_assoc, smul_smul, neg_smul, neg_mul, one_mul, map_neg, smul_neg]
  · intro i _ hi
    have hi1 : i = 0 := by fin_cases i <;> [rfl; exact (hi rfl).elim]
    subst hi1
    exact Finset.sum_eq_zero fun j _ => by simp [isClosedField]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The letter `μ_{∅,0}` of `μ_{∅,0} A_a` is contracted with a letter of `y`. -/
theorem closedChannel_disk0Word (a : A.Index) (ha : A.str (A.basis a) ≠ 0)
    (y : JetWord (BCOVField A) 3) :
    closedChannelContraction A (disk0Word A a) y =
      ∑ j : Fin y.len,
        (if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A) (y.jet j)
              (match y.label j with
              | .closed J 0 =>
                -∑ c : Fin 3, (insertSign c J * shuffleSign ∅ (insert c J)) •
                  (derivatives (bcovOdd A) 3).D c (openJet A a)
              | _ => 0) * wordRest (bcovOdd A) y j) := by
  have hodd_a : A.isOdd a = false := by
    by_contra h
    have ht : A.isOdd a = true := by cases hm : A.isOdd a <;> simp_all
    have hsp := A.str_parity (A.basis a)
    rw [A.parity_basis a, map_smul, smul_eq_mul] at hsp
    simp only [gradeSign, ht, ↓reduceIte, neg_one_mul] at hsp
    have h2 : (2 : ℂ) * A.str (A.basis a) = 0 := by linear_combination -hsp
    exact ha ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hdeg0 : (-1 : ℂ) ^ degree (bcovOdd A) (disk0Word A a) = -1 := by
    have hcard : degree (bcovOdd A) (disk0Word A a) = 1 := by
      unfold degree oddPlaces
      have hset : (Finset.univ.filter fun r : Fin 2 =>
          bcovOdd A ((disk0Word A a).label r) = true) = {(1 : Fin 2)} := by
        ext r
        rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
        · rw [Finset.mem_filter, Finset.mem_singleton]
          simp [bcovOdd]
        · rw [Finset.mem_filter, Finset.mem_singleton]
          simp [bcovOdd, hodd_a]
      rw [hset, Finset.card_singleton]
    rw [hcard]; norm_num
  have hlen : 2 < (disk0Word A a).len + y.len := by
    have := y.pos; change 2 < 2 + y.len; omega
  unfold closedChannelContraction
  rw [ite_eq_left hlen, Finset.sum_eq_single (0 : Fin 2)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    cases hj : y.label j with
    | openF b => simp [isClosedField]
    | closed J l =>
      cases l with
      | succ l =>
        have hpair0 : (bcovEmb A).effPair (doubledPairing A) rfl (.closed ∅ 0) (.closed J (l + 1)) = 0 :=
          bcov_effPair_higher_right A (.closed ∅ 0) J l
        simp [isClosedField, disk0Word, hpair0]
      | zero =>
        simp only [isClosedField, disk0Word, Matrix.cons_val_zero, bcovEmb]
        have hdiag : diagonal (3 + 0) 2 = -1 := by unfold diagonal; norm_num
        have hpar : bcovOdd A ((disk0Word A a).label 0) = false := by simp [bcovOdd]
        have hpair := bcov_effPair_closed_zero A ∅ J
        have hwr : wordRest (bcovOdd A) (disk0Word A a) 0 = openJet A a := by
          unfold wordRest
          have hflt : (List.finRange 2).filter (· ≠ (0 : Fin 2)) = [1] := by decide
          rw [hflt]; simp [disk0Word, openJet]
        change (diagonal (3 + 0) 2 * binarySign (bcovOdd A) (disk0Word A a) y 0 j) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A)
              (substNeg 3 ((bcovEmbedding A).effPair (doubledPairing A) rfl (.closed ∅ 0) (.closed J 0) * 1) *
                y.jet j)
              (wordRest (bcovOdd A) (disk0Word A a) 0) *
            wordRest (bcovOdd A) y j) = _
        rw [hwr, hpair, mul_one]
        by_cases hJ2 : J.card = 2
        · have hjodd : bcovOdd A (y.label j) = false := by rw [hj]; simp [bcovOdd, hJ2]
          have hbs : binarySign (bcovOdd A) (disk0Word A a) y 0 j = 1 := by
            rw [binarySign_odd_same (bcovOdd A) (disk0Word A a) y 0 j hdeg0 (hpar.trans hjodd.symm)]
            simp [bcovOdd]
          rw [hdiag, hbs, mul_one, neg_one_smul]
          have hjodd' : bcovOdd A (.closed J 0) = false := by simp [bcovOdd, hJ2]
          rw [hjodd']
          simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
          have hsub : substNeg 3 (-∑ c : Fin 3, MvPolynomial.C (insertSign c J * shuffleSign ∅ (insert c J)) *
              MvPolynomial.X c) =
              ∑ c : Fin 3, MvPolynomial.C (insertSign c J * shuffleSign ∅ (insert c J)) *
                MvPolynomial.X c := by
            rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ => by
              rw [map_mul, substNeg_X]; unfold substNeg; rw [MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap]; ring
          rw [hsub, ← map_neg, ← neg_mul]
          congr 1; congr 1
          rw [map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, map_sum, LinearMap.sum_apply,
            map_neg, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, polyDeriv_C, polyDeriv_X,
            map_smul, ← polyDeriv_comm_D (bcovOdd A) (y.jet j) c (openJet A a)]
        · have hzero : ∀ c : Fin 3, insertSign c J * shuffleSign ∅ (insert c J) = 0 := by
            intro c
            by_cases hc : c ∈ J
            · simp [insertSign, hc]
            · by_cases hs : shuffleSign ∅ (insert c J) = 0
              · simp [hs]
              · exfalso
                have hcard := card_add_eq_three_of_shuffleSign_ne_zero hs
                rw [Finset.card_empty, zero_add, Finset.card_insert_of_notMem hc] at hcard
                omega
          simp [hzero]
  · intro i _ hi
    have hi1 : i = 1 := by fin_cases i <;> [exact (hi rfl).elim; rfl]
    subst hi1
    refine Finset.sum_eq_zero fun j _ => by simp [isClosedField]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **The bracket with the first disc** is an odd derivation. -/
theorem disk0_binary (y : JetWord (BCOVField A) 3) :
    ∑ a : A.Index, A.str (A.basis a) •
      (bcovEmb A).effBinaryContraction (doubledPairing A) (disk0Word A a) y =
        (disk0Deriv A).toIn ((trivialPairing (bcovOdd A) 3 0).wordClass y) := by
  let e (j : Fin y.len) : ℂ :=
    if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1
  let v (a : A.Index) (j : Fin y.len) : Alg (bcovOdd A) 3 :=
    (match y.label j with
      | .closed J 0 => -∑ c : Fin 3, (insertSign c J * shuffleSign ∅ (insert c J)) •
          (derivatives (bcovOdd A) 3).D c (openJet A a)
      | _ => 0) +
    (match y.label j with
      | .openF b => -A.invMetric a b • closedJet A ∅ 0
      | _ => 0)
  have h1 (a : A.Index) : A.str (A.basis a) •
      (bcovEmb A).effBinaryContraction (doubledPairing A) (disk0Word A a) y =
        ∑ j, e j • algToIn (bcovOdd A) 3 (polyDeriv (bcovOdd A) (y.jet j)
          (A.str (A.basis a) • v a j) * wordRest (bcovOdd A) y j) := by
    by_cases ha : A.str (A.basis a) = 0
    · simp only [ha, zero_smul, map_zero, zero_mul, smul_zero, Finset.sum_const_zero]
    · rw [effBinaryContraction_eq_closed_add_open, closedChannel_disk0Word A a ha,
        openChannel_disk0Word A a ha, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_add, ← map_add, ← add_mul, ← map_add,
        map_smul (polyDeriv (bcovOdd A) (y.jet j)), smul_mul_assoc, map_smul (algToIn (bcovOdd A) 3)]
      exact smul_comm _ _ _
  have h2 (j : Fin y.len) : ∑ a, A.str (A.basis a) • v a j = (disk0Deriv A).gen (y.label j) := by
    change _ = disk0Gen A (y.label j)
    simp only [v]
    cases y.label j with
    | openF b =>
      simp only [zero_add, disk0Gen, unitCoeff]
      rw [← Finset.sum_neg_distrib, Finset.sum_smul]
      exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_neg]
    | closed J l =>
      cases l with
      | succ l => simp [disk0Gen]
      | zero =>
        simp only [add_zero, disk0Gen]
        have h3 : ∑ a, A.str (A.basis a) • -∑ c : Fin 3, (insertSign c J * shuffleSign ∅ (insert c J)) •
            (derivatives (bcovOdd A) 3).D c (openJet A a) =
              -∑ c : Fin 3, (insertSign c J * shuffleSign ∅ (insert c J)) •
                (derivatives (bcovOdd A) 3).D c (matStr A (fieldA A)) := by
          simp only [smul_neg, Finset.smul_sum, Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
          refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
          rw [matStr, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [smul_comm, map_smul]
          rfl
        rw [h3]
        split_ifs with hJ2
        · rfl
        · rw [Finset.sum_eq_zero fun c _ => ?_, neg_zero]
          have h4 : insertSign c J * shuffleSign ∅ (insert c J) = 0 := by
            by_cases hc : c ∈ J
            · simp [insertSign, hc]
            · by_cases hs : shuffleSign ∅ (insert c J) = 0
              · simp [hs]
              · exfalso
                have hcard := card_add_eq_three_of_shuffleSign_ne_zero hs
                rw [Finset.card_empty, zero_add, Finset.card_insert_of_notMem hc] at hcard
                omega
          rw [h4, zero_smul]
  rw [wordClass_eq_algToIn, oddJetDeriv_toIn_algToIn, oddJetDeriv_toAlg_word, map_sum,
    Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← Finset.smul_sum, ← map_sum, ← Finset.sum_mul, ← map_sum, h2]

end BCOV.CubicTerm
end

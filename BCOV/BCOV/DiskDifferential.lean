module

public import BCOV.CyclicPolynomials
public import BCOV.LinearPowers

/-!
# The coupling to the disk as a differential

The couplings of one closed field to the disk, contracted with the propagator of the closed fields, give an odd derivation. It replaces a
closed field `μ_{J,0}` by derivatives of traces with `3 - |J|` letters `A`, and the other letters by zero (`disk1ClosedGen`). This is the
binary bracket with the coupling of the disk (`disk1Closed_binary_eq_disk1ClosedDerivIn`).

`univDisk1ClosedDerivAlg` is the same derivation of the universal algebra. It squares to zero, it anticommutes with `D_{t∂}` and with the
Chern–Simons differential, and it is equivariant under `SL(3)` and the scaling.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  TracedSuperAlg MvPolynomial TensorProduct

open scoped Classical DirectSum

/-! ### Linear combinations of closed fields -/

section SingleClosedModel

/-- The linear combinations of closed fields. -/
def SingleClosedSubmodule : Submodule ℂ UnivAlg :=
  Submodule.span ℂ (Set.range fun t : Finset (Fin 3) × ℕ × (Fin 3 → ℕ) =>
    univGen (.closed t.1 t.2.1 t.2.2))

theorem univGen_closed_mem_singleClosed (I : Finset (Fin 3)) (k : ℕ) (p : Fin 3 → ℕ) :
    univGen (.closed I k p) ∈ SingleClosedSubmodule :=
  Submodule.subset_span ⟨(I, k, p), rfl⟩

theorem univSl3Alg_mapsTo_singleClosed (M : Matrix (Fin 3) (Fin 3) ℂ)
    {x : UnivAlg} (hx : x ∈ SingleClosedSubmodule) :
    univSl3Alg M x ∈ SingleClosedSubmodule := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨⟨I, k, p⟩, rfl⟩
  dsimp only
  rw [univSl3Alg_closed]
  refine Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _ ?_
  rw [Finsupp.sum]
  exact Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (univGen_closed_mem_singleClosed _ _ _)

end SingleClosedModel

/-! ### The derivation for a gauge algebra -/

section PhysicalDisk1Closed

variable (A : TracedSuperAlg)

/-- **The values of the derivation on the letters.** Only the closed fields `μ_{J,0}` with `|J| ≤ 2` have a value which is not zero. -/
def disk1ClosedGen : BCOVField A → Alg (bcovOdd A) 3
  | .closed J 0 =>
      if J.card = 2 then
        -∑ a : Fin 3, (insertSign a J * shuffleSign ∅ (insert a J)) •
          (derivatives (bcovOdd A) 3).D a (matStr A (fieldA A))
      else if J.card = 1 then
        (2 : ℂ)⁻¹ • ∑ a : Fin 3, ∑ b : Fin 3,
          (insertSign a J * shuffleSign {b} (insert a J)) •
            (derivatives (bcovOdd A) 3).D a (matStr A (matMul A (fieldA A) (derivA A b)))
      else if J.card = 0 then
        (6 : ℂ)⁻¹ • ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          leviCivita a b c •
            (derivatives (bcovOdd A) 3).D a
              (matStr A (matMul A (matMul A (fieldA A) (derivA A b)) (derivA A c)))
      else 0
  | .closed _ (_ + 1) => 0
  | .openF _ => 0

theorem disk1ClosedGen_const_zero (i : BCOVField A) :
    constant (bcovOdd A) 3 (disk1ClosedGen A i) = 0 := by
  cases i with
  | openF _ => simp [disk1ClosedGen]
  | closed J k =>
    cases k with
    | succ _ => simp [disk1ClosedGen]
    | zero =>
      dsimp only [disk1ClosedGen]
      split_ifs
      · rw [map_neg, map_sum, neg_eq_zero]
        exact Finset.sum_eq_zero fun a _ => by rw [map_smul, constant_derivative, smul_zero]
      · rw [map_smul, map_sum]
        exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => by
          rw [map_sum]; exact Finset.sum_eq_zero fun b _ => by rw [map_smul, constant_derivative, smul_zero])
      · rw [map_smul, map_sum]
        exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => by
          rw [map_sum]; exact Finset.sum_eq_zero fun b _ => by
            rw [map_sum]; exact Finset.sum_eq_zero fun c _ => by rw [map_smul, constant_derivative, smul_zero])
      · simp

theorem disk1ClosedGen_reflect (i : BCOVField A) :
    reflectFields (bcovOdd A) 3 (disk1ClosedGen A i) =
      (-fieldSign (bcovOdd A) i) • disk1ClosedGen A i := by
  cases i with
  | openF a => simp [disk1ClosedGen]
  | closed J k =>
    cases k with
    | succ k => simp [disk1ClosedGen]
    | zero =>
      dsimp only [disk1ClosedGen]
      split_ifs with h2 h1 h0
      · rw [map_neg, map_sum, smul_neg, Finset.smul_sum]; congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, reflect_derivative, matStr_reflect A (fieldA_homog A)]
        simp [fieldSign, bcovOdd, h2, smul_comm]
      · rw [map_smul, map_sum, smul_comm]; congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hhom : MatHomog A false (matMul A (fieldA A) (derivA A b)) :=
          matMul_homog A (fieldA_homog A) (derivA_homog A b)
        rw [map_smul, reflect_derivative, matStr_reflect A hhom]
        simp [fieldSign, bcovOdd, h1]
      · rw [map_smul, map_sum, smul_comm]; congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hhom : MatHomog A true (matMul A (matMul A (fieldA A) (derivA A b)) (derivA A c)) :=
          matMul_homog A (matMul_homog A (fieldA_homog A) (derivA_homog A b)) (derivA_homog A c)
        rw [map_smul, reflect_derivative, matStr_reflect A hhom]
        simp [fieldSign, bcovOdd, h0, smul_comm]
      · simp

/-- The derivation with these values. -/
def disk1ClosedOddDeriv : OddJetDeriv (bcovOdd A) 3 where
  gen := disk1ClosedGen A
  const_zero := disk1ClosedGen_const_zero A
  parity_flip := disk1ClosedGen_reflect A

def disk1ClosedDerivAlg : Alg (bcovOdd A) 3 →ₗ[ℂ] Alg (bcovOdd A) 3 :=
  (disk1ClosedOddDeriv A).toAlg

def disk1ClosedDerivIn : In (bcovOdd A) 3 →ₗ[ℂ] In (bcovOdd A) 3 :=
  (disk1ClosedOddDeriv A).toIn

private theorem closedChannel_disk0Word (a : A.Index) (ha : A.str (A.basis a) ≠ 0)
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

private theorem closedChannel_disk10Word (b : Fin 3) (u v : A.Index) (huv : A.metric u v ≠ 0)
    (y : JetWord (BCOVField A) 3) :
    closedChannelContraction A (disk10Word A (b, u, v)) y =
      ∑ j : Fin y.len,
        (if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A) (y.jet j)
              (match y.label j with
              | .closed J 0 =>
                if J.card = 1 then
                  -∑ a : Fin 3, (insertSign a J * shuffleSign {b} (insert a J)) •
                    (derivatives (bcovOdd A) 3).D a (openJet A u * openDerivJet A b v)
                else 0
              | _ => 0) * wordRest (bcovOdd A) y j) := by
  have hlen10 : 2 < (disk10Word A (b, u, v)).len + y.len := by
    have := y.pos; change 2 < 3 + y.len; omega
  have hdeg10 : (-1 : ℂ) ^ degree (bcovOdd A) (disk10Word A (b, u, v)) = -1 :=
    disk10Word_degree_odd A (p := (b, u, v)) huv
  unfold closedChannelContraction
  rw [ite_eq_left hlen10, Finset.sum_eq_single (0 : Fin 3)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    cases hj : y.label j with
    | openF d => simp [isClosedField]
    | closed J l =>
      cases l with
      | succ l =>
        have hpair0 : (bcovEmb A).effPair (doubledPairing A) rfl (.closed {b} 0) (.closed J (l + 1)) = 0 :=
          bcov_effPair_higher_right A (.closed {b} 0) J l
        simp [isClosedField, disk10Word, hpair0]
      | zero =>
        simp only [isClosedField, disk10Word, Matrix.cons_val_zero, bcovEmb]
        have hdiag : diagonal (3 + 0) 2 = -1 := by unfold diagonal; norm_num
        have hwr : wordRest (bcovOdd A) (disk10Word A (b, u, v)) 0 =
            openJet A u * openDerivJet A b v := by
          unfold wordRest
          have hflt : (List.finRange 3).filter (· ≠ (0 : Fin 3)) = [1, 2] := by decide
          rw [hflt]; simp [disk10Word, openJet, openDerivJet, polyDeriv_X]
        change (diagonal (3 + 0) 2 * binarySign (bcovOdd A) (disk10Word A (b, u, v)) y 0 j) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A)
              (substNeg 3 ((bcovEmbedding A).effPair (doubledPairing A) rfl (.closed {b} 0) (.closed J 0) * 1) *
                y.jet j)
              (wordRest (bcovOdd A) (disk10Word A (b, u, v)) 0) *
            wordRest (bcovOdd A) y j) = _
        rw [hwr, bcov_effPair_closed_zero A {b} J, mul_one]
        by_cases hJ1 : J.card = 1
        · rw [ite_eq_left hJ1]
          have hpar : bcovOdd A ((disk10Word A (b, u, v)).label 0) = bcovOdd A (y.label j) := by
            rw [hj]; simp [bcovOdd, hJ1]
          have hodd0 : bcovOdd A ((disk10Word A (b, u, v)).label 0) = true := by
            simp [bcovOdd]
          have hoddJ : bcovOdd A (.closed J 0) = true := by simp [bcovOdd, hJ1]
          have hsp0 : wordPrefixSign (bcovOdd A) (disk10Word A (b, u, v)).label 0 = 1 := by
            unfold wordPrefixSign oddPlaces
            have : (Finset.univ.filter (fun r : Fin 3 =>
                bcovOdd A ((disk10Word A (b, u, v)).label r) = true)).filter (· < 0) = ∅ := by
              ext r; simp
            rw [this]; simp
          rw [binarySign_odd_same (bcovOdd A) _ _ 0 j hdeg10 hpar, hodd0, hoddJ,
            ite_eq_left rfl, ite_eq_left rfl, hsp0, one_mul, hdiag, mul_comm (-1 : ℂ),
            ← smul_smul, neg_one_smul]
          congr 1
          have hsub : substNeg 3 (-∑ a : Fin 3, MvPolynomial.C (insertSign a J * shuffleSign {b} (insert a J)) *
              MvPolynomial.X a) =
              ∑ a : Fin 3, MvPolynomial.C (insertSign a J * shuffleSign {b} (insert a J)) *
                MvPolynomial.X a := by
            rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => by
              rw [map_mul, substNeg_X]; unfold substNeg; rw [MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap]; ring
          rw [hsub, ← map_neg, ← neg_mul]
          congr 1; congr 1
          rw [map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, map_sum, LinearMap.sum_apply,
            map_neg, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, polyDeriv_C, polyDeriv_X,
            map_smul, ← polyDeriv_comm_D (bcovOdd A) (y.jet j) a (openJet A u * openDerivJet A b v)]
        · rw [ite_eq_right hJ1]
          have hzero : ∀ a : Fin 3, insertSign a J * shuffleSign {b} (insert a J) = 0 := by
            intro a
            by_cases ha : a ∈ J
            · simp [insertSign, ha]
            · by_cases hs : shuffleSign {b} (insert a J) = 0
              · simp [hs]
              · exfalso
                have hcard := card_add_eq_three_of_shuffleSign_ne_zero hs
                rw [Finset.card_singleton, Finset.card_insert_of_notMem ha] at hcard; omega
          simp [hzero]
  · intro i _ hi
    fin_cases i
    · exact (hi rfl).elim
    · refine Finset.sum_eq_zero fun j _ => by simp [isClosedField]
    · refine Finset.sum_eq_zero fun j _ => by simp [isClosedField]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem closedChannel_disk20Word (b c : Fin 3) (u v w : A.Index)
    (hbc : pairSign b c ≠ 0) (hcub : A.cubic u v w ≠ 0) (y : JetWord (BCOVField A) 3) :
    closedChannelContraction A (disk20Word A (b, c, u, v, w)) y =
      ∑ j : Fin y.len,
        (if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A) (y.jet j)
              (match y.label j with
              | .closed J 0 =>
                if J.card = 0 then
                  -∑ a : Fin 3, (insertSign a J * shuffleSign {b, c} (insert a J)) •
                    (derivatives (bcovOdd A) 3).D a
                      (openJet A u * openDerivJet A b v * openDerivJet A c w)
                else 0
              | _ => 0) * wordRest (bcovOdd A) y j) := by
  have hlen20 : 2 < (disk20Word A (b, c, u, v, w)).len + y.len := by
    have := y.pos; change 2 < 4 + y.len; omega
  have hcard_bc : ({b, c} : Finset (Fin 3)).card = 2 := card_pair_of_pairSign_ne_zero hbc
  have hdeg20 : (-1 : ℂ) ^ degree (bcovOdd A) (disk20Word A (b, c, u, v, w)) = -1 := by
    have hodd_sum := cubic_parity_even A hcub
    have hdeg_eq : degree (bcovOdd A) (disk20Word A (b, c, u, v, w)) =
        (!A.isOdd u).toNat + (!A.isOdd v).toNat + (!A.isOdd w).toNat := by
      unfold degree oddPlaces
      rw [Finset.card_filter, Fin.sum_univ_four]
      simp [bcovOdd, hcard_bc]
      cases A.isOdd u <;> cases A.isOdd v <;> cases A.isOdd w <;> rfl
    rw [hdeg_eq]
    cases h1 : A.isOdd u <;> cases h2 : A.isOdd v <;> cases h3 : A.isOdd w <;>
      simp_all
    norm_num
  unfold closedChannelContraction
  rw [ite_eq_left hlen20, Finset.sum_eq_single (0 : Fin 4)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    cases hj : y.label j with
    | openF d => simp [isClosedField]
    | closed J l =>
      cases l with
      | succ l =>
        have hpair0 : (bcovEmb A).effPair (doubledPairing A) rfl (.closed {b, c} 0) (.closed J (l + 1)) = 0 :=
          bcov_effPair_higher_right A (.closed {b, c} 0) J l
        simp [isClosedField, disk20Word, hpair0]
      | zero =>
        simp only [isClosedField, disk20Word, Matrix.cons_val_zero, bcovEmb]
        have hdiag : diagonal (3 + 0) 2 = -1 := by unfold diagonal; norm_num
        have hwr : wordRest (bcovOdd A) (disk20Word A (b, c, u, v, w)) 0 =
            openJet A u * openDerivJet A b v * openDerivJet A c w := by
          unfold wordRest
          have hflt : (List.finRange 4).filter (· ≠ (0 : Fin 4)) = [1, 2, 3] := by decide
          rw [hflt]; simp [disk20Word, openJet, openDerivJet, polyDeriv_X, mul_assoc]
        change (diagonal (3 + 0) 2 * binarySign (bcovOdd A) (disk20Word A (b, c, u, v, w)) y 0 j) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A)
              (substNeg 3 ((bcovEmbedding A).effPair (doubledPairing A) rfl (.closed {b, c} 0) (.closed J 0) * 1) *
                y.jet j)
              (wordRest (bcovOdd A) (disk20Word A (b, c, u, v, w)) 0) *
            wordRest (bcovOdd A) y j) = _
        rw [hwr, bcov_effPair_closed_zero A {b, c} J, mul_one]
        by_cases hJ0 : J.card = 0
        · rw [ite_eq_left hJ0]
          have hpar : bcovOdd A ((disk20Word A (b, c, u, v, w)).label 0) = bcovOdd A (y.label j) := by
            rw [hj]; simp [bcovOdd, hcard_bc, hJ0]
          have hodd0 : bcovOdd A ((disk20Word A (b, c, u, v, w)).label 0) = false := by
            simp [bcovOdd, hcard_bc]
          have hoddJ : bcovOdd A (.closed J 0) = false := by simp [bcovOdd, hJ0]
          rw [binarySign_odd_same (bcovOdd A) _ _ 0 j hdeg20 hpar, hodd0, hoddJ]
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_smul, hdiag, neg_one_smul]
          have hsub : substNeg 3 (-∑ a : Fin 3, MvPolynomial.C (insertSign a J * shuffleSign {b, c} (insert a J)) *
              MvPolynomial.X a) =
              ∑ a : Fin 3, MvPolynomial.C (insertSign a J * shuffleSign {b, c} (insert a J)) *
                MvPolynomial.X a := by
            rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => by
              rw [map_mul, substNeg_X]; unfold substNeg; rw [MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap]; ring
          rw [hsub, ← map_neg, ← neg_mul]
          congr 1; congr 1
          rw [map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, map_sum, LinearMap.sum_apply,
            map_neg, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, polyDeriv_C, polyDeriv_X,
            map_smul, ← polyDeriv_comm_D (bcovOdd A) (y.jet j) a (openJet A u * openDerivJet A b v * openDerivJet A c w)]
        · rw [ite_eq_right hJ0]
          have hzero : ∀ a : Fin 3, insertSign a J * shuffleSign {b, c} (insert a J) = 0 := by
            intro a
            by_cases ha : a ∈ J
            · simp [insertSign, ha]
            · by_cases hs : shuffleSign {b, c} (insert a J) = 0
              · simp [hs]
              · exfalso
                have hcard := card_add_eq_three_of_shuffleSign_ne_zero hs
                rw [hcard_bc, Finset.card_insert_of_notMem ha] at hcard; omega
          simp [hzero]
  · intro i _ hi
    fin_cases i
    · exact (hi rfl).elim
    · refine Finset.sum_eq_zero fun j _ => by simp [isClosedField]
    · refine Finset.sum_eq_zero fun j _ => by simp [isClosedField]
    · refine Finset.sum_eq_zero fun j _ => by simp [isClosedField]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **The derivation is the bracket with the coupling to the disk**: it is the contraction of one closed field of a word with the closed field
of this coupling. -/
theorem disk1Closed_binary_eq_disk1ClosedDerivIn (y : JetWord (BCOVField A) 3) :
    (∑ a : A.Index, A.str (A.basis a) • closedChannelContraction A (disk0Word A a) y) +
    (-(2 : ℂ)⁻¹) • (∑ p : Fin 3 × A.Index × A.Index,
        (A.metric p.2.1 p.2.2) • closedChannelContraction A (disk10Word A p) y) +
    (-(6 : ℂ)⁻¹) • (∑ j : Fin 3, ∑ k : Fin 3, pairSign j k •
        ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index,
          superCubic A a b c • closedChannelContraction A (disk20Word A (j, k, a, b, c)) y) =
      disk1ClosedDerivIn A (algToIn (bcovOdd A) 3
        (orderedProduct fun r : Fin y.len =>
          polyDeriv (bcovOdd A) (y.jet r) (jet (bcovOdd A) (y.label r) 0))) := by
  change _ = (disk1ClosedOddDeriv A).toIn (algToIn (bcovOdd A) 3 _)
  rw [oddJetDeriv_toIn_algToIn, oddJetDeriv_toAlg_word, map_sum]
  have h1 : (∑ a : A.Index, A.str (A.basis a) • closedChannelContraction A (disk0Word A a) y) =
      ∑ j : Fin y.len,
        (if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A) (y.jet j)
              (match y.label j with
              | .closed J 0 =>
                if J.card = 2 then
                  -∑ c : Fin 3, (insertSign c J * shuffleSign ∅ (insert c J)) •
                    (derivatives (bcovOdd A) 3).D c (matStr A (fieldA A))
                else 0
              | _ => 0) * wordRest (bcovOdd A) y j) := by
    have hstep : ∀ a : A.Index,
        A.str (A.basis a) • closedChannelContraction A (disk0Word A a) y =
        ∑ j : Fin y.len,
          (if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1) •
            algToIn (bcovOdd A) 3
              (polyDeriv (bcovOdd A) (y.jet j)
                (match y.label j with
                | .closed J 0 =>
                  if J.card = 2 then
                    -∑ c : Fin 3, (insertSign c J * shuffleSign ∅ (insert c J)) •
                      (derivatives (bcovOdd A) 3).D c (A.str (A.basis a) • openJet A a)
                  else 0
                | _ => 0) * wordRest (bcovOdd A) y j) := by
      intro a
      by_cases ha : A.str (A.basis a) = 0
      · rw [ha, zero_smul]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        cases y.label j with
        | openF _ => simp
        | closed J l => cases l <;> simp
      · rw [closedChannel_disk0Word A a ha y, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_comm]; congr 1
        rw [← map_smul, ← smul_mul_assoc, ← map_smul]
        congr 3
        cases y.label j with
        | openF _ => simp
        | closed J l =>
          cases l with
          | succ _ => simp
          | zero =>
            simp only
            by_cases hJ2 : J.card = 2
            · rw [ite_eq_left hJ2, smul_neg, Finset.smul_sum]; congr 1
              refine Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_comm]
            · rw [ite_eq_right hJ2]
              have hzero : ∀ c : Fin 3, insertSign c J * shuffleSign ∅ (insert c J) = 0 := by
                intro c
                by_cases hc : c ∈ J
                · simp [insertSign, hc]
                · by_cases hs : shuffleSign ∅ (insert c J) = 0
                  · simp [hs]
                  · exfalso
                    have hcard := card_add_eq_three_of_shuffleSign_ne_zero hs
                    rw [Finset.card_empty, zero_add, Finset.card_insert_of_notMem hc] at hcard; omega
              simp [hzero]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, ← map_sum, ← Finset.sum_mul, ← map_sum]
    congr 4
    cases y.label j with
    | openF _ => simp
    | closed J l =>
      cases l with
      | succ _ => simp
      | zero =>
        simp only
        by_cases hJ2 : J.card = 2
        · rw [ite_eq_left hJ2]
          simp_rw [ite_eq_left hJ2]
          rw [Finset.sum_neg_distrib, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.smul_sum, ← map_sum]; rfl
        · simp [hJ2]
  have h2 : (-(2 : ℂ)⁻¹) • (∑ p : Fin 3 × A.Index × A.Index,
        (A.metric p.2.1 p.2.2) • closedChannelContraction A (disk10Word A p) y) =
      ∑ j : Fin y.len,
        (if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A) (y.jet j)
              (match y.label j with
              | .closed J 0 =>
                if J.card = 1 then
                  (2 : ℂ)⁻¹ • ∑ a : Fin 3, ∑ b : Fin 3,
                    (insertSign a J * shuffleSign {b} (insert a J)) •
                      (derivatives (bcovOdd A) 3).D a (matStr A (matMul A (fieldA A) (derivA A b)))
                else 0
              | _ => 0) * wordRest (bcovOdd A) y j) := by
    simp only [Fintype.sum_prod_type]
    have hstep : ∀ (b : Fin 3) (u v : A.Index),
        A.metric u v • closedChannelContraction A (disk10Word A (b, u, v)) y =
        ∑ j : Fin y.len,
          (if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1) •
            algToIn (bcovOdd A) 3
              (polyDeriv (bcovOdd A) (y.jet j)
                (match y.label j with
                | .closed J 0 =>
                  if J.card = 1 then
                    -∑ a : Fin 3, (insertSign a J * shuffleSign {b} (insert a J)) •
                      (derivatives (bcovOdd A) 3).D a
                        (A.metric u v • (openJet A u * openDerivJet A b v))
                  else 0
                | _ => 0) * wordRest (bcovOdd A) y j) := by
      intro b u v
      by_cases huv : A.metric u v = 0
      · rw [huv, zero_smul]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        cases y.label j with
        | openF _ => simp
        | closed J l => cases l <;> simp
      · rw [closedChannel_disk10Word A b u v huv y, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_comm]; congr 1
        rw [← map_smul, ← smul_mul_assoc, ← map_smul]; congr 3
        cases y.label j with
        | openF _ => simp
        | closed J l =>
          cases l with
          | succ _ => simp
          | zero =>
            simp only
            split_ifs with hJ1
            · rw [smul_neg, Finset.smul_sum]; congr 1
              refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_comm]
            · simp
    simp_rw [hstep]
    rw [Finset.smul_sum]
    have hswap : ∀ (f : Fin 3 → A.Index → A.Index → Fin y.len → In (bcovOdd A) 3),
        (∑ b : Fin 3, (-(2 : ℂ)⁻¹) • ∑ u : A.Index, ∑ v : A.Index, ∑ j : Fin y.len, f b u v j) =
        ∑ j : Fin y.len, (-(2 : ℂ)⁻¹) • ∑ b : Fin 3, ∑ u : A.Index, ∑ v : A.Index, f b u v j := by
      intro f
      rw [← Finset.smul_sum]
      conv_lhs => arg 2; arg 2; ext b; arg 2; ext u; rw [Finset.sum_comm]
      conv_lhs => arg 2; arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm, Finset.smul_sum]
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← Finset.smul_sum]
    rw [smul_comm]; congr 1
    simp_rw [← map_sum, ← Finset.sum_mul]
    rw [← map_smul, ← smul_mul_assoc]
    simp_rw [← map_sum]
    rw [← map_smul]
    congr 3
    cases y.label j with
    | openF _ => simp
    | closed J l =>
      cases l with
      | succ _ => simp
      | zero =>
        by_cases hJ1 : J.card = 1
        · simp_rw [ite_eq_left hJ1]
          simp only [Finset.sum_neg_distrib, smul_neg, neg_smul, neg_neg]
          congr 1
          have hpull1 : ∀ (g : Fin 3 → Fin 3 → A.Index → A.Index → Alg (bcovOdd A) 3),
              (∑ b : Fin 3, ∑ u : A.Index, ∑ v : A.Index, ∑ a : Fin 3, g a b u v) =
              ∑ a : Fin 3, ∑ b : Fin 3, ∑ u : A.Index, ∑ v : A.Index, g a b u v := by
            intro g
            conv_lhs => arg 2; ext b; arg 2; ext u; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          rw [hpull1]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp_rw [← Finset.smul_sum, ← map_sum]
          congr 2
          symm
          unfold matStr matMul fieldA derivA openDerivJet openJet
          simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          have hmet : ∑ c : A.Index, A.str (A.basis c) * A.basis.repr (A.basis u * A.basis v) c =
              A.metric u v := by
            change _ = A.str (A.basis u * A.basis v)
            conv_rhs => rw [← A.basis.sum_repr (A.basis u * A.basis v)]
            rw [map_sum]
            refine Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, mul_comm]
          have hact : ∀ (u v : A.Index), A.metric u v ≠ 0 →
              matAct A v (jet (bcovOdd A) (.openF u) 0) = jet (bcovOdd A) (.openF u) 0 := fun u v huv => by
            unfold matAct
            by_cases hv : A.isOdd v = true
            · rw [ite_eq_left hv, reflect_jet]
              have hu : A.isOdd u = true := by
                by_contra hne
                exact huv (A.metric_eq_zero_of_ne_parity (by rw [hv]; exact hne))
              simp [fieldSign, bcovOdd, hu]
            · simp [hv]
          simp_rw [smul_smul, ← Finset.sum_smul, hmet]
          by_cases huv : A.metric u v = 0
          · simp [huv]
          · rw [hact u v huv]
        · simp [hJ1]
  have h3 : (-(6 : ℂ)⁻¹) • (∑ b : Fin 3, ∑ c : Fin 3, pairSign b c •
        ∑ u : A.Index, ∑ v : A.Index, ∑ w : A.Index,
          superCubic A u v w • closedChannelContraction A (disk20Word A (b, c, u, v, w)) y) =
      ∑ j : Fin y.len,
        (if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A) (y.jet j)
              (match y.label j with
              | .closed J 0 =>
                if J.card = 0 then
                  (6 : ℂ)⁻¹ • ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
                    leviCivita a b c •
                      (derivatives (bcovOdd A) 3).D a
                        (matStr A (matMul A (matMul A (fieldA A) (derivA A b)) (derivA A c)))
                else 0
              | _ => 0) * wordRest (bcovOdd A) y j) := by
    have hstep : ∀ (b c : Fin 3) (u v w : A.Index),
        pairSign b c • (superCubic A u v w • closedChannelContraction A (disk20Word A (b, c, u, v, w)) y) =
        ∑ j : Fin y.len,
          (if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1) •
            algToIn (bcovOdd A) 3
              (polyDeriv (bcovOdd A) (y.jet j)
                (match y.label j with
                | .closed J 0 =>
                  if J.card = 0 then
                    -∑ a : Fin 3, leviCivita a b c •
                      (derivatives (bcovOdd A) 3).D a
                        (superCubic A u v w • (openJet A u * openDerivJet A b v * openDerivJet A c w))
                  else 0
                | _ => 0) * wordRest (bcovOdd A) y j) := by
      intro b c u v w
      by_cases hbc : pairSign b c = 0
      · have hlev : ∀ a : Fin 3, leviCivita a b c = 0 := fun a => by
          rw [← pairSign_mul_insertSign_shuffleSign_20 a b c, hbc, zero_mul]
        rw [hbc, zero_smul]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        cases y.label j with
        | openF _ => simp
        | closed J l => cases l <;> simp [hlev]
      · by_cases hcub : A.cubic u v w = 0
        · have hsc0 : superCubic A u v w = 0 := by simp [superCubic, hcub]
          rw [hsc0, zero_smul, smul_zero]
          refine (Finset.sum_eq_zero fun j _ => ?_).symm
          cases y.label j with
          | openF _ => simp
          | closed J l => cases l <;> simp
        · rw [closedChannel_disk20Word A b c u v w hbc hcub y, Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_comm (superCubic A u v w), smul_comm (pairSign b c)]; congr 1
          rw [← map_smul, ← map_smul, ← smul_mul_assoc, ← smul_mul_assoc, ← map_smul, ← map_smul]
          congr 3
          cases y.label j with
          | openF _ => simp
          | closed J l =>
            cases l with
            | succ _ => simp
            | zero =>
              simp only
              split_ifs with hJ0
              · have hJ : J = ∅ := Finset.card_eq_zero.mp hJ0
                subst hJ
                rw [smul_neg, smul_neg, Finset.smul_sum, Finset.smul_sum]; congr 1
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [smul_comm (superCubic A u v w), smul_smul, pairSign_mul_insertSign_shuffleSign_20,
                  map_smul, smul_comm]
              · simp
    simp_rw [Finset.smul_sum, hstep]
    have hpull : ∀ (f : Fin 3 → Fin 3 → A.Index → A.Index → A.Index → Fin y.len → In (bcovOdd A) 3),
        (∑ b : Fin 3, ∑ c : Fin 3, ∑ u : A.Index, ∑ v : A.Index, ∑ w : A.Index, ∑ j : Fin y.len, f b c u v w j) =
        ∑ j : Fin y.len, ∑ b : Fin 3, ∑ c : Fin 3, ∑ u : A.Index, ∑ v : A.Index, ∑ w : A.Index, f b c u v w j := by
      intro f
      conv_lhs => arg 2; ext b; arg 2; ext c; arg 2; ext u; arg 2; ext v; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; arg 2; ext c; arg 2; ext u; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
    rw [hpull, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← Finset.smul_sum]
    rw [smul_comm]; congr 1
    simp_rw [← map_sum, ← Finset.sum_mul]
    rw [← map_smul, ← smul_mul_assoc]
    simp_rw [← map_sum]
    rw [← map_smul]
    congr 3
    cases y.label j with
    | openF _ => simp
    | closed J l =>
      cases l with
      | succ _ => simp
      | zero =>
        by_cases hJ0 : J.card = 0
        · simp_rw [ite_eq_left hJ0]
          simp only [Finset.sum_neg_distrib, smul_neg, neg_smul, neg_neg]
          congr 1
          have hpull2 : ∀ (g : Fin 3 → Fin 3 → Fin 3 → Alg (bcovOdd A) 3),
              (∑ b : Fin 3, ∑ c : Fin 3, ∑ a : Fin 3, g a b c) =
              ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, g a b c := by
            intro g
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          have hinner : ∀ b c : Fin 3,
              (∑ u : A.Index, ∑ v : A.Index, ∑ w : A.Index,
                ∑ a : Fin 3, leviCivita a b c •
                  (derivatives (bcovOdd A) 3).D a
                    (superCubic A u v w • (openJet A u * openDerivJet A b v * openDerivJet A c w))) =
              ∑ a : Fin 3, leviCivita a b c •
                (derivatives (bcovOdd A) 3).D a
                  (matStr A (matMul A (matMul A (fieldA A) (derivA A b)) (derivA A c))) := by
            intro b c
            conv_lhs => arg 2; ext u; arg 2; ext v; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp_rw [← Finset.smul_sum, ← map_sum]
            rw [matStr_fieldA_derivA_derivA A b c]
          simp_rw [hinner]
          exact hpull2 _
        · simp [hJ0]
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add, ← smul_add, ← map_add, ← map_add, ← add_mul, ← add_mul, ← map_add, ← map_add,
    map_smul]
  congr 4
  change _ = disk1ClosedGen A (y.label j)
  cases y.label j with
  | openF _ => simp [disk1ClosedGen]
  | closed J l =>
    cases l with
    | succ _ => simp [disk1ClosedGen]
    | zero =>
      dsimp only [disk1ClosedGen]
      have hle : J.card ≤ 3 := by
        calc J.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ J
          _ = 3 := Fintype.card_fin 3
      rcases (show J.card = 0 ∨ J.card = 1 ∨ J.card = 2 ∨ J.card = 3 by omega) with
        h | h | h | h <;> simp [h]

end PhysicalDisk1Closed

/-! ### The derivation of the universal algebra -/

section UnivDisk1Closed

/-- The derivative `∂^p` of the universal algebra. -/
def derivUnivIter (p : Fin 3 → ℕ) : UnivAlg →ₗ[ℂ] UnivAlg :=
  (linPow (derivUniv 0) (p 0)).comp ((linPow (derivUniv 1) (p 1)).comp (linPow (derivUniv 2) (p 2)))

theorem evalUnivAlg_derivUnivIter (K : ℕ) (p : Fin 3 → ℕ) (x : UnivAlg) :
    evalUnivAlg K (derivUnivIter p x) = polyDeriv (bcovOdd (glSuper K)) (orders p) (evalUnivAlg K x) := by
  have hpow : ∀ (a : Fin 3) (n : ℕ) (u : UnivAlg),
      evalUnivAlg K (linPow (derivUniv a) n u) =
        polyDeriv (bcovOdd (glSuper K)) ((MvPolynomial.X a : MvPolynomial (Fin 3) ℂ) ^ n) (evalUnivAlg K u) := by
    intro a n; induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [linPow_succ_apply, evalUnivAlg_derivUniv, ih, pow_succ', map_mul, mul_apply_eq_comp,
        polyDeriv_X]
  unfold derivUnivIter orders
  rw [Fin.prod_univ_three]
  simp only [LinearMap.comp_apply, map_mul, mul_apply_eq_comp, hpow]

theorem derivUnivIter_zero (x : UnivAlg) : derivUnivIter 0 x = x := by
  simp [derivUnivIter]

theorem derivUnivIter_derivUniv (a : Fin 3) (p : Fin 3 → ℕ) (x : UnivAlg) :
    derivUniv a (derivUnivIter p x) = derivUnivIter (p + Pi.single a 1) x := by
  apply sub_eq_zero.mp; apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [map_sub, evalUnivAlg_derivUniv, evalUnivAlg_derivUnivIter, evalUnivAlg_derivUnivIter]
  have hmp : MvPolynomial.X a * orders p = orders (p + Pi.single a 1) := by
    unfold orders
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    rw [← mul_assoc]
    congr 1
    · simp only [Pi.add_apply, Pi.single_eq_same, pow_succ']
    · refine Finset.prod_congr rfl fun b hb => by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hb)]
  rw [← hmp, map_mul, mul_apply_eq_comp, polyDeriv_X, sub_self]

theorem derivUnivIter_mapsTo_singleTrace (p : Fin 3 → ℕ) {x : UnivAlg}
    (hx : x ∈ SingleTraceSubmodule) : derivUnivIter p x ∈ SingleTraceSubmodule := by
  have hpow : ∀ (a : Fin 3) (n : ℕ) {u : UnivAlg}, u ∈ SingleTraceSubmodule →
      linPow (derivUniv a) n u ∈ SingleTraceSubmodule := by
    intro a n; induction n with
    | zero => intro _ hu; exact hu
    | succ n ih => intro _ hu; exact derivUniv_mapsTo_singleTrace a (ih hu)
  exact hpow 0 (p 0) (hpow 1 (p 1) (hpow 2 (p 2) hx))

theorem derivUnivIter_reflect (p : Fin 3 → ℕ) (x : UnivAlg) :
    reflectFields univOdd 0 (derivUnivIter p x) = derivUnivIter p (reflectFields univOdd 0 x) := by
  apply sub_eq_zero.mp; apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [map_sub, evalUnivAlg_reflect, evalUnivAlg_derivUnivIter, evalUnivAlg_derivUnivIter,
    evalUnivAlg_reflect, polyDeriv_reflect, sub_self]

theorem derivUniv_comm (a b : Fin 3) (x : UnivAlg) :
    derivUniv a (derivUniv b x) = derivUniv b (derivUniv a x) := by
  apply sub_eq_zero.mp; apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [map_sub, evalUnivAlg_derivUniv, evalUnivAlg_derivUniv, evalUnivAlg_derivUniv,
    evalUnivAlg_derivUniv]
  have h := polyDeriv_comm_D (odd := bcovOdd (glSuper K)) (MvPolynomial.X b) a (evalUnivAlg K x)
  rw [polyDeriv_X, polyDeriv_X] at h
  rw [h, sub_self]

/-- The values on `μ_{J,0}` as derivatives of traces. -/
def univDisk1ClosedGenZero (J : Finset (Fin 3)) : UnivAlg :=
  if J.card = 2 then
    -∑ a : Fin 3, (insertSign a J * shuffleSign ∅ (insert a J)) •
      derivUniv a (univTrace [0])
  else if J.card = 1 then
    (2 : ℂ)⁻¹ • ∑ a : Fin 3, ∑ b : Fin 3,
      (insertSign a J * shuffleSign {b} (insert a J)) •
        derivUniv a (univTrace [0, Pi.single b 1])
  else if J.card = 0 then
    (6 : ℂ)⁻¹ • ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita a b c •
        derivUniv a (univTrace [0, Pi.single b 1, Pi.single c 1])
  else 0

theorem univDisk1ClosedGenZero_mem_singleTrace (J : Finset (Fin 3)) :
    univDisk1ClosedGenZero J ∈ SingleTraceSubmodule := by
  unfold univDisk1ClosedGenZero
  split_ifs
  · exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (derivUniv_mapsTo_singleTrace a (univTrace_mem_singleTrace _)))
  · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (derivUniv_mapsTo_singleTrace a (univTrace_mem_singleTrace _)))
  · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.sum_mem _ fun c _ =>
        Submodule.smul_mem _ _ (derivUniv_mapsTo_singleTrace a (univTrace_mem_singleTrace _)))
  · exact Submodule.zero_mem _

theorem evalUnivAlg_univDisk1ClosedGenZero (K : ℕ) (J : Finset (Fin 3)) :
    evalUnivAlg K (univDisk1ClosedGenZero J) = disk1ClosedGen (glSuper K) (.closed J 0) := by
  have hjet_single : ∀ (a : (glSuper K).Index) (b : Fin 3),
      jet (bcovOdd (glSuper K)) (.openF a) (Pi.single b 1) = openDerivJet (glSuper K) b a := by
    intro a b
    unfold openDerivJet openJet
    rw [step, zero_add]
  have ht0 : evalUnivAlg K (univTrace [0]) = matStr (glSuper K) (fieldA (glSuper K)) := by
    rw [evalUnivAlg_univTrace]
    rfl
  have ht1 : ∀ b : Fin 3, evalUnivAlg K (univTrace [0, Pi.single b 1]) =
      matStr (glSuper K) (matMul (glSuper K) (fieldA (glSuper K)) (derivA (glSuper K) b)) := by
    intro b
    rw [evalUnivAlg_univTrace]
    unfold evalTraceAlgFun
    congr 1; funext a
    simp only [evalMatWordFun, matMul]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hjet_single]; rfl
  have ht2 : ∀ b c : Fin 3, evalUnivAlg K (univTrace [0, Pi.single b 1, Pi.single c 1]) =
      matStr (glSuper K) (matMul (glSuper K)
        (matMul (glSuper K) (fieldA (glSuper K)) (derivA (glSuper K) b)) (derivA (glSuper K) c)) := by
    intro b c
    rw [evalUnivAlg_univTrace]
    unfold evalTraceAlgFun
    congr 1
    rw [matMul_assoc]
    funext ⟨i, j⟩
    simp only [evalMatWordFun, matMul_glSuper_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    · unfold matAct; split_ifs
      · congr 1; exact hjet_single (k, m) b
      · exact hjet_single (k, m) b
    · exact hjet_single (m, j) c
  unfold univDisk1ClosedGenZero disk1ClosedGen
  dsimp only
  split_ifs
  · rw [map_neg, map_sum]; congr 1
    refine Finset.sum_congr rfl fun a _ => by rw [map_smul, evalUnivAlg_derivUniv, ht0]
  · rw [map_smul, map_sum]; congr 1
    refine Finset.sum_congr rfl fun a _ => by
      rw [map_sum]; refine Finset.sum_congr rfl fun b _ => by
        rw [map_smul, evalUnivAlg_derivUniv, ht1 b]
  · rw [map_smul, map_sum]; congr 1
    refine Finset.sum_congr rfl fun a _ => by
      rw [map_sum]; refine Finset.sum_congr rfl fun b _ => by
        rw [map_sum]; refine Finset.sum_congr rfl fun c _ => by
          rw [map_smul, evalUnivAlg_derivUniv, ht2 b c]
  · rw [map_zero]

/-- **The differential of the disk** on the universal algebra. -/
def univDisk1ClosedDerivAlg : UnivAlg →ₗ[ℂ] UnivAlg :=
  superDerivAlg (odd := univOdd) (H := 0) true
    (fun g _ =>
      match g with
      | .closed J 0 p => derivUnivIter p (univDisk1ClosedGenZero J)
      | .closed _ (_ + 1) _ => 0
      | .trace _ => 0)
    (by
      intro g _
      cases g with
      | trace _ => simp
      | closed J k p =>
        cases k with
        | succ _ => simp
        | zero =>
          simp only [↓reduceIte]
          rw [derivUnivIter_reflect]
          apply sub_eq_zero.mp; apply evalUnivAlg_eq_zero_of_forall; intro K
          rw [map_sub, map_smul, evalUnivAlg_derivUnivIter, evalUnivAlg_reflect,
            evalUnivAlg_univDisk1ClosedGenZero, evalUnivAlg_derivUnivIter,
            evalUnivAlg_univDisk1ClosedGenZero, disk1ClosedGen_reflect, map_smul,
            show fieldSign (bcovOdd (glSuper K)) (.closed J 0) = fieldSign univOdd (.closed J 0 p) by
              simp [fieldSign, bcovOdd, univOdd],
            sub_self])

theorem univDisk1ClosedDerivAlg_scalar (z : ℂ) :
    univDisk1ClosedDerivAlg (algebraMap ℂ UnivAlg z) = 0 :=
  superDerivAlg_scalar true _ _ z

theorem univDisk1ClosedDerivAlg_mul (x y : UnivAlg) :
    univDisk1ClosedDerivAlg (x * y) =
      univDisk1ClosedDerivAlg x * y + reflectFields univOdd 0 x * univDisk1ClosedDerivAlg y := by
  unfold univDisk1ClosedDerivAlg
  simpa [parityTwist] using superDerivAlg_mul (odd := univOdd) (H := 0) true _ _ x y

theorem univDisk1ClosedDerivAlg_closed_zero (J : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    univDisk1ClosedDerivAlg (univGen (.closed J 0 p)) =
      derivUnivIter p (univDisk1ClosedGenZero J) :=
  superDerivAlg_jet true _ _ (UnivGen.closed J 0 p) Fin.elim0

theorem univDisk1ClosedDerivAlg_closed_succ (J : Finset (Fin 3)) (k : ℕ) (p : Fin 3 → ℕ) :
    univDisk1ClosedDerivAlg (univGen (.closed J (k + 1) p)) = 0 :=
  superDerivAlg_jet true _ _ (UnivGen.closed J (k + 1) p) Fin.elim0

theorem univDisk1ClosedDerivAlg_trace (n : Necklace) :
    univDisk1ClosedDerivAlg (univGen (.trace n)) = 0 :=
  superDerivAlg_jet true _ _ (UnivGen.trace n) Fin.elim0

theorem univDisk1ClosedDerivAlg_reflect (x : UnivAlg) :
    reflectFields univOdd 0 (univDisk1ClosedDerivAlg x) =
      -univDisk1ClosedDerivAlg (reflectFields univOdd 0 x) := by
  unfold univDisk1ClosedDerivAlg
  simpa using superDerivAlg_reflect (odd := univOdd) (H := 0) true _ _ x

theorem evalUnivAlg_univDisk1ClosedDerivAlg (K : ℕ) (x : UnivAlg) :
    evalUnivAlg K (univDisk1ClosedDerivAlg x) =
      disk1ClosedDerivAlg (glSuper K) (evalUnivAlg K x) := by
  have hd_trace : ∀ w : List (Fin 3 → ℕ),
      disk1ClosedDerivAlg (glSuper K) (evalTraceAlgFun (glSuper K) w) = 0 := by
    intro w
    have hword : ∀ (L : List (Fin 3 → ℕ)) (a : (glSuper K).Index),
        disk1ClosedDerivAlg (glSuper K) (evalMatWordFun (glSuper K) L a) = 0 := by
      intro L; induction L with
      | nil => intro _; simp [evalMatWordFun]
      | cons q rest ih =>
        cases rest with
        | nil =>
          intro a
          have hp : jet (bcovOdd (glSuper K)) (.openF a) q =
              polyDeriv (bcovOdd (glSuper K)) (orders q) (jet (bcovOdd (glSuper K)) (.openF a) 0) := by
            rw [polyDeriv_orders_jet, zero_add]
          change (disk1ClosedOddDeriv (glSuper K)).toAlg (jet (bcovOdd (glSuper K)) (.openF a) q) = 0
          rw [hp, (disk1ClosedOddDeriv (glSuper K)).toAlg_polyDeriv,
            (disk1ClosedOddDeriv (glSuper K)).toAlg_jet_zero]
          simp [disk1ClosedOddDeriv, disk1ClosedGen]
        | cons q' tail =>
          intro ⟨i, j⟩
          simp only [evalMatWordFun, matMul_glSuper_apply, map_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          change (disk1ClosedOddDeriv (glSuper K)).toAlg (_ * _) = 0
          rw [(disk1ClosedOddDeriv (glSuper K)).toAlg_mul,
            show (disk1ClosedOddDeriv (glSuper K)).toAlg (evalMatWordFun (glSuper K) (q' :: tail) (k, j)) = 0
              from ih (k, j), mul_zero, add_zero]
          have hjet0 : ∀ r, (disk1ClosedOddDeriv (glSuper K)).toAlg
              (jet (bcovOdd (glSuper K)) (.openF (i, k)) r) = 0 := fun r => by
            have hp : jet (bcovOdd (glSuper K)) (.openF (i, k)) r =
                polyDeriv (bcovOdd (glSuper K)) (orders r) (jet (bcovOdd (glSuper K)) (.openF (i, k)) 0) := by
              rw [polyDeriv_orders_jet, zero_add]
            rw [hp, (disk1ClosedOddDeriv (glSuper K)).toAlg_polyDeriv,
              (disk1ClosedOddDeriv (glSuper K)).toAlg_jet_zero]
            simp [disk1ClosedOddDeriv, disk1ClosedGen]
          have hact : (disk1ClosedOddDeriv (glSuper K)).toAlg
              (matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q)) = 0 := by
            unfold matAct; split_ifs
            · rw [reflect_jet, map_smul, hjet0, smul_zero]
            · exact hjet0 q
          rw [hact, zero_mul]
    unfold evalTraceAlgFun
    rw [matStr_glSuper_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hword w (i, i), smul_zero]
  induction x using Operator.induction univOdd with
  | c z =>
    rw [univDisk1ClosedDerivAlg_scalar, map_zero, AlgHom.commutes]
    exact ((disk1ClosedOddDeriv (glSuper K)).toAlg_scalar z).symm
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    cases g with
    | closed J k p =>
      change evalUnivAlg K (univDisk1ClosedDerivAlg (univGen (.closed J k p))) =
        disk1ClosedDerivAlg (glSuper K) (evalUnivAlg K (univGen (.closed J k p)))
      rw [evalUnivAlg_closed]
      have hp : jet (bcovOdd (glSuper K)) (.closed J k) p =
          polyDeriv (bcovOdd (glSuper K)) (orders p) (jet (bcovOdd (glSuper K)) (.closed J k) 0) := by
        rw [polyDeriv_orders_jet, zero_add]
      change _ = (disk1ClosedOddDeriv (glSuper K)).toAlg _
      rw [hp, (disk1ClosedOddDeriv (glSuper K)).toAlg_polyDeriv,
        (disk1ClosedOddDeriv (glSuper K)).toAlg_jet_zero]
      cases k with
      | zero =>
        rw [univDisk1ClosedDerivAlg_closed_zero, evalUnivAlg_derivUnivIter,
          evalUnivAlg_univDisk1ClosedGenZero]; rfl
      | succ k =>
        rw [univDisk1ClosedDerivAlg_closed_succ, map_zero]
        simp [disk1ClosedOddDeriv, disk1ClosedGen]
    | trace n =>
      change evalUnivAlg K (univDisk1ClosedDerivAlg (univGen (.trace n))) =
        disk1ClosedDerivAlg (glSuper K) (evalUnivAlg K (univGen (.trace n)))
      rw [univDisk1ClosedDerivAlg_trace, map_zero, evalUnivAlg_trace, hd_trace]
  | mul u v hu hv =>
    have hleib := (disk1ClosedOddDeriv (glSuper K)).toAlg_mul (evalUnivAlg K u) (evalUnivAlg K v)
    rw [univDisk1ClosedDerivAlg_mul, map_add, map_mul, map_mul, hu, hv, evalUnivAlg_reflect, map_mul]
    exact hleib.symm
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

theorem univDisk1ClosedDerivAlg_derivUniv (a : Fin 3) (x : UnivAlg) :
    univDisk1ClosedDerivAlg (derivUniv a x) = derivUniv a (univDisk1ClosedDerivAlg x) := by
  apply sub_eq_zero.mp; apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [map_sub, evalUnivAlg_univDisk1ClosedDerivAlg, evalUnivAlg_derivUniv,
    evalUnivAlg_derivUniv, evalUnivAlg_univDisk1ClosedDerivAlg]
  change (disk1ClosedOddDeriv (glSuper K)).toAlg ((derivatives _ 3).D a _) -
    (derivatives _ 3).D a ((disk1ClosedOddDeriv (glSuper K)).toAlg _) = 0
  rw [(disk1ClosedOddDeriv (glSuper K)).toAlg_deriv, sub_self]

theorem constant_univDisk1ClosedDerivAlg (x : UnivAlg) :
    constant univOdd 0 (univDisk1ClosedDerivAlg x) = 0 := by
  rw [← constant_evalUnivAlg 0, evalUnivAlg_univDisk1ClosedDerivAlg]
  exact (disk1ClosedOddDeriv (glSuper 0)).toAlg_constant _

def univDisk1ClosedDerivOp : UnivOp →ₗ[ℂ] UnivOp :=
  LinearMap.codRestrict (positive univOdd 0)
    (univDisk1ClosedDerivAlg.comp (positive univOdd 0).subtype)
    (fun x => constant_univDisk1ClosedDerivAlg x.val)

def univDisk1ClosedDerivIn : UnivIn →ₗ[ℂ] UnivIn :=
  totalsUniv.mapQ totalsUniv univDisk1ClosedDerivOp (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : univDisk1ClosedDerivOp (derivUnivOp a x) = derivUnivOp a (univDisk1ClosedDerivOp x) := by
      apply Subtype.ext; exact univDisk1ClosedDerivAlg_derivUniv a x.val
    rw [h]
    exact Submodule.mem_iSup_of_mem a ⟨univDisk1ClosedDerivOp x, rfl⟩)

theorem evalUnivIn_univDisk1ClosedDerivIn (K : ℕ) (x : UnivIn) :
    evalUnivIn K (univDisk1ClosedDerivIn x) = disk1ClosedDerivIn (glSuper K) (evalUnivIn K x) := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change (totalsOp (bcovOdd (glSuper K)) 3).mkQ (evalUnivOp K (univDisk1ClosedDerivOp y)) =
    (totalsOp (bcovOdd (glSuper K)) 3).mkQ ((disk1ClosedOddDeriv (glSuper K)).toOp (evalUnivOp K y))
  congr 1; apply Subtype.ext
  exact evalUnivAlg_univDisk1ClosedDerivAlg K y.val

theorem univDisk1ClosedDerivAlg_mapsTo_singleTrace {x : UnivAlg} (hx : x ∈ SingleClosedSubmodule) :
    univDisk1ClosedDerivAlg x ∈ SingleTraceSubmodule := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨⟨J, k, p⟩, rfl⟩
  dsimp only
  cases k with
  | succ k => rw [univDisk1ClosedDerivAlg_closed_succ]; exact Submodule.zero_mem _
  | zero =>
    rw [univDisk1ClosedDerivAlg_closed_zero]
    exact derivUnivIter_mapsTo_singleTrace p (univDisk1ClosedGenZero_mem_singleTrace J)

theorem univDisk1ClosedDerivAlg_eq_zero_on_singleTrace {x : UnivAlg} (hx : x ∈ SingleTraceSubmodule) :
    univDisk1ClosedDerivAlg x = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c _ _ ha => by rw [map_smul, ha, smul_zero]) hx
  rintro _ ⟨n, rfl⟩
  exact univDisk1ClosedDerivAlg_trace n

theorem univDisk1ClosedDerivAlg_sq_zero (x : UnivAlg) :
    univDisk1ClosedDerivAlg (univDisk1ClosedDerivAlg x) = 0 := by
  induction x using Operator.induction univOdd with
  | c z => rw [univDisk1ClosedDerivAlg_scalar, map_zero]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0; subst hq
    cases g with
    | trace n =>
      change univDisk1ClosedDerivAlg (univDisk1ClosedDerivAlg (univGen (.trace n))) = 0
      rw [univDisk1ClosedDerivAlg_trace, map_zero]
    | closed J k p =>
      change univDisk1ClosedDerivAlg (univDisk1ClosedDerivAlg (univGen (.closed J k p))) = 0
      exact univDisk1ClosedDerivAlg_eq_zero_on_singleTrace
        (univDisk1ClosedDerivAlg_mapsTo_singleTrace (univGen_closed_mem_singleClosed J k p))
  | mul u v hu hv =>
    rw [univDisk1ClosedDerivAlg_mul, map_add, univDisk1ClosedDerivAlg_mul, univDisk1ClosedDerivAlg_mul,
      hu, hv, univDisk1ClosedDerivAlg_reflect, zero_mul, mul_zero, zero_add, add_zero, neg_mul,
      neg_add_cancel]
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]

/-! ### Equivariance and anticommutators -/

theorem polyToUnivTrace_one_zero :
    polyToUnivTrace 0 (1 : CH 0) = univTrace [0] := by
  have h1 : (1 : CH 0) = tupleToPoly 0 (fun _ => 0) := by
    rw [tupleToPoly_eq_prod]; simp
  rw [h1, polyToUnivTrace_tupleToPoly]; rfl

theorem polyToUnivTrace_X_one (b : Fin 3) :
    polyToUnivTrace 1 (MvPolynomial.X ((1 : Fin 2), b) : CH 1) = univTrace [0, Pi.single b 1] := by
  have h1 : (MvPolynomial.X ((1 : Fin 2), b) : CH 1) =
      tupleToPoly 1 (![0, Pi.single b 1]) := by
    rw [tupleToPoly_eq_prod, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply,
      pow_zero, Finset.prod_const_one, one_mul]
    rw [Finset.prod_eq_single b]
    · simp
    · intro c _ hcb; simp [Pi.single_eq_of_ne hcb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  rw [h1, polyToUnivTrace_tupleToPoly]; rfl

theorem polyToUnivTrace_XX_two (b c : Fin 3) :
    polyToUnivTrace 2 ((MvPolynomial.X ((1 : Fin 3), b) : CH 2) * MvPolynomial.X ((2 : Fin 3), c)) =
      univTrace [0, Pi.single b 1, Pi.single c 1] := by
  have h1 : ((MvPolynomial.X ((1 : Fin 3), b) : CH 2) * MvPolynomial.X ((2 : Fin 3), c)) =
      tupleToPoly 2 (![0, Pi.single b 1, Pi.single c 1]) := by
    rw [tupleToPoly_eq_prod, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
    congr 1
    · rw [Finset.prod_eq_single b]
      · simp
      · intro d _ hdb; simp [Pi.single_eq_of_ne hdb]
      · intro h; exact (h (Finset.mem_univ b)).elim
    · rw [Finset.prod_eq_single c]
      · simp
      · intro d _ hdc; simp [Pi.single_eq_of_ne hdc]
      · intro h; exact (h (Finset.mem_univ c)).elim
  rw [h1, polyToUnivTrace_tupleToPoly]; rfl

private theorem univHcsDerivAlg_trace_0bc (b c : Fin 3) :
    univHcsDerivAlg (univTrace [0, Pi.single b 1, Pi.single c 1]) =
      -polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), b) : CH 3) * MvPolynomial.X ((2 : Fin 4), c)) := by
  rw [← polyToUnivTrace_XX_two b c]
  have hcf : ∀ (j : Fin 3) (r : Fin 3) (d : Fin 3),
      coface 2 (Fin.castSucc j) (MvPolynomial.X (r, d) : CH 2) =
        if r.val < j.val then (MvPolynomial.X (r.castSucc, d) : CH 3)
        else if r.val = j.val then (MvPolynomial.X (r.castSucc, d) : CH 3) + MvPolynomial.X (r.succ, d)
        else MvPolynomial.X (r.succ, d) := by
    intro j r d
    unfold coface; rw [MvPolynomial.aeval_X]
    have hle : (Fin.castSucc j).val ≤ 2 := Nat.le_of_lt_succ j.isLt
    rw [dite_eq_left hle]; rfl
  have hbp : bPrime 2 ((MvPolynomial.X ((1 : Fin 3), b) : CH 2) * MvPolynomial.X ((2 : Fin 3), c)) =
      (MvPolynomial.X ((1 : Fin 4), b) : CH 3) * MvPolynomial.X ((2 : Fin 4), c) := by
    unfold bPrime
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      Fin.val_two, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, map_mul, hcf]
    norm_num
    change (MvPolynomial.X ((2 : Fin 4), b) : CH 3) * MvPolynomial.X ((3 : Fin 4), c) +
      -((MvPolynomial.X ((1 : Fin 4), b) + MvPolynomial.X ((2 : Fin 4), b)) *
          MvPolynomial.X ((3 : Fin 4), c)) +
      MvPolynomial.X ((1 : Fin 4), b) *
        (MvPolynomial.X ((2 : Fin 4), c) + MvPolynomial.X ((3 : Fin 4), c)) = _
    ring
  have hpb := polyToUnivTrace_bPrime 2 ((MvPolynomial.X ((1 : Fin 3), b) : CH 2) * MvPolynomial.X ((2 : Fin 3), c))
  rw [hbp] at hpb
  exact neg_eq_iff_eq_neg.mp hpb.symm

private theorem polyToUnivTrace3_antisym (b c : Fin 3) :
    (polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), b) : CH 3) * MvPolynomial.X ((2 : Fin 4), c)) -
      polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), c) : CH 3) * MvPolynomial.X ((2 : Fin 4), b))) =
    (2 : ℂ)⁻¹ • (derivUniv c (polyToUnivTrace 3 (MvPolynomial.X ((1 : Fin 4), b) : CH 3)) -
      derivUniv b (polyToUnivTrace 3 (MvPolynomial.X ((1 : Fin 4), c) : CH 3))) := by
  have hterm : ∀ x y : Fin 3,
      derivUniv x (polyToUnivTrace 3 (MvPolynomial.X ((1 : Fin 4), y) : CH 3)) =
      -polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), x) : CH 3) * MvPolynomial.X ((2 : Fin 4), y)) +
      polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), x) : CH 3) * MvPolynomial.X ((1 : Fin 4), y)) +
      polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), y) : CH 3) * MvPolynomial.X ((2 : Fin 4), x)) +
      polyToUnivTrace 3 ((MvPolynomial.X ((3 : Fin 4), x) : CH 3) * MvPolynomial.X ((1 : Fin 4), y)) := by
    intro x y
    rw [← polyToUnivTrace_mulTotalP 3 x (MvPolynomial.X ((1 : Fin 4), y) : CH 3)]
    simp only [mulTotalP, LinearMap.mulLeft_apply]
    rw [Fin.sum_univ_four, add_mul, add_mul, add_mul, map_add, map_add, map_add]
    have h0' : polyToUnivTrace 3 ((MvPolynomial.X ((0 : Fin 4), x) : CH 3) * MvPolynomial.X ((1 : Fin 4), y)) =
        -polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), x) : CH 3) * MvPolynomial.X ((2 : Fin 4), y)) := by
      have hrot := polyToUnivTrace_cycTInv 3 ((MvPolynomial.X ((1 : Fin 4), x) : CH 3) * MvPolynomial.X ((2 : Fin 4), y))
      have hcyc : cycTInv 3 ((MvPolynomial.X ((1 : Fin 4), x) : CH 3) * MvPolynomial.X ((2 : Fin 4), y)) =
          -((MvPolynomial.X ((0 : Fin 4), x) : CH 3) * MvPolynomial.X ((1 : Fin 4), y)) := by
        simp only [cycTInv, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_mul,
          cycShiftInvAlg, MvPolynomial.aeval_X]
        norm_num
      rw [hcyc, map_neg] at hrot
      exact neg_eq_iff_eq_neg.mp hrot
    have h2' : (MvPolynomial.X ((2 : Fin 4), x) : CH 3) * MvPolynomial.X ((1 : Fin 4), y) =
        (MvPolynomial.X ((1 : Fin 4), y) : CH 3) * MvPolynomial.X ((2 : Fin 4), x) := mul_comm _ _
    rw [h0', h2']
  have hsym3 : polyToUnivTrace 3 ((MvPolynomial.X ((3 : Fin 4), c) : CH 3) * MvPolynomial.X ((1 : Fin 4), b)) =
      polyToUnivTrace 3 ((MvPolynomial.X ((3 : Fin 4), b) : CH 3) * MvPolynomial.X ((1 : Fin 4), c)) := by
    rw [← polyToUnivTrace_cycTInv 3 ((MvPolynomial.X ((3 : Fin 4), c) : CH 3) * MvPolynomial.X ((1 : Fin 4), b))]
    rw [← polyToUnivTrace_cycTInv 3]
    have hcyc2 : cycTInv 3 (cycTInv 3 ((MvPolynomial.X ((3 : Fin 4), c) : CH 3) * MvPolynomial.X ((1 : Fin 4), b))) =
        (MvPolynomial.X ((3 : Fin 4), b) : CH 3) * MvPolynomial.X ((1 : Fin 4), c) := by
      simp only [cycTInv, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_smul, map_mul,
        cycShiftInvAlg, MvPolynomial.aeval_X, smul_smul]
      norm_num
      exact mul_comm (MvPolynomial.X ((1 : Fin 4), c)) (MvPolynomial.X ((3 : Fin 4), b))
    rw [hcyc2]
  have hsym1 : (MvPolynomial.X ((1 : Fin 4), c) : CH 3) * MvPolynomial.X ((1 : Fin 4), b) =
      (MvPolynomial.X ((1 : Fin 4), b) : CH 3) * MvPolynomial.X ((1 : Fin 4), c) := mul_comm _ _
  rw [hterm c b, hterm b c, hsym3, hsym1]
  have h2' : (2 : ℂ) • (polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), b) : CH 3) * MvPolynomial.X ((2 : Fin 4), c)) -
      polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), c) : CH 3) * MvPolynomial.X ((2 : Fin 4), b))) =
      ((-polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), c) : CH 3) * MvPolynomial.X ((2 : Fin 4), b)) +
        polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), b) : CH 3) * MvPolynomial.X ((1 : Fin 4), c)) +
        polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), b) : CH 3) * MvPolynomial.X ((2 : Fin 4), c)) +
        polyToUnivTrace 3 ((MvPolynomial.X ((3 : Fin 4), b) : CH 3) * MvPolynomial.X ((1 : Fin 4), c))) -
       (-polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), b) : CH 3) * MvPolynomial.X ((2 : Fin 4), c)) +
        polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), b) : CH 3) * MvPolynomial.X ((1 : Fin 4), c)) +
        polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), c) : CH 3) * MvPolynomial.X ((2 : Fin 4), b)) +
        polyToUnivTrace 3 ((MvPolynomial.X ((3 : Fin 4), b) : CH 3) * MvPolynomial.X ((1 : Fin 4), c)))) := by
    rw [two_smul]; abel
  rw [← h2', smul_smul]; norm_num

private theorem univHcsDerivAlg_univDisk1ClosedGenZero_empty :
    univHcsDerivAlg ((6 : ℂ)⁻¹ • ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita a b c • derivUniv a (univTrace [0, Pi.single b 1, Pi.single c 1])) = 0 := by
  have hcs_deriv : ∀ (a : Fin 3) (u : UnivAlg),
      univHcsDerivAlg (derivUniv a u) = derivUniv a (univHcsDerivAlg u) :=
    fun a u => univHcsDerivAlg_derivUniv a u
  rw [map_smul]
  have hsum_zero : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita a b c • derivUniv a (univHcsDerivAlg (univTrace [0, Pi.single b 1, Pi.single c 1])) = 0 := by
    have hstep : ∀ a b c : Fin 3,
        leviCivita a b c • derivUniv a (univHcsDerivAlg (univTrace [0, Pi.single b 1, Pi.single c 1])) +
        leviCivita a c b • derivUniv a (univHcsDerivAlg (univTrace [0, Pi.single c 1, Pi.single b 1])) =
        (-(2 : ℂ)⁻¹) • (leviCivita a b c •
          (derivUniv a (derivUniv c (polyToUnivTrace 3 (MvPolynomial.X ((1 : Fin 4), b) : CH 3))) -
           derivUniv a (derivUniv b (polyToUnivTrace 3 (MvPolynomial.X ((1 : Fin 4), c) : CH 3))))) := by
      intro a b c
      have hlc : leviCivita a c b = -leviCivita a b c := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]
      rw [hlc, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← map_sub,
        univHcsDerivAlg_trace_0bc b c, univHcsDerivAlg_trace_0bc c b,
        show -polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), b) : CH 3) * MvPolynomial.X ((2 : Fin 4), c)) -
            -polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), c) : CH 3) * MvPolynomial.X ((2 : Fin 4), b)) =
          -(polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), b) : CH 3) * MvPolynomial.X ((2 : Fin 4), c)) -
            polyToUnivTrace 3 ((MvPolynomial.X ((1 : Fin 4), c) : CH 3) * MvPolynomial.X ((2 : Fin 4), b))) by abel,
        polyToUnivTrace3_antisym b c, map_neg, map_smul, map_sub, smul_neg, neg_smul,
        smul_comm (leviCivita a b c) (2 : ℂ)⁻¹]
    have hsym_ac : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        leviCivita a b c • derivUniv a (derivUniv c (polyToUnivTrace 3 (MvPolynomial.X ((1 : Fin 4), b) : CH 3))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      have h2' : (2 : ℂ) • (∑ a : Fin 3, ∑ c : Fin 3,
          leviCivita a b c • derivUniv a (derivUniv c (polyToUnivTrace 3 (MvPolynomial.X ((1 : Fin 4), b) : CH 3)))) = 0 := by
        rw [two_smul]
        conv_lhs => rhs; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [derivUniv_comm c a, ← add_smul]
        have hanti : leviCivita a b c + leviCivita c b a = 0 := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]
        rw [hanti, zero_smul]
      exact (smul_eq_zero.mp h2').resolve_left (by norm_num)
    have hsym_ab : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        leviCivita a b c • derivUniv a (derivUniv b (polyToUnivTrace 3 (MvPolynomial.X ((1 : Fin 4), c) : CH 3))) = 0 := by
      have h2' : (2 : ℂ) • (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          leviCivita a b c • derivUniv a (derivUniv b (polyToUnivTrace 3 (MvPolynomial.X ((1 : Fin 4), c) : CH 3)))) = 0 := by
        rw [two_smul]
        conv_lhs => rhs; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [derivUniv_comm b a, ← add_smul]
        have hanti : leviCivita a b c + leviCivita b a c = 0 := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]
        rw [hanti, zero_smul]
      exact (smul_eq_zero.mp h2').resolve_left (by norm_num)
    have h2' : (2 : ℂ) • (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        leviCivita a b c • derivUniv a (univHcsDerivAlg (univTrace [0, Pi.single b 1, Pi.single c 1]))) = 0 := by
      rw [two_smul]
      conv_lhs => rhs; arg 2; ext a; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib, hstep, ← Finset.smul_sum, smul_sub,
        Finset.sum_sub_distrib]
      rw [hsym_ac, hsym_ab, sub_self, smul_zero]
    exact (smul_eq_zero.mp h2').resolve_left (by norm_num)
  rw [map_sum]
  have hmap : (∑ a : Fin 3, univHcsDerivAlg (∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita a b c • derivUniv a (univTrace [0, Pi.single b 1, Pi.single c 1]))) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        leviCivita a b c • derivUniv a (univHcsDerivAlg (univTrace [0, Pi.single b 1, Pi.single c 1])) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun c _ => by rw [map_smul, hcs_deriv]
  rw [hmap, hsum_zero, smul_zero]

/-- The Chern–Simons differential of the values on the closed fields is zero. -/
theorem univHcsDerivAlg_univDisk1ClosedGenZero (J : Finset (Fin 3)) :
    univHcsDerivAlg (univDisk1ClosedGenZero J) = 0 := by
  have hcs_deriv : ∀ (a : Fin 3) (u : UnivAlg),
      univHcsDerivAlg (derivUniv a u) = derivUniv a (univHcsDerivAlg u) :=
    fun a u => univHcsDerivAlg_derivUniv a u
  unfold univDisk1ClosedGenZero
  split_ifs with h2 h1 h0
  · rw [map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul, hcs_deriv, ← polyToUnivTrace_one_zero]
    have hb : bPrime 0 (1 : CH 0) = (1 : CH 1) := by
      unfold bPrime; rw [Fin.sum_univ_one]; simp [coface]
    have htr1 : polyToUnivTrace 1 (1 : CH 1) = 0 := by
      have hrot := polyToUnivTrace_cycTInv 1 (1 : CH 1)
      have hcyc : cycTInv 1 (1 : CH 1) = -(1 : CH 1) := by
        simp [cycTInv, cycShiftInvAlg]
      rw [hcyc, map_neg] at hrot
      have h2' : (2 : ℂ) • polyToUnivTrace 1 (1 : CH 1) = 0 := by
        rw [two_smul]
        calc polyToUnivTrace 1 (1 : CH 1) + polyToUnivTrace 1 (1 : CH 1)
            = polyToUnivTrace 1 (1 : CH 1) + -polyToUnivTrace 1 (1 : CH 1) := by rw [hrot]
          _ = 0 := add_neg_cancel _
      exact (smul_eq_zero.mp h2').resolve_left (by norm_num)
    have hpb := polyToUnivTrace_bPrime 0 (1 : CH 0)
    rw [hb, htr1] at hpb
    have h0' : univHcsDerivAlg (polyToUnivTrace 0 (1 : CH 0)) = 0 := neg_eq_zero.mp hpb.symm
    rw [h0', map_zero, smul_zero]
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
    rw [map_smul]
    have hinner : ∀ b : Fin 3,
        univHcsDerivAlg (univTrace [0, Pi.single b 1]) =
          (3 : ℂ)⁻¹ • derivUniv b (polyToUnivTrace 2 (1 : CH 2)) := by
      intro b
      rw [← polyToUnivTrace_X_one b]
      have hcf0 : coface 1 (Fin.castSucc 0) (MvPolynomial.X ((1 : Fin 2), b) : CH 1) =
          (MvPolynomial.X ((2 : Fin 3), b) : CH 2) := by
        unfold coface; rw [MvPolynomial.aeval_X]
        have hle : (Fin.castSucc (0 : Fin 2)).val ≤ 1 := by decide
        have hlt : ¬ ((1 : Fin 2).val < (Fin.castSucc (0 : Fin 2)).val) := by decide
        have hne : (1 : Fin 2).val ≠ (Fin.castSucc (0 : Fin 2)).val := by decide
        rw [dite_eq_left hle, ite_eq_right hlt, ite_eq_right hne]; rfl
      have hcf1 : coface 1 (Fin.castSucc 1) (MvPolynomial.X ((1 : Fin 2), b) : CH 1) =
          (MvPolynomial.X ((1 : Fin 3), b) : CH 2) + MvPolynomial.X ((2 : Fin 3), b) := by
        unfold coface; rw [MvPolynomial.aeval_X]
        have hle : (Fin.castSucc (1 : Fin 2)).val ≤ 1 := by decide
        have hlt : ¬ ((1 : Fin 2).val < (Fin.castSucc (1 : Fin 2)).val) := by decide
        have heq : (1 : Fin 2).val = (Fin.castSucc (1 : Fin 2)).val := by decide
        rw [dite_eq_left hle, ite_eq_right hlt, ite_eq_left heq]; rfl
      have hb : bPrime 1 (MvPolynomial.X ((1 : Fin 2), b) : CH 1) =
          -(MvPolynomial.X ((1 : Fin 3), b) : CH 2) := by
        unfold bPrime
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
          LinearMap.add_apply, LinearMap.neg_apply, AlgHom.toLinearMap_apply, hcf0, hcf1]
        ring
      have hpb := polyToUnivTrace_bPrime 1 (MvPolynomial.X ((1 : Fin 2), b) : CH 1)
      rw [hb, map_neg] at hpb
      have htr : univHcsDerivAlg (polyToUnivTrace 1 (MvPolynomial.X ((1 : Fin 2), b) : CH 1)) =
          polyToUnivTrace 2 (MvPolynomial.X ((1 : Fin 3), b) : CH 2) := neg_inj.mp hpb.symm
      rw [htr]
      have hmulP : polyToUnivTrace 2 (mulTotalP 2 b (1 : CH 2)) =
          (3 : ℂ) • polyToUnivTrace 2 (MvPolynomial.X ((1 : Fin 3), b) : CH 2) := by
        change polyToUnivTrace 2 ((∑ i : Fin 3, (MvPolynomial.X (i, b) : CH 2)) * 1) = _
        rw [mul_one, Fin.sum_univ_three, map_add, map_add]
        have hc0 : polyToUnivTrace 2 (MvPolynomial.X ((0 : Fin 3), b) : CH 2) =
            polyToUnivTrace 2 (MvPolynomial.X ((1 : Fin 3), b) : CH 2) := by
          rw [← polyToUnivTrace_cycTInv 2 (MvPolynomial.X ((1 : Fin 3), b) : CH 2)]
          have hcyc : cycTInv 2 (MvPolynomial.X ((1 : Fin 3), b) : CH 2) =
              MvPolynomial.X ((0 : Fin 3), b) := by
            simp only [cycTInv, LinearMap.smul_apply, AlgHom.toLinearMap_apply, cycShiftInvAlg,
              MvPolynomial.aeval_X]
            norm_num
          rw [hcyc]
        have hc2 : polyToUnivTrace 2 (MvPolynomial.X ((2 : Fin 3), b) : CH 2) =
            polyToUnivTrace 2 (MvPolynomial.X ((1 : Fin 3), b) : CH 2) := by
          rw [← hc0, ← polyToUnivTrace_cycTInv 2 (MvPolynomial.X ((0 : Fin 3), b) : CH 2)]
          have hcyc : cycTInv 2 (MvPolynomial.X ((0 : Fin 3), b) : CH 2) =
              MvPolynomial.X ((2 : Fin 3), b) := by
            simp only [cycTInv, LinearMap.smul_apply, AlgHom.toLinearMap_apply, cycShiftInvAlg,
              MvPolynomial.aeval_X]
            norm_num
          rw [hcyc]
        rw [hc0, hc2]
        module
      rw [← polyToUnivTrace_mulTotalP 2 b 1, hmulP, smul_smul]; norm_num
    rw [map_sum]
    have hzero : ∑ a : Fin 3, ∑ b : Fin 3,
        (insertSign a {c} * shuffleSign {b} (insert a {c})) •
          derivUniv a (univHcsDerivAlg (univTrace [0, Pi.single b 1])) = 0 := by
      simp_rw [hinner, map_smul, smul_comm _ (3 : ℂ)⁻¹, ← Finset.smul_sum]
      have h2' : (2 : ℂ) • (∑ a : Fin 3, ∑ b : Fin 3,
          (insertSign a {c} * shuffleSign {b} (insert a {c})) •
            derivUniv a (derivUniv b (polyToUnivTrace 2 (1 : CH 2)))) = 0 := by
        rw [two_smul]
        conv_lhs => rhs; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [derivUniv_comm b a, ← add_smul, insertSign_mul_shuffleSign_11 b a c,
          insertSign_mul_shuffleSign_11 a b c]
        have hanti : leviCivita b a c + leviCivita a b c = 0 := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]
        rw [hanti, zero_smul]
      rw [(smul_eq_zero.mp h2').resolve_left (by norm_num), smul_zero]
    rw [show (∑ a : Fin 3, univHcsDerivAlg (∑ b : Fin 3,
        (insertSign a {c} * shuffleSign {b} (insert a {c})) •
          derivUniv a (univTrace [0, Pi.single b 1]))) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (insertSign a {c} * shuffleSign {b} (insert a {c})) •
            derivUniv a (univHcsDerivAlg (univTrace [0, Pi.single b 1])) from by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [map_smul, hcs_deriv]]
    rw [hzero, smul_zero]
  · exact univHcsDerivAlg_univDisk1ClosedGenZero_empty
  · rw [map_zero]

/-- The differential of the disk anticommutes with the Chern–Simons differential. -/
theorem univHcsDerivAlg_comp_univDisk1ClosedDerivAlg (x : UnivAlg) :
    univHcsDerivAlg (univDisk1ClosedDerivAlg x) + univDisk1ClosedDerivAlg (univHcsDerivAlg x) = 0 := by
  have hcs_iter : ∀ (p : Fin 3 → ℕ) (u : UnivAlg),
      univHcsDerivAlg (derivUnivIter p u) = derivUnivIter p (univHcsDerivAlg u) := by
    intro p u
    have hpow : ∀ (a : Fin 3) (n : ℕ) (v : UnivAlg),
        univHcsDerivAlg (linPow (derivUniv a) n v) = linPow (derivUniv a) n (univHcsDerivAlg v) := by
      intro a n; induction n with
      | zero => intro _; simp
      | succ n ih => intro v; rw [linPow_succ_apply, univHcsDerivAlg_derivUniv, ih, ← linPow_succ_apply]
    unfold derivUnivIter
    simp only [LinearMap.comp_apply, hpow]
  induction x using Operator.induction univOdd with
  | c z => rw [univDisk1ClosedDerivAlg_scalar, univHcsDerivAlg_scalar, map_zero, map_zero, add_zero]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0; subst hq
    cases g with
    | trace n =>
      change univHcsDerivAlg (univDisk1ClosedDerivAlg (univGen (.trace n))) +
        univDisk1ClosedDerivAlg (univHcsDerivAlg (univGen (.trace n))) = 0
      rw [univDisk1ClosedDerivAlg_trace, map_zero, zero_add]
      exact univDisk1ClosedDerivAlg_eq_zero_on_singleTrace
        (univHcsDerivAlg_mapsTo_singleTrace (univGen_trace_mem_singleTrace n))
    | closed J k p =>
      change univHcsDerivAlg (univDisk1ClosedDerivAlg (univGen (.closed J k p))) +
        univDisk1ClosedDerivAlg (univHcsDerivAlg (univGen (.closed J k p))) = 0
      rw [univHcsDerivAlg_closed, map_zero, add_zero]
      cases k with
      | succ k => rw [univDisk1ClosedDerivAlg_closed_succ, map_zero]
      | zero =>
        rw [univDisk1ClosedDerivAlg_closed_zero, hcs_iter, univHcsDerivAlg_univDisk1ClosedGenZero,
          map_zero]
  | mul u v hu hv =>
    rw [univDisk1ClosedDerivAlg_mul, univHcsDerivAlg_mul, map_add, map_add,
      univHcsDerivAlg_mul, univHcsDerivAlg_mul, univDisk1ClosedDerivAlg_mul,
      univDisk1ClosedDerivAlg_mul, univDisk1ClosedDerivAlg_reflect, univHcsDerivAlg_reflect]
    have h1 : univHcsDerivAlg (univDisk1ClosedDerivAlg u) * v +
        univDisk1ClosedDerivAlg (univHcsDerivAlg u) * v = 0 := by rw [← add_mul, hu, zero_mul]
    have h2 : u * univHcsDerivAlg (univDisk1ClosedDerivAlg v) +
        u * univDisk1ClosedDerivAlg (univHcsDerivAlg v) = 0 := by
      rw [← mul_add, hv, mul_zero]
    have hrearr :
        (univHcsDerivAlg (univDisk1ClosedDerivAlg u) * v +
          -(univDisk1ClosedDerivAlg (reflectFields univOdd 0 u)) * univHcsDerivAlg v +
          (univHcsDerivAlg (reflectFields univOdd 0 u) * univDisk1ClosedDerivAlg v +
            reflectFields univOdd 0 (reflectFields univOdd 0 u) * univHcsDerivAlg (univDisk1ClosedDerivAlg v))) +
        (univDisk1ClosedDerivAlg (univHcsDerivAlg u) * v +
          -(univHcsDerivAlg (reflectFields univOdd 0 u)) * univDisk1ClosedDerivAlg v +
          (univDisk1ClosedDerivAlg (reflectFields univOdd 0 u) * univHcsDerivAlg v +
            reflectFields univOdd 0 (reflectFields univOdd 0 u) * univDisk1ClosedDerivAlg (univHcsDerivAlg v))) =
        (univHcsDerivAlg (univDisk1ClosedDerivAlg u) * v +
          univDisk1ClosedDerivAlg (univHcsDerivAlg u) * v) +
        (reflectFields univOdd 0 (reflectFields univOdd 0 u) * univHcsDerivAlg (univDisk1ClosedDerivAlg v) +
          reflectFields univOdd 0 (reflectFields univOdd 0 u) * univDisk1ClosedDerivAlg (univHcsDerivAlg v)) := by
      simp only [neg_mul]; abel
    rw [hrearr, reflect_twice, h1, h2, add_zero]
  | add u v hu hv =>
    simp only [map_add]
    calc univHcsDerivAlg (univDisk1ClosedDerivAlg u) + univHcsDerivAlg (univDisk1ClosedDerivAlg v) +
          (univDisk1ClosedDerivAlg (univHcsDerivAlg u) + univDisk1ClosedDerivAlg (univHcsDerivAlg v))
        = (univHcsDerivAlg (univDisk1ClosedDerivAlg u) + univDisk1ClosedDerivAlg (univHcsDerivAlg u)) +
          (univHcsDerivAlg (univDisk1ClosedDerivAlg v) + univDisk1ClosedDerivAlg (univHcsDerivAlg v)) := by abel
      _ = 0 := by rw [hu, hv, add_zero]

/-- The differential of the disk anticommutes with `D_{t∂}`. -/
theorem univTDivAlg_comp_univDisk1ClosedDerivAlg (x : UnivAlg) :
    univTDivAlg (univDisk1ClosedDerivAlg x) + univDisk1ClosedDerivAlg (univTDivAlg x) = 0 := by
  have htd_tr : ∀ u ∈ SingleTraceSubmodule, univTDivAlg u = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun c _ _ ha => by rw [map_smul, ha, smul_zero]) hu
    rintro _ ⟨n, rfl⟩; exact univTDivAlg_trace n
  have htd_ref : ∀ u : UnivAlg, reflectFields univOdd 0 (univTDivAlg u) = -univTDivAlg (reflectFields univOdd 0 u) := by
    intro u; unfold univTDivAlg
    simpa using superDerivAlg_reflect (odd := univOdd) (H := 0) true _ _ u
  have hd_gen : ∀ I : Finset (Fin 3),
      ∑ a : Fin 3, insertSign a I • derivUniv a (univDisk1ClosedGenZero (insert a I)) = 0 := by
    intro I
    have hle : I.card ≤ 3 := by
      calc I.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ I
        _ = 3 := Fintype.card_fin 3
    rcases (show I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 by omega) with
      h0 | h1 | h2 | h3
    · have hI : I = ∅ := Finset.card_eq_zero.mp h0; subst hI
      have hterm : ∀ a : Fin 3,
          insertSign a ∅ • derivUniv a (univDisk1ClosedGenZero (insert a ∅)) =
          (2 : ℂ)⁻¹ • ∑ b : Fin 3, ∑ c : Fin 3,
            leviCivita c b a • derivUniv a (derivUniv b (univTrace [0, Pi.single c 1])) := by
        intro a
        have hins : insert a (∅ : Finset (Fin 3)) = {a} := rfl
        rw [hins]
        simp only [insertSign, Finset.notMem_empty, ↓reduceIte, Finset.filter_empty,
          Finset.card_empty, pow_zero, one_smul]
        unfold univDisk1ClosedGenZero
        simp only [Finset.card_singleton, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, map_smul,
          map_sum]
        congr 1
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [insertSign_mul_shuffleSign_11 c b a]
      simp_rw [hterm, ← Finset.smul_sum]
      have h2' : (2 : ℂ) • (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          leviCivita c b a • derivUniv a (derivUniv b (univTrace [0, Pi.single c 1]))) = 0 := by
        rw [two_smul]
        conv_lhs => rhs; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [derivUniv_comm b a, ← add_smul]
        have hanti : leviCivita c b a + leviCivita c a b = 0 := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]
        rw [hanti, zero_smul]
      rw [(smul_eq_zero.mp h2').resolve_left (by norm_num), smul_zero]
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
      have hterm : ∀ a : Fin 3,
          insertSign a {c} • derivUniv a (univDisk1ClosedGenZero (insert a {c})) =
          -∑ b : Fin 3, (insertSign a {c} * (insertSign b (insert a {c}) * shuffleSign ∅ (insert b (insert a {c})))) •
            derivUniv a (derivUniv b (univTrace [0])) := by
        intro a
        by_cases hac : a = c
        · subst hac; simp [insertSign]
        · have hnot : a ∉ ({c} : Finset (Fin 3)) := by simpa using hac
          have hcard2 : (insert a ({c} : Finset (Fin 3))).card = 2 := by
            rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
          unfold univDisk1ClosedGenZero
          rw [ite_eq_left hcard2, map_neg, map_sum, smul_neg, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_smul]
      simp_rw [hterm, Finset.sum_neg_distrib, neg_eq_zero]
      have h2' : (2 : ℂ) • (∑ a : Fin 3, ∑ b : Fin 3,
          (insertSign a {c} * (insertSign b (insert a {c}) * shuffleSign ∅ (insert b (insert a {c})))) •
            derivUniv a (derivUniv b (univTrace [0]))) = 0 := by
        rw [two_smul]
        conv_lhs => rhs; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [derivUniv_comm b a, ← add_smul]
        have hanti : insertSign a {c} * (insertSign b (insert a {c}) * shuffleSign ∅ (insert b (insert a {c}))) +
            insertSign b {c} * (insertSign a (insert b {c}) * shuffleSign ∅ (insert a (insert b {c}))) = 0 := by
          have h1 := insertSign_anticomm b a ({c} : Finset (Fin 3))
          have hu : insert b (insert a ({c} : Finset (Fin 3))) = insert a (insert b {c}) :=
            Finset.insert_comm b a {c}
          rw [hu]
          linear_combination shuffleSign ∅ (insert a (insert b {c})) * h1
        rw [hanti, zero_smul]
      exact (smul_eq_zero.mp h2').resolve_left (by norm_num)
    · refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a ∈ I
      · simp [insertSign, ha]
      · have hcard3 : (insert a I).card = 3 := by rw [Finset.card_insert_of_notMem ha, h2]
        unfold univDisk1ClosedGenZero
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), map_zero, smul_zero]
    · have hI : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using h3)
      subst hI
      refine Finset.sum_eq_zero fun a _ => by simp [insertSign]
  induction x using Operator.induction univOdd with
  | c z => rw [univDisk1ClosedDerivAlg_scalar, univTDivAlg_scalar, map_zero, map_zero, add_zero]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0; subst hq
    cases g with
    | trace n =>
      change univTDivAlg (univDisk1ClosedDerivAlg (univGen (.trace n))) +
        univDisk1ClosedDerivAlg (univTDivAlg (univGen (.trace n))) = 0
      rw [univDisk1ClosedDerivAlg_trace, univTDivAlg_trace, map_zero, map_zero, add_zero]
    | closed I k p =>
      change univTDivAlg (univDisk1ClosedDerivAlg (univGen (.closed I k p))) +
        univDisk1ClosedDerivAlg (univTDivAlg (univGen (.closed I k p))) = 0
      rw [htd_tr _ (univDisk1ClosedDerivAlg_mapsTo_singleTrace (univGen_closed_mem_singleClosed I k p)),
        zero_add]
      cases k with
      | zero => rw [univTDivAlg_closed_zero, map_zero]
      | succ k =>
        rw [univTDivAlg_closed_succ, map_sum]
        cases k with
        | succ k' =>
          refine Finset.sum_eq_zero fun a _ => by
            rw [map_smul, univDisk1ClosedDerivAlg_closed_succ, smul_zero]
        | zero =>
          have hiter : ∀ a : Fin 3,
              univDisk1ClosedDerivAlg (univGen (.closed (insert a I) 0 (p + Pi.single a 1))) =
                derivUnivIter p (derivUniv a (univDisk1ClosedGenZero (insert a I))) := by
            intro a
            rw [univDisk1ClosedDerivAlg_closed_zero, ← derivUnivIter_derivUniv]
            have hcomm_iter : ∀ (q : Fin 3 → ℕ) (u : UnivAlg),
                derivUniv a (derivUnivIter q u) = derivUnivIter q (derivUniv a u) := by
              intro q u
              have hpow : ∀ (b : Fin 3) (n : ℕ) (v : UnivAlg),
                  derivUniv a (linPow (derivUniv b) n v) = linPow (derivUniv b) n (derivUniv a v) := by
                intro b n; induction n with
                | zero => intro _; simp
                | succ n ih => intro v; rw [linPow_succ_apply, derivUniv_comm a b, ih, ← linPow_succ_apply]
              unfold derivUnivIter; simp only [LinearMap.comp_apply, hpow]
            exact hcomm_iter p _
          have hsum : (∑ a : Fin 3, univDisk1ClosedDerivAlg
                (insertSign a I • univGen (.closed (insert a I) 0 (p + Pi.single a 1)))) =
              derivUnivIter p (∑ a : Fin 3,
                insertSign a I • derivUniv a (univDisk1ClosedGenZero (insert a I))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun a _ => by rw [map_smul, hiter, map_smul]
          rw [hsum, hd_gen I, map_zero]
  | mul u v hu hv =>
    rw [univDisk1ClosedDerivAlg_mul, univTDivAlg_mul, map_add, map_add,
      univTDivAlg_mul, univTDivAlg_mul, univDisk1ClosedDerivAlg_mul,
      univDisk1ClosedDerivAlg_mul, univDisk1ClosedDerivAlg_reflect, htd_ref]
    have h1 : univTDivAlg (univDisk1ClosedDerivAlg u) * v +
        univDisk1ClosedDerivAlg (univTDivAlg u) * v = 0 := by rw [← add_mul, hu, zero_mul]
    have h2 : u * univTDivAlg (univDisk1ClosedDerivAlg v) +
        u * univDisk1ClosedDerivAlg (univTDivAlg v) = 0 := by
      rw [← mul_add, hv, mul_zero]
    have hrearr :
        (univTDivAlg (univDisk1ClosedDerivAlg u) * v +
          -(univDisk1ClosedDerivAlg (reflectFields univOdd 0 u)) * univTDivAlg v +
          (univTDivAlg (reflectFields univOdd 0 u) * univDisk1ClosedDerivAlg v +
            reflectFields univOdd 0 (reflectFields univOdd 0 u) * univTDivAlg (univDisk1ClosedDerivAlg v))) +
        (univDisk1ClosedDerivAlg (univTDivAlg u) * v +
          -(univTDivAlg (reflectFields univOdd 0 u)) * univDisk1ClosedDerivAlg v +
          (univDisk1ClosedDerivAlg (reflectFields univOdd 0 u) * univTDivAlg v +
            reflectFields univOdd 0 (reflectFields univOdd 0 u) * univDisk1ClosedDerivAlg (univTDivAlg v))) =
        (univTDivAlg (univDisk1ClosedDerivAlg u) * v +
          univDisk1ClosedDerivAlg (univTDivAlg u) * v) +
        (reflectFields univOdd 0 (reflectFields univOdd 0 u) * univTDivAlg (univDisk1ClosedDerivAlg v) +
          reflectFields univOdd 0 (reflectFields univOdd 0 u) * univDisk1ClosedDerivAlg (univTDivAlg v)) := by
      simp only [neg_mul]; abel
    rw [hrearr, reflect_twice, h1, h2, add_zero]
  | add u v hu hv =>
    simp only [map_add]
    calc univTDivAlg (univDisk1ClosedDerivAlg u) + univTDivAlg (univDisk1ClosedDerivAlg v) +
          (univDisk1ClosedDerivAlg (univTDivAlg u) + univDisk1ClosedDerivAlg (univTDivAlg v))
        = (univTDivAlg (univDisk1ClosedDerivAlg u) + univDisk1ClosedDerivAlg (univTDivAlg u)) +
          (univTDivAlg (univDisk1ClosedDerivAlg v) + univDisk1ClosedDerivAlg (univTDivAlg v)) := by abel
      _ = 0 := by rw [hu, hv, add_zero]

/-- The differential of the disk has the scaling weight `-3`. -/
theorem univScaleAlg_univDisk1ClosedDerivAlg (s : ℂˣ) (x : UnivAlg) :
    univScaleAlg s (univDisk1ClosedDerivAlg x) =
      ((s ^ (-3 : ℤ) : ℂˣ) : ℂ) • univDisk1ClosedDerivAlg (univScaleAlg s x) := by
  have hsc_deriv : ∀ (a : Fin 3) (u : UnivAlg),
      univScaleAlg s (derivUniv a u) = ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • derivUniv a (univScaleAlg s u) := by
    intro a u
    apply sub_eq_zero.mp; apply evalUnivAlg_eq_zero_of_forall; intro K
    rw [map_sub, map_smul, evalUnivAlg_univScaleAlg, evalUnivAlg_derivUniv, physScaleAlg_deriv,
      evalUnivAlg_derivUniv, evalUnivAlg_univScaleAlg, sub_self]
  have hsc_trace : ∀ w : List (Fin 3 → ℕ),
      univScaleAlg s (univTrace w) =
        ((s ^ (-2 * ((w.map jetOrder).sum : ℤ)) : ℂˣ) : ℂ) • univTrace w := by
    intro w
    unfold univTrace
    cases h : wordToNecklace w with
    | none => simp
    | some cn =>
      rw [map_smul, univScaleAlg_gen, smul_comm]
      rcases (wordToNecklace_eq_some_iff w cn.1 cn.2).mp h with ⟨k, hrot, _⟩
      have hsum : (cn.2.word.map jetOrder).sum = (w.map jetOrder).sum := by
        rw [← hrot]
        exact ((List.rotate_perm w k).map jetOrder).sum_eq
      simp [univScaleExp, hsum]
  have hgen0 : ∀ J : Finset (Fin 3),
      univScaleAlg s (univDisk1ClosedGenZero J) =
        ((s ^ (-3 : ℤ) : ℂˣ) : ℂ) •
          (((s ^ (2 * (J.card : ℤ) - 3) : ℂˣ) : ℂ) • univDisk1ClosedGenZero J) := by
    intro J
    unfold univDisk1ClosedGenZero
    split_ifs with h2 h1 h0
    · rw [map_neg, map_sum, smul_smul, smul_neg, Finset.smul_sum]; congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, hsc_deriv, hsc_trace, map_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hexp : ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) *
          ((s ^ (-2 * ((List.map jetOrder [0]).sum : ℤ)) : ℂˣ) : ℂ) =
          ((s ^ (-3 : ℤ) : ℂˣ) : ℂ) * ((s ^ (2 * (J.card : ℤ) - 3) : ℂˣ) : ℂ) := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, jetOrder_zero,
          add_zero, h2]
        rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]; congr 2
      linear_combination (insertSign a J * shuffleSign ∅ (insert a J)) * hexp
    · rw [map_smul, map_sum, smul_smul, smul_comm _ (2 : ℂ)⁻¹]; congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, hsc_deriv, hsc_trace, map_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hexp : ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) *
          ((s ^ (-2 * ((List.map jetOrder [0, Pi.single b 1]).sum : ℤ)) : ℂˣ) : ℂ) =
          ((s ^ (-3 : ℤ) : ℂˣ) : ℂ) * ((s ^ (2 * (J.card : ℤ) - 3) : ℂˣ) : ℂ) := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, jetOrder_zero,
          jetOrder_single, zero_add, add_zero, h1]
        rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]; congr 2
      linear_combination (insertSign a J * shuffleSign {b} (insert a J)) * hexp
    · rw [map_smul, map_sum, smul_smul, smul_comm _ (6 : ℂ)⁻¹]; congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, hsc_deriv, hsc_trace, map_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hexp : ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) *
          ((s ^ (-2 * ((List.map jetOrder [0, Pi.single b 1, Pi.single c 1]).sum : ℤ)) : ℂˣ) : ℂ) =
          ((s ^ (-3 : ℤ) : ℂˣ) : ℂ) * ((s ^ (2 * (J.card : ℤ) - 3) : ℂˣ) : ℂ) := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, jetOrder_zero,
          jetOrder_single, zero_add, add_zero, h0]
        rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]; congr 2
      linear_combination leviCivita a b c * hexp
    · simp
  have hsc_iter : ∀ (p : Fin 3 → ℕ) (u : UnivAlg),
      univScaleAlg s (derivUnivIter p u) =
        ((s ^ (-2 * (jetOrder p : ℤ)) : ℂˣ) : ℂ) • derivUnivIter p (univScaleAlg s u) := by
    intro p u
    have hpow : ∀ (a : Fin 3) (n : ℕ) (v : UnivAlg),
        univScaleAlg s (linPow (derivUniv a) n v) =
          ((s ^ (-2 * (n : ℤ)) : ℂˣ) : ℂ) • linPow (derivUniv a) n (univScaleAlg s v) := by
      intro a n; induction n with
      | zero => intro v; simp
      | succ n ih =>
        intro v
        rw [linPow_succ_apply, hsc_deriv, ih, map_smul, smul_smul, ← linPow_succ_apply]
        congr 1; norm_cast; rw [← zpow_add]; congr 1; push_cast; ring
    unfold derivUnivIter jetOrder
    simp only [LinearMap.comp_apply, Fin.sum_univ_three]
    rw [hpow, hpow, hpow, map_smul, map_smul, map_smul, smul_smul, smul_smul]
    congr 1; norm_cast; rw [← zpow_add, ← zpow_add]; congr 1; push_cast; ring
  induction x using Operator.induction univOdd with
  | c z => rw [univDisk1ClosedDerivAlg_scalar, map_zero, AlgHom.commutes,
      univDisk1ClosedDerivAlg_scalar, smul_zero]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0; subst hq
    cases g with
    | trace n =>
      change univScaleAlg s (univDisk1ClosedDerivAlg (univGen (.trace n))) =
        ((s ^ (-3 : ℤ) : ℂˣ) : ℂ) • univDisk1ClosedDerivAlg (univScaleAlg s (univGen (.trace n)))
      rw [univDisk1ClosedDerivAlg_trace, map_zero, univScaleAlg_gen, map_smul,
        univDisk1ClosedDerivAlg_trace, smul_zero, smul_zero]
    | closed J k p =>
      change univScaleAlg s (univDisk1ClosedDerivAlg (univGen (.closed J k p))) =
        ((s ^ (-3 : ℤ) : ℂˣ) : ℂ) • univDisk1ClosedDerivAlg (univScaleAlg s (univGen (.closed J k p)))
      cases k with
      | succ k =>
        rw [univDisk1ClosedDerivAlg_closed_succ, map_zero, univScaleAlg_gen, map_smul,
          univDisk1ClosedDerivAlg_closed_succ, smul_zero, smul_zero]
      | zero =>
        rw [univDisk1ClosedDerivAlg_closed_zero, univScaleAlg_gen, map_smul,
          univDisk1ClosedDerivAlg_closed_zero, hsc_iter, hgen0, map_smul, map_smul,
          smul_smul, smul_smul, smul_smul]
        congr 1
        simp only [univScaleExp]
        rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, ← zpow_add]
        congr 2; ring
  | mul u v hu hv =>
    rw [univDisk1ClosedDerivAlg_mul, map_add, map_mul, map_mul, hu, hv, map_mul,
      univDisk1ClosedDerivAlg_mul, smul_add, smul_mul_assoc, mul_smul_comm]
    have href : univScaleAlg s (reflectFields univOdd 0 u) = reflectFields univOdd 0 (univScaleAlg s u) := by
      apply sub_eq_zero.mp; apply evalUnivAlg_eq_zero_of_forall; intro K
      rw [map_sub, evalUnivAlg_univScaleAlg, evalUnivAlg_reflect, evalUnivAlg_reflect,
        evalUnivAlg_univScaleAlg, physScaleAlg_reflect, sub_self]
    rw [href]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv, smul_add]

/-- The differential of the disk is equivariant under `SL(3)`. -/
theorem univSl3Alg_univDisk1ClosedDerivAlg (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1)
    (x : UnivAlg) :
    univSl3Alg M (univDisk1ClosedDerivAlg x) = univDisk1ClosedDerivAlg (univSl3Alg M x) := by
  have htr0 : univSl3Alg M (univTrace [0]) = univTrace [0] := by
    rw [← polyToUnivTrace_one_zero, ← polyToUnivTrace_glCH 0 M 1, map_one]
  have htr1 : ∀ b : Fin 3, univSl3Alg M (univTrace [0, Pi.single b 1]) =
      ∑ b' : Fin 3, M b b' • univTrace [0, Pi.single b' 1] := by
    intro b
    rw [← polyToUnivTrace_X_one b, ← polyToUnivTrace_glCH 1 M (MvPolynomial.X ((1 : Fin 2), b) : CH 1)]
    simp only [glCH, MvPolynomial.aeval_X, map_sum, map_smul, polyToUnivTrace_X_one]
  have htr2 : ∀ b c : Fin 3, univSl3Alg M (univTrace [0, Pi.single b 1, Pi.single c 1]) =
      ∑ b' : Fin 3, ∑ c' : Fin 3, (M b b' * M c c') • univTrace [0, Pi.single b' 1, Pi.single c' 1] := by
    intro b c
    rw [← polyToUnivTrace_XX_two b c,
      ← polyToUnivTrace_glCH 2 M ((MvPolynomial.X ((1 : Fin 3), b) : CH 2) * MvPolynomial.X ((2 : Fin 3), c))]
    simp only [map_mul, glCH, MvPolynomial.aeval_X, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [smul_smul, mul_comm (M c c'), polyToUnivTrace_XX_two]
  have hgen0 : ∀ J : Finset (Fin 3),
      univSl3Alg M (univDisk1ClosedGenZero J) =
        ∑ I : Finset (Fin 3), sl3PolyMat M J I • univDisk1ClosedGenZero I := by
    intro J
    have hle : J.card ≤ 3 := by
      calc J.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ J
        _ = 3 := Fintype.card_fin 3
    rcases (show J.card = 0 ∨ J.card = 1 ∨ J.card = 2 ∨ J.card = 3 by omega) with
      h0 | h1 | h2 | h3
    · have hJ : J = ∅ := Finset.card_eq_zero.mp h0; subst hJ
      rw [Finset.sum_eq_single (∅ : Finset (Fin 3))]
      · rw [sl3PolyMat_empty, ite_eq_left rfl, one_smul]
        unfold univDisk1ClosedGenZero
        simp only [Finset.card_empty, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide,
          ↓reduceIte, map_smul, map_sum]
        congr 1
        simp_rw [univSl3Alg_derivUniv, htr2, map_sum, map_smul, Finset.smul_sum, smul_smul]
        have hrearr :
            (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3,
              (leviCivita a b c * (M a a' * (M b b' * M c c'))) •
                derivUniv a' (univTrace [0, Pi.single b' 1, Pi.single c' 1])) =
            ∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3,
              (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
                leviCivita a b c * M a a' * M b b' * M c c') •
                derivUniv a' (univTrace [0, Pi.single b' 1, Pi.single c' 1]) := by
          conv_lhs =>
            arg 2; ext a; arg 2; ext b; arg 2; ext c; arg 2; ext a'; arg 2; ext b'; arg 2; ext c'
            rw [show leviCivita a b c * (M a a' * (M b b' * M c c')) =
                leviCivita a b c * M a a' * M b b' * M c c' by ring]
          have h3swap : ∀ (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → UnivAlg),
              (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3, f a b c a' b' c') =
              ∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, f a b c a' b' c' := by
            intro f
            conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a' _ => ?_
            conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => ?_
            conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          rw [h3swap]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
            Finset.sum_congr rfl fun c' _ => by
              simp_rw [Finset.sum_smul]
        rw [hrearr]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun c' _ => ?_
        congr 1
        have hdet_id : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            leviCivita a b c * M a a' * M b b' * M c c' = leviCivita a' b' c' * M.det := by
          fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
            simp [Fin.sum_univ_three, leviCivita, Matrix.det_fin_three] <;> ring
        rw [hdet_id, hdet, mul_one]
      · intro I _ hI; rw [sl3PolyMat_empty, ite_eq_right hI, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
      have hrhs : ∑ I : Finset (Fin 3), sl3PolyMat M {c} I • univDisk1ClosedGenZero I =
          ∑ c' : Fin 3, M.adjugate c' c • univDisk1ClosedGenZero {c'} := by
        have hsupp : ∀ I : Finset (Fin 3), sl3PolyMat M {c} I • univDisk1ClosedGenZero I =
            ∑ c' : Fin 3, if I = {c'} then M.adjugate c' c • univDisk1ClosedGenZero {c'} else 0 := by
          intro I; rw [sl3PolyMat_singleton, Finset.sum_smul]
          refine Finset.sum_congr rfl fun c' _ => by split_ifs with h <;> simp [h]
        simp_rw [hsupp]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => by simp
      rw [hrhs]
      unfold univDisk1ClosedGenZero
      simp only [Finset.card_singleton, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, map_smul, map_sum]
      conv_rhs =>
        arg 2; ext c'
        rw [smul_comm (M.adjugate c' c) (2 : ℂ)⁻¹]
      rw [← Finset.smul_sum]
      congr 1
      simp_rw [Finset.smul_sum, smul_smul, insertSign_mul_shuffleSign_11, univSl3Alg_derivUniv,
        htr1, map_sum, map_smul, Finset.smul_sum, smul_smul]
      have hswapL :
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ a' : Fin 3, ∑ b' : Fin 3,
            (leviCivita b a c * (M a a' * M b b')) • derivUniv a' (univTrace [0, Pi.single b' 1])) =
          ∑ a' : Fin 3, ∑ b' : Fin 3,
            (∑ a : Fin 3, ∑ b : Fin 3, leviCivita b a c * M a a' * M b b') •
              derivUniv a' (univTrace [0, Pi.single b' 1]) := by
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun b _ => by rw [mul_assoc]
      have hswapR :
          (∑ c' : Fin 3, ∑ a' : Fin 3, ∑ b' : Fin 3,
            (M.adjugate c' c * leviCivita b' a' c') • derivUniv a' (univTrace [0, Pi.single b' 1])) =
          ∑ a' : Fin 3, ∑ b' : Fin 3,
            (∑ c' : Fin 3, M.adjugate c' c * leviCivita b' a' c') •
              derivUniv a' (univTrace [0, Pi.single b' 1]) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => by rw [Finset.sum_smul]
      rw [hswapL, hswapR]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      congr 1
      fin_cases a' <;> fin_cases b' <;> fin_cases c <;>
        simp [Fin.sum_univ_three, leviCivita, Matrix.adjugate_apply, Matrix.det_fin_three,
          Matrix.updateRow_apply] <;> ring
    · have hc_compl : Jᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc_compl
      have hJ : J = ({c}ᶜ : Finset (Fin 3)) := by rw [← compl_compl J, hc]
      subst hJ
      have hcard2 : ∀ k : Fin 3, ({k}ᶜ : Finset (Fin 3)).card = 2 := fun k => by
        rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      have hgen2 : ∀ k : Fin 3,
          univDisk1ClosedGenZero ({k}ᶜ : Finset (Fin 3)) =
            -shuffleSign {k} ({k}ᶜ) • derivUniv k (univTrace [0]) := by
        intro k
        unfold univDisk1ClosedGenZero
        rw [ite_eq_left (hcard2 k), Finset.sum_eq_single k]
        · have hsgn : insertSign k ({k}ᶜ) * shuffleSign ∅ (insert k ({k}ᶜ)) = shuffleSign {k} ({k}ᶜ) := by
            have hk_not : k ∉ ({k}ᶜ : Finset (Fin 3)) := by simp
            have hinv_eq : ({x ∈ ({k}ᶜ : Finset (Fin 3)) | x < k}).card = inversions {k} ({k}ᶜ) := by
              fin_cases k <;> decide
            have hsh_emp : shuffleSign ∅ (insert k ({k}ᶜ : Finset (Fin 3))) = 1 := by
              have hcond : Disjoint (∅ : Finset (Fin 3)) (insert k ({k}ᶜ)) ∧
                  ∅ ∪ insert k ({k}ᶜ) = Finset.univ := by
                refine ⟨Finset.disjoint_empty_left _, ?_⟩
                ext x; by_cases hx : x = k <;> simp [hx]
              have hinv0 : inversions (∅ : Finset (Fin 3)) (insert k ({k}ᶜ)) = 0 := by
                simp [inversions]
              unfold shuffleSign; rw [ite_eq_left hcond, hinv0]; norm_num
            have hcond2 : Disjoint ({k} : Finset (Fin 3)) ({k}ᶜ) ∧ {k} ∪ {k}ᶜ = Finset.univ :=
              ⟨disjoint_compl_right, Finset.union_compl _⟩
            rw [hsh_emp, mul_one]
            unfold insertSign shuffleSign
            rw [ite_eq_right hk_not, ite_eq_left hcond2, hinv_eq]
          rw [hsgn, neg_smul]
        · intro a _ hak
          have ha : a ∈ ({k}ᶜ : Finset (Fin 3)) := by simp [hak]
          simp [insertSign, ha]
        · intro h; exact (h (Finset.mem_univ k)).elim
      have hrhs : ∑ I : Finset (Fin 3), sl3PolyMat M ({c}ᶜ) I • univDisk1ClosedGenZero I =
          ∑ a' : Fin 3, (shuffleSign {c} ({c}ᶜ) * shuffleSign {a'} ({a'}ᶜ) * M c a') •
            univDisk1ClosedGenZero ({a'}ᶜ) := by
        have hsupp : ∀ I : Finset (Fin 3), sl3PolyMat M ({c}ᶜ) I • univDisk1ClosedGenZero I =
            ∑ a' : Fin 3, if I = ({a'}ᶜ : Finset (Fin 3)) then
              (shuffleSign {c} ({c}ᶜ) * shuffleSign {a'} ({a'}ᶜ) * M c a') •
                univDisk1ClosedGenZero ({a'}ᶜ) else 0 := by
          intro I; rw [sl3PolyMat_compl_singleton, Finset.sum_smul]
          refine Finset.sum_congr rfl fun a' _ => by split_ifs with h <;> simp [h]
        simp_rw [hsupp]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => by simp
      rw [hrhs, hgen2 c, map_smul, univSl3Alg_derivUniv, htr0, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [hgen2 a', smul_smul, smul_smul]
      congr 1
      have hsh2 : shuffleSign ({a'} : Finset (Fin 3)) ({a'}ᶜ) * shuffleSign {a'} ({a'}ᶜ) = 1 := by
        unfold shuffleSign
        have hcond : Disjoint ({a'} : Finset (Fin 3)) ({a'}ᶜ) ∧ {a'} ∪ {a'}ᶜ = Finset.univ :=
          ⟨disjoint_compl_right, Finset.union_compl _⟩
        rw [ite_eq_left hcond, ← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination shuffleSign {c} ({c}ᶜ) * M c a' * hsh2
    · have hJ : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using h3)
      subst hJ
      rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 3))]
      · rw [sl3PolyMat_univ, ite_eq_left rfl, one_smul]
        unfold univDisk1ClosedGenZero
        simp
      · intro I _ hI; rw [sl3PolyMat_univ, ite_eq_right hI, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hiter_sl3 : ∀ (p : Fin 3 → ℕ) (u : UnivAlg),
      univSl3Alg M (derivUnivIter p u) =
        (glPolyMultiCoeff M p).sum fun r c => c • derivUnivIter r (univSl3Alg M u) := by
    intro p u
    apply sub_eq_zero.mp; apply evalUnivAlg_eq_zero_of_forall; intro K
    rw [map_sub, evalUnivAlg_univSl3Alg, evalUnivAlg_derivUnivIter]
    rw [Finsupp.sum, map_sum]
    simp_rw [map_smul, evalUnivAlg_derivUnivIter, evalUnivAlg_univSl3Alg]
    have hsl_pd : ∀ (P : MvPolynomial (Fin 3) ℂ) (v : Alg (bcovOdd (glSuper K)) 3),
        sl3PhysAlg (glSuper K) M (polyDeriv (bcovOdd (glSuper K)) P v) =
          polyDeriv (bcovOdd (glSuper K)) (glPoly M P) (sl3PhysAlg (glSuper K) M v) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C z => intro v; simp [glPoly]
      | add P₁ P₂ h1 h2 => intro v; simp [map_add, h1, h2]
      | mul_X P₁ a h1 =>
        intro v
        rw [map_mul (polyDeriv (bcovOdd (glSuper K))), mul_apply_eq_comp, polyDeriv_X, h1,
          sl3PhysAlg_deriv, map_sum, map_mul (glPoly M), map_mul (polyDeriv (bcovOdd (glSuper K))),
          mul_apply_eq_comp]
        have hglX : glPoly M (MvPolynomial.X a) = ∑ b : Fin 3, M a b • MvPolynomial.X b := by
          simp [glPoly]
        rw [hglX, map_sum, LinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun b _ => by
          rw [map_smul, map_smul, LinearMap.smul_apply, polyDeriv_X, map_smul]
    rw [hsl_pd]
    have hP_exp : glPoly M (orders p) =
        ∑ r ∈ (glPolyMultiCoeff M p).support, (glPolyMultiCoeff M p r) • orders r := by
      have hP := (glPoly M (orders p)).as_sum
      conv_lhs => rw [hP]
      refine Finset.sum_bij (fun d _ => Finsupp.equivFunOnFinite d) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finsupp.mem_support_iff, glPolyMultiCoeff_apply, Finsupp.equivFunOnFinite.symm_apply_apply]
        exact MvPolynomial.mem_support_iff.mp hd
      · intro d₁ _ d₂ _ h; exact Finsupp.equivFunOnFinite.injective h
      · intro r hr
        refine ⟨Finsupp.equivFunOnFinite.symm r, ?_, Finsupp.equivFunOnFinite.apply_symm_apply r⟩
        rw [MvPolynomial.mem_support_iff]
        rw [Finsupp.mem_support_iff, glPolyMultiCoeff_apply] at hr; exact hr
      · intro d _
        rw [glPolyMultiCoeff_apply, Finsupp.equivFunOnFinite.symm_apply_apply]
        unfold orders
        rw [MvPolynomial.monomial_eq, MvPolynomial.smul_eq_C_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; rfl
    rw [hP_exp, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply]
    exact sub_self _
  induction x using Operator.induction univOdd with
  | c z => rw [univDisk1ClosedDerivAlg_scalar, map_zero, AlgHom.commutes,
      univDisk1ClosedDerivAlg_scalar]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0; subst hq
    cases g with
    | trace n =>
      change univSl3Alg M (univDisk1ClosedDerivAlg (univGen (.trace n))) =
        univDisk1ClosedDerivAlg (univSl3Alg M (univGen (.trace n)))
      rw [univDisk1ClosedDerivAlg_trace, map_zero]
      exact (univDisk1ClosedDerivAlg_eq_zero_on_singleTrace
        (univSl3Alg_mapsTo_singleTrace M (univGen_trace_mem_singleTrace n))).symm
    | closed J k p =>
      change univSl3Alg M (univDisk1ClosedDerivAlg (univGen (.closed J k p))) =
        univDisk1ClosedDerivAlg (univSl3Alg M (univGen (.closed J k p)))
      rw [univSl3Alg_closed, map_sum]
      cases k with
      | succ k =>
        rw [univDisk1ClosedDerivAlg_closed_succ, map_zero]
        symm
        refine Finset.sum_eq_zero fun I _ => by
          rw [map_smul, Finsupp.sum, map_sum]
          exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => by
            rw [map_smul, univDisk1ClosedDerivAlg_closed_succ, smul_zero])
      | zero =>
        rw [univDisk1ClosedDerivAlg_closed_zero, hiter_sl3, hgen0, Finsupp.sum]
        simp_rw [map_sum, map_smul, Finsupp.sum, map_sum, map_smul,
          univDisk1ClosedDerivAlg_closed_zero, Finset.smul_sum, smul_comm (sl3PolyMat M J _)]
        rw [Finset.sum_comm]
  | mul u v hu hv =>
    have href : univSl3Alg M (reflectFields univOdd 0 u) = reflectFields univOdd 0 (univSl3Alg M u) := by
      apply sub_eq_zero.mp; apply evalUnivAlg_eq_zero_of_forall; intro K
      rw [map_sub, evalUnivAlg_univSl3Alg, evalUnivAlg_reflect, evalUnivAlg_reflect,
        evalUnivAlg_univSl3Alg, sl3PhysAlg_reflect, sub_self]
    rw [univDisk1ClosedDerivAlg_mul, map_add, map_mul, map_mul, hu, hv, href, map_mul,
      univDisk1ClosedDerivAlg_mul]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

end UnivDisk1Closed

end BCOV
end

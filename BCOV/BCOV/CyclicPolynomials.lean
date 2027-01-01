module

public import BCOV.ChernSimonsDifferential
public import BCOV.CyclicCochains

/-!
# Traces from polynomials in the momenta

`polyToUnivTrace n` is the linear map from the polynomials in `n + 1` momenta to the universal algebra which maps the monomial with the
exponents `q_0, …, q_n` to the trace `str(∂^{q_0} A ⋯ ∂^{q_n} A)`. It does not change if the momenta are rotated, with a sign
(`polyToUnivTrace_cycTInv`). The Chern–Simons differential, the derivatives and the linear changes of the coordinates become operations on
polynomials (`polyToUnivTrace_bPrime`, `polyToUnivTrace_mulTotalP`, `polyToUnivTrace_glCH`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator MvPolynomial TensorProduct

open scoped Classical DirectSum

/-- The word whose letters are the exponents of a monomial in `n + 1` momenta. -/
def expToWord (n : ℕ) (e : (Fin (n + 1) × Fin 3) →₀ ℕ) : List (Fin 3 → ℕ) :=
  List.ofFn fun i : Fin (n + 1) => fun a : Fin 3 => e (i, a)

/-- The monomial in `n + 1` momenta whose exponents are the letters of a word. -/
def tupleToPoly (n : ℕ) (q : Fin (n + 1) → (Fin 3 → ℕ)) : CH n :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun p : Fin (n + 1) × Fin 3 => q p.1 p.2) 1

theorem tupleToPoly_eq_prod (n : ℕ) (q : Fin (n + 1) → (Fin 3 → ℕ)) :
    tupleToPoly n q = ∏ i : Fin (n + 1), ∏ a : Fin 3, (MvPolynomial.X (i, a) : CH n) ^ (q i a) := by
  unfold tupleToPoly
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a _ => rfl

/-- **The trace of a polynomial in** `n + 1` **momenta**: the monomial with the exponents `q_0, …, q_n` is mapped to the trace
`str(∂^{q_0} A ⋯ ∂^{q_n} A)`. -/
def polyToUnivTrace (n : ℕ) : CH n →ₗ[ℂ] UnivAlg :=
  (MvPolynomial.basisMonomials (Fin (n + 1) × Fin 3) ℂ).constr ℂ fun e =>
    univTrace (expToWord n e)

theorem polyToUnivTrace_monomial (n : ℕ) (e : (Fin (n + 1) × Fin 3) →₀ ℕ) (c : ℂ) :
    polyToUnivTrace n (MvPolynomial.monomial e c) = c • univTrace (expToWord n e) := by
  have h1 : MvPolynomial.monomial e c = c • MvPolynomial.basisMonomials (Fin (n + 1) × Fin 3) ℂ e := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, polyToUnivTrace, Module.Basis.constr_basis]

theorem polyToUnivTrace_tupleToPoly (n : ℕ) (q : Fin (n + 1) → (Fin 3 → ℕ)) :
    polyToUnivTrace n (tupleToPoly n q) = univTrace (List.ofFn q) := by
  unfold tupleToPoly
  rw [polyToUnivTrace_monomial, one_smul]
  congr 1

theorem monomial_eq_smul_tupleToPoly (n : ℕ) (e : (Fin (n + 1) × Fin 3) →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial e c = c • tupleToPoly n (fun i a => e (i, a)) := by
  unfold tupleToPoly
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  congr 2
  apply Finsupp.ext
  rintro ⟨i, a⟩
  exact (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun p : Fin (n + 1) × Fin 3 => e (p.1, p.2))) (i, a)).symm

/-- The trace does not change under the rotation of the momenta with its sign. -/
theorem polyToUnivTrace_cycTInv (n : ℕ) (F : CH n) :
    polyToUnivTrace n (cycTInv n F) = polyToUnivTrace n F := by
  rw [F.as_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monomial_eq_smul_tupleToPoly, map_smul, map_smul, map_smul]; congr 1
  set q : Fin (n + 1) → (Fin 3 → ℕ) := fun i a => e (i, a)
  have hshift : cycShiftInvAlg n (tupleToPoly n q) =
      tupleToPoly n (fun i => q ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) := by
    rw [tupleToPoly_eq_prod, tupleToPoly_eq_prod, map_prod]
    let σ : Fin (n + 1) ≃ Fin (n + 1) :=
      { toFun := fun i => ⟨(i.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
        invFun := fun j => ⟨(j.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
        left_inv := fun i => by
          apply Fin.ext; dsimp only
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.isLt]
        right_inv := fun j => by
          apply Fin.ext; dsimp only
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc,
            show 1 + n = n + 1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
    rw [← Equiv.prod_comp σ.symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow]
    simp only [cycShiftInvAlg, MvPolynomial.aeval_X]
    congr 2
    exact Prod.ext (σ.apply_symm_apply j) rfl
  simp only [cycTInv, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_smul, hshift,
    polyToUnivTrace_tupleToPoly]
  have hrot : (List.ofFn fun i : Fin (n + 1) =>
        q ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) = (List.ofFn q).rotate 1 := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      rw [List.getElem_ofFn, List.getElem_rotate, List.getElem_ofFn]
      simp [List.length_ofFn]
  rw [hrot, univTrace_rotate, List.length_ofFn, smul_smul]
  have hsgn : ((-1 : ℂ) ^ n) * rotSign (n + 1) 1 = 1 := by
    unfold rotSign
    simp only [Nat.add_sub_cancel, mul_one]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h
      simp [h, pow_mul]
    · have hodd : Odd n := Nat.odd_iff.mpr h
      simp [h, hodd.neg_one_pow]
  rw [hsgn, one_smul]

/-- The trace after one momentum is replaced by the sum of two: the binomial formula. -/
theorem polyToUnivTrace_coface_tuple (n : ℕ) (j : Fin (n + 1)) (q : Fin (n + 1) → (Fin 3 → ℕ)) :
    polyToUnivTrace (n + 1) (coface n j.castSucc (tupleToPoly n q)) =
      ∑ r ∈ splitBox (q j), multiChoose (q j) r •
        univTrace (wordSplit (List.ofFn q) ⟨j.val, by rw [List.length_ofFn]; exact j.isLt⟩ r) := by
  rw [tupleToPoly_eq_prod, map_prod]
  have hj_lt : j.val < (List.ofFn q).length := by rw [List.length_ofFn]; exact j.isLt
  have hprod_other : ∀ i : Fin (n + 1), i ≠ j →
      coface n j.castSucc (∏ a : Fin 3, (MvPolynomial.X (i, a) : CH n) ^ (q i a)) =
        ∏ a : Fin 3, (MvPolynomial.X (if i.val < j.val then i.castSucc else i.succ, a) : CH (n + 1)) ^ (q i a) := by
    intro i hij
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow]
    simp only [coface, Fin.val_castSucc, Nat.le_of_lt_succ j.isLt, ↓reduceDIte, MvPolynomial.aeval_X]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hlt : i.val < j.val
    · simp [hlt]
    · simp [hlt, hne]
  have hprod_j :
      coface n j.castSucc (∏ a : Fin 3, (MvPolynomial.X (j, a) : CH n) ^ (q j a)) =
        ∑ r ∈ splitBox (q j), multiChoose (q j) r •
          ((∏ a : Fin 3, (MvPolynomial.X (j.castSucc, a) : CH (n + 1)) ^ (r a)) *
           (∏ a : Fin 3, (MvPolynomial.X (j.succ, a) : CH (n + 1)) ^ (q j a - r a))) := by
    rw [map_prod]
    have hbin : ∀ a : Fin 3,
        coface n j.castSucc ((MvPolynomial.X (j, a) : CH n) ^ (q j a)) =
          ∑ k ∈ Finset.range (q j a + 1), (Nat.choose (q j a) k : ℂ) •
            ((MvPolynomial.X (j.castSucc, a) : CH (n + 1)) ^ k *
             (MvPolynomial.X (j.succ, a) : CH (n + 1)) ^ (q j a - k)) := by
      intro a
      rw [map_pow]
      simp only [coface, Fin.val_castSucc, Nat.le_of_lt_succ j.isLt, ↓reduceDIte,
        lt_self_iff_false, ↓reduceIte, MvPolynomial.aeval_X]
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, mul_comm, map_natCast]
    simp_rw [hbin]
    rw [Finset.prod_univ_sum]
    change ∑ r ∈ splitBox (q j), _ = _
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [Finset.prod_smul, Finset.prod_mul_distrib]
    rfl
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hprod_j, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_mul_assoc, map_smul]
  congr 1
  have hprod_eq :
      ((∏ a : Fin 3, (MvPolynomial.X (j.castSucc, a) : CH (n + 1)) ^ (r a)) *
       (∏ a : Fin 3, (MvPolynomial.X (j.succ, a) : CH (n + 1)) ^ (q j a - r a))) *
      (∏ i ∈ Finset.univ.erase j, coface n j.castSucc (∏ a : Fin 3, (MvPolynomial.X (i, a) : CH n) ^ (q i a))) =
      tupleToPoly (n + 1) (fun k =>
        (wordSplit (List.ofFn q) ⟨j.val, hj_lt⟩ r)[k.val]'(by rw [wordSplit_length, List.length_ofFn]; exact k.isLt)) := by
    rw [tupleToPoly_eq_prod]
    have herase : ∏ i ∈ Finset.univ.erase j,
          coface n j.castSucc (∏ a : Fin 3, (MvPolynomial.X (i, a) : CH n) ^ (q i a)) =
        ∏ i ∈ Finset.univ.erase j,
          ∏ a : Fin 3, (MvPolynomial.X (if i.val < j.val then i.castSucc else i.succ, a) : CH (n + 1)) ^ (q i a) :=
      Finset.prod_congr rfl fun i hi => hprod_other i (Finset.ne_of_mem_erase hi)
    rw [herase]
    have hj_ne : j.castSucc ≠ j.succ := fun h => by
      have := congrArg Fin.val h; simp at this
    have hsplit_rhs :
        (∏ k : Fin (n + 2), ∏ a : Fin 3,
          (MvPolynomial.X (k, a) : CH (n + 1)) ^
            (((wordSplit (List.ofFn q) ⟨j.val, hj_lt⟩ r)[k.val]'(by rw [wordSplit_length, List.length_ofFn]; exact k.isLt)) a)) =
        (∏ a : Fin 3, (MvPolynomial.X (j.castSucc, a) : CH (n + 1)) ^ (r a)) *
        ((∏ a : Fin 3, (MvPolynomial.X (j.succ, a) : CH (n + 1)) ^ (q j a - r a)) *
        (∏ k ∈ (Finset.univ.erase j.castSucc).erase j.succ, ∏ a : Fin 3,
          (MvPolynomial.X (k, a) : CH (n + 1)) ^
            (((wordSplit (List.ofFn q) ⟨j.val, hj_lt⟩ r)[k.val]'(by rw [wordSplit_length, List.length_ofFn]; exact k.isLt)) a))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j.castSucc)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase j.castSucc) _ (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ _⟩)]
      congr 1
      · refine Finset.prod_congr rfl fun a _ => ?_
        congr 1
        exact congrFun (wordSplit_getElem_eq (List.ofFn q) ⟨j.val, hj_lt⟩ r) a
      · congr 1
        refine Finset.prod_congr rfl fun a _ => ?_
        congr 1
        have hws := wordSplit_getElem_succ (List.ofFn q) ⟨j.val, hj_lt⟩ r
        have hwa := congrFun hws a
        change ((wordSplit (List.ofFn q) ⟨j.val, hj_lt⟩ r)[j.val + 1]'(by rw [wordSplit_length, List.length_ofFn]; exact j.succ.isLt)) a = q j a - r a
        rw [hwa, Pi.sub_apply]
        change ((List.ofFn q)[j.val]'hj_lt) a - r a = q j a - r a
        rw [List.getElem_ofFn]
    rw [hsplit_rhs, mul_assoc]
    congr 1; congr 1
    refine Finset.prod_bij (fun i _ => if i.val < j.val then i.castSucc else i.succ) ?_ ?_ ?_ ?_
    · intro i hi
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, ?_, Finset.mem_univ _⟩
      · intro heq; split_ifs at heq with hlt
        · have := congrArg Fin.val heq; simp at this; omega
        · exact hne (Fin.succ_injective _ heq)
      · intro heq; split_ifs at heq with hlt
        · exact hne (Fin.castSucc_injective _ heq)
        · have := congrArg Fin.val heq; simp at this; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.castSucc_injective _ heq
      · have := congrArg Fin.val heq; simp at this; omega
      · have := congrArg Fin.val heq; simp at this; omega
      · exact Fin.succ_injective _ heq
    · intro k hk
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      have hne_s : k.val ≠ j.val + 1 := fun h => hk.1 (Fin.ext h)
      have hne_c : k.val ≠ j.val := fun h => hk.2.1 (Fin.ext h)
      by_cases hlt : k.val < j.val
      · refine ⟨⟨k.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => hne_c (congrArg Fin.val h), Finset.mem_univ _⟩, ?_⟩
        simp [hlt]
      · refine ⟨⟨k.val - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩, ?_⟩
        have hnotlt : ¬(k.val - 1 < j.val) := by omega
        simp only [hnotlt, ↓reduceIte]
        apply Fin.ext; simp; omega
    · intro i hi
      have hne : i.val ≠ j.val := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
      refine Finset.prod_congr rfl fun a _ => ?_
      congr 1
      generalize hk_def : (if i.val < j.val then i.castSucc else i.succ) = k
      by_cases hlt : i.val < j.val
      · simp only [hlt, ↓reduceIte] at hk_def; subst hk_def
        have hws := wordSplit_getElem_lt (List.ofFn q) ⟨j.val, hj_lt⟩ r i.val hlt
        rw [List.getElem_ofFn] at hws
        exact (congrFun hws a).symm
      · simp only [hlt, ↓reduceIte] at hk_def; subst hk_def
        have hgt : j.val + 1 < i.val + 1 := by omega
        have hws := wordSplit_getElem_gt (List.ofFn q) ⟨j.val, hj_lt⟩ r (i.val + 1) hgt (by rw [List.length_ofFn]; omega)
        simp only [Nat.add_sub_cancel] at hws
        rw [List.getElem_ofFn] at hws
        exact (congrFun hws a).symm
  rw [hprod_eq, polyToUnivTrace_tupleToPoly]
  congr 1
  apply List.ext_getElem
  · rw [List.length_ofFn, wordSplit_length, List.length_ofFn]
  · intro k hk1 hk2
    rw [List.getElem_ofFn]

/-- The Chern–Simons differential is the alternating sum of these operations, with the sign `-1`. -/
theorem polyToUnivTrace_bPrime (n : ℕ) (F : CH n) :
    polyToUnivTrace (n + 1) (bPrime n F) = -univHcsDerivAlg (polyToUnivTrace n F) := by
  rw [F.as_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monomial_eq_smul_tupleToPoly, map_smul, map_smul, map_smul, map_smul, ← smul_neg]
  congr 1
  set q : Fin (n + 1) → (Fin 3 → ℕ) := fun i a => e (i, a)
  rw [polyToUnivTrace_tupleToPoly, univHcsDerivAlg_univTrace]
  simp only [bPrime, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    map_sum, map_smul, polyToUnivTrace_coface_tuple, univHcsTrace, neg_neg]
  let eFin : Fin (n + 1) ≃ Fin (List.ofFn q).length := finCongr (by simp)
  rw [← Equiv.sum_comp eFin]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_eq : (⟨j.val, by rw [List.length_ofFn]; exact j.isLt⟩ : Fin (List.ofFn q).length) = eFin j :=
    Fin.ext rfl
  have hq_eq : (List.ofFn q)[eFin j] = q j := by
    change (List.ofFn q)[j.val]'(by rw [List.length_ofFn]; exact j.isLt) = q j
    rw [List.getElem_ofFn]
  simp only [eFin, finCongr_apply, Fin.val_cast] at hj_eq hq_eq ⊢
  rw [hj_eq, hq_eq]

/-- The derivative `∂_a` is the product with the total momentum. -/
theorem polyToUnivTrace_mulTotalP (n : ℕ) (a : Fin 3) (F : CH n) :
    polyToUnivTrace n (mulTotalP n a F) = derivUniv a (polyToUnivTrace n F) := by
  rw [F.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monomial_eq_smul_tupleToPoly, map_smul, map_smul, map_smul, map_smul]; congr 1
  set q : Fin (n + 1) → (Fin 3 → ℕ) := fun i b => e (i, b)
  rw [polyToUnivTrace_tupleToPoly, derivUniv_univTrace]
  simp only [mulTotalP, LinearMap.mulLeft_apply, Finset.sum_mul, map_sum]
  let eFin : Fin (n + 1) ≃ Fin (List.ofFn q).length := finCongr (by simp)
  rw [← Equiv.sum_comp eFin]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmul : (MvPolynomial.X (i, a) : CH n) * tupleToPoly n q =
      tupleToPoly n (Function.update q i (q i + Pi.single a 1)) := by
    unfold tupleToPoly
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    congr 2
    apply Finsupp.ext
    rintro ⟨k, b⟩
    have hL : (Finsupp.equivFunOnFinite.symm fun p : Fin (n + 1) × Fin 3 => q p.1 p.2) (k, b) = q k b :=
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply fun p : Fin (n + 1) × Fin 3 => q p.1 p.2) (k, b)
    have hR : (Finsupp.equivFunOnFinite.symm fun p : Fin (n + 1) × Fin 3 =>
        Function.update q i (q i + Pi.single a 1) p.1 p.2) (k, b) =
        Function.update q i (q i + Pi.single a 1) k b := by
      simp
    rw [Finsupp.add_apply, Finsupp.single_apply, hL, hR]
    by_cases hk : k = i
    · subst hk
      by_cases hb : b = a
      · subst hb; simp [Function.update_self, Pi.single_eq_same, add_comm]
      · simp [Function.update_self, Ne.symm hb]
    · simp [Function.update_of_ne hk, Ne.symm hk]
  rw [hmul, polyToUnivTrace_tupleToPoly]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hk_lt : k < n + 1 := by simpa [List.length_ofFn] using hk1
    have hget_q : (List.ofFn q)[eFin i] = q i := by
      change (List.ofFn q)[i.val]'(by rw [List.length_ofFn]; exact i.isLt) = q i
      rw [List.getElem_ofFn]
    rw [List.getElem_ofFn, List.getElem_set]
    simp only [eFin, finCongr_apply, Fin.val_cast] at hget_q ⊢
    by_cases hki : i.val = k
    · have hki' : (⟨k, hk_lt⟩ : Fin (n + 1)) = i := Fin.ext hki.symm
      simp only [hki, ↓reduceIte, hki', Function.update_self, hget_q]
    · have hki' : (⟨k, hk_lt⟩ : Fin (n + 1)) ≠ i := fun h => hki (congrArg Fin.val h).symm
      simp only [hki, ↓reduceIte]
      rw [Function.update_of_ne hki', List.getElem_ofFn]

/-- The linear changes of the coordinates. -/
theorem polyToUnivTrace_glCH (n : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) (F : CH n) :
    polyToUnivTrace n (glCH n M F) = univSl3Alg M (polyToUnivTrace n F) := by
  have hunivGl : ∀ w : List (Fin 3 → ℕ), univSl3Alg M (univTrace w) = univGlTrace M w := by
    intro w
    apply sub_eq_zero.mp
    apply evalUnivAlg_eq_zero_of_forall; intro K
    rw [map_sub, evalUnivAlg_univSl3Alg, evalUnivAlg_univTrace, evalUnivAlg_univGlTrace]
    have hsl3_eq : sl3PhysAlg (TracedSuperAlg.glSuper K) M
          (evalTraceAlgFun (TracedSuperAlg.glSuper K) w) =
        glAlg (bcovOdd (TracedSuperAlg.glSuper K)) M
          (evalTraceAlgFun (TracedSuperAlg.glSuper K) w) := by
      have h1 : ∀ (L : List (Fin 3 → ℕ)) (a : (TracedSuperAlg.glSuper K).Index),
          (sl3PhysLabelEmb (TracedSuperAlg.glSuper K) M).algMap
            (evalMatWordFun (TracedSuperAlg.glSuper K) L a) =
          evalMatWordFun (TracedSuperAlg.glSuper K) L a := by
        intro L
        induction L with
        | nil => intro a; simp [evalMatWordFun]
        | cons q rest ih =>
          cases rest with
          | nil =>
            intro a
            simp only [evalMatWordFun]
            rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg]
            have hgen : (sl3PhysLabelEmb (TracedSuperAlg.glSuper K) M).genImg (.openF a) =
                jet (bcovOdd (TracedSuperAlg.glSuper K)) (.openF a) 0 := by
              unfold JetEmbedding.genImg sl3PhysLabelEmb
              change ((sl3PhysLabelMap (TracedSuperAlg.glSuper K) M (.openF a)).mapRange
                MvPolynomial.C (map_zero _)).sum
                (fun k P => polyDeriv (bcovOdd (TracedSuperAlg.glSuper K)) P (jet _ k 0)) = _
              rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
              simp [sl3PhysLabelMap, Finsupp.sum_single_index]
            rw [hgen, polyDeriv_orders_jet, zero_add]
          | cons q' tail =>
            intro c
            simp only [evalMatWordFun, matMul, map_sum, map_smul]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            congr 1; rw [map_mul, ih b]
            congr 1
            have hjet : (sl3PhysLabelEmb (TracedSuperAlg.glSuper K) M).algMap
                (jet (bcovOdd (TracedSuperAlg.glSuper K)) (.openF a) q) =
                jet (bcovOdd (TracedSuperAlg.glSuper K)) (.openF a) q := by
              rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg]
              have hgen : (sl3PhysLabelEmb (TracedSuperAlg.glSuper K) M).genImg (.openF a) =
                  jet (bcovOdd (TracedSuperAlg.glSuper K)) (.openF a) 0 := by
                unfold JetEmbedding.genImg sl3PhysLabelEmb
                change ((sl3PhysLabelMap (TracedSuperAlg.glSuper K) M (.openF a)).mapRange
                  MvPolynomial.C (map_zero _)).sum
                  (fun k P => polyDeriv (bcovOdd (TracedSuperAlg.glSuper K)) P (jet _ k 0)) = _
                rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
                simp [sl3PhysLabelMap, Finsupp.sum_single_index]
              rw [hgen, polyDeriv_orders_jet, zero_add]
            unfold matAct; split_ifs
            · rw [← JetEmbedding.algMap_reflect, hjet]
            · exact hjet
      simp only [sl3PhysAlg, AlgHom.comp_apply, evalTraceAlgFun, matStr, map_sum, map_smul]
      exact Finset.sum_congr rfl fun a _ => by rw [h1 w a]
    rw [hsl3_eq, sub_self]
  rw [F.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monomial_eq_smul_tupleToPoly, map_smul, map_smul, map_smul, map_smul]; congr 1
  set q : Fin (n + 1) → (Fin 3 → ℕ) := fun i a => e (i, a)
  rw [polyToUnivTrace_tupleToPoly, hunivGl]
  -- Expand `glCH n M (tupleToPoly n q)` slot-by-slot using `glPolyMultiCoeff`.
  have hslot : ∀ (i : Fin (n + 1)) (p : Fin 3 → ℕ),
      glCH n M (∏ a : Fin 3, (MvPolynomial.X (i, a) : CH n) ^ (p a)) =
        ∑ r ∈ (glPolyMultiCoeff M p).support,
          glPolyMultiCoeff M p r • (∏ a : Fin 3, (MvPolynomial.X (i, a) : CH n) ^ (r a)) := by
    intro i p
    let emb : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] CH n :=
      MvPolynomial.aeval fun a : Fin 3 => (MvPolynomial.X (i, a) : CH n)
    have hcomp : (glCH n M).comp emb = emb.comp (glPoly M) := by
      apply MvPolynomial.algHom_ext; intro a
      simp [emb, glCH, glPoly, map_sum, map_smul]
    have hmp : emb (orders p) = ∏ a : Fin 3, (MvPolynomial.X (i, a) : CH n) ^ (p a) := by
      unfold orders
      rw [map_prod]
      refine Finset.prod_congr rfl fun a _ => by simp [emb]
    rw [← hmp, ← AlgHom.comp_apply, hcomp, AlgHom.comp_apply]
    have hP := (glPoly M (orders p)).as_sum
    conv_lhs => rw [hP, map_sum]
    have hterm : ∀ d : Fin 3 →₀ ℕ,
        emb (MvPolynomial.monomial d ((glPoly M (orders p)).coeff d)) =
          (glPoly M (orders p)).coeff d •
            (∏ a : Fin 3, (MvPolynomial.X (i, a) : CH n) ^ (d a)) := by
      intro d
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Algebra.smul_def]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      refine Finset.prod_congr rfl fun a _ => by simp [emb]
    simp_rw [hterm]
    symm
    refine Finset.sum_bij (fun r _ => Finsupp.equivFunOnFinite.symm r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finsupp.mem_support_iff, glPolyMultiCoeff_apply] at hr
      exact MvPolynomial.mem_support_iff.mpr hr
    · intro r₁ _ r₂ _ h
      exact Finsupp.equivFunOnFinite.symm.injective h
    · intro d hd
      refine ⟨Finsupp.equivFunOnFinite d, ?_, Finsupp.equivFunOnFinite.symm_apply_apply d⟩
      rw [Finsupp.mem_support_iff, glPolyMultiCoeff_apply, Finsupp.equivFunOnFinite.symm_apply_apply]
      exact MvPolynomial.mem_support_iff.mp hd
    · intro r _
      rw [glPolyMultiCoeff_apply]
      rfl
  rw [tupleToPoly_eq_prod, map_prod]
  simp_rw [hslot]
  rw [Finset.prod_univ_sum, map_sum]
  have hgl_eq : ∀ (w : List (Fin 3 → ℕ)), w ≠ [] → univGlTrace M w =
      ∑ r ∈ Fintype.piFinset (fun t : Fin w.length => (glPolyMultiCoeff M w[t]).support),
        (∏ t : Fin w.length, glPolyMultiCoeff M w[t] (r t)) •
          univTrace ((List.finRange w.length).map r) := by
    rintro (_ | ⟨q₀, rest⟩) hne
    · exact (hne rfl).elim
    · rfl
  rw [hgl_eq (List.ofFn q) (by simp)]
  let eFin : Fin (n + 1) ≃ Fin (List.ofFn q).length := finCongr (by simp)
  have hget_symm : ∀ t : Fin (List.ofFn q).length, (List.ofFn q)[t] = q (eFin.symm t) := fun t => by
    change (List.ofFn q)[t.val]'t.isLt = q (eFin.symm t)
    rw [List.getElem_ofFn]; rfl
  have hget_fwd : ∀ i : Fin (n + 1), (List.ofFn q)[eFin i] = q i := fun i => by
    change (List.ofFn q)[i.val]'(by rw [List.length_ofFn]; exact i.isLt) = q i
    rw [List.getElem_ofFn]
  refine Finset.sum_bij (fun r _ => fun t => r (eFin.symm t)) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Fintype.mem_piFinset] at hr ⊢
    intro t
    rw [hget_symm t]
    exact hr (eFin.symm t)
  · intro r₁ _ r₂ _ h
    funext i
    have h1 := congrFun h (eFin i)
    simpa using h1
  · intro r' hr'
    rw [Fintype.mem_piFinset] at hr'
    refine ⟨fun i => r' (eFin i), ?_, by funext t; simp⟩
    rw [Fintype.mem_piFinset]
    intro i
    have h1 := hr' (eFin i)
    rw [hget_fwd i] at h1
    exact h1
  · intro r _
    simp_rw [Finset.prod_smul, map_smul]
    congr 1
    · rw [← Equiv.prod_comp eFin]
      refine Finset.prod_congr rfl fun i _ => by rw [hget_fwd i, Equiv.symm_apply_apply]
    · rw [← tupleToPoly_eq_prod, polyToUnivTrace_tupleToPoly]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        rw [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
        rfl

end BCOV
end

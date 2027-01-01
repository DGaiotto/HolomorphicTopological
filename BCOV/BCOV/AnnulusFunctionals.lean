module

public import BCOV.RankRestriction
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Two local functionals for the annulus

The anomaly of the annulus is a combination of the functionals

* `∑ ε_{ijk} ∫ STr(A) STr(∂_i A ∂_j A ∂_k A)` (`annulus13In`),
* `∑ ε_{ijk} ∫ STr(A ∂_i A) STr(∂_j A ∂_k A)` (`annulus22In`).

Here `ε_{ijk}` is the antisymmetric tensor `leviCivita`. This file proves that they are compatible with the restriction of the rank, and it
contains two integrations by parts.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator MvPolynomial TensorProduct

open scoped Classical

section HolomorphicScaling

variable (A : TracedSuperAlg)

/-- The order `∑_c p_c` of a derivative `∂^p`. -/
def jetOrder (p : Fin 3 → ℕ) : ℕ :=
  ∑ c : Fin 3, p c

@[simp] theorem jetOrder_zero : jetOrder 0 = 0 := by
  simp [jetOrder]

theorem jetOrder_add (p q : Fin 3 → ℕ) : jetOrder (p + q) = jetOrder p + jetOrder q := by
  unfold jetOrder
  simp only [Pi.add_apply, Finset.sum_add_distrib]

theorem jetOrder_single (a : Fin 3) (n : ℕ) : jetOrder (Pi.single a n) = n := by
  unfold jetOrder
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro h; exact (h (Finset.mem_univ a)).elim

end HolomorphicScaling

/-! ### The antisymmetric tensor and the two functionals -/

section AnnulusCohomology

/-- The antisymmetric tensor `ε_{ijk}` with `ε_{012} = 1`. -/
def leviCivita (i j k : Fin 3) : ℂ :=
  if i = 0 ∧ j = 1 ∧ k = 2 then 1
  else if i = 1 ∧ j = 2 ∧ k = 0 then 1
  else if i = 2 ∧ j = 0 ∧ k = 1 then 1
  else if i = 0 ∧ j = 2 ∧ k = 1 then -1
  else if i = 2 ∧ j = 1 ∧ k = 0 then -1
  else if i = 1 ∧ j = 0 ∧ k = 2 then -1
  else 0

theorem leviCivita_swap_12 (i j k : Fin 3) : leviCivita j i k = -leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita]

theorem leviCivita_swap_23 (i j k : Fin 3) : leviCivita i k j = -leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita]

theorem leviCivita_swap_13 (i j k : Fin 3) : leviCivita k j i = -leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita]

theorem leviCivita_cyc (i j k : Fin 3) : leviCivita j k i = leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [leviCivita]

/-- The contraction with a function which is symmetric in `i` and `j` is zero. -/
theorem sum_leviCivita_symm_12 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Fin 3 → Fin 3 → Fin 3 → M) (hsym : ∀ i j k, f j i k = f i j k) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i j k = 0 := by
  have h2 : (2 : ℂ) • (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i j k) = 0 := by
    rw [two_smul]
    conv_lhs =>
      rhs
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [leviCivita_swap_12, hsym j i k, neg_smul, neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The contraction with a function which is symmetric in `j` and `k` is zero. -/
theorem sum_leviCivita_symm_23 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Fin 3 → Fin 3 → Fin 3 → M) (hsym : ∀ i j k, f i k j = f i j k) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i j k = 0 := by
  have h2 : (2 : ℂ) • (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i j k) = 0 := by
    rw [two_smul]
    conv_lhs =>
      rhs
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [leviCivita_swap_23, hsym i k j, neg_smul, neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The contraction with a function which is symmetric in `i` and `k` is zero. -/
theorem sum_leviCivita_symm_13 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Fin 3 → Fin 3 → Fin 3 → M) (hsym : ∀ i j k, f k j i = f i j k) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i j k = 0 := by
  have h2 : (2 : ℂ) • (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k • f i j k) = 0 := by
    rw [two_smul]
    conv_lhs =>
      rhs
      arg 2; ext i
      rw [Finset.sum_comm]
    conv_lhs =>
      rhs
      rw [Finset.sum_comm]
    conv_lhs =>
      rhs
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [leviCivita_swap_13, hsym k j i, neg_smul, neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

variable (A : TracedSuperAlg)

/-- The derivatives on `MatAlg A` commute. -/
theorem matDeriv_comm (a b : Fin 3) (M : MatAlg A) :
    matDeriv A a (matDeriv A b M) = matDeriv A b (matDeriv A a M) := by
  funext idx
  exact derivatives_commute (bcovOdd A) a b (M idx)

theorem reflectIn_algToIn (x : Alg (bcovOdd A) 3) :
    reflectIn (bcovOdd A) 3 (algToIn (bcovOdd A) 3 x) =
      algToIn (bcovOdd A) 3 (reflectFields (bcovOdd A) 3 x) := by
  change reflectIn (bcovOdd A) 3 ((totalsOp (bcovOdd A) 3).mkQ (remove (bcovOdd A) 3 x)) = _
  rw [reflectIn_mk, reflect_remove]
  rfl

theorem tDivIn_algToIn (x : Alg (bcovOdd A) 3) :
    tDivIn A (algToIn (bcovOdd A) 3 x) = algToIn (bcovOdd A) 3 (tDivAlg A x) := by
  change (tDivDeriv A).toIn ((totalsOp (bcovOdd A) 3).mkQ (remove (bcovOdd A) 3 x)) = _
  rw [OddJetDeriv.toIn_mk, OddJetDeriv.toOp_remove]
  rfl

theorem tDivAlg_matAct (b : A.Index) {x : Alg (bcovOdd A) 3} (hx : tDivAlg A x = 0) :
    tDivAlg A (matAct A b x) = 0 := by
  unfold matAct
  split_ifs
  · have hr := (tDivDeriv A).toAlg_reflect x
    change reflectFields (bcovOdd A) 3 (tDivAlg A x) =
      -tDivAlg A (reflectFields (bcovOdd A) 3 x) at hr
    rw [hx, map_zero] at hr
    exact neg_eq_zero.mp hr.symm
  · exact hx

theorem matMul_add_left (M₁ M₂ M₃ : MatAlg A) :
    matMul A (M₁ + M₂) M₃ = matMul A M₁ M₃ + matMul A M₂ M₃ := by
  funext c
  change ∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a + M₂ a) * M₃ b) =
    (∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₁ a) * M₃ b)) +
    (∑ a : A.Index, ∑ b : A.Index,
      A.basis.repr (A.basis a * A.basis b) c • (matAct A b (M₂ a) * M₃ b))
  simp_rw [matAct_add, add_mul, smul_add, Finset.sum_add_distrib]

theorem matStr_add (M₁ M₂ : MatAlg A) :
    matStr A (M₁ + M₂) = matStr A M₁ + matStr A M₂ := by
  unfold matStr
  simp_rw [Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The functional `∑ ε_{ijk} ∫ STr(A) STr(∂_i A ∂_j A ∂_k A)`. -/
def annulus13In : In (bcovOdd A) 3 :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    leviCivita i j k • algToIn (bcovOdd A) 3
      (matStr A (fieldA A) *
        matStr A (matMul A (matMul A (derivA A i) (derivA A j)) (derivA A k)))

/-- The functional `∑ ε_{ijk} ∫ STr(A ∂_i A) STr(∂_j A ∂_k A)`. -/
def annulus22In : In (bcovOdd A) 3 :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    leviCivita i j k • algToIn (bcovOdd A) 3
      (matStr A (matMul A (fieldA A) (derivA A i)) *
        matStr A (matMul A (derivA A j) (derivA A k)))

/-- The parity of a supertrace. -/
theorem matStr_reflect {p : Bool} {M : MatAlg A} (hM : MatHomog A p M) :
    reflectFields (bcovOdd A) 3 (matStr A M) =
      (if p = true then (-1 : ℂ) else 1) • matStr A M := by
  unfold matStr
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, hM a, smul_smul, smul_smul]
  by_cases ha : A.isOdd a = true
  · have hp : A.parity (A.basis a) = -A.basis a := by
      rw [A.parity_basis a]; simp [gradeSign, ha]
    have hsp := A.str_parity (A.basis a)
    rw [hp, map_neg] at hsp
    have hstr0 : A.str (A.basis a) = 0 := by
      have h2 : (2 : ℂ) * A.str (A.basis a) = 0 := by linear_combination -hsp
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [hstr0]
  · have ha' : A.isOdd a = false := Bool.eq_false_iff.mpr ha
    cases p <;> simp [gradeSign, ha']

/-- The functional is compatible with the restriction of the rank. -/
theorem glRestrictIn_annulus13In (K m : ℕ) :
    glRestrictIn K m (annulus13In (TracedSuperAlg.glSuper (K + m))) =
      annulus13In (TracedSuperAlg.glSuper K) := by
  unfold annulus13In
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, glRestrictIn_algToIn, map_mul,
    glRestrictAlg_matStr (fieldA_matRestricts K m),
    glRestrictAlg_matStr (matMul_matRestricts
      (matMul_matRestricts (derivA_matRestricts K m i) (derivA_matRestricts K m j))
      (derivA_matRestricts K m k))]

theorem glRestrictIn_annulus22In (K m : ℕ) :
    glRestrictIn K m (annulus22In (TracedSuperAlg.glSuper (K + m))) =
      annulus22In (TracedSuperAlg.glSuper K) := by
  unfold annulus22In
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, glRestrictIn_algToIn, map_mul,
    glRestrictAlg_matStr (matMul_matRestricts (fieldA_matRestricts K m)
      (derivA_matRestricts K m i)),
    glRestrictAlg_matStr (matMul_matRestricts (derivA_matRestricts K m j)
      (derivA_matRestricts K m k))]

/-- An integration by parts: `∑ ε_{ijk} ∫ STr(∂_i A) STr(A ∂_j A ∂_k A)` is minus the first functional. -/
theorem annulus13In_ibp :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita i j k • algToIn (bcovOdd A) 3
          (matStr A (derivA A i) *
            matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (derivA A k))) =
      -annulus13In A := by
  have htot : ∀ i j k : Fin 3,
      algToIn (bcovOdd A) 3 ((derivatives (bcovOdd A) 3).D i
        (matStr A (fieldA A) *
          matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (derivA A k)))) = 0 :=
    fun i j k => algToIn_deriv_eq_zero i _
  have hexp : ∀ i j k : Fin 3,
      algToIn (bcovOdd A) 3
          (matStr A (derivA A i) *
            matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (derivA A k))) +
      algToIn (bcovOdd A) 3
          (matStr A (fieldA A) *
            matStr A (matMul A (matMul A (derivA A i) (derivA A j)) (derivA A k))) +
      algToIn (bcovOdd A) 3
          (matStr A (fieldA A) *
            matStr A (matMul A (matMul A (fieldA A) (matDeriv A i (derivA A j))) (derivA A k))) +
      algToIn (bcovOdd A) 3
          (matStr A (fieldA A) *
            matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (matDeriv A i (derivA A k)))) = 0 := by
    intro i j k
    have h := htot i j k
    rw [Derivatives.leibniz, matDeriv_matStr, matDeriv_matStr, matDeriv_matMul, matDeriv_matMul,
      matMul_add_left, matStr_add, matStr_add, mul_add, mul_add, map_add, map_add, map_add] at h
    have hd : matDeriv A i (fieldA A) = derivA A i := rfl
    rw [hd] at h
    rw [← add_assoc, ← add_assoc] at h
    exact h
  have hsum0 :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3 (matStr A (derivA A i) *
          matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (derivA A k)))) +
      annulus13In A +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3 (matStr A (fieldA A) *
          matStr A (matMul A (matMul A (fieldA A) (matDeriv A i (derivA A j))) (derivA A k)))) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3 (matStr A (fieldA A) *
          matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (matDeriv A i (derivA A k))))) = 0 := by
    unfold annulus13In
    simp_rw [← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    rw [hexp i j k, smul_zero]
  have hterm3 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3 (matStr A (fieldA A) *
          matStr A (matMul A (matMul A (fieldA A) (matDeriv A i (derivA A j))) (derivA A k))) = 0 :=
    sum_leviCivita_symm_12 _ (fun i j k => by
      change algToIn (bcovOdd A) 3 (matStr A (fieldA A) *
        matStr A (matMul A (matMul A (fieldA A) (matDeriv A j (matDeriv A i (fieldA A)))) (derivA A k))) = _
      rw [matDeriv_comm A j i (fieldA A)]; rfl)
  have hterm4 :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
        algToIn (bcovOdd A) 3 (matStr A (fieldA A) *
          matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (matDeriv A i (derivA A k)))) = 0 :=
    sum_leviCivita_symm_13 _ (fun i j k => by
      change algToIn (bcovOdd A) 3 (matStr A (fieldA A) *
        matStr A (matMul A (matMul A (fieldA A) (derivA A j)) (matDeriv A k (matDeriv A i (fieldA A))))) = _
      rw [matDeriv_comm A k i (fieldA A)]; rfl)
  rw [hterm3, hterm4, add_zero, add_zero] at hsum0
  exact eq_neg_of_add_eq_zero_left hsum0

/-- A derivative: `∑ ε_{ijk} ∫ STr(A ∂_i A) ∂_j(STr(A ∂_k A))` is the second functional. -/
theorem annulus22In_ibp :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita i j k • algToIn (bcovOdd A) 3
          (matStr A (matMul A (fieldA A) (derivA A i)) *
            (derivatives (bcovOdd A) 3).D j (matStr A (matMul A (fieldA A) (derivA A k)))) =
      annulus22In A := by
  have hexp : ∀ i j k : Fin 3,
      algToIn (bcovOdd A) 3
          (matStr A (matMul A (fieldA A) (derivA A i)) *
            (derivatives (bcovOdd A) 3).D j (matStr A (matMul A (fieldA A) (derivA A k)))) =
      algToIn (bcovOdd A) 3
          (matStr A (matMul A (fieldA A) (derivA A i)) *
            matStr A (matMul A (derivA A j) (derivA A k))) +
      algToIn (bcovOdd A) 3
          (matStr A (matMul A (fieldA A) (derivA A i)) *
            matStr A (matMul A (fieldA A) (matDeriv A j (derivA A k)))) := by
    intro i j k
    rw [matDeriv_matStr, matDeriv_matMul, matStr_add, mul_add, map_add]
    rfl
  simp_rw [hexp, smul_add, Finset.sum_add_distrib]
  have hsym : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      algToIn (bcovOdd A) 3 (matStr A (matMul A (fieldA A) (derivA A i)) *
        matStr A (matMul A (fieldA A) (matDeriv A j (derivA A k)))) = 0 :=
    sum_leviCivita_symm_23 _ (fun i j k => by
      change algToIn (bcovOdd A) 3 (matStr A (matMul A (fieldA A) (derivA A i)) *
        matStr A (matMul A (fieldA A) (matDeriv A k (matDeriv A j (fieldA A))))) = _
      rw [matDeriv_comm A k j (fieldA A)]; rfl)
  rw [hsym, add_zero]
  rfl

end AnnulusCohomology

end BCOV
end

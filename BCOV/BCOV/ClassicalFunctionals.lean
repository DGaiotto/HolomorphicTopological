module

public import HTProof.Fields.Embeddings.BinaryBracket
public import BCOV.MCSystem

/-!
# Functionals with values in the gauge algebra, and the Chern–Simons action

`MatAlg A` is the tensor product of the gauge algebra `A` with the algebra of functionals. It has the product `matMul`, the supertrace
`matStr` and the derivatives `matDeriv`. The open field is the odd element `fieldA A`. The supertrace is cyclic up to a sign
(`matStr_comm`), so `STr(A⁴) = 0` (`matStr_fieldA_fourth`).

* `hcsIn A` is the Chern–Simons action `⅓ ∫ STr(A³)`. Its bracket with itself is zero (`hcs_binary_self_zero`).
* `disk0In A` and `disk10In A` are couplings of one closed field to the disk.
* For `ħ = 0` the master operator consists of the differential `D_{t∂}` and the binary bracket (`bcov_etaTot_classical_comm`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord MvPolynomial
  TensorProduct

open scoped Classical

section SuperAlgHelpers

variable (A : TracedSuperAlg)

/-- The letters: the derivatives of the open and of the closed fields. -/
def openJet (a : A.Index) : Alg (bcovOdd A) 3 :=
  jet (bcovOdd A) (.openF a) 0

def openDerivJet (k : Fin 3) (a : A.Index) : Alg (bcovOdd A) 3 :=
  (derivatives (bcovOdd A) 3).D k (openJet A a)

def closedJet (I : Finset (Fin 3)) (k : ℕ) : Alg (bcovOdd A) 3 :=
  jet (bcovOdd A) (.closed I k) 0

theorem reflect_openJet (a : A.Index) :
    reflectFields (bcovOdd A) 3 (openJet A a) = (-gradeSign (A.isOdd a)) • openJet A a := by
  unfold openJet
  rw [reflect_jet]
  cases ha : A.isOdd a <;> simp [fieldSign, bcovOdd, gradeSign, ha]

theorem reflect_openDerivJet (k : Fin 3) (a : A.Index) :
    reflectFields (bcovOdd A) 3 (openDerivJet A k a) =
      (-gradeSign (A.isOdd a)) • openDerivJet A k a := by
  unfold openDerivJet
  rw [reflect_derivative, reflect_openJet, map_smul]

theorem reflect_closedJet (I : Finset (Fin 3)) (k : ℕ) :
    reflectFields (bcovOdd A) 3 (closedJet A I k) =
      ((-1 : ℂ) ^ I.card) • closedJet A I k := by
  unfold closedJet
  rw [reflect_jet]
  have hfs : fieldSign (bcovOdd A) (.closed I k) = (-1 : ℂ) ^ I.card := by
    simp only [fieldSign, bcovOdd]
    have hmod : I.card = 2 * (I.card / 2) + I.card % 2 := (Nat.div_add_mod I.card 2).symm
    conv_rhs => rw [hmod, pow_add, pow_mul]
    have h2 : ((-1 : ℂ) ^ 2) ^ (I.card / 2) = 1 := by norm_num
    rw [h2, one_mul]
    rcases Nat.mod_two_eq_zero_or_one I.card with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hfs]

/-- Two elements with parities `m` and `n` commute up to the sign `(-1)^(m n)`. -/
theorem alg_supercommute_nat (x y : Alg (bcovOdd A) 3) (m n : ℕ)
    (hx : reflectFields (bcovOdd A) 3 x = ((-1 : ℂ) ^ m) • x)
    (hy : reflectFields (bcovOdd A) 3 y = ((-1 : ℂ) ^ n) • y) :
    x * y = ((-1 : ℂ) ^ (m * n)) • (y * x) := by
  have hpow : ∀ k : ℕ, (-1 : ℂ) ^ k = if decide (k % 2 = 1) then -1 else 1 := fun k => by
    have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul]
    have h2 : ((-1 : ℂ) ^ 2) ^ (k / 2) = 1 := by norm_num
    rw [h2, one_mul]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
  rw [hpow m] at hx
  rw [hpow n] at hy
  have h := alg_supercommute (odd := bcovOdd A) (H := 3) hx hy
  rw [h, hpow (m * n)]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    simp [Nat.mul_mod, hm, hn]

/-- The sign `(-1)^((1 - |a|) |b|)` in the product of `e_a ⊗ A_a` and `e_b ⊗ A_b`. -/
def superSign2 (a b : A.Index) : ℂ :=
  if A.isOdd b = true then -gradeSign (A.isOdd a) else 1

/-- The parity of the product of two basis elements. -/
theorem parity_mul_basis (a b : A.Index) :
    A.parity (A.basis a * A.basis b) =
      (gradeSign (A.isOdd a) * gradeSign (A.isOdd b)) • (A.basis a * A.basis b) := by
  rw [map_mul, A.parity_basis, A.parity_basis, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The basis elements which occur in the product of two others have the right parity. -/
theorem basis_repr_mul_parity (a b c : A.Index)
    (h : A.basis.repr (A.basis a * A.basis b) c ≠ 0) :
    A.isOdd c = (A.isOdd a != A.isOdd b) := by
  have hpar := congrArg (fun x => A.basis.repr x c) (parity_mul_basis A a b)
  have hrep : A.basis a * A.basis b = ∑ d, (A.basis.repr (A.basis a * A.basis b) d) • A.basis d :=
    (A.basis.sum_repr _).symm
  have hlhs : A.basis.repr (A.parity (A.basis a * A.basis b)) c =
      gradeSign (A.isOdd c) * A.basis.repr (A.basis a * A.basis b) c := by
    conv_lhs => rw [hrep, map_sum]
    simp only [map_smul, A.parity_basis, smul_smul, map_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [hlhs, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hpar
  have hgs : gradeSign (A.isOdd c) = gradeSign (A.isOdd a) * gradeSign (A.isOdd b) :=
    mul_right_cancel₀ h hpar
  cases ha : A.isOdd a <;> cases hb : A.isOdd b <;> cases hc : A.isOdd c <;>
    simp [gradeSign, ha, hb, hc] at hgs ⊢
  all_goals (have hre := congrArg Complex.re hgs; norm_num at hre)

/-- The cubic form is even. -/
theorem cubic_parity_even {a b c : A.Index} (h : A.cubic a b c ≠ 0) :
    (A.isOdd a != A.isOdd b) = A.isOdd c := by
  have h1 := A.str_parity (A.basis a * A.basis b * A.basis c)
  rw [map_mul, parity_mul_basis, A.parity_basis, smul_mul_assoc, mul_smul_comm,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h1
  change (gradeSign (A.isOdd a) * gradeSign (A.isOdd b) * gradeSign (A.isOdd c)) * A.cubic a b c =
    A.cubic a b c at h1
  have hgs : gradeSign (A.isOdd a) * gradeSign (A.isOdd b) * gradeSign (A.isOdd c) = 1 :=
    mul_right_cancel₀ h (h1.trans (one_mul _).symm)
  cases ha : A.isOdd a <;> cases hb : A.isOdd b <;> cases hc : A.isOdd c <;>
    simp [gradeSign, ha, hb, hc] at hgs ⊢
  all_goals (have hre := congrArg Complex.re hgs; norm_num at hre)

/-- The contraction of the supertrace of a product with the inverse metric gives the components. -/
theorem str_invMetric_eq_repr (x : A.Carrier) (d : A.Index) :
    ∑ c : A.Index, A.str (x * A.basis c) * A.invMetric c d = A.basis.repr x d := by
  conv_lhs => rw [← A.basis.sum_repr x]
  simp_rw [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ p : A.Index,
      ∑ c : A.Index, A.basis.repr x p * A.str (A.basis p * A.basis c) * A.invMetric c d =
      A.basis.repr x p * (if p = d then 1 else 0) := by
    intro p
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [A.invMetric_mul_right p d]
  simp_rw [hterm]
  simp

/-- The tensor product of the gauge algebra `A` with the algebra of functionals. The function `f` stands for `∑_a e_a ⊗ f a`. -/
abbrev MatAlg := A.Index → Alg (bcovOdd A) 3

/-- The sign for moving a functional across the basis element `e_b`. -/
def matAct (b : A.Index) (x : Alg (bcovOdd A) 3) : Alg (bcovOdd A) 3 :=
  if A.isOdd b = true then reflectFields (bcovOdd A) 3 x else x

theorem matAct_mul (b : A.Index) (x y : Alg (bcovOdd A) 3) :
    matAct A b (x * y) = matAct A b x * matAct A b y := by
  unfold matAct; split_ifs <;> simp [map_mul]

theorem matAct_add (b : A.Index) (x y : Alg (bcovOdd A) 3) :
    matAct A b (x + y) = matAct A b x + matAct A b y := by
  unfold matAct; split_ifs <;> simp [map_add]

theorem matAct_smul (b : A.Index) (z : ℂ) (x : Alg (bcovOdd A) 3) :
    matAct A b (z • x) = z • matAct A b x := by
  unfold matAct; split_ifs <;> simp [map_smul]

theorem matAct_deriv (b : A.Index) (k : Fin 3) (x : Alg (bcovOdd A) 3) :
    matAct A b ((derivatives (bcovOdd A) 3).D k x) =
      (derivatives (bcovOdd A) 3).D k (matAct A b x) := by
  unfold matAct; split_ifs <;> simp [reflect_derivative]

/-- The product of `MatAlg A`. -/
def matMul (f g : MatAlg A) : MatAlg A :=
  fun c => ∑ a : A.Index, ∑ b : A.Index,
    A.basis.repr (A.basis a * A.basis b) c • (matAct A b (f a) * g b)

/-- The supertrace. -/
def matStr (f : MatAlg A) : Alg (bcovOdd A) 3 :=
  ∑ a : A.Index, A.str (A.basis a) • f a

/-- The derivative `∂_k`, component by component. -/
def matDeriv (k : Fin 3) (f : MatAlg A) : MatAlg A :=
  fun a => (derivatives (bcovOdd A) 3).D k (f a)

/-- The element `f` of `MatAlg A` has the total parity `p`. -/
def MatHomog (p : Bool) (f : MatAlg A) : Prop :=
  ∀ a : A.Index, reflectFields (bcovOdd A) 3 (f a) =
    (if p = true then -gradeSign (A.isOdd a) else gradeSign (A.isOdd a)) • f a

/-- **The open field** `∑_a e_a ⊗ A_a`, an odd element. -/
def fieldA : MatAlg A := openJet A

/-- The derivative `∂_k A` of the open field. -/
def derivA (k : Fin 3) : MatAlg A := openDerivJet A k

theorem fieldA_homog : MatHomog A true (fieldA A) := fun a => by
  simp only [↓reduceIte]; exact reflect_openJet A a

theorem derivA_homog (k : Fin 3) : MatHomog A true (derivA A k) := fun a => by
  simp only [↓reduceIte]; exact reflect_openDerivJet A k a

theorem matMul_homog {p q : Bool} {f g : MatAlg A}
    (hf : MatHomog A p f) (hg : MatHomog A q g) :
    MatHomog A (p != q) (matMul A f g) := by
  intro c
  unfold matMul
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hrep : A.basis.repr (A.basis a * A.basis b) c = 0
  · simp [hrep]
  · have hc := basis_repr_mul_parity A a b c hrep
    rw [map_smul, smul_comm]
    congr 1
    rw [map_mul]
    have hact : reflectFields (bcovOdd A) 3 (matAct A b (f a)) =
        (if p = true then -gradeSign (A.isOdd a) else gradeSign (A.isOdd a)) • matAct A b (f a) := by
      by_cases hb : A.isOdd b = true
      · simp only [matAct, hb, ↓reduceIte]
        conv_lhs => rw [hf a]
        rw [map_smul]
      · simp only [matAct, hb]
        exact hf a
    rw [hact, hg b, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [hc]
    cases p <;> cases q <;> cases A.isOdd a <;> cases A.isOdd b <;> simp [gradeSign]

theorem matMul_assoc (f g h : MatAlg A) :
    matMul A (matMul A f g) h = matMul A f (matMul A g h) := by
  funext d
  have hact_comp : ∀ (b c : A.Index) (x : Alg (bcovOdd A) 3),
      matAct A c (matAct A b x) =
        if (A.isOdd b != A.isOdd c) = true then reflectFields (bcovOdd A) 3 x else x := by
    intro b c x
    unfold matAct
    cases A.isOdd b <;> cases A.isOdd c <;> simp [reflect_twice]
  unfold matMul
  have hL :
      ∑ p : A.Index, ∑ c : A.Index, A.basis.repr (A.basis p * A.basis c) d •
        (matAct A c (∑ a : A.Index, ∑ b : A.Index, A.basis.repr (A.basis a * A.basis b) p •
          (matAct A b (f a) * g b)) * h c) =
      ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index,
        (∑ p : A.Index, A.basis.repr (A.basis a * A.basis b) p * A.basis.repr (A.basis p * A.basis c) d) •
          (matAct A c (matAct A b (f a)) * matAct A c (g b) * h c) := by
    have h1 : ∀ p c : A.Index,
        A.basis.repr (A.basis p * A.basis c) d •
          (matAct A c (∑ a : A.Index, ∑ b : A.Index, A.basis.repr (A.basis a * A.basis b) p •
            (matAct A b (f a) * g b)) * h c) =
        ∑ a : A.Index, ∑ b : A.Index,
          (A.basis.repr (A.basis a * A.basis b) p * A.basis.repr (A.basis p * A.basis c) d) •
            (matAct A c (matAct A b (f a)) * matAct A c (g b) * h c) := by
      intro p c
      have hact_sum : ∀ {α : Type} (s : Finset α) (u : α → Alg (bcovOdd A) 3),
          matAct A c (∑ x ∈ s, u x) = ∑ x ∈ s, matAct A c (u x) := fun s u => by
        unfold matAct; split_ifs <;> simp [map_sum]
      rw [hact_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hact_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [matAct_smul, matAct_mul, smul_mul_assoc, smul_smul, mul_comm]
    simp_rw [h1]
    trans ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index, ∑ p : A.Index,
        (A.basis.repr (A.basis a * A.basis b) p * A.basis.repr (A.basis p * A.basis c) d) •
          (matAct A c (matAct A b (f a)) * matAct A c (g b) * h c)
    · trans ∑ c : A.Index, ∑ a : A.Index, ∑ b : A.Index, ∑ p : A.Index,
          (A.basis.repr (A.basis a * A.basis b) p * A.basis.repr (A.basis p * A.basis c) d) •
            (matAct A c (matAct A b (f a)) * matAct A c (g b) * h c)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_smul]
  have hR :
      ∑ a : A.Index, ∑ q : A.Index, A.basis.repr (A.basis a * A.basis q) d •
        (matAct A q (f a) *
          ∑ b : A.Index, ∑ c : A.Index, A.basis.repr (A.basis b * A.basis c) q •
            (matAct A c (g b) * h c)) =
      ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index,
        (∑ q : A.Index, A.basis.repr (A.basis b * A.basis c) q * A.basis.repr (A.basis a * A.basis q) d) •
          (matAct A c (matAct A b (f a)) * matAct A c (g b) * h c) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : ∀ q : A.Index,
        A.basis.repr (A.basis a * A.basis q) d •
          (matAct A q (f a) *
            ∑ b : A.Index, ∑ c : A.Index, A.basis.repr (A.basis b * A.basis c) q •
              (matAct A c (g b) * h c)) =
        ∑ b : A.Index, ∑ c : A.Index,
          (A.basis.repr (A.basis b * A.basis c) q * A.basis.repr (A.basis a * A.basis q) d) •
            (matAct A c (matAct A b (f a)) * matAct A c (g b) * h c) := by
      intro q
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hbc : A.basis.repr (A.basis b * A.basis c) q = 0
      · simp [hbc]
      · have hq := basis_repr_mul_parity A b c q hbc
        rw [mul_smul_comm, smul_smul, mul_comm (A.basis.repr (A.basis a * A.basis q) d),
          mul_assoc, hact_comp b c (f a)]
        unfold matAct
        rw [hq]
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_smul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have hassoc_coeff :
      (∑ p : A.Index, A.basis.repr (A.basis a * A.basis b) p * A.basis.repr (A.basis p * A.basis c) d) =
      (∑ q : A.Index, A.basis.repr (A.basis b * A.basis c) q * A.basis.repr (A.basis a * A.basis q) d) := by
    have h1 : A.basis.repr (A.basis a * A.basis b * A.basis c) d =
        ∑ p : A.Index, A.basis.repr (A.basis a * A.basis b) p * A.basis.repr (A.basis p * A.basis c) d := by
      conv_lhs => rw [← A.basis.sum_repr (A.basis a * A.basis b), Finset.sum_mul, map_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, smul_mul_assoc, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h2 : A.basis.repr (A.basis a * (A.basis b * A.basis c)) d =
        ∑ q : A.Index, A.basis.repr (A.basis b * A.basis c) q * A.basis.repr (A.basis a * A.basis q) d := by
      conv_lhs => rw [← A.basis.sum_repr (A.basis b * A.basis c), Finset.mul_sum, map_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, mul_smul_comm, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← h1, ← h2, mul_assoc]
  rw [hassoc_coeff]

theorem matDeriv_matMul (k : Fin 3) (f g : MatAlg A) :
    matDeriv A k (matMul A f g) = matMul A (matDeriv A k f) g + matMul A f (matDeriv A k g) := by
  funext c
  simp only [matDeriv, matMul, Pi.add_apply, map_sum, map_smul, Derivatives.leibniz,
    matAct_deriv, smul_add, Finset.sum_add_distrib]

theorem matDeriv_matStr (k : Fin 3) (f : MatAlg A) :
    (derivatives (bcovOdd A) 3).D k (matStr A f) = matStr A (matDeriv A k f) := by
  simp [matStr, matDeriv, map_sum, map_smul]

/-- The supertrace of a product in terms of the metric. -/
theorem matStr_matMul (f g : MatAlg A) :
    matStr A (matMul A f g) =
      ∑ a : A.Index, ∑ b : A.Index, A.metric a b • (matAct A b (f a) * g b) := by
  unfold matStr matMul
  simp_rw [Finset.smul_sum, smul_smul]
  trans ∑ a : A.Index, ∑ b : A.Index,
      (∑ c : A.Index, A.str (A.basis c) * A.basis.repr (A.basis a * A.basis b) c) •
        (matAct A b (f a) * g b)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    unfold TracedSuperAlg.metric
    conv_rhs => rw [← A.basis.sum_repr (A.basis a * A.basis b), map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]

/-- **The supertrace is cyclic**, up to the sign for the parities of the two factors. -/
theorem matStr_comm {p q : Bool} {f g : MatAlg A}
    (hf : MatHomog A p f) (hg : MatHomog A q g) :
    matStr A (matMul A f g) = (if p = true ∧ q = true then (-1 : ℂ) else 1) •
      matStr A (matMul A g f) := by
  rw [matStr_matMul, matStr_matMul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hab : A.isOdd a = A.isOdd b
  · rw [A.metric_swap b a, smul_smul]
    have hact_fa : matAct A b (f a) =
        (if A.isOdd b = true then (if p = true then -gradeSign (A.isOdd a) else gradeSign (A.isOdd a)) else 1) • f a := by
      by_cases hb : A.isOdd b = true
      · simp [matAct, hb, hf a]
      · simp [matAct, hb]
    have hact_gb : matAct A a (g b) =
        (if A.isOdd a = true then (if q = true then -gradeSign (A.isOdd b) else gradeSign (A.isOdd b)) else 1) • g b := by
      by_cases ha : A.isOdd a = true
      · simp [matAct, ha, hg b]
      · simp [matAct, ha]
    rw [hact_fa, hact_gb, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]
    -- Commute `f a` and `g b` in `Alg (bcovOdd A) 3`
    have hfa_par : reflectFields (bcovOdd A) 3 (f a) =
        (-1 : ℂ) ^ (p.toNat + (A.isOdd a).toNat) • f a := by
      rw [hf a]; congr 1
      cases p <;> cases A.isOdd a <;> simp [gradeSign]
    have hgb_par : reflectFields (bcovOdd A) 3 (g b) =
        (-1 : ℂ) ^ (q.toNat + (A.isOdd b).toNat) • g b := by
      rw [hg b]; congr 1
      cases q <;> cases A.isOdd b <;> simp [gradeSign]
    have hcomm := alg_supercommute_nat A (f a) (g b)
      (p.toNat + (A.isOdd a).toNat) (q.toNat + (A.isOdd b).toNat) hfa_par hgb_par
    rw [hcomm, smul_smul]
    congr 1
    rw [← hab]
    cases p <;> cases q <;> cases A.isOdd a <;> simp [gradeSign]
    ring
  · rw [A.metric_eq_zero_of_ne_parity hab, A.metric_eq_zero_of_ne_parity (Ne.symm hab)]
    simp

/-- `STr(A⁴) = 0`. -/
theorem matStr_fieldA_fourth :
    matStr A (matMul A (matMul A (fieldA A) (fieldA A)) (matMul A (fieldA A) (fieldA A))) = 0 := by
  have h3 : MatHomog A true (matMul A (fieldA A) (matMul A (fieldA A) (fieldA A))) := by
    have h := matMul_homog A (fieldA_homog A) (matMul_homog A (fieldA_homog A) (fieldA_homog A))
    simpa using h
  have h := matStr_comm A (fieldA_homog A) h3
  simp only [and_self, ↓reduceIte, neg_one_smul] at h
  rw [matMul_assoc]
  have h2 : (2 : ℂ) • matStr A (matMul A (fieldA A) (matMul A (fieldA A) (matMul A (fieldA A) (fieldA A)))) = 0 := by
    rw [two_smul]
    calc
      _ = matStr A (matMul A (fieldA A) (matMul A (fieldA A) (matMul A (fieldA A) (fieldA A)))) +
          -matStr A (matMul A (matMul A (fieldA A) (matMul A (fieldA A) (fieldA A))) (fieldA A)) := by
            nth_rw 2 [h]
      _ = _ := by rw [matMul_assoc, matMul_assoc, add_neg_cancel]
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end SuperAlgHelpers

section PureHCS

variable (A : TracedSuperAlg)

/-- The coefficients of `STr(A³)`: the cubic form with the signs of the tensor product. -/
def superCubic (a b c : A.Index) : ℂ :=
  superSign2 A a b * superSign2 A a c * superSign2 A b c * A.cubic a b c

theorem matStr_fieldA_cube :
    matStr A (matMul A (matMul A (fieldA A) (fieldA A)) (fieldA A)) =
      ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index,
        superCubic A a b c • (openJet A a * openJet A b * openJet A c) := by
  rw [matStr_matMul]
  unfold matMul
  have hinner : ∀ a b c : A.Index,
      matAct A c (matAct A b (fieldA A a) * fieldA A b) * fieldA A c =
        (superSign2 A a b * superSign2 A a c * superSign2 A b c) •
          (openJet A a * openJet A b * openJet A c) := by
    intro a b c
    have h1 : matAct A b (fieldA A a) = superSign2 A a b • openJet A a := by
      unfold matAct superSign2 fieldA
      split_ifs <;> simp [reflect_openJet]
    have h2 : matAct A c (openJet A a) = superSign2 A a c • openJet A a := by
      unfold matAct superSign2
      split_ifs <;> simp [reflect_openJet]
    have h3 : matAct A c (openJet A b) = superSign2 A b c • openJet A b := by
      unfold matAct superSign2
      split_ifs <;> simp [reflect_openJet]
    change matAct A c (matAct A b (fieldA A a) * openJet A b) * openJet A c = _
    rw [h1, smul_mul_assoc, matAct_smul, matAct_mul, h2, h3, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]
    congr 1; ring
  have hsum_act : ∀ (c : A.Index) (x : A.Index → Alg (bcovOdd A) 3),
      matAct A c (∑ i, x i) = ∑ i, matAct A c (x i) := fun c x => by
    unfold matAct; split_ifs <;> simp [map_sum]
  have hstep : ∀ d c : A.Index,
      A.metric d c • (matAct A c (∑ a, ∑ b, A.basis.repr (A.basis a * A.basis b) d •
        (matAct A b (fieldA A a) * fieldA A b)) * fieldA A c) =
      ∑ a, ∑ b, (A.basis.repr (A.basis a * A.basis b) d * A.metric d c *
        (superSign2 A a b * superSign2 A a c * superSign2 A b c)) •
        (openJet A a * openJet A b * openJet A c) := by
    intro d c
    rw [hsum_act, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsum_act, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [matAct_smul, smul_mul_assoc, hinner a b c, smul_smul, smul_smul]
    congr 1; ring
  simp_rw [hstep]
  trans ∑ a, ∑ b, ∑ c,
      (∑ d, A.basis.repr (A.basis a * A.basis b) d * A.metric d c) •
        ((superSign2 A a b * superSign2 A a c * superSign2 A b c) •
          (openJet A a * openJet A b * openJet A c))
  · rw [Finset.sum_comm]
    trans ∑ c, ∑ a, ∑ b, ∑ d,
        (A.basis.repr (A.basis a * A.basis b) d * A.metric d c *
          (superSign2 A a b * superSign2 A a c * superSign2 A b c)) •
          (openJet A a * openJet A b * openJet A c)
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      trans ∑ d, (A.basis.repr (A.basis a * A.basis b) d * A.metric d c) •
          ((superSign2 A a b * superSign2 A a c * superSign2 A b c) •
            (openJet A a * openJet A b * openJet A c))
      · refine Finset.sum_congr rfl fun d _ => mul_smul _ _ _
      · rw [← Finset.sum_smul]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul]
    congr 1
    have hc : ∑ d, A.basis.repr (A.basis a * A.basis b) d * A.metric d c = A.cubic a b c := by
      unfold TracedSuperAlg.cubic TracedSuperAlg.metric
      conv_rhs => rw [← A.basis.sum_repr (A.basis a * A.basis b), Finset.sum_mul, map_sum]
      simp only [smul_mul_assoc, map_smul, smul_eq_mul]
    rw [hc, superCubic]; ring

/-- **The Chern–Simons action** `⅓ ∫ STr(A³)`. -/
def hcsIn : In (bcovOdd A) 3 :=
  (3 : ℂ)⁻¹ • algToIn (bcovOdd A) 3 (matStr A (matMul A (matMul A (fieldA A) (fieldA A)) (fieldA A)))

/-- The monomial `A_a A_b A_c`. -/
abbrev hcsWord (p : A.Index × A.Index × A.Index) : JetWord (BCOVField A) 3 where
  len := 3
  pos := by decide
  label := ![.openF p.1, .openF p.2.1, .openF p.2.2]
  jet := fun _ => 1

theorem hcsWord_wordClass (p : A.Index × A.Index × A.Index) :
    (trivialPairing (bcovOdd A) 3 0).wordClass (hcsWord A p) =
      algToIn (bcovOdd A) 3 (openJet A p.1 * openJet A p.2.1 * openJet A p.2.2) := by
  rw [wordClass_eq_algToIn]
  congr 1
  simp [orderedProduct, openJet, mul_assoc]

theorem hcsWord_degree_odd {a b c : A.Index} (h : A.cubic a b c ≠ 0) :
    (-1 : ℂ) ^ degree (bcovOdd A) (hcsWord A (a, b, c)) = -1 := by
  have hev := cubic_parity_even A h
  have hdeg : degree (bcovOdd A) (hcsWord A (a, b, c)) =
      (!A.isOdd a).toNat + (!A.isOdd b).toNat + (!A.isOdd c).toNat := by
    unfold degree oddPlaces hcsWord
    have hcard : ∀ (f : Fin 3 → Bool),
        (Finset.univ.filter (fun i : Fin 3 => f i = true)).card =
          (f 0).toNat + (f 1).toNat + (f 2).toNat := by
      intro f
      have hsum : (Finset.univ.filter (fun i : Fin 3 => f i = true)).card =
          ∑ i : Fin 3, (f i).toNat := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases f i <;> rfl
      rw [hsum, Fin.sum_univ_three]
    simpa [bcovOdd] using hcard (fun i => bcovOdd A (![.openF a, .openF b, .openF c] i))
  rw [hdeg]
  cases ha : A.isOdd a <;> cases hb : A.isOdd b <;> cases hc : A.isOdd c <;>
    simp [ha, hb, hc] at hev ⊢
  norm_num

/-- The differential `D_{t∂}` of the Chern–Simons action is zero. -/
theorem hcs_tDiv_eq_zero : tDivIn A (hcsIn A) = 0 := by
  unfold hcsIn
  rw [map_smul]
  refine smul_eq_zero_of_right _ ?_
  change (tDivDeriv A).toIn (algToIn (bcovOdd A) 3 _) = 0
  rw [oddJetDeriv_toIn_algToIn, matStr_fieldA_cube, map_sum, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [map_smul, map_smul]
  refine smul_eq_zero_of_right _ ?_
  change algToIn (bcovOdd A) 3 (tDivAlg A (openJet A a * openJet A b * openJet A c)) = 0
  have h0 : tDivAlg A (openJet A a * openJet A b * openJet A c) = 0 := by
    change (tDivDeriv A).toAlg _ = 0
    rw [(tDivDeriv A).toAlg_mul, (tDivDeriv A).toAlg_mul]
    change (tDivAlg A (openJet A a) * openJet A b + _ * tDivAlg A (openJet A b)) * openJet A c +
      _ * tDivAlg A (openJet A c) = 0
    unfold openJet
    rw [tDivAlg_open, tDivAlg_open, tDivAlg_open]
    simp
  rw [h0, map_zero]

theorem card_odd_lt_two (p q r : Bool) :
    (Finset.univ.filter (fun i : Fin 3 => (![p, q, r] i) = true ∧ i < 2)).card =
      p.toNat + q.toNat := by
  cases p <;> cases q <;> cases r <;> decide

theorem card_odd_lt_one (p q r : Bool) :
    (Finset.univ.filter (fun i : Fin 3 => (![p, q, r] i) = true ∧ i < 1)).card =
      p.toNat := by
  cases p <;> cases q <;> cases r <;> decide

private theorem bcovOdd_vec3 (a b c : A.Index) :
    (fun r : Fin 3 => bcovOdd A (![.openF a, .openF b, .openF c] r)) =
      ![!A.isOdd a, !A.isOdd b, !A.isOdd c] := by
  funext r; fin_cases r <;> rfl

/-- The contraction of one of the three fields of the Chern–Simons vertex with the inverse metric gives the components of `A²`, for each of
the three fields. -/
theorem hcs_slot_contract (d : A.Index) (i : Fin 3) :
    ∑ p : A.Index × A.Index × A.Index,
      (superCubic A p.1 p.2.1 p.2.2 *
        (if bcovOdd A ((hcsWord A p).label i) = true then
          wordPrefixSign (bcovOdd A) (hcsWord A p).label i else 1) *
        A.invMetric (match (hcsWord A p).label i with | .openF x => x | .closed _ _ => d) d) •
        wordRest (bcovOdd A) (hcsWord A p) i =
      gradeSign (A.isOdd d) • (matMul A (fieldA A) (fieldA A) d) := by
  have hslot2 :
      ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index,
        (superCubic A a b c *
          (if bcovOdd A (.openF c) = true then
            wordPrefixSign (bcovOdd A) ![.openF a, .openF b, .openF c] 2 else 1) *
          A.invMetric c d) • (openJet A a * openJet A b) =
      gradeSign (A.isOdd d) • (matMul A (fieldA A) (fieldA A) d) := by
    unfold matMul
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hact : matAct A b (fieldA A a) * fieldA A b =
        superSign2 A a b • (openJet A a * openJet A b) := by
      unfold matAct superSign2 fieldA
      split_ifs <;> simp [reflect_openJet]
    rw [hact, smul_smul, smul_smul, ← Finset.sum_smul]
    congr 1
    have hterm : ∀ c : A.Index,
        superCubic A a b c *
          (if bcovOdd A (.openF c) = true then
            wordPrefixSign (bcovOdd A) ![.openF a, .openF b, .openF c] 2 else 1) *
          A.invMetric c d =
        gradeSign (A.isOdd d) * superSign2 A a b * (A.cubic a b c * A.invMetric c d) := by
      intro c
      by_cases hc0 : A.cubic a b c = 0
      · simp [superCubic, hc0]
      · by_cases hcd : A.isOdd c = A.isOdd d
        · have hev := cubic_parity_even A hc0
          have hpref : (if bcovOdd A (.openF c) = true then
              wordPrefixSign (bcovOdd A) ![.openF a, .openF b, .openF c] 2 else 1) = 1 := by
            by_cases ho : A.isOdd c = true
            · simp [bcovOdd, ho]
            · have hcf : A.isOdd c = false := Bool.eq_false_iff.mpr ho
              simp only [bcovOdd, hcf, Bool.not_false, ↓reduceIte, wordPrefixSign]
              have hcard : ((oddPlaces (bcovOdd A) ![.openF a, .openF b, .openF c]).filter
                  (· < (2 : Fin 3))).card = (!A.isOdd a).toNat + (!A.isOdd b).toNat := by
                have h2 := card_odd_lt_two (!A.isOdd a) (!A.isOdd b) (!A.isOdd c)
                have h3 : (Finset.univ.filter (fun r : Fin 3 =>
                    bcovOdd A (![.openF a, .openF b, .openF c] r) = true ∧ r < 2)) =
                    (Finset.univ.filter (fun r : Fin 3 =>
                    (![!A.isOdd a, !A.isOdd b, !A.isOdd c] r) = true ∧ r < 2)) := by
                  congr 1; funext r; rw [congrFun (bcovOdd_vec3 A a b c) r]
                rw [oddPlaces, Finset.filter_filter, h3]
                exact h2
              rw [hcard]
              cases ha : A.isOdd a <;> cases hb : A.isOdd b <;>
                simp [ha, hb, hcf] at hev ⊢
          rw [hpref, mul_one, superCubic, ← hcd]
          have hsc : superSign2 A a c * superSign2 A b c = gradeSign (A.isOdd c) := by
            cases ha : A.isOdd a <;> cases hb : A.isOdd b <;> cases hc' : A.isOdd c <;>
              simp [ha, hb, hc', superSign2, gradeSign] at hev ⊢
          calc
            superSign2 A a b * superSign2 A a c * superSign2 A b c * A.cubic a b c * A.invMetric c d
              = (superSign2 A a c * superSign2 A b c) * superSign2 A a b *
                  (A.cubic a b c * A.invMetric c d) := by ring
            _ = gradeSign (A.isOdd c) * superSign2 A a b * (A.cubic a b c * A.invMetric c d) := by
                  rw [hsc]
        · rw [A.invMetric_eq_zero_of_ne_parity hcd]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hrepr := str_invMetric_eq_repr A (A.basis a * A.basis b) d
    change ∑ c, A.cubic a b c * A.invMetric c d = A.basis.repr (A.basis a * A.basis b) d at hrepr
    rw [hrepr]
    ring
  have hrest_eq : ∀ (p : A.Index × A.Index × A.Index),
      wordRest (bcovOdd A) (hcsWord A p) 0 = openJet A p.2.1 * openJet A p.2.2 ∧
      wordRest (bcovOdd A) (hcsWord A p) 1 = openJet A p.1 * openJet A p.2.2 ∧
      wordRest (bcovOdd A) (hcsWord A p) 2 = openJet A p.1 * openJet A p.2.1 := by
    intro ⟨a, b, c⟩
    have h0 : (List.finRange 3).filter (fun x : Fin 3 => !decide (x = 0)) = [1, 2] := by decide
    have h1 : (List.finRange 3).filter (fun x : Fin 3 => !decide (x = 1)) = [0, 2] := by decide
    have h2 : (List.finRange 3).filter (fun x : Fin 3 => !decide (x = 2)) = [0, 1] := by decide
    exact ⟨by simp [wordRest, openJet, h0],
      by simp [wordRest, openJet, h1],
      by simp [wordRest, openJet, h2]⟩
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  fin_cases i
  · -- `i = 0`: cyclically reindex `(a, b, c) ↦ (b, c, a)` to reduce to `hslot2`.
    dsimp only
    rw [← hslot2]
    trans ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index,
        (superCubic A c a b *
          (if bcovOdd A (.openF c) = true then
            wordPrefixSign (bcovOdd A) ![.openF c, .openF a, .openF b] 0 else 1) *
          A.invMetric c d) • (openJet A a * openJet A b)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      have h0e : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
      rw [h0e, (hrest_eq (a, b, c)).1]; rfl
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      congr 1
      by_cases hc0 : A.cubic a b c = 0
      · have hc0' : A.cubic c a b = 0 := by
          have hcyc := A.cubic_cycle a b c
          rw [hc0] at hcyc
          by_contra hne
          have hnz : (if A.isOdd c = true ∧ (A.isOdd a != A.isOdd b) = true then (-1 : ℂ) else 1) ≠ 0 := by
            split_ifs <;> norm_num
          exact hnz ((mul_eq_zero.mp hcyc.symm).resolve_right hne)
        simp [superCubic, hc0, hc0']
      · have hev := cubic_parity_even A hc0
        have hcyc := A.cubic_cycle a b c
        have h0p : wordPrefixSign (bcovOdd A) ![.openF c, .openF a, .openF b] 0 = 1 := by
          simp [wordPrefixSign]
        have h2p : (if bcovOdd A (.openF c) = true then
            wordPrefixSign (bcovOdd A) ![.openF a, .openF b, .openF c] 2 else 1) = 1 := by
          by_cases ho : A.isOdd c = true
          · simp [bcovOdd, ho]
          · have hcf : A.isOdd c = false := Bool.eq_false_iff.mpr ho
            simp only [bcovOdd, hcf, Bool.not_false, ↓reduceIte, wordPrefixSign]
            have hcard : ((oddPlaces (bcovOdd A) ![.openF a, .openF b, .openF c]).filter
                (· < (2 : Fin 3))).card = (!A.isOdd a).toNat + (!A.isOdd b).toNat := by
              have h2 := card_odd_lt_two (!A.isOdd a) (!A.isOdd b) (!A.isOdd c)
              have h3 : (Finset.univ.filter (fun r : Fin 3 =>
                  bcovOdd A (![.openF a, .openF b, .openF c] r) = true ∧ r < 2)) =
                  (Finset.univ.filter (fun r : Fin 3 =>
                  (![!A.isOdd a, !A.isOdd b, !A.isOdd c] r) = true ∧ r < 2)) := by
                congr 1; funext r; rw [congrFun (bcovOdd_vec3 A a b c) r]
              rw [oddPlaces, Finset.filter_filter, h3]
              exact h2
            rw [hcard]
            cases ha : A.isOdd a <;> cases hb : A.isOdd b <;>
              simp [ha, hb, hcf] at hev ⊢
        rw [h0p, h2p, ite_self, mul_one, mul_one]
        congr 1
        unfold superCubic
        rw [hcyc]
        cases ha : A.isOdd a <;> cases hb : A.isOdd b <;> cases hc' : A.isOdd c <;>
          simp [ha, hb, hc', superSign2, gradeSign] at hev ⊢
  · -- `i = 1`: cyclically reindex `(a, b, c) ↦ (b, c, a)` (so `b` is contracted)
    dsimp only
    rw [← hslot2]
    trans ∑ a : A.Index, ∑ b : A.Index, ∑ c : A.Index,
        (superCubic A b c a *
          (if bcovOdd A (.openF c) = true then
            wordPrefixSign (bcovOdd A) ![.openF b, .openF c, .openF a] 1 else 1) *
          A.invMetric c d) • (openJet A b * openJet A a)
    · conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      have h1e : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
      rw [h1e, (hrest_eq (b, c, a)).2.1]; rfl
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      have hswap_jet : openJet A b * openJet A a =
          (if A.isOdd a = false ∧ A.isOdd b = false then (-1 : ℂ) else 1) •
            (openJet A a * openJet A b) := by
        have h := alg_supercommute_nat A (openJet A b) (openJet A a)
          (!A.isOdd b).toNat (!A.isOdd a).toNat
          (by rw [reflect_openJet]; cases A.isOdd b <;> simp [gradeSign])
          (by rw [reflect_openJet]; cases A.isOdd a <;> simp [gradeSign])
        rw [h]; congr 1
        cases A.isOdd a <;> cases A.isOdd b <;> norm_num
      rw [hswap_jet, smul_smul]
      congr 1
      by_cases hc0 : A.cubic a b c = 0
      · have hc0' : A.cubic b c a = 0 := by
          have h1 := A.cubic_cycle b c a
          rw [hc0] at h1
          simpa using h1
        simp [superCubic, hc0, hc0']
      · have hev := cubic_parity_even A hc0
        have hcyc := A.cubic_cycle b c a
        have h1p : (if bcovOdd A (.openF c) = true then
            wordPrefixSign (bcovOdd A) ![.openF b, .openF c, .openF a] 1 else 1) =
            if A.isOdd c = false ∧ A.isOdd b = false then -1 else 1 := by
          by_cases ho : A.isOdd c = true
          · simp [bcovOdd, ho]
          · have hcf : A.isOdd c = false := Bool.eq_false_iff.mpr ho
            simp only [bcovOdd, hcf, Bool.not_false, ↓reduceIte, wordPrefixSign]
            have hcard : ((oddPlaces (bcovOdd A) ![.openF b, .openF c, .openF a]).filter
                (· < (1 : Fin 3))).card = (!A.isOdd b).toNat := by
              have h2 := card_odd_lt_one (!A.isOdd b) (!A.isOdd c) (!A.isOdd a)
              have h3 : (Finset.univ.filter (fun r : Fin 3 =>
                  bcovOdd A (![.openF b, .openF c, .openF a] r) = true ∧ r < 1)) =
                  (Finset.univ.filter (fun r : Fin 3 =>
                  (![!A.isOdd b, !A.isOdd c, !A.isOdd a] r) = true ∧ r < 1)) := by
                congr 1; funext r; rw [congrFun (bcovOdd_vec3 A b c a) r]
              rw [oddPlaces, Finset.filter_filter, h3]
              exact h2
            rw [hcard]
            cases A.isOdd b <;> simp
        have h2p : (if bcovOdd A (.openF c) = true then
            wordPrefixSign (bcovOdd A) ![.openF a, .openF b, .openF c] 2 else 1) = 1 := by
          by_cases ho : A.isOdd c = true
          · simp [bcovOdd, ho]
          · have hcf : A.isOdd c = false := Bool.eq_false_iff.mpr ho
            simp only [bcovOdd, hcf, Bool.not_false, ↓reduceIte, wordPrefixSign]
            have hcard : ((oddPlaces (bcovOdd A) ![.openF a, .openF b, .openF c]).filter
                (· < (2 : Fin 3))).card = (!A.isOdd a).toNat + (!A.isOdd b).toNat := by
              have h2 := card_odd_lt_two (!A.isOdd a) (!A.isOdd b) (!A.isOdd c)
              have h3 : (Finset.univ.filter (fun r : Fin 3 =>
                  bcovOdd A (![.openF a, .openF b, .openF c] r) = true ∧ r < 2)) =
                  (Finset.univ.filter (fun r : Fin 3 =>
                  (![!A.isOdd a, !A.isOdd b, !A.isOdd c] r) = true ∧ r < 2)) := by
                congr 1; funext r; rw [congrFun (bcovOdd_vec3 A a b c) r]
              rw [oddPlaces, Finset.filter_filter, h3]
              exact h2
            rw [hcard]
            cases ha : A.isOdd a <;> cases hb : A.isOdd b <;>
              simp [ha, hb, hcf] at hev ⊢
        rw [h1p, h2p, mul_one]
        unfold superCubic
        rw [hcyc]
        cases ha : A.isOdd a <;> cases hb : A.isOdd b <;> cases hc' : A.isOdd c <;>
          simp [ha, hb, hc', superSign2, gradeSign] at hev ⊢
  · -- `i = 2`: directly `hslot2`.
    dsimp only
    rw [← hslot2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    have h2e : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [h2e, (hrest_eq (a, b, c)).2.2]; rfl

/-- **The bracket of the Chern–Simons action with itself is zero.** -/
theorem hcs_binary_self_zero :
    ∑ p : A.Index × A.Index × A.Index, ∑ q : A.Index × A.Index × A.Index,
      ((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2 * ((3 : ℂ)⁻¹ * superCubic A q.1 q.2.1 q.2.2)) •
        (bcovEmbedding A).effBinaryContraction (doubledPairing A) (hcsWord A p) (hcsWord A q) = 0 := by
  have hterm : ∀ p q : A.Index × A.Index × A.Index,
      ((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2 * ((3 : ℂ)⁻¹ * superCubic A q.1 q.2.1 q.2.2)) •
        (bcovEmbedding A).effBinaryContraction (doubledPairing A) (hcsWord A p) (hcsWord A q) =
      (9 : ℂ)⁻¹ • ∑ i : Fin 3, ∑ j : Fin 3,
        ((-1 : ℂ) * superCubic A p.1 p.2.1 p.2.2 * superCubic A q.1 q.2.1 q.2.2 *
          (if bcovOdd A ((hcsWord A p).label i) = true then
            wordPrefixSign (bcovOdd A) (hcsWord A p).label i else 1) *
          (if bcovOdd A ((hcsWord A q).label j) = true then
            wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1) *
          A.invMetric (match (hcsWord A p).label i with | .openF x => x | .closed _ _ => p.1)
            (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) •
          algToIn (bcovOdd A) 3
            (wordRest (bcovOdd A) (hcsWord A p) i * wordRest (bcovOdd A) (hcsWord A q) j) := by
    intro p q
    by_cases hp0 : A.cubic p.1 p.2.1 p.2.2 = 0
    · simp [superCubic, hp0]
    · unfold JetEmbedding.effBinaryContraction
      have hlen : 2 < (hcsWord A p).len + (hcsWord A q).len := by simp
      rw [ite_eq_left hlen, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hli : ∃ a, (hcsWord A p).label i = .openF a := by
        fin_cases i <;> exact ⟨_, rfl⟩
      have hlj : ∃ b, (hcsWord A q).label j = .openF b := by
        fin_cases j <;> exact ⟨_, rfl⟩
      obtain ⟨a, ha⟩ := hli
      obtain ⟨b, hb⟩ := hlj
      rw [ha, hb]
      have heff : @JetEmbedding.effPair (BCOVField A) (DoubledField A) (bcovOdd A)
          (doubledPairing A).odd 3 0 (bcovEmbedding A) (doubledPairing A) rfl (.openF a) (.openF b) =
          MvPolynomial.C (A.invMetric a b) := bcov_effPair_open A a b
      rw [heff]
      change _ • _ • algToIn (bcovOdd A) 3
        ((polyDeriv (bcovOdd A) (substNeg 3 (MvPolynomial.C (A.invMetric a b) * 1) * 1)) _ * _) = _
      rw [mul_one, mul_one]
      have hsn : substNeg 3 (MvPolynomial.C (A.invMetric a b)) = MvPolynomial.C (A.invMetric a b) := by
        simp [substNeg]
      rw [hsn, polyDeriv_C, smul_mul_assoc, map_smul, smul_smul, smul_smul, smul_smul]
      by_cases hab : A.isOdd a = A.isOdd b
      · have hpar : bcovOdd A ((hcsWord A p).label i) = bcovOdd A ((hcsWord A q).label j) := by
          rw [ha, hb]; simp [bcovOdd, hab]
        have hbs := binarySign_odd_same (bcovOdd A) (hcsWord A p) (hcsWord A q) i j
          (hcsWord_degree_odd A hp0) hpar
        rw [hbs, ha]
        have hdiag : diagonal (3 + 0) 2 = -1 := by unfold diagonal; norm_num
        rw [hdiag]
        congr 1
        have h9 : (3 : ℂ)⁻¹ * (3 : ℂ)⁻¹ = (9 : ℂ)⁻¹ := by norm_num
        cases ha_odd : A.isOdd a <;> cases hb_odd : A.isOdd b
        · simp only [ha_odd, hb_odd, bcovOdd, Bool.not_false, ite_true]
          rw [← h9]; ring
        · rw [ha_odd, hb_odd] at hab; exact Bool.noConfusion hab
        · rw [ha_odd, hb_odd] at hab; exact Bool.noConfusion hab
        · simp only [ha_odd, hb_odd, bcovOdd, Bool.not_true, Bool.false_eq_true, ite_false]
          rw [← h9]; ring
      · rw [A.invMetric_eq_zero_of_ne_parity hab]; simp
  simp_rw [hterm, ← Finset.smul_sum]
  refine smul_eq_zero_of_right _ ?_
  -- Swap sums so `i, j` are outside, then apply `hcs_slot_contract` on `p` and `q`.
  trans ∑ i : Fin 3, ∑ j : Fin 3,
      ∑ q : A.Index × A.Index × A.Index,
        (superCubic A q.1 q.2.1 q.2.2 *
          (if bcovOdd A ((hcsWord A q).label j) = true then
            wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1)) •
          algToIn (bcovOdd A) 3
            ((-1 : ℂ) •
              (gradeSign (A.isOdd (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) •
                matMul A (fieldA A) (fieldA A)
                  (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) *
              wordRest (bcovOdd A) (hcsWord A q) j)
  · rw [Finset.sum_comm]
    trans ∑ q, ∑ i : Fin 3, ∑ j : Fin 3, ∑ p,
        ((-1 : ℂ) * superCubic A p.1 p.2.1 p.2.2 * superCubic A q.1 q.2.1 q.2.2 *
          (if bcovOdd A ((hcsWord A p).label i) = true then
            wordPrefixSign (bcovOdd A) (hcsWord A p).label i else 1) *
          (if bcovOdd A ((hcsWord A q).label j) = true then
            wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1) *
          A.invMetric (match (hcsWord A p).label i with | .openF x => x | .closed _ _ => p.1)
            (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) •
          algToIn (bcovOdd A) 3
            (wordRest (bcovOdd A) (hcsWord A p) i * wordRest (bcovOdd A) (hcsWord A q) j)
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
      set d := match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1
      have hcon := hcs_slot_contract A d i
      have hfactor : ∀ p : A.Index × A.Index × A.Index,
          ((-1 : ℂ) * superCubic A p.1 p.2.1 p.2.2 * superCubic A q.1 q.2.1 q.2.2 *
            (if bcovOdd A ((hcsWord A p).label i) = true then
              wordPrefixSign (bcovOdd A) (hcsWord A p).label i else 1) *
            (if bcovOdd A ((hcsWord A q).label j) = true then
              wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1) *
            A.invMetric (match (hcsWord A p).label i with | .openF x => x | .closed _ _ => p.1) d) •
            algToIn (bcovOdd A) 3
              (wordRest (bcovOdd A) (hcsWord A p) i * wordRest (bcovOdd A) (hcsWord A q) j) =
          (superCubic A q.1 q.2.1 q.2.2 *
            (if bcovOdd A ((hcsWord A q).label j) = true then
              wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1)) •
            algToIn (bcovOdd A) 3
              ((-1 : ℂ) •
                ((superCubic A p.1 p.2.1 p.2.2 *
                  (if bcovOdd A ((hcsWord A p).label i) = true then
                    wordPrefixSign (bcovOdd A) (hcsWord A p).label i else 1) *
                  A.invMetric (match (hcsWord A p).label i with | .openF x => x | .closed _ _ => p.1) d) •
                  wordRest (bcovOdd A) (hcsWord A p) i) *
                wordRest (bcovOdd A) (hcsWord A q) j) := by
        intro p
        rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_smul, smul_smul]
        congr 1; ring
      simp_rw [hfactor]
      rw [← Finset.smul_sum, ← map_sum, ← Finset.sum_mul, ← Finset.smul_sum]
      have hcon' :
          ∑ p : A.Index × A.Index × A.Index,
            (superCubic A p.1 p.2.1 p.2.2 *
              (if bcovOdd A ((hcsWord A p).label i) = true then
                wordPrefixSign (bcovOdd A) (hcsWord A p).label i else 1) *
              A.invMetric (match (hcsWord A p).label i with | .openF x => x | .closed _ _ => p.1) d) •
              wordRest (bcovOdd A) (hcsWord A p) i =
            gradeSign (A.isOdd d) • matMul A (fieldA A) (fieldA A) d := by
        rw [← hcon]
        refine Finset.sum_congr rfl fun p _ => ?_
        fin_cases i <;> rfl
      rw [hcon']
  -- Now for each fixed `(i, j)`, the `q`-sum equals `-(algToIn (matStr (𝐀^4))) = 0`.
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hq_sum :
      ∑ q : A.Index × A.Index × A.Index,
        (superCubic A q.1 q.2.1 q.2.2 *
          (if bcovOdd A ((hcsWord A q).label j) = true then
            wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1)) •
          ((-1 : ℂ) •
            (gradeSign (A.isOdd (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) •
              matMul A (fieldA A) (fieldA A)
                (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) *
            wordRest (bcovOdd A) (hcsWord A q) j) =
      (-1 : ℂ) • matStr A (matMul A (matMul A (fieldA A) (fieldA A)) (matMul A (fieldA A) (fieldA A))) := by
    have hdelta : ∀ (y : A.Index),
        matMul A (fieldA A) (fieldA A) y =
          ∑ c : A.Index, ∑ e : A.Index,
            (A.invMetric y c * A.metric c e) • matMul A (fieldA A) (fieldA A) e := by
      intro y
      rw [Finset.sum_comm]
      trans ∑ e : A.Index, (if y = e then (1 : ℂ) else 0) • matMul A (fieldA A) (fieldA A) e
      · simp
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        exact (A.invMetric_mul_left y e).symm
    have hlhs :
        ∑ q : A.Index × A.Index × A.Index,
          (superCubic A q.1 q.2.1 q.2.2 *
            (if bcovOdd A ((hcsWord A q).label j) = true then
              wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1)) •
            ((-1 : ℂ) •
              (gradeSign (A.isOdd (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) •
                matMul A (fieldA A) (fieldA A)
                  (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) *
              wordRest (bcovOdd A) (hcsWord A q) j) =
        (-1 : ℂ) • ∑ c : A.Index, ∑ e : A.Index, A.metric c e •
          (matMul A (fieldA A) (fieldA A) e *
            (gradeSign (A.isOdd c) •
              ∑ q : A.Index × A.Index × A.Index,
                (superCubic A q.1 q.2.1 q.2.2 *
                  (if bcovOdd A ((hcsWord A q).label j) = true then
                    wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1) *
                  A.invMetric (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1) c) •
                  wordRest (bcovOdd A) (hcsWord A q) j)) := by
      have hterm_q : ∀ q : A.Index × A.Index × A.Index,
          (superCubic A q.1 q.2.1 q.2.2 *
            (if bcovOdd A ((hcsWord A q).label j) = true then
              wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1)) •
            ((-1 : ℂ) •
              (gradeSign (A.isOdd (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) •
                matMul A (fieldA A) (fieldA A)
                  (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) *
              wordRest (bcovOdd A) (hcsWord A q) j) =
          ∑ c : A.Index, ∑ e : A.Index,
            ((-1 : ℂ) * A.metric c e * gradeSign (A.isOdd c) *
              (superCubic A q.1 q.2.1 q.2.2 *
                (if bcovOdd A ((hcsWord A q).label j) = true then
                  wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1) *
                A.invMetric (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1) c)) •
              (matMul A (fieldA A) (fieldA A) e * wordRest (bcovOdd A) (hcsWord A q) j) := by
        intro q
        let y := match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1
        change _ • ((-1 : ℂ) • (gradeSign (A.isOdd y) • matMul A (fieldA A) (fieldA A) y) * _) = _
        rw [hdelta y, Finset.smul_sum, Finset.smul_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.smul_sum, Finset.smul_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
          smul_smul, smul_smul, smul_smul]
        by_cases hyc : A.isOdd y = A.isOdd c
        · rw [hyc]; congr 1; ring
        · rw [A.invMetric_eq_zero_of_ne_parity hyc]; simp
      simp_rw [hterm_q]
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [mul_smul_comm, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_smul_comm, smul_smul, smul_smul, smul_smul]
    rw [hlhs]
    refine congrArg ((-1 : ℂ) • ·) ?_
    have hcon_c : ∀ c : A.Index,
        ∑ q : A.Index × A.Index × A.Index,
          (superCubic A q.1 q.2.1 q.2.2 *
            (if bcovOdd A ((hcsWord A q).label j) = true then
              wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1) *
            A.invMetric (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1) c) •
            wordRest (bcovOdd A) (hcsWord A q) j =
          gradeSign (A.isOdd c) • matMul A (fieldA A) (fieldA A) c := fun c => by
      rw [← hcs_slot_contract A c j]
      refine Finset.sum_congr rfl fun q _ => ?_
      fin_cases j <;> rfl
    simp_rw [hcon_c]
    rw [matStr_matMul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases hce : A.isOdd c = A.isOdd e
    · have h2 : MatHomog A false (matMul A (fieldA A) (fieldA A)) := by
        simpa using matMul_homog A (fieldA_homog A) (fieldA_homog A)
      have hact : matAct A c (matMul A (fieldA A) (fieldA A) e) =
          (if A.isOdd c = true then gradeSign (A.isOdd e) else 1) • matMul A (fieldA A) (fieldA A) e := by
        unfold matAct; split_ifs with hc
        · rw [h2 e]; simp
        · simp
      rw [hact, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, smul_smul,
        A.metric_swap e c, ← hce]
      congr 1
      cases A.isOdd c <;> simp [gradeSign]
    · rw [A.metric_eq_zero_of_ne_parity hce, A.metric_eq_zero_of_ne_parity (Ne.symm hce)]
      simp
  have hwrap :
      ∑ q : A.Index × A.Index × A.Index,
        (superCubic A q.1 q.2.1 q.2.2 *
          (if bcovOdd A ((hcsWord A q).label j) = true then
            wordPrefixSign (bcovOdd A) (hcsWord A q).label j else 1)) •
          algToIn (bcovOdd A) 3
            ((-1 : ℂ) •
              (gradeSign (A.isOdd (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) •
                matMul A (fieldA A) (fieldA A)
                  (match (hcsWord A q).label j with | .openF y => y | .closed _ _ => q.1)) *
              wordRest (bcovOdd A) (hcsWord A q) j) =
      algToIn (bcovOdd A) 3
        ((-1 : ℂ) • matStr A (matMul A (matMul A (fieldA A) (fieldA A)) (matMul A (fieldA A) (fieldA A)))) := by
    rw [← hq_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => (map_smul _ _ _).symm
  rw [hwrap, matStr_fieldA_fourth, smul_zero, map_zero]

end PureHCS

section ClosedBCOV

variable (A : TracedSuperAlg)

/-- The embedding of the theory into the doubled theory, with the type of the fields which the brackets need. -/
def bcovEmb : JetEmbedding (bcovOdd A) (doubledPairing A).odd 3 := bcovEmbedding A

/-- **The master operator for** `ħ = 0` on a coupling of the embedded theory: the differential `D_{t∂}` and one half of the binary bracket. -/
theorem bcov_etaTot_classical_comm {R : Type} [CommRing R] [Algebra ℂ R]
    (I : Ideal R) (b : ℕ) (hb : I ^ b = ⊥) (hb3 : 2 < b)
    (g : (doubledPairing A).SpaceAt (commParameters I b hb 0) (3 + 0))
    {β : Type} [Fintype β] (X : β → JetWord (BCOVField A) 3) (c : β → R)
    (hp : ∀ i, (-1 : ℂ) ^ degree (bcovOdd A) (X i) = (-1 : ℂ) ^ (3 + 0))
    (hc : ∀ i, c i ∈ I)
    (x : In (bcovOdd A) 3 ⊗[ℂ] R)
    (hx : ((bcovEmb A).inMap.rTensor R) x = g.val)
    (he : ((bcovEmb A).inMap.rTensor R) ((trivialPairing (bcovOdd A) 3 0).present X c) = g.val) :
    ((bcovMCSystem A).etaTot (commParameters I b hb 0) g).val =
      ((bcovEmb A).inMap.rTensor R)
        (((tDivIn A).rTensor R) x +
          (2 : ℂ)⁻¹ • ∑ i : β, ∑ j : β,
            (bcovEmb A).effBinaryContraction (doubledPairing A) (X i) (X j) ⊗ₜ[ℂ]
              (c i * c j)) := by
  change ((bcovMCSystem A).DR R) g.val +
      ((doubledPairing A).eta bcov_dim_pos (doubledPairing_compatible A)
        (commParameters I b hb 0) g).val = _
  have hD : ((bcovMCSystem A).DR R) g.val = ((bcovEmb A).inMap.rTensor R) (((tDivIn A).rTensor R) x) := by
    rw [← hx]
    change (((bcovMCSystem A).D.rTensor R).comp ((bcovEmb A).inMap.rTensor R)) x =
      (((bcovEmb A).inMap.rTensor R).comp ((tDivIn A).rTensor R)) x
    rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
    congr 2
    exact LinearMap.ext fun v => bcovMCSystem_D_inMap A v
  have heta := (bcovEmb A).eta_classical_comm (doubledPairing A) bcov_dim_pos
    (doubledPairing_compatible A) I b hb hb3 g X c hp hc he
  rw [hD, heta, ← map_add]

end ClosedBCOV

/-! ### Couplings of one closed field to the disk -/

section OpenClosedDisk

variable (A : TracedSuperAlg)

theorem str_basis_eq_zero_of_odd {a : A.Index} (h : A.isOdd a = true) :
    A.str (A.basis a) = 0 := by
  have hp := A.str_parity (A.basis a)
  rw [A.parity_basis, h, gradeSign, ite_eq_left rfl, map_smul, smul_eq_mul, neg_one_mul] at hp
  have h2 : (2 : ℂ) * A.str (A.basis a) = 0 := by
    calc
      (2 : ℂ) * A.str (A.basis a) = A.str (A.basis a) + A.str (A.basis a) := two_mul _
      _ = A.str (A.basis a) + -A.str (A.basis a) := by nth_rw 2 [← hp]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem matStr_fieldA_derivA (k : Fin 3) :
    matStr A (matMul A (fieldA A) (derivA A k)) =
      ∑ a : A.Index, ∑ b : A.Index, A.metric a b • (openJet A a * openDerivJet A k b) := by
  rw [matStr_matMul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : A.isOdd a = A.isOdd b
  · have hact : matAct A b (fieldA A a) = openJet A a := by
      unfold matAct fieldA
      by_cases hb : A.isOdd b = true
      · rw [ite_eq_left hb, reflect_openJet, hab, hb]
        simp [gradeSign]
      · rw [ite_eq_right hb]
    rw [hact]; rfl
  · rw [A.metric_eq_zero_of_ne_parity hab]; simp

/-- The coupling `∫ μ_∅ STr(A)` of a closed field to the disk. -/
def disk0In : In (bcovOdd A) 3 :=
  algToIn (bcovOdd A) 3 (closedJet A ∅ 0 * matStr A (fieldA A))

/-- The coupling `∑_k ∫ μ_k STr(A ∂_k A)` of a closed field to the disk. -/
def disk10In : In (bcovOdd A) 3 :=
  ∑ k : Fin 3, algToIn (bcovOdd A) 3
    (closedJet A {k} 0 * matStr A (matMul A (fieldA A) (derivA A k)))

/-- The coupling `-⅓ ∫ μ_{∅,1} STr(A³)` of a closed field with one descendant to the disk. -/
def disk11In : In (bcovOdd A) 3 :=
  -(3 : ℂ)⁻¹ • algToIn (bcovOdd A) 3
    (closedJet A ∅ 1 * matStr A (matMul A (matMul A (fieldA A) (fieldA A)) (fieldA A)))

/-- The monomial `μ_∅ A_a`. -/
abbrev disk0Word (a : A.Index) : JetWord (BCOVField A) 3 where
  len := 2
  pos := by decide
  label := ![.closed ∅ 0, .openF a]
  jet := fun _ => 1

/-- The monomial `μ_k A_a ∂_k A_b`. -/
abbrev disk10Word (p : Fin 3 × A.Index × A.Index) : JetWord (BCOVField A) 3 where
  len := 3
  pos := by decide
  label := ![.closed {p.1} 0, .openF p.2.1, .openF p.2.2]
  jet := ![1, 1, MvPolynomial.X p.1]

/-- The monomial `μ_{∅,1} A_a A_b A_c`. -/
abbrev disk11Word (p : A.Index × A.Index × A.Index) : JetWord (BCOVField A) 3 where
  len := 4
  pos := by decide
  label := ![.closed ∅ 1, .openF p.1, .openF p.2.1, .openF p.2.2]
  jet := fun _ => 1

theorem disk0Word_wordClass (a : A.Index) :
    (trivialPairing (bcovOdd A) 3 0).wordClass (disk0Word A a) =
      algToIn (bcovOdd A) 3 (closedJet A ∅ 0 * openJet A a) := by
  rw [wordClass_eq_algToIn]
  congr 1
  simp [orderedProduct, closedJet, openJet, mul_one]

theorem disk0Word_degree_odd {a : A.Index} (ha : A.str (A.basis a) ≠ 0) :
    (-1 : ℂ) ^ degree (bcovOdd A) (disk0Word A a) = -1 := by
  have haf : A.isOdd a = false := by
    by_contra h
    have ht : A.isOdd a = true := by cases hm : A.isOdd a <;> simp_all
    exact ha (str_basis_eq_zero_of_odd A ht)
  have hdeg : degree (bcovOdd A) (disk0Word A a) = 1 := by
    unfold degree oddPlaces
    have hset : Finset.univ.filter (fun i : Fin 2 => bcovOdd A ((disk0Word A a).label i) = true) =
        {1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i
      · change bcovOdd A (.closed ∅ 0) = true ↔ (0 : Fin 2) = 1; simp [bcovOdd]
      · change bcovOdd A (.openF a) = true ↔ (1 : Fin 2) = 1; simp [bcovOdd, haf]
    rw [hset, Finset.card_singleton]
  rw [hdeg]; norm_num

theorem disk10Word_wordClass (p : Fin 3 × A.Index × A.Index) :
    (trivialPairing (bcovOdd A) 3 0).wordClass (disk10Word A p) =
      algToIn (bcovOdd A) 3 (closedJet A {p.1} 0 * openJet A p.2.1 * openDerivJet A p.1 p.2.2) := by
  rw [wordClass_eq_algToIn]
  congr 1
  simp [orderedProduct, closedJet, openJet, openDerivJet, polyDeriv_X,
    mul_one, mul_assoc]

theorem disk10Word_degree_odd {p : Fin 3 × A.Index × A.Index}
    (hp : A.metric p.2.1 p.2.2 ≠ 0) :
    (-1 : ℂ) ^ degree (bcovOdd A) (disk10Word A p) = -1 := by
  have hab : A.isOdd p.2.1 = A.isOdd p.2.2 := by
    by_contra hne; exact hp (A.metric_eq_zero_of_ne_parity hne)
  unfold degree oddPlaces
  have hset : Finset.univ.filter (fun i : Fin 3 => bcovOdd A ((disk10Word A p).label i) = true) =
      if A.isOdd p.2.1 = false then Finset.univ else {0} := by
    ext i
    cases ha : A.isOdd p.2.1
    · have hb : A.isOdd p.2.2 = false := by rw [← hab, ha]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, iff_true]
      fin_cases i
      · change bcovOdd A (.closed {p.1} 0) = true; simp [bcovOdd]
      · change bcovOdd A (.openF p.2.1) = true; simp [bcovOdd, ha]
      · change bcovOdd A (.openF p.2.2) = true; simp [bcovOdd, hb]
    · have hb : A.isOdd p.2.2 = true := by rw [← hab, ha]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.true_eq_false, ↓reduceIte,
        Finset.mem_singleton]
      fin_cases i
      · change bcovOdd A (.closed {p.1} 0) = true ↔ (0 : Fin 3) = 0; simp [bcovOdd]
      · change bcovOdd A (.openF p.2.1) = true ↔ (1 : Fin 3) = 0; simp [bcovOdd, ha]
      · change bcovOdd A (.openF p.2.2) = true ↔ (2 : Fin 3) = 0; simp [bcovOdd, hb]
  rw [hset]
  split_ifs <;> norm_num

theorem disk11Word_wordClass (p : A.Index × A.Index × A.Index) :
    (trivialPairing (bcovOdd A) 3 0).wordClass (disk11Word A p) =
      algToIn (bcovOdd A) 3
        (closedJet A ∅ 1 * openJet A p.1 * openJet A p.2.1 * openJet A p.2.2) := by
  rw [wordClass_eq_algToIn]
  congr 1
  simp [orderedProduct, closedJet, openJet, mul_one, mul_assoc]

theorem disk11Word_degree_odd {p : A.Index × A.Index × A.Index}
    (hp : A.cubic p.1 p.2.1 p.2.2 ≠ 0) :
    (-1 : ℂ) ^ degree (bcovOdd A) (disk11Word A p) = -1 := by
  have hcard : degree (bcovOdd A) (disk11Word A p) = degree (bcovOdd A) (hcsWord A p) := by
    unfold degree oddPlaces
    symm
    refine Finset.card_bij (fun (i : Fin 3) _ => i.succ) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      fin_cases i <;> exact hi
    · intro i _ j _ h; exact Fin.succ_injective _ h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      fin_cases j
      · simp [bcovOdd] at hj
      · exact ⟨0, by simp [Finset.mem_filter]; exact hj, rfl⟩
      · exact ⟨1, by simp [Finset.mem_filter]; exact hj, rfl⟩
      · exact ⟨2, by simp [Finset.mem_filter]; exact hj, rfl⟩
  rw [hcard]
  exact hcsWord_degree_odd A hp

theorem disk0_tDiv_eq_zero : tDivIn A (disk0In A) = 0 := by
  unfold disk0In tDivIn
  rw [oddJetDeriv_toIn_algToIn]
  change algToIn (bcovOdd A) 3 (tDivAlg A (closedJet A ∅ 0 * matStr A (fieldA A))) = 0
  have h0 : tDivAlg A (closedJet A ∅ 0 * matStr A (fieldA A)) = 0 := by
    change (tDivDeriv A).toAlg (closedJet A ∅ 0 * matStr A (fieldA A)) = 0
    rw [(tDivDeriv A).toAlg_mul]
    have hcl : (tDivDeriv A).toAlg (closedJet A ∅ 0) = 0 := tDivAlg_closed_zero A ∅
    have hop : (tDivDeriv A).toAlg (matStr A (fieldA A)) = 0 := by
      unfold matStr fieldA
      rw [map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      have ha : (tDivDeriv A).toAlg (openJet A a) = 0 := tDivAlg_open A a
      rw [map_smul, ha, smul_zero]
    rw [hcl, hop, zero_mul, mul_zero, zero_add]
  rw [h0, map_zero]

theorem disk10_tDiv_eq_zero : tDivIn A (disk10In A) = 0 := by
  unfold disk10In
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  unfold tDivIn
  rw [oddJetDeriv_toIn_algToIn]
  change algToIn (bcovOdd A) 3
      (tDivAlg A (closedJet A {k} 0 * matStr A (matMul A (fieldA A) (derivA A k)))) = 0
  have h0 : tDivAlg A (closedJet A {k} 0 * matStr A (matMul A (fieldA A) (derivA A k))) = 0 := by
    change (tDivDeriv A).toAlg _ = 0
    rw [(tDivDeriv A).toAlg_mul]
    have hcl : (tDivDeriv A).toAlg (closedJet A {k} 0) = 0 := tDivAlg_closed_zero A {k}
    have hop : (tDivDeriv A).toAlg (matStr A (matMul A (fieldA A) (derivA A k))) = 0 := by
      rw [matStr_fieldA_derivA, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [map_smul, (tDivDeriv A).toAlg_mul]
      have ha0 : (tDivDeriv A).toAlg (openJet A a) = 0 := tDivAlg_open A a
      have hb0 : (tDivDeriv A).toAlg (openDerivJet A k b) = 0 := by
        unfold openDerivJet openJet
        change tDivAlg A ((derivatives (bcovOdd A) 3).D k (jet (bcovOdd A) (.openF b) 0)) = 0
        rw [tDivAlg_deriv, tDivAlg_open, map_zero]
      rw [ha0, hb0, zero_mul, mul_zero, zero_add, smul_zero]
    rw [hcl, hop, zero_mul, mul_zero, zero_add]
  rw [h0, map_zero]

end OpenClosedDisk

end BCOV
end

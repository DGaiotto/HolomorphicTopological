module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic

/-!
# Superalgebras with a trace

A `TracedSuperAlg` is a finite-dimensional associative superalgebra over `ℂ` with a unit, with a homogeneous basis and with an even
supertrace `str` such that `str 1 = 0` and the pairing `str (x y)` is nondegenerate. It is the gauge algebra of holomorphic Chern–Simons
theory. The inverse `invMetric` of the pairing is graded symmetric (`invMetric_swap`), as the propagator of the open field has to be.

Examples are `TracedSuperAlg.glSuper K`, that is `gl(K|K)` with the supertrace, and `TracedSuperAlg.zero` for the theory of the closed fields
alone.
-/

@[expose] public section
noncomputable section

namespace BCOV

open Matrix

/-- The sign `(-1)^(|a| |b|)`. -/
def superSign (a b : Bool) : ℂ :=
  if a = true ∧ b = true then -1 else 1

/-- The sign `(-1)^|a|`. -/
def gradeSign (a : Bool) : ℂ :=
  if a = true then -1 else 1

/-- **A superalgebra with a trace**: a finite-dimensional associative superalgebra with a homogeneous basis and a supertrace with `str 1 = 0`,
for which the pairing `str (x y)` has the inverse `invMetric`. -/
structure TracedSuperAlg where
  Carrier : Type
  Index : Type
  [ring : Ring Carrier]
  [alg : Algebra ℂ Carrier]
  [fintype : Fintype Index]
  [decEq : DecidableEq Index]
  isOdd : Index → Bool
  basis : Module.Basis Index ℂ Carrier
  parity : Carrier →ₐ[ℂ] Carrier
  parity_basis : ∀ a, parity (basis a) = gradeSign (isOdd a) • basis a
  str : Carrier →ₗ[ℂ] ℂ
  str_one : str 1 = 0
  str_parity : ∀ x, str (parity x) = str x
  str_supercyclic : ∀ a b,
    str (basis a * basis b) = superSign (isOdd a) (isOdd b) * str (basis b * basis a)
  invMetric : Index → Index → ℂ
  invMetric_mul_left : ∀ a c,
    ∑ b, invMetric a b * str (basis b * basis c) = if a = c then 1 else 0
  invMetric_mul_right : ∀ a c,
    ∑ b, str (basis a * basis b) * invMetric b c = if a = c then 1 else 0

attribute [instance] TracedSuperAlg.ring TracedSuperAlg.alg
  TracedSuperAlg.fintype TracedSuperAlg.decEq

namespace TracedSuperAlg

variable (A : TracedSuperAlg)

/-- The pairing `str (e_a e_b)`. -/
def metric (a b : A.Index) : ℂ := A.str (A.basis a * A.basis b)

/-- The cubic form `str (e_a e_b e_c)`. -/
def cubic (a b c : A.Index) : ℂ := A.str (A.basis a * A.basis b * A.basis c)

private theorem eq_zero_of_neg_eq {z : ℂ} (h : -z = z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by
    calc
      (2 : ℂ) * z = z + z := two_mul z
      _ = z + -z := by nth_rw 2 [← h]
      _ = 0 := add_neg_cancel z
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The pairing of basis elements with different parities is zero. -/
theorem metric_eq_zero_of_ne_parity {a b : A.Index} (h : A.isOdd a ≠ A.isOdd b) :
    A.metric a b = 0 := by
  have h1 := A.str_parity (A.basis a * A.basis b)
  rw [map_mul, A.parity_basis, A.parity_basis, smul_mul_assoc, mul_smul_comm,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
  have hsign : gradeSign (A.isOdd a) * gradeSign (A.isOdd b) = -1 := by
    cases ha : A.isOdd a <;> cases hb : A.isOdd b <;> simp_all [gradeSign]
  change A.str (A.basis a * A.basis b) = 0
  rw [← mul_assoc, hsign, neg_one_mul] at h1
  exact eq_zero_of_neg_eq h1

/-- The pairing is graded symmetric. -/
theorem metric_swap (a b : A.Index) :
    A.metric b a = gradeSign (A.isOdd a) * A.metric a b := by
  by_cases hp : A.isOdd a = A.isOdd b
  · unfold metric
    rw [A.str_supercyclic b a, ← hp]
    cases A.isOdd a <;> simp [superSign, gradeSign]
  · rw [A.metric_eq_zero_of_ne_parity hp, A.metric_eq_zero_of_ne_parity (Ne.symm hp), mul_zero]

/-- The inverse pairing of basis elements with different parities is zero. -/
theorem invMetric_eq_zero_of_ne_parity {a c : A.Index} (h : A.isOdd a ≠ A.isOdd c) :
    A.invMetric a c = 0 := by
  have hsum : ∀ d : A.Index,
      ∑ b, (gradeSign (A.isOdd a) * gradeSign (A.isOdd b) * A.invMetric a b) * A.metric b d =
        if a = d then 1 else 0 := by
    intro d
    have hterm : ∀ b, (gradeSign (A.isOdd a) * gradeSign (A.isOdd b) * A.invMetric a b) *
        A.metric b d = gradeSign (A.isOdd a) * gradeSign (A.isOdd d) *
        (A.invMetric a b * A.metric b d) := by
      intro b
      by_cases hbd : A.isOdd b = A.isOdd d
      · rw [hbd]; ring
      · rw [A.metric_eq_zero_of_ne_parity hbd, mul_zero, mul_zero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum]
    have hmul := A.invMetric_mul_left a d
    change ∑ b, A.invMetric a b * A.metric b d = if a = d then 1 else 0 at hmul
    rw [hmul]
    split_ifs with had
    · subst had
      cases A.isOdd a <;> simp [gradeSign]
    · simp
  have heq : gradeSign (A.isOdd a) * gradeSign (A.isOdd c) * A.invMetric a c = A.invMetric a c := by
    calc
      gradeSign (A.isOdd a) * gradeSign (A.isOdd c) * A.invMetric a c
        = ∑ d, (gradeSign (A.isOdd a) * gradeSign (A.isOdd d) * A.invMetric a d) *
            (if d = c then 1 else 0) := by simp
      _ = ∑ d, (gradeSign (A.isOdd a) * gradeSign (A.isOdd d) * A.invMetric a d) *
            (∑ b, A.metric d b * A.invMetric b c) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← A.invMetric_mul_right d c]; rfl
      _ = ∑ b, (∑ d, (gradeSign (A.isOdd a) * gradeSign (A.isOdd d) * A.invMetric a d) *
            A.metric d b) * A.invMetric b c := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ b, (if a = b then 1 else 0) * A.invMetric b c := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hsum b]
      _ = A.invMetric a c := by simp
  have hsign : gradeSign (A.isOdd a) * gradeSign (A.isOdd c) = -1 := by
    cases ha : A.isOdd a <;> cases hc : A.isOdd c <;> simp_all [gradeSign]
  rw [hsign, neg_one_mul] at heq
  exact eq_zero_of_neg_eq heq

/-- **The inverse pairing is graded symmetric.** This is the symmetry which the propagator of the open field needs. -/
theorem invMetric_swap (a c : A.Index) :
    A.invMetric c a = gradeSign (A.isOdd a) * A.invMetric a c := by
  have hsq : ∀ b : A.Index, gradeSign (A.isOdd b) * gradeSign (A.isOdd b) = 1 := fun b => by
    cases A.isOdd b <;> simp [gradeSign]
  have hleft : ∀ d, ∑ b, (gradeSign (A.isOdd a) * A.invMetric b a) * A.metric b d =
      if a = d then 1 else 0 := by
    intro d
    calc
      ∑ b, (gradeSign (A.isOdd a) * A.invMetric b a) * A.metric b d
        = ∑ b, (gradeSign (A.isOdd d) * A.metric d b) * (gradeSign (A.isOdd a) * A.invMetric b a) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [A.metric_swap d b]; ring
      _ = gradeSign (A.isOdd d) * gradeSign (A.isOdd a) *
          (∑ b, A.metric d b * A.invMetric b a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = gradeSign (A.isOdd d) * gradeSign (A.isOdd a) * (if d = a then 1 else 0) := by
          rw [← A.invMetric_mul_right d a]; rfl
      _ = if a = d then 1 else 0 := by
          by_cases hda : d = a
          · subst hda; simp [hsq]
          · have had : a ≠ d := Ne.symm hda
            simp [hda, had]
  have huniq : gradeSign (A.isOdd a) * A.invMetric c a = A.invMetric a c := by
    calc
      gradeSign (A.isOdd a) * A.invMetric c a
        = ∑ d, (gradeSign (A.isOdd a) * A.invMetric d a) * (if d = c then 1 else 0) := by simp
      _ = ∑ d, (gradeSign (A.isOdd a) * A.invMetric d a) * (∑ b, A.metric d b * A.invMetric b c) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← A.invMetric_mul_right d c]; rfl
      _ = ∑ b, (∑ d, (gradeSign (A.isOdd a) * A.invMetric d a) * A.metric d b) * A.invMetric b c := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ b, (if a = b then 1 else 0) * A.invMetric b c := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hleft b]
      _ = A.invMetric a c := by simp
  calc
    A.invMetric c a = 1 * A.invMetric c a := (one_mul _).symm
    _ = (gradeSign (A.isOdd a) * gradeSign (A.isOdd a)) * A.invMetric c a := by rw [hsq a]
    _ = gradeSign (A.isOdd a) * (gradeSign (A.isOdd a) * A.invMetric c a) := by rw [mul_assoc]
    _ = gradeSign (A.isOdd a) * A.invMetric a c := by rw [huniq]

/-- The cubic form is cyclic. -/
theorem cubic_cycle (a b c : A.Index) :
    A.cubic a b c =
      (if A.isOdd c = true ∧ (A.isOdd a != A.isOdd b) = true then -1 else 1) *
        A.cubic c a b := by
  unfold cubic
  have hpar : A.parity (A.basis a * A.basis b) =
      (gradeSign (A.isOdd a) * gradeSign (A.isOdd b)) • (A.basis a * A.basis b) := by
    rw [map_mul, A.parity_basis, A.parity_basis, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hrep : A.basis a * A.basis b = ∑ d, (A.basis.repr (A.basis a * A.basis b) d) • A.basis d :=
    (A.basis.sum_repr _).symm
  have hsupp : ∀ d, A.basis.repr (A.basis a * A.basis b) d ≠ 0 →
      A.isOdd d = (A.isOdd a != A.isOdd b) := by
    intro d hd
    have hcoeff := congrArg (fun x => A.basis.repr x d) hpar
    have hlhs : A.basis.repr (A.parity (A.basis a * A.basis b)) d =
        gradeSign (A.isOdd d) * A.basis.repr (A.basis a * A.basis b) d := by
      conv_lhs => rw [hrep, map_sum]
      simp only [map_smul, A.parity_basis, smul_smul, map_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    rw [hlhs, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoeff
    have hgs : gradeSign (A.isOdd d) = gradeSign (A.isOdd a) * gradeSign (A.isOdd b) :=
      mul_right_cancel₀ hd hcoeff
    cases ha : A.isOdd a <;> cases hb : A.isOdd b <;> cases hd' : A.isOdd d <;>
      simp [gradeSign, ha, hb, hd'] at hgs ⊢
    all_goals (have hre := congrArg Complex.re hgs; norm_num at hre)
  rw [mul_assoc (A.basis c), hrep, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : A.basis.repr (A.basis a * A.basis b) d = 0
  · simp [hd]
  · rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      A.str_supercyclic d c, hsupp d hd]
    cases A.isOdd c <;> cases (A.isOdd a != A.isOdd b) <;> simp [superSign]

/-- The zero algebra, for the theory of the closed fields alone. -/
def zero : TracedSuperAlg where
  Carrier := PUnit
  Index := Empty
  ring := inferInstance
  alg := inferInstance
  fintype := inferInstance
  decEq := inferInstance
  isOdd := Empty.elim
  basis := Module.Basis.ofRepr
    { toFun := fun _ => 0
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun f => by ext x; exact x.elim }
  parity := AlgHom.id ℂ PUnit
  parity_basis a := a.elim
  str := 0
  str_one := rfl
  str_parity _ := rfl
  str_supercyclic a := a.elim
  invMetric a := a.elim
  invMetric_mul_left a := a.elim
  invMetric_mul_right a := a.elim

section GlSuper

variable (K : ℕ)

/-- The sign `+1` on the first block and `-1` on the second one. -/
def blockSign (i : Fin K ⊕ Fin K) : ℂ :=
  match i with
  | Sum.inl _ => 1
  | Sum.inr _ => -1

/-- The matrix units in the blocks off the diagonal are odd. -/
def glIsOdd (p : (Fin K ⊕ Fin K) × (Fin K ⊕ Fin K)) : Bool :=
  p.1.isLeft != p.2.isLeft

/-- The parity of `gl(K|K)`. -/
def glParity : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℂ →ₐ[ℂ]
    Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℂ where
  toFun M := Matrix.of fun i j => blockSign K i * blockSign K j * M i j
  map_one' := by
    ext i j
    by_cases h : i = j
    · subst h
      cases i <;> simp [blockSign]
    · simp [Matrix.one_apply_ne h]
  map_mul' M N := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : blockSign K k * blockSign K k = 1 := by cases k <;> simp [blockSign]
    calc
      blockSign K i * blockSign K j * (M i k * N k j)
        = (blockSign K i * blockSign K j) * (blockSign K k * blockSign K k) * (M i k * N k j) := by
          rw [hk, mul_one]
      _ = (blockSign K i * blockSign K k * M i k) * (blockSign K k * blockSign K j * N k j) := by
          ring
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp [mul_add]
  commutes' z := by
    ext i j
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h
      cases i <;> simp [blockSign]
    · simp [Matrix.one_apply_ne h]

/-- The supertrace of `gl(K|K)`. -/
def glStr : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℂ →ₗ[ℂ] ℂ where
  toFun M := ∑ i : Fin K ⊕ Fin K, blockSign K i * M i i
  map_add' M N := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- The basis of matrix units. -/
def glBasis : Module.Basis ((Fin K ⊕ Fin K) × (Fin K ⊕ Fin K)) ℂ
    (Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℂ) :=
  Module.Basis.ofRepr
    { toFun := fun M => Finsupp.equivFunOnFinite.symm fun p => M p.1 p.2
      map_add' := fun M N => by ext p; simp
      map_smul' := fun c M => by ext p; simp
      invFun := fun f => Matrix.of fun i j => f (i, j)
      left_inv := fun M => by ext i j; simp
      right_inv := fun f => by ext p; simp }

theorem glBasis_apply (a : (Fin K ⊕ Fin K) × (Fin K ⊕ Fin K)) (i j : Fin K ⊕ Fin K) :
    glBasis K a i j = if a.1 = i ∧ a.2 = j then 1 else 0 := by
  change (Finsupp.single a (1 : ℂ)) (i, j) = _
  rw [Finsupp.single_apply]
  by_cases h : a.1 = i ∧ a.2 = j
  · have heq : a = (i, j) := Prod.ext h.1 h.2
    simp [heq]
  · have hne : a ≠ (i, j) := fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    simp [h, hne]

/-- The inverse of the supertrace pairing in terms of matrix units. -/
def glInvMetric (a b : (Fin K ⊕ Fin K) × (Fin K ⊕ Fin K)) : ℂ :=
  if a.2 = b.1 ∧ a.1 = b.2 then blockSign K a.2 else 0

theorem glStr_stdBasis_mul (a b : (Fin K ⊕ Fin K) × (Fin K ⊕ Fin K)) :
    glStr K (glBasis K a * glBasis K b) =
      if a.2 = b.1 ∧ a.1 = b.2 then blockSign K a.1 else 0 := by
  unfold glStr
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, glBasis_apply]
  have hdiag : ∀ i : Fin K ⊕ Fin K,
      (∑ k : Fin K ⊕ Fin K,
        (if a.1 = i ∧ a.2 = k then (1 : ℂ) else 0) *
        (if b.1 = k ∧ b.2 = i then (1 : ℂ) else 0)) =
      if a.1 = i ∧ a.2 = b.1 ∧ b.2 = i then 1 else 0 := by
    intro i
    rw [Finset.sum_eq_single a.2]
    · by_cases h1 : a.1 = i ∧ a.2 = b.1 ∧ b.2 = i
      · rcases h1 with ⟨h1a, h1b, h1c⟩
        simp [h1a, h1b, h1c]
      · split_ifs with h2 h3
        · exfalso; exact h1 ⟨h2.1, h3.1.symm, h3.2⟩
        · simp
        · simp
        · simp
    · intro k _ hka
      simp [Ne.symm hka]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hdiag]
  rw [Finset.sum_eq_single a.1]
  · by_cases h : a.2 = b.1 ∧ a.1 = b.2
    · rcases h with ⟨h1, h2⟩
      simp [h1, h2]
    · have h' : ¬(a.2 = b.1 ∧ b.2 = a.1) := fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩
      rw [ite_eq_right h]
      simp [h']
  · intro i _ hia
    have hne : a.1 ≠ i := Ne.symm hia
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **The superalgebra** `gl(K|K)` **with the supertrace.** -/
def glSuper (K : ℕ) : TracedSuperAlg where
  Carrier := Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℂ
  Index := (Fin K ⊕ Fin K) × (Fin K ⊕ Fin K)
  isOdd := glIsOdd K
  basis := glBasis K
  parity := glParity K
  parity_basis a := by
    ext i j
    simp only [glParity, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply, glBasis_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : a.1 = i ∧ a.2 = j
    · rcases h with ⟨h1, h2⟩
      obtain ⟨a1, a2⟩ := a
      simp only at h1 h2
      subst h1; subst h2
      cases a1 <;> cases a2 <;> simp [blockSign, glIsOdd, gradeSign]
    · simp [h]
  str := glStr K
  str_one := by
    change ∑ i : Fin K ⊕ Fin K, blockSign K i * (1 : Matrix _ _ ℂ) i i = 0
    rw [Fintype.sum_sum_type]
    simp [blockSign]
  str_parity M := by
    change ∑ i : Fin K ⊕ Fin K, blockSign K i * (blockSign K i * blockSign K i * M i i) =
      ∑ i : Fin K ⊕ Fin K, blockSign K i * M i i
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i <;> simp [blockSign]
  str_supercyclic a b := by
    rw [glStr_stdBasis_mul, glStr_stdBasis_mul]
    by_cases h : a.2 = b.1 ∧ a.1 = b.2
    · rcases h with ⟨h1, h2⟩
      have h' : b.2 = a.1 ∧ b.1 = a.2 := ⟨h2.symm, h1.symm⟩
      rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h']
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at h1 h2
      subst h1; subst h2
      cases a1 <;> cases a2 <;> simp [blockSign, glIsOdd, superSign]
    · have h' : ¬(b.2 = a.1 ∧ b.1 = a.2) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
      rw [ite_eq_right h, ite_eq_right h', mul_zero]
  invMetric := glInvMetric K
  invMetric_mul_left a c := by
    simp_rw [glStr_stdBasis_mul, glInvMetric]
    rw [Finset.sum_eq_single (a.2, a.1)]
    · by_cases hac : a = c
      · subst hac
        simp only [and_self, ↓reduceIte]
        cases a.2 <;> simp [blockSign]
      · have hne : ¬(a.1 = c.1 ∧ a.2 = c.2) := fun ⟨h1, h2⟩ => hac (Prod.ext h1 h2)
        simp [hne, hac]
    · intro b _ hb
      have hne : ¬(a.2 = b.1 ∧ a.1 = b.2) := fun ⟨h1, h2⟩ => hb (Prod.ext h1.symm h2.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  invMetric_mul_right a c := by
    simp_rw [glStr_stdBasis_mul, glInvMetric]
    rw [Finset.sum_eq_single (a.2, a.1)]
    · by_cases hac : a = c
      · subst hac
        simp only [and_self, ↓reduceIte]
        cases a.1 <;> simp [blockSign]
      · have hne : ¬(a.1 = c.1 ∧ a.2 = c.2) := fun ⟨h1, h2⟩ => hac (Prod.ext h1 h2)
        simp [hne, hac]
    · intro b _ hb
      have hne : ¬(a.2 = b.1 ∧ a.1 = b.2) := fun ⟨h1, h2⟩ => hb (Prod.ext h1.symm h2.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

end GlSuper

end TracedSuperAlg

end BCOV
end

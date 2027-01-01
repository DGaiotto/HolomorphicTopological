module

public import BCOV.AnnulusCancellation

/-!
# The part without closed fields

Setting the closed fields to zero is a homomorphism of the algebra of functionals (`openProjAlg`). The part without closed fields of the
bracket of two words is zero, unless each word has at most one closed field. If each word has one, it is the contraction of these two
fields (`openProjIn_effBinaryContraction_oneClosed_each`).

A closed field `μ_{I,k}` with `k ≥ 1` or `|I| = 3` has no propagator (`isDeadClosed`), so words with such a field do not contribute.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul HTProof.Graph MvPolynomial TensorProduct

open scoped Classical

section OpenProjection

variable (A : TracedSuperAlg)

/-- **The homomorphism which sets the closed fields to zero.** -/
def openProjAlg : Alg (bcovOdd A) 3 →ₐ[ℂ] Alg (bcovOdd A) 3 :=
  lift (bcovOdd A)
    (fun i p =>
      match i with
      | .closed _ _ => 0
      | .openF a => jet (bcovOdd A) (.openF a) p)
    (by
      intro i j p q
      cases i <;> cases j
      · simp
      · simp
      · simp
      · rw [commute (bcovOdd A)])

@[simp] theorem openProjAlg_jet_closed (I : Finset (Fin 3)) (k : ℕ) (p : Fin 3 → ℕ) :
    openProjAlg A (jet (bcovOdd A) (.closed I k) p) = 0 := by
  simp [openProjAlg, lift_jet]

@[simp] theorem openProjAlg_jet_open (a : A.Index) (p : Fin 3 → ℕ) :
    openProjAlg A (jet (bcovOdd A) (.openF a) p) = jet (bcovOdd A) (.openF a) p := by
  simp [openProjAlg, lift_jet]

theorem openProjAlg_deriv (a : Fin 3) (x : Alg (bcovOdd A) 3) :
    openProjAlg A ((derivatives (bcovOdd A) 3).D a x) =
      (derivatives (bcovOdd A) 3).D a (openProjAlg A x) := by
  induction x using Operator.induction (bcovOdd A) with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i p =>
    rw [step]
    cases i <;> simp [openProjAlg, lift_jet, step]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, map_mul, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem openProjAlg_polyDeriv (P : MvPolynomial (Fin 3) ℂ) (x : Alg (bcovOdd A) 3) :
    openProjAlg A (polyDeriv (bcovOdd A) P x) = polyDeriv (bcovOdd A) P (openProjAlg A x) := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C c => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P a hP =>
    simp only [map_mul, mul_apply_eq_comp, polyDeriv_X]
    rw [hP, openProjAlg_deriv]

theorem openProjAlg_constant (x : Alg (bcovOdd A) 3) :
    constant (bcovOdd A) 3 (openProjAlg A x) = constant (bcovOdd A) 3 x := by
  induction x using Operator.induction (bcovOdd A) with
  | c z => simp [AlgHom.commutes]
  | j i p => cases i <;> simp [openProjAlg, lift_jet, constant_jet]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The part without closed fields of an element without constant term. -/
def openProjOp : Op (bcovOdd A) 3 →ₗ[ℂ] Op (bcovOdd A) 3 :=
  LinearMap.codRestrict (positive (bcovOdd A) 3)
    ((openProjAlg A).toLinearMap.comp (positive (bcovOdd A) 3).subtype)
    (fun x => by
      change constant (bcovOdd A) 3 (openProjAlg A x.val) = 0
      rw [openProjAlg_constant]
      exact x.prop)

/-- The part without closed fields of a local functional. -/
def openProjIn : In (bcovOdd A) 3 →ₗ[ℂ] In (bcovOdd A) 3 :=
  (totalsOp (bcovOdd A) 3).mapQ (totalsOp (bcovOdd A) 3) (openProjOp A) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : openProjOp A (partialOp (bcovOdd A) a x) =
        partialOp (bcovOdd A) a (openProjOp A x) := by
      apply Subtype.ext
      exact openProjAlg_deriv A a x.val
    rw [h]
    exact Submodule.mem_iSup_of_mem a ⟨openProjOp A x, rfl⟩)

theorem openProjIn_algToIn (x : Alg (bcovOdd A) 3) :
    openProjIn A (algToIn (bcovOdd A) 3 x) = algToIn (bcovOdd A) 3 (openProjAlg A x) := by
  change (totalsOp (bcovOdd A) 3).mkQ (openProjOp A (remove (bcovOdd A) 3 x)) =
    (totalsOp (bcovOdd A) 3).mkQ (remove (bcovOdd A) 3 (openProjAlg A x))
  congr 1
  apply Subtype.ext
  change openProjAlg A (remove (bcovOdd A) 3 x).val = (remove (bcovOdd A) 3 (openProjAlg A x)).val
  rw [remove_val, remove_val, map_sub, AlgHom.commutes, openProjAlg_constant]

/-- The values of `D_{t∂}` have no part without closed fields. -/
theorem openProjAlg_tDivAlg (x : Alg (bcovOdd A) 3) :
    openProjAlg A (tDivAlg A x) = 0 := by
  induction x using Operator.induction (bcovOdd A) with
  | c z =>
    change openProjAlg A ((tDivDeriv A).toAlg (algebraMap ℂ _ z)) = 0
    rw [(tDivDeriv A).toAlg_scalar, map_zero]
  | j i p =>
    cases i with
    | openF a =>
      have h0 : tDivAlg A (jet (bcovOdd A) (.openF a) p) = 0 := by
        have hp : jet (bcovOdd A) (.openF a) p =
            polyDeriv (bcovOdd A) (orders p) (jet (bcovOdd A) (.openF a) 0) := by
          rw [polyDeriv_orders_jet, zero_add]
        rw [hp]
        change (tDivDeriv A).toAlg _ = 0
        rw [(tDivDeriv A).toAlg_polyDeriv]
        change polyDeriv (bcovOdd A) (orders p) (tDivAlg A (jet (bcovOdd A) (.openF a) 0)) = 0
        rw [tDivAlg_open, map_zero]
      rw [h0, map_zero]
    | closed I k =>
      have hp : jet (bcovOdd A) (.closed I k) p =
          polyDeriv (bcovOdd A) (orders p) (jet (bcovOdd A) (.closed I k) 0) := by
        rw [polyDeriv_orders_jet, zero_add]
      rw [hp]
      change openProjAlg A ((tDivDeriv A).toAlg _) = 0
      rw [(tDivDeriv A).toAlg_polyDeriv, openProjAlg_polyDeriv]
      cases k with
      | zero =>
        change polyDeriv (bcovOdd A) (orders p)
          (openProjAlg A (tDivAlg A (jet (bcovOdd A) (.closed I 0) 0))) = 0
        rw [tDivAlg_closed_zero, map_zero, map_zero]
      | succ k =>
        change polyDeriv (bcovOdd A) (orders p)
          (openProjAlg A (tDivAlg A (jet (bcovOdd A) (.closed I (k + 1)) 0))) = 0
        rw [tDivAlg_closed_succ, map_sum]
        have hzero : ∑ d : Fin 3, openProjAlg A
            (insertSign d I • (derivatives (bcovOdd A) 3).D d
              (jet (bcovOdd A) (.closed (insert d I) k) 0)) = 0 :=
          Finset.sum_eq_zero fun d _ => by
            rw [map_smul, openProjAlg_deriv, openProjAlg_jet_closed, map_zero, smul_zero]
        rw [hzero, map_zero]
  | mul x y hx hy =>
    change openProjAlg A ((tDivDeriv A).toAlg (x * y)) = 0
    rw [(tDivDeriv A).toAlg_mul, map_add, map_mul, map_mul]
    change openProjAlg A (tDivAlg A x) * openProjAlg A y +
      openProjAlg A (reflectFields (bcovOdd A) 3 x) * openProjAlg A (tDivAlg A y) = 0
    rw [hx, hy, zero_mul, mul_zero, add_zero]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, add_zero]

/-- The same for local functionals. -/
theorem openProjIn_tDivIn (x : In (bcovOdd A) 3) :
    openProjIn A (tDivIn A x) = 0 := by
  obtain ⟨y, rfl⟩ := (totalsOp (bcovOdd A) 3).mkQ_surjective x
  have hmk : (totalsOp (bcovOdd A) 3).mkQ y = algToIn (bcovOdd A) 3 y.val := by
    change (totalsOp (bcovOdd A) 3).mkQ y = (totalsOp (bcovOdd A) 3).mkQ (remove (bcovOdd A) 3 y.val)
    rw [remove_positive]
  rw [hmk, tDivIn_algToIn, openProjIn_algToIn, openProjAlg_tDivAlg, map_zero]

/-- The closed fields without propagator: `μ_{I,k}` with `k ≥ 1` or `|I| = 3`. -/
def isDeadClosed : BCOVField A → Bool
  | .closed I k => decide (I = Finset.univ ∨ 0 < k)
  | .openF _ => false

theorem bcov_effPair_deadClosed_left {x : BCOVField A} (hx : isDeadClosed A x = true)
    (y : BCOVField A) :
    (bcovEmb A).effPair (doubledPairing A) rfl x y = 0 := by
  cases x with
  | openF a => simp [isDeadClosed] at hx
  | closed I k =>
    simp only [isDeadClosed, decide_eq_true_eq] at hx
    cases k with
    | succ k' => exact bcov_effPair_higher_left A I k' y
    | zero =>
      have hI : I = Finset.univ := hx.resolve_right (by omega)
      subst hI
      cases y with
      | openF b => exact bcov_effPair_closed_open A Finset.univ 0 b
      | closed J l =>
        cases l with
        | succ l' => exact bcov_effPair_higher_right A (.closed Finset.univ 0) J l'
        | zero =>
          change (bcovEmbedding A).effPair (doubledPairing A) rfl (.closed Finset.univ 0) (.closed J 0) = 0
          rw [bcov_effPair_closed_zero]
          have h0 : ∑ a : Fin 3, MvPolynomial.C (insertSign a J * shuffleSign Finset.univ (insert a J)) *
              MvPolynomial.X a = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            have hsh : shuffleSign Finset.univ (insert a J) = 0 := by
              unfold shuffleSign
              have hnd : ¬Disjoint (Finset.univ : Finset (Fin 3)) (insert a J) := by
                rw [Finset.not_disjoint_iff]
                exact ⟨a, Finset.mem_univ a, Finset.mem_insert_self a J⟩
              simp [hnd]
            simp [hsh]
          rw [h0, neg_zero]

theorem bcov_effPair_deadClosed_right (x : BCOVField A) {y : BCOVField A}
    (hy : isDeadClosed A y = true) :
    (bcovEmb A).effPair (doubledPairing A) rfl x y = 0 := by
  cases y with
  | openF b => simp [isDeadClosed] at hy
  | closed J l =>
    simp only [isDeadClosed, decide_eq_true_eq] at hy
    cases l with
    | succ l' => exact bcov_effPair_higher_right A x J l'
    | zero =>
      have hJ : J = Finset.univ := hy.resolve_right (by omega)
      subst hJ
      cases x with
      | openF a => exact bcov_effPair_open_closed A a Finset.univ 0
      | closed I k =>
        cases k with
        | succ k' => exact bcov_effPair_higher_left A I k' (.closed Finset.univ 0)
        | zero =>
          change (bcovEmbedding A).effPair (doubledPairing A) rfl (.closed I 0) (.closed Finset.univ 0) = 0
          rw [bcov_effPair_closed_zero]
          have h0 : ∑ a : Fin 3, MvPolynomial.C (insertSign a Finset.univ *
              shuffleSign I (insert a Finset.univ)) * MvPolynomial.X a = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            simp [insertSign]
          rw [h0, neg_zero]

private theorem openProjAlg_wordRest_eq_zero_of_closed (y : JetWord (BCOVField A) 3)
    (i : Fin y.len) {r : Fin y.len} (hri : r ≠ i) (hr : isClosedField A (y.label r) = true) :
    openProjAlg A (wordRest (bcovOdd A) y i) = 0 := by
  unfold wordRest
  have hmem : r ∈ (List.finRange y.len).filter (· ≠ i) := by
    simp [hri]
  have haux : ∀ (L : List (Fin y.len)), r ∈ L →
      openProjAlg A (L.map fun k => polyDeriv (bcovOdd A) (y.jet k)
        (jet (bcovOdd A) (y.label k) 0)).prod = 0 := by
    intro L hL
    induction L with
    | nil => cases hL
    | cons a L' ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      rcases List.mem_cons.mp hL with rfl | hL'
      · rw [openProjAlg_polyDeriv]
        cases hy : y.label r with
        | closed I k => rw [openProjAlg_jet_closed, map_zero, zero_mul]
        | openF d => rw [hy] at hr; simp [isClosedField] at hr
      · rw [ih hL', mul_zero]
  exact haux _ hmem

/-- The bracket with a word which has a closed field without propagator has no part without closed fields. -/
theorem openProjIn_effBinaryContraction_deadClosed_left (y₀ y₁ : JetWord (BCOVField A) 3)
    {r₀ : Fin y₀.len} (hr₀ : isDeadClosed A (y₀.label r₀) = true) :
    openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A) y₀ y₁) = 0 := by
  unfold JetEmbedding.effBinaryContraction
  split_ifs with hlen
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, openProjIn_algToIn]
    by_cases hi : i = r₀
    · subst hi
      rw [bcov_effPair_deadClosed_left A hr₀, zero_mul, map_zero, zero_mul, map_zero,
        LinearMap.zero_apply, zero_mul, map_zero, map_zero, smul_zero]
    · have hcl : isClosedField A (y₀.label r₀) = true := by
        cases h : y₀.label r₀ <;> (rw [h] at hr₀; simp [isDeadClosed, isClosedField] at hr₀ ⊢)
      rw [map_mul, openProjAlg_polyDeriv,
        openProjAlg_wordRest_eq_zero_of_closed A y₀ i (Ne.symm hi) hcl,
        map_zero, zero_mul, map_zero, smul_zero]
  · simp

theorem openProjIn_effBinaryContraction_deadClosed_right (y₀ y₁ : JetWord (BCOVField A) 3)
    {r₁ : Fin y₁.len} (hr₁ : isDeadClosed A (y₁.label r₁) = true) :
    openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A) y₀ y₁) = 0 := by
  unfold JetEmbedding.effBinaryContraction
  split_ifs with hlen
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, openProjIn_algToIn]
    by_cases hj : j = r₁
    · subst hj
      rw [bcov_effPair_deadClosed_right A _ hr₁, zero_mul, map_zero, zero_mul, map_zero,
        LinearMap.zero_apply, zero_mul, map_zero, map_zero, smul_zero]
    · have hcl : isClosedField A (y₁.label r₁) = true := by
        cases h : y₁.label r₁ <;> (rw [h] at hr₁; simp [isDeadClosed, isClosedField] at hr₁ ⊢)
      rw [map_mul, openProjAlg_wordRest_eq_zero_of_closed A y₁ j (Ne.symm hj) hcl,
        mul_zero, map_zero, smul_zero]
  · simp

/-- The same for the bracket of a word without closed fields with a word which has one. -/
theorem openProjIn_effBinaryContraction_open_closed (y₀ y₁ : JetWord (BCOVField A) 3)
    (h0 : ∀ i : Fin y₀.len, isClosedField A (y₀.label i) = false)
    {r₁ : Fin y₁.len} (hr₁ : isClosedField A (y₁.label r₁) = true) :
    openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A) y₀ y₁) = 0 := by
  unfold JetEmbedding.effBinaryContraction
  split_ifs with hlen
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, openProjIn_algToIn]
    by_cases hj : j = r₁
    · subst hj
      cases hi : y₀.label i with
      | closed I k =>
        have := h0 i; rw [hi] at this; simp [isClosedField] at this
      | openF a =>
        cases h1 : y₁.label j with
        | openF b => rw [h1] at hr₁; simp [isClosedField] at hr₁
        | closed J l =>
          have hp0 : @JetEmbedding.effPair (BCOVField A) (DoubledField A) (bcovOdd A)
              (doubledPairing A).odd 3 0 (bcovEmb A) (doubledPairing A) rfl
              (.openF a) (.closed J l) = 0 := bcov_effPair_open_closed A a J l
          rw [hp0, zero_mul, map_zero, zero_mul, map_zero, LinearMap.zero_apply,
            zero_mul, map_zero, map_zero, smul_zero]
    · rw [map_mul, openProjAlg_wordRest_eq_zero_of_closed A y₁ j (Ne.symm hj) hr₁,
        mul_zero, map_zero, smul_zero]
  · simp

theorem openProjIn_effBinaryContraction_closed_open (y₀ y₁ : JetWord (BCOVField A) 3)
    {r₀ : Fin y₀.len} (hr₀ : isClosedField A (y₀.label r₀) = true)
    (h1 : ∀ j : Fin y₁.len, isClosedField A (y₁.label j) = false) :
    openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A) y₀ y₁) = 0 := by
  unfold JetEmbedding.effBinaryContraction
  split_ifs with hlen
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, openProjIn_algToIn]
    by_cases hi : i = r₀
    · subst hi
      cases h0 : y₀.label i with
      | openF a => rw [h0] at hr₀; simp [isClosedField] at hr₀
      | closed I k =>
        cases hj : y₁.label j with
        | closed J l =>
          have := h1 j; rw [hj] at this; simp [isClosedField] at this
        | openF b =>
          have hp0 : @JetEmbedding.effPair (BCOVField A) (DoubledField A) (bcovOdd A)
              (doubledPairing A).odd 3 0 (bcovEmb A) (doubledPairing A) rfl
              (.closed I k) (.openF b) = 0 := bcov_effPair_closed_open A I k b
          rw [hp0, zero_mul, map_zero, zero_mul, map_zero, LinearMap.zero_apply,
            zero_mul, map_zero, map_zero, smul_zero]
    · rw [map_mul, openProjAlg_polyDeriv,
        openProjAlg_wordRest_eq_zero_of_closed A y₀ i (Ne.symm hi) hr₀,
        map_zero, zero_mul, map_zero, smul_zero]
  · simp

/-- **The exchange of a closed field**: if each of two words has one closed field, then the part without closed fields of their bracket is the
contraction of these two fields. -/
theorem openProjIn_effBinaryContraction_oneClosed_each (y₀ y₁ : JetWord (BCOVField A) 3)
    (h0c : isClosedField A (y₀.label ⟨0, y₀.pos⟩) = true)
    (h0o : ∀ i : Fin y₀.len, i ≠ ⟨0, y₀.pos⟩ → isClosedField A (y₀.label i) = false)
    (_h1c : isClosedField A (y₁.label ⟨0, y₁.pos⟩) = true)
    (h1o : ∀ j : Fin y₁.len, j ≠ ⟨0, y₁.pos⟩ → isClosedField A (y₁.label j) = false) :
    openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A) y₀ y₁) =
      closedChannelContraction A y₀ y₁ := by
  rw [effBinaryContraction_eq_closed_add_open, map_add]
  have hop0 : openProjIn A (openChannelContraction A y₀ y₁) = 0 := by
    unfold openChannelContraction
    split_ifs with hlen
    · rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with ho
      · have hi : i ≠ ⟨0, y₀.pos⟩ := by
          intro h; rw [h, h0c] at ho; exact Bool.false_ne_true ho.1.symm
        rw [map_smul, openProjIn_algToIn, map_mul, openProjAlg_polyDeriv,
          openProjAlg_wordRest_eq_zero_of_closed A y₀ i hi.symm h0c,
          map_zero, zero_mul, map_zero, smul_zero]
      · simp
    · simp
  have hcl_fix : openProjIn A (closedChannelContraction A y₀ y₁) =
      closedChannelContraction A y₀ y₁ := by
    unfold closedChannelContraction
    split_ifs with hlen
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hc
      · have hi : i = ⟨0, y₀.pos⟩ := by
          by_contra hne; have := h0o i hne; rw [this] at hc; exact Bool.false_ne_true hc.1
        have hj : j = ⟨0, y₁.pos⟩ := by
          by_contra hne; have := h1o j hne; rw [this] at hc; exact Bool.false_ne_true hc.2
        have hfix_rest : ∀ (y : JetWord (BCOVField A) 3) (k : Fin y.len),
            (∀ r : Fin y.len, r ≠ k → isClosedField A (y.label r) = false) →
            openProjAlg A (wordRest (bcovOdd A) y k) = wordRest (bcovOdd A) y k := by
          intro y k hk
          unfold wordRest
          have haux : ∀ (L : List (Fin y.len)), (∀ r ∈ L, r ≠ k) →
              openProjAlg A (L.map fun r => polyDeriv (bcovOdd A) (y.jet r)
                (jet (bcovOdd A) (y.label r) 0)).prod =
              (L.map fun r => polyDeriv (bcovOdd A) (y.jet r)
                (jet (bcovOdd A) (y.label r) 0)).prod := by
            intro L hL
            induction L with
            | nil => simp
            | cons a L' ih =>
              simp only [List.map_cons, List.prod_cons, map_mul]
              rw [openProjAlg_polyDeriv, ih (fun r hr => hL r (List.mem_cons_of_mem a hr))]
              congr 2
              cases hy : y.label a with
              | openF d => rw [openProjAlg_jet_open]
              | closed I m =>
                have := hk a (hL a List.mem_cons_self)
                rw [hy] at this; simp [isClosedField] at this
          exact haux _ (fun r hr => by simpa using (List.mem_filter.mp hr).2)
        rw [map_smul, openProjIn_algToIn, map_mul, openProjAlg_polyDeriv,
          hfix_rest y₀ i (fun r hr => h0o r (hi ▸ hr)),
          hfix_rest y₁ j (fun r hr => h1o r (hj ▸ hr))]
      · simp
    · simp
  rw [hop0, add_zero, hcl_fix]

private theorem alg_exists_monomial_list (z : Alg (bcovOdd A) 3) :
    ∃ L : List (ℂ × List (BCOVField A × (Fin 3 → ℕ))),
      z = (L.map fun e => e.1 • (e.2.map fun g => jet (bcovOdd A) g.1 g.2).prod).sum := by
  induction z using Operator.induction (bcovOdd A) with
  | c c =>
    refine ⟨[(c, [])], ?_⟩
    simp [Algebra.algebraMap_eq_smul_one]
  | j i p =>
    refine ⟨[(1, [(i, p)])], ?_⟩
    simp
  | add x y hx hy =>
    obtain ⟨L₁, rfl⟩ := hx
    obtain ⟨L₂, rfl⟩ := hy
    exact ⟨L₁ ++ L₂, by rw [List.map_append, List.sum_append]⟩
  | mul x y hx hy =>
    obtain ⟨L₁, rfl⟩ := hx
    obtain ⟨L₂, rfl⟩ := hy
    refine ⟨L₁.flatMap fun e₁ => L₂.map fun e₂ => (e₁.1 * e₂.1, e₁.2 ++ e₂.2), ?_⟩
    induction L₁ with
    | nil => simp
    | cons e₁ L₁' ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons, List.map_append,
        List.sum_append, ih]
      congr 1
      clear ih L₁'
      induction L₂ with
      | nil => simp
      | cons e₂ L₂' ih₂ =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih₂, List.map_append, List.prod_append,
          smul_mul_smul_comm]

/-- An odd element with a closed letter in front is a combination of odd words whose first field is closed. -/
theorem exists_closedHead_word_presentation (I : Finset (Fin 3)) (k : ℕ)
    (x : Alg (bcovOdd A) 3)
    (hodd : reflectFields (bcovOdd A) 3 (closedJet A I k * x) = -(closedJet A I k * x)) :
    ∃ (β : Type) (_ : Fintype β) (Y : β → JetWord (BCOVField A) 3) (α : β → ℂ),
      (∀ i, (Y i).label ⟨0, (Y i).pos⟩ = .closed I k) ∧
      (∀ i, (-1 : ℂ) ^ degree (bcovOdd A) (Y i) = -1) ∧
      algToIn (bcovOdd A) 3 (closedJet A I k * x) =
        ∑ i : β, α i • (trivialPairing (bcovOdd A) 3 0).wordClass (Y i) := by
  obtain ⟨L, hxL⟩ := alg_exists_monomial_list A x
  let mkWord (gs : List (BCOVField A × (Fin 3 → ℕ))) : JetWord (BCOVField A) 3 :=
    { len := gs.length + 1
      pos := Nat.succ_pos _
      label := fun r => Fin.cases (.closed I k) (fun j => (gs.get j).1) r
      jet := fun r => Fin.cases 1 (fun j => orders (gs.get j).2) r }
  have hmk_eval : ∀ gs : List (BCOVField A × (Fin 3 → ℕ)),
      closedJet A I k * (gs.map fun g => jet (bcovOdd A) g.1 g.2).prod =
        orderedProduct fun r =>
          polyDeriv (bcovOdd A) ((mkWord gs).jet r) (jet (bcovOdd A) ((mkWord gs).label r) 0) := by
    intro gs
    have hprod_ord : ∀ (L' : List (BCOVField A × (Fin 3 → ℕ))),
        (L'.map fun g => jet (bcovOdd A) g.1 g.2).prod =
          orderedProduct fun j : Fin L'.length =>
            polyDeriv (bcovOdd A) (orders (L'.get j).2) (jet (bcovOdd A) (L'.get j).1 0) := by
      intro L'
      induction L' with
      | nil => simp [orderedProduct]
      | cons g L'' ih =>
        simp only [List.map_cons, List.prod_cons, ih, orderedProduct, List.length_cons,
          List.get_eq_getElem, polyDeriv_orders_jet, zero_add]
        rfl
    rw [orderedProduct]
    simp only [mkWord, Fin.cases_zero, Fin.cases_succ, map_one, one_apply_eq_self, closedJet]
    rw [hprod_ord gs]
  have hmk_refl : ∀ gs : List (BCOVField A × (Fin 3 → ℕ)),
      reflectFields (bcovOdd A) 3
        (orderedProduct fun r =>
          polyDeriv (bcovOdd A) ((mkWord gs).jet r) (jet (bcovOdd A) ((mkWord gs).label r) 0)) =
      ((-1 : ℂ) ^ degree (bcovOdd A) (mkWord gs)) •
        (orderedProduct fun r =>
          polyDeriv (bcovOdd A) ((mkWord gs).jet r) (jet (bcovOdd A) ((mkWord gs).label r) 0)) := by
    intro gs
    have haux : ∀ {m : ℕ} (f : Fin m → BCOVField A) (q : Fin m → MvPolynomial (Fin 3) ℂ),
        reflectFields (bcovOdd A) 3
          (orderedProduct fun r => polyDeriv (bcovOdd A) (q r) (jet (bcovOdd A) (f r) 0)) =
        ((-1 : ℂ) ^ (oddPlaces (bcovOdd A) f).card) •
          (orderedProduct fun r => polyDeriv (bcovOdd A) (q r) (jet (bcovOdd A) (f r) 0)) := by
      intro m
      induction m with
      | zero => intro f q; simp [orderedProduct, oddPlaces]
      | succ m ih =>
        intro f q
        have hih := ih (fun r => f r.succ) (fun r => q r.succ)
        rw [orderedProduct, map_mul, polyDeriv_reflect, reflect_jet, map_smul,
          hih, smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        have hcard : (oddPlaces (bcovOdd A) f).card =
            (bcovOdd A (f 0)).toNat + (oddPlaces (bcovOdd A) (fun r => f r.succ)).card := by
          unfold oddPlaces
          have hfin : (Finset.univ.filter fun r : Fin (m + 1) => bcovOdd A (f r) = true) =
              (if bcovOdd A (f 0) = true then {0} else ∅) ∪
                (Finset.univ.filter fun r : Fin m => bcovOdd A (f r.succ) = true).map
                  ⟨Fin.succ, Fin.succ_injective m⟩ := by
            ext r
            refine Fin.cases ?_ (fun j => ?_) r
            · by_cases h : bcovOdd A (f 0) = true <;> simp [h]
            · by_cases h : bcovOdd A (f 0) = true <;> simp [h]
          rw [hfin, Finset.card_union_of_disjoint, Finset.card_map]
          · cases bcovOdd A (f 0) <;> simp
          · refine Finset.disjoint_left.mpr fun r hr1 hr2 => ?_
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hr2
            obtain ⟨j, _, rfl⟩ := hr2
            by_cases h : bcovOdd A (f 0) = true <;> simp [h] at hr1
        rw [hcard, pow_add]
        cases h0 : bcovOdd A (f 0) <;> simp [fieldSign, h0]
    exact haux (mkWord gs).label (mkWord gs).jet
  -- Project `closedJet A I k * x = (1/2) * (y - reflectFields y)` to retain only odd-degree words.
  let Lodd := L.filter fun e => decide (degree (bcovOdd A) (mkWord e.2) % 2 = 1)
  have hhalf : closedJet A I k * x =
      (Lodd.map fun e => e.1 • orderedProduct fun r =>
        polyDeriv (bcovOdd A) ((mkWord e.2).jet r) (jet (bcovOdd A) ((mkWord e.2).label r) 0)).sum := by
    have hmul_sum : ∀ (a : Alg (bcovOdd A) 3) (M : List (Alg (bcovOdd A) 3)),
        a * M.sum = (M.map (a * ·)).sum := by
      intro a M
      induction M with
      | nil => simp
      | cons b M' ih => simp [mul_add, ih]
    have hfull : closedJet A I k * x =
        (L.map fun e => e.1 • orderedProduct fun r =>
          polyDeriv (bcovOdd A) ((mkWord e.2).jet r) (jet (bcovOdd A) ((mkWord e.2).label r) 0)).sum := by
      rw [hxL, hmul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply, mul_smul_comm, hmk_eval]
    have hproj : ∀ y : Alg (bcovOdd A) 3,
        reflectFields (bcovOdd A) 3 y = -y →
        y = (2 : ℂ)⁻¹ • (y - reflectFields (bcovOdd A) 3 y) := fun y hy => by
      rw [hy, sub_neg_eq_add, ← two_smul ℂ y, smul_smul]; norm_num
    rw [hproj _ hodd, hfull, map_list_sum, List.map_map]
    have hstep : ∀ M : List (ℂ × List (BCOVField A × (Fin 3 → ℕ))),
        (2 : ℂ)⁻¹ •
          ((M.map fun e => e.1 • orderedProduct fun r =>
              polyDeriv (bcovOdd A) ((mkWord e.2).jet r) (jet (bcovOdd A) ((mkWord e.2).label r) 0)).sum -
           (M.map fun e => reflectFields (bcovOdd A) 3 (e.1 • orderedProduct fun r =>
              polyDeriv (bcovOdd A) ((mkWord e.2).jet r) (jet (bcovOdd A) ((mkWord e.2).label r) 0))).sum) =
        ((M.filter fun e => decide (degree (bcovOdd A) (mkWord e.2) % 2 = 1)).map fun e =>
            e.1 • orderedProduct fun r =>
              polyDeriv (bcovOdd A) ((mkWord e.2).jet r) (jet (bcovOdd A) ((mkWord e.2).label r) 0)).sum := by
      intro M
      induction M with
      | nil => simp
      | cons e M' ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        have hsplit : ∀ (a b c d : Alg (bcovOdd A) 3),
            (2 : ℂ)⁻¹ • ((a + b) - (c + d)) = (2 : ℂ)⁻¹ • (a - c) + (2 : ℂ)⁻¹ • (b - d) :=
          fun a b c d => by rw [← smul_add]; congr 1; abel
        rw [hsplit, ih, map_smul, hmk_refl]
        by_cases hmod : degree (bcovOdd A) (mkWord e.2) % 2 = 1
        · have hneg : (-1 : ℂ) ^ degree (bcovOdd A) (mkWord e.2) = -1 := by
            rw [← Nat.div_add_mod (degree (bcovOdd A) (mkWord e.2)) 2, hmod, pow_add, pow_mul]
            norm_num
          simp only [hmod, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, hneg,
            neg_one_smul, smul_neg, sub_neg_eq_add]
          congr 1
          rw [← two_smul ℂ, smul_smul]; norm_num
        · have hev : degree (bcovOdd A) (mkWord e.2) % 2 = 0 := by omega
          have hpos : (-1 : ℂ) ^ degree (bcovOdd A) (mkWord e.2) = 1 := by
            rw [← Nat.div_add_mod (degree (bcovOdd A) (mkWord e.2)) 2, hev, add_zero, pow_mul]
            norm_num
          simp [hmod, hpos]
    exact hstep L
  refine ⟨Fin Lodd.length, inferInstance, fun i => mkWord (Lodd.get i).2, fun i => (Lodd.get i).1,
    fun i => rfl, fun i => ?_, ?_⟩
  · have hmem := List.get_mem Lodd i
    have hmod : degree (bcovOdd A) (mkWord (Lodd.get i).2) % 2 = 1 :=
      of_decide_eq_true (List.mem_filter.mp hmem).2
    rw [← Nat.div_add_mod (degree (bcovOdd A) (mkWord (Lodd.get i).2)) 2, hmod, pow_add, pow_mul]
    norm_num
  · rw [hhalf, map_list_sum, List.map_map]
    have hlist : ∀ (M : List (ℂ × List (BCOVField A × (Fin 3 → ℕ)))),
        (M.map (algToIn (bcovOdd A) 3 ∘ fun e => e.1 • orderedProduct fun r =>
          polyDeriv (bcovOdd A) ((mkWord e.2).jet r) (jet (bcovOdd A) ((mkWord e.2).label r) 0))).sum =
        ∑ i : Fin M.length, (M.get i).1 •
          (trivialPairing (bcovOdd A) 3 0).wordClass (mkWord (M.get i).2) := by
      intro M
      induction M with
      | nil => simp
      | cons e M' ih =>
        rw [List.map_cons, List.sum_cons, ih]
        change _ = ∑ i : Fin (M'.length + 1), _
        rw [Fin.sum_univ_succ]
        simp only [Function.comp_apply, map_smul, wordClass_eq_algToIn, List.get_eq_getElem,
          Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    exact hlist Lodd

end OpenProjection

end BCOV
end

module

public import BCOV.Necklaces
public import BCOV.TestFields

/-!
# The universal algebra

Consider polynomials in the closed fields `∂^p μ_{I,k}` of BCOV theory and in the supertraces of words in the derivatives of the open
field `A`. The algebra `UnivAlg` has these letters and traces as free generators, so it does not depend on the gauge algebra. The
homomorphism `evalUnivAlg K` gives the polynomial for `gl(K|K)`.

* `derivUniv a` is the derivative `∂_a` of the universal algebra. `UnivIn` is the space of local functionals, that is the elements
  without constant term modulo total derivatives. The evaluation is compatible with both (`evalUnivAlg_derivUniv`, `evalUnivIn`).
* `univOpenDegProj p` is the projection to the terms with `p` letters `A`.

For `K ≥ p` the evaluation is injective on the terms with `p` letters `A`, see `BCOV.LargeRank`.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing hiding blockSign
open HTProof.Pairing.Operator TracedSuperAlg
open scoped Classical

/-- **The generators of the universal algebra**: the derivatives `∂^p μ_{I, k}` of the closed fields, and the traces
`str(∂^{q_0} A ⋯ ∂^{q_m} A)` of necklaces. -/
inductive UnivGen where
  | closed (I : Finset (Fin 3)) (k : ℕ) (p : Fin 3 → ℕ)
  | trace (n : Necklace)
  deriving DecidableEq

/-- The parity of the generators: `|I|` for a closed field, and the number of letters for a trace. -/
def univOdd : UnivGen → Bool
  | .closed I _ _ => decide (I.card % 2 = 1)
  | .trace n => decide (n.word.length % 2 = 1)

/-- **The universal algebra**: the free graded commutative algebra of the closed fields and of the traces. -/
abbrev UnivAlg := Alg univOdd 0

/-- The elements without constant term. -/
abbrev UnivOp := Op univOdd 0

/-- A generator as an element of the universal algebra. -/
def univGen (g : UnivGen) : UnivAlg :=
  jet univOdd g Fin.elim0

/-- The trace of an arbitrary word as an element of the universal algebra: a sign times the trace of its necklace, or zero if
`IsCyclicZero w`. -/
def univTrace (w : List (Fin 3 → ℕ)) : UnivAlg :=
  match wordToNecklace w with
  | none => 0
  | some (c, n) => c • univGen (.trace n)

theorem univTrace_nil : univTrace [] = 0 := by
  unfold univTrace
  rw [(wordToNecklace_eq_none_iff []).mpr (Or.inl rfl)]

theorem univTrace_necklace (n : Necklace) : univTrace n.word = univGen (.trace n) := by
  simp [univTrace, wordToNecklace_necklace]

theorem univTrace_rotate (w : List (Fin 3 → ℕ)) (k : ℕ) :
    univTrace (w.rotate k) = rotSign w.length k • univTrace w := by
  by_cases hcz : IsCyclicZero w
  · have hcz' : IsCyclicZero (w.rotate k) := (isCyclicZero_rotate_iff w k).mpr hcz
    simp [univTrace, (wordToNecklace_eq_none_iff _).mpr hcz, (wordToNecklace_eq_none_iff _).mpr hcz']
  · rcases exists_necklace_of_not_isCyclicZero hcz with ⟨n, r, hr⟩
    have hw : wordToNecklace w = some (rotSign w.length r.val, n) :=
      (wordToNecklace_eq_some_iff w _ n).mpr ⟨r.val, hr, rfl⟩
    have hlen : w.length = n.word.length := by rw [← hr, List.length_rotate]
    have hpos : 0 < w.length := by rw [hlen]; exact n.length_pos
    let k' := (w.length - k % w.length) + r.val
    have hrot : (w.rotate k).rotate k' = n.word := by
      rw [List.rotate_rotate, ← add_assoc]
      have hmod : (k + (w.length - k % w.length)) % w.length = 0 := by
        have hklt : k % w.length < w.length := Nat.mod_lt k hpos
        have h1 : k = w.length * (k / w.length) + k % w.length := (Nat.div_add_mod k w.length).symm
        calc (k + (w.length - k % w.length)) % w.length
            = (w.length * (k / w.length) + w.length) % w.length := by congr 1; omega
          _ = (w.length * (k / w.length + 1)) % w.length := by rw [Nat.mul_succ]
          _ = 0 := Nat.mul_mod_right _ _
      rw [← List.rotate_mod, Nat.add_mod, hmod, zero_add, Nat.mod_mod, List.rotate_mod, hr]
    have hwk : wordToNecklace (w.rotate k) = some (rotSign (w.rotate k).length k', n) :=
      (wordToNecklace_eq_some_iff (w.rotate k) _ n).mpr ⟨k', hrot, rfl⟩
    have hsgn : rotSign (w.rotate k).length k' = rotSign w.length k * rotSign w.length r.val := by
      rw [List.length_rotate, rotSign_add]
      congr 1
      have hklt : k % w.length < w.length := Nat.mod_lt k hpos
      have hadd : rotSign w.length (k % w.length) * rotSign w.length (w.length - k % w.length) = 1 := by
        rw [← rotSign_add, Nat.add_sub_of_le (le_of_lt hklt)]
        simpa [rotSign_zero] using rotSign_add_length w.length 0
      rw [rotSign_mod_length] at hadd
      calc rotSign w.length (w.length - k % w.length)
          = rotSign w.length k * (rotSign w.length k * rotSign w.length (w.length - k % w.length)) := by
            rw [← mul_assoc, rotSign_mul_self, one_mul]
        _ = rotSign w.length k := by rw [hadd, mul_one]
    simp only [univTrace, hw, hwk, hsgn, smul_smul]

theorem univTrace_reflect (w : List (Fin 3 → ℕ)) :
    reflectFields univOdd 0 (univTrace w) =
      (if w.length % 2 = 1 then (-1 : ℂ) else 1) • univTrace w := by
  unfold univTrace
  cases h : wordToNecklace w with
  | none => simp
  | some cn =>
    rcases cn with ⟨c, n⟩
    rcases (wordToNecklace_eq_some_iff w c n).mp h with ⟨k, hk, _⟩
    have hlen : n.word.length = w.length := by rw [← hk, List.length_rotate]
    rw [map_smul, univGen, reflect_jet, smul_comm]
    simp only [fieldSign, univOdd, hlen, decide_eq_true_eq]
    rfl

theorem univTrace_comm (w₁ w₂ : List (Fin 3 → ℕ)) :
    univTrace w₁ * univTrace w₂ =
      (if w₁.length % 2 = 1 ∧ w₂.length % 2 = 1 then (-1 : ℂ) else 1) •
        (univTrace w₂ * univTrace w₁) := by
  have h := alg_supercommute (odd := univOdd) (H := 0)
    (a := decide (w₁.length % 2 = 1)) (b := decide (w₂.length % 2 = 1))
    (by simpa [decide_eq_true_eq] using univTrace_reflect w₁)
    (by simpa [decide_eq_true_eq] using univTrace_reflect w₂)
  simpa [decide_eq_true_eq] using h

/-- The product of the traces along the cycles of the permutation `σ`, in which the letter `r` is `∂^{q_r} A`. -/
def univPermTrace (p : ℕ) (σ : Equiv.Perm (Fin p)) (q : Fin p → (Fin 3 → ℕ)) : UnivAlg :=
  ((cyclesOf σ).map fun c => univTrace (c.map q)).prod

/-- The polynomials in the closed fields as elements of the universal algebra. -/
def closedToUniv : Alg (bcovOdd (glSuper 0)) 3 →ₐ[ℂ] UnivAlg :=
  Operator.lift (bcovOdd (glSuper 0))
    (fun i p =>
      match i with
      | .closed I k => univGen (.closed I k p)
      | .openF a => (glSuper_zero_index_empty a).elim)
    (by
      intro i j p q
      cases i with
      | openF a => exact (glSuper_zero_index_empty a).elim
      | closed I k =>
        cases j with
        | openF b => exact (glSuper_zero_index_empty b).elim
        | closed J l =>
          exact commute univOdd (.closed I k p) (.closed J l q) Fin.elim0 Fin.elim0)

theorem closedToUniv_jet (I : Finset (Fin 3)) (k : ℕ) (p : Fin 3 → ℕ) :
    closedToUniv (jet (bcovOdd (glSuper 0)) (.closed I k) p) = univGen (.closed I k p) := by
  unfold closedToUniv; exact Operator.lift_jet _ _ _ (BCOVField.closed I k) p

theorem closedToUniv_reflect (c : Alg (bcovOdd (glSuper 0)) 3) :
    reflectFields univOdd 0 (closedToUniv c) = closedToUniv (reflectFields (bcovOdd (glSuper 0)) 3 c) := by
  induction c using Operator.induction (bcovOdd (glSuper 0)) with
  | c z => simp [AlgHom.commutes]
  | j i p =>
    cases i with
    | openF a => exact (glSuper_zero_index_empty a).elim
    | closed I k =>
      rw [closedToUniv_jet, reflect_jet, map_smul, closedToUniv_jet]
      change reflectFields univOdd 0 (jet univOdd (.closed I k p) Fin.elim0) = _
      rw [reflect_jet]
      simp [univGen, fieldSign, univOdd, bcovOdd]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- **The evaluation at the rank** `K`: the homomorphism from the universal algebra to the polynomials in the fields for `gl(K|K)`. -/
def evalUnivAlg (K : ℕ) : UnivAlg →ₐ[ℂ] Alg (bcovOdd (glSuper K)) 3 :=
  Operator.lift univOdd
    (fun g _ =>
      match g with
      | .closed I k p => jet (bcovOdd (glSuper K)) (.closed I k) p
      | .trace n => evalTraceAlgFun (glSuper K) n.word)
    (by
      intro g₁ g₂ _ _
      have hpar : ∀ g : UnivGen,
          reflectFields (bcovOdd (glSuper K)) 3
            (match g with
              | .closed I k p => jet (bcovOdd (glSuper K)) (.closed I k) p
              | .trace n => evalTraceAlgFun (glSuper K) n.word) =
          (if univOdd g = true then (-1 : ℂ) else 1) •
            (match g with
              | .closed I k p => jet (bcovOdd (glSuper K)) (.closed I k) p
              | .trace n => evalTraceAlgFun (glSuper K) n.word) := by
        intro g; cases g with
        | closed I k p =>
          rw [reflect_jet]; simp [fieldSign, bcovOdd, univOdd]
        | trace n =>
          simpa [univOdd] using evalTraceAlgFun_reflect (glSuper K) n.word
      have hcomm := alg_supercommute (odd := bcovOdd (glSuper K)) (H := 3)
        (a := univOdd g₁) (b := univOdd g₂) (hpar g₁) (hpar g₂)
      simpa [exchange] using hcomm)

theorem evalUnivAlg_closed (K : ℕ) (I : Finset (Fin 3)) (k : ℕ) (p : Fin 3 → ℕ) :
    evalUnivAlg K (univGen (.closed I k p)) = jet (bcovOdd (glSuper K)) (.closed I k) p := by
  unfold evalUnivAlg univGen; exact Operator.lift_jet _ _ _ (UnivGen.closed I k p) Fin.elim0

theorem evalUnivAlg_trace (K : ℕ) (n : Necklace) :
    evalUnivAlg K (univGen (.trace n)) = evalTraceAlgFun (glSuper K) n.word := by
  unfold evalUnivAlg univGen; exact Operator.lift_jet _ _ _ (UnivGen.trace n) Fin.elim0

theorem evalUnivAlg_univTrace (K : ℕ) (w : List (Fin 3 → ℕ)) :
    evalUnivAlg K (univTrace w) = evalTraceAlgFun (glSuper K) w := by
  unfold univTrace
  cases h : wordToNecklace w with
  | none =>
    rw [map_zero, evalTraceAlgFun_eq_zero_of_isCyclicZero (glSuper K)
      ((wordToNecklace_eq_none_iff w).mp h)]
  | some cn =>
    rcases cn with ⟨c, n⟩
    rw [map_smul, evalUnivAlg_trace, evalTraceAlgFun_eq_of_wordToNecklace_some (glSuper K) h]

theorem evalUnivAlg_univPermTrace (K p : ℕ) (σ : Equiv.Perm (Fin p)) (q : Fin p → (Fin 3 → ℕ)) :
    evalUnivAlg K (univPermTrace p σ q) = permTraceAlg K p σ q := by
  unfold univPermTrace permTraceAlg
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, evalUnivAlg_univTrace]

theorem evalUnivAlg_closedToUniv (K : ℕ) (c : Alg (bcovOdd (glSuper 0)) 3) :
    evalUnivAlg K (closedToUniv c) = closedEmbed K c := by
  induction c using Operator.induction (bcovOdd (glSuper 0)) with
  | c z => simp [AlgHom.commutes]
  | j i p =>
    cases i with
    | openF a => exact (glSuper_zero_index_empty a).elim
    | closed I k => simp [closedToUniv_jet, evalUnivAlg_closed, closedEmbed, Operator.lift_jet]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem evalUnivAlg_reflect (K : ℕ) (x : UnivAlg) :
    evalUnivAlg K (reflectFields univOdd 0 x) =
      reflectFields (bcovOdd (glSuper K)) 3 (evalUnivAlg K x) := by
  induction x using Operator.induction univOdd with
  | c z => simp [AlgHom.commutes]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    rw [reflect_jet, map_smul]
    cases g with
    | closed I k p =>
      change _ • evalUnivAlg K (univGen (.closed I k p)) =
        reflectFields (bcovOdd (glSuper K)) 3 (evalUnivAlg K (univGen (.closed I k p)))
      rw [evalUnivAlg_closed, reflect_jet]
      simp [fieldSign, univOdd, bcovOdd]
    | trace n =>
      change _ • evalUnivAlg K (univGen (.trace n)) =
        reflectFields (bcovOdd (glSuper K)) 3 (evalUnivAlg K (univGen (.trace n)))
      rw [evalUnivAlg_trace, evalTraceAlgFun_reflect]
      simp [fieldSign, univOdd]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

theorem constant_evalUnivAlg (K : ℕ) (x : UnivAlg) :
    constant (bcovOdd (glSuper K)) 3 (evalUnivAlg K x) = constant univOdd 0 x := by
  induction x using Operator.induction univOdd with
  | c z => simp [AlgHom.commutes]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    rw [constant_jet]
    cases g with
    | closed I k p =>
      change constant (bcovOdd (glSuper K)) 3 (evalUnivAlg K (univGen (.closed I k p))) = 0
      rw [evalUnivAlg_closed, constant_jet]
    | trace n =>
      change constant (bcovOdd (glSuper K)) 3 (evalUnivAlg K (univGen (.trace n))) = 0
      rw [evalUnivAlg_trace, evalTraceAlgFun_constant]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem glRestrictAlg_evalUnivAlg (K m : ℕ) (x : UnivAlg) :
    glRestrictAlg K m (evalUnivAlg (K + m) x) = evalUnivAlg K x := by
  induction x using Operator.induction univOdd with
  | c z => simp [AlgHom.commutes]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    cases g with
    | closed I k p =>
      change glRestrictAlg K m (evalUnivAlg (K + m) (univGen (.closed I k p))) =
        evalUnivAlg K (univGen (.closed I k p))
      rw [evalUnivAlg_closed, evalUnivAlg_closed]
      simp [glRestrictAlg, Operator.lift_jet]
    | trace n =>
      change glRestrictAlg K m (evalUnivAlg (K + m) (univGen (.trace n))) =
        evalUnivAlg K (univGen (.trace n))
      rw [evalUnivAlg_trace, evalUnivAlg_trace, glRestrictAlg_evalTraceAlgFun]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-! ### Derivatives and local functionals -/

/-- **The derivative** `∂_a` of the universal algebra: the even derivation which adds `e_a` to the multi-index of a closed field, and to
the letters of a trace one after the other. -/
def derivUniv (a : Fin 3) : UnivAlg →ₗ[ℂ] UnivAlg :=
  superDerivAlg (odd := univOdd) (H := 0) (isOdd := false)
    (fun g _ =>
      match g with
      | .closed I k p => univGen (.closed I k (p + Pi.single a 1))
      | .trace n =>
        ∑ t : Fin n.word.length, univTrace (n.word.set t.val (n.word[t] + Pi.single a 1)))
    (by
      intro g _
      cases g with
      | closed I k p =>
        simp [univGen, reflect_jet, fieldSign, univOdd]
      | trace n =>
        simp only [Bool.false_eq_true, ↓reduceIte, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [univTrace_reflect, List.length_set]
        simp [fieldSign, univOdd])

theorem derivUniv_scalar (a : Fin 3) (z : ℂ) :
    derivUniv a (algebraMap ℂ UnivAlg z) = 0 := by
  unfold derivUniv; exact superDerivAlg_scalar false _ _ z

theorem derivUniv_mul (a : Fin 3) (x y : UnivAlg) :
    derivUniv a (x * y) = derivUniv a x * y + x * derivUniv a y := by
  unfold derivUniv
  simpa [parityTwist] using superDerivAlg_mul (odd := univOdd) (H := 0) false _ _ x y

theorem derivUniv_closed (a : Fin 3) (I : Finset (Fin 3)) (k : ℕ) (p : Fin 3 → ℕ) :
    derivUniv a (univGen (.closed I k p)) = univGen (.closed I k (p + Pi.single a 1)) := by
  unfold derivUniv univGen; exact superDerivAlg_jet false _ _ (UnivGen.closed I k p) Fin.elim0

theorem derivUniv_trace (a : Fin 3) (n : Necklace) :
    derivUniv a (univGen (.trace n)) =
      ∑ t : Fin n.word.length, univTrace (n.word.set t.val (n.word[t] + Pi.single a 1)) := by
  unfold derivUniv univGen; exact superDerivAlg_jet false _ _ (UnivGen.trace n) Fin.elim0

theorem derivUniv_univTrace (a : Fin 3) (w : List (Fin 3 → ℕ)) :
    derivUniv a (univTrace w) =
      ∑ t : Fin w.length, univTrace (w.set t.val (w[t] + Pi.single a 1)) := by
  have hsum_congr : ∀ {L₁ L₂ : List (Fin 3 → ℕ)}, L₁ = L₂ →
      (∑ t : Fin L₁.length, univTrace (L₁.set t.val (L₁[t] + Pi.single a 1))) =
        ∑ t : Fin L₂.length, univTrace (L₂.set t.val (L₂[t] + Pi.single a 1)) := by
    rintro L _ rfl; rfl
  have hset_rot : ∀ (L : List (Fin 3 → ℕ)) (k : ℕ) (t : Fin L.length),
      (L.set t.val (L[t] + Pi.single a 1)).rotate k =
        (L.rotate k).set ((t.val + (L.length - k % L.length)) % L.length)
          ((L.rotate k)[(t.val + (L.length - k % L.length)) % L.length]'(by
            rw [List.length_rotate]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)) + Pi.single a 1) := by
    intro L k t
    have hpos : 0 < L.length := Nat.zero_lt_of_lt t.isLt
    have hklt : k % L.length < L.length := Nat.mod_lt k hpos
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_rotate, List.length_set] at hi1 hi2
      rw [List.getElem_rotate, List.getElem_set]
      simp only [List.length_set]
      rw [List.getElem_set]
      have hiff : (i + k) % L.length = t.val ↔
          (t.val + (L.length - k % L.length)) % L.length = i := by
        have h1 : k = L.length * (k / L.length) + k % L.length := (Nat.div_add_mod k L.length).symm
        constructor
        · intro heq
          have h2 : (i + k % L.length) % L.length = t.val := by
            rw [← heq, Nat.add_mod, Nat.add_mod i k, Nat.mod_mod]
          have h3 : (t.val + (L.length - k % L.length)) % L.length =
              ((i + k % L.length) + (L.length - k % L.length)) % L.length := by
            rw [← h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h3]
          have h4 : (i + k % L.length) + (L.length - k % L.length) = i + L.length := by omega
          rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt hi1]
        · intro heq
          have h3 : (i + k % L.length) % L.length =
              ((t.val + (L.length - k % L.length)) + k % L.length) % L.length := by
            rw [← heq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h4 : t.val + (L.length - k % L.length) + k % L.length = t.val + L.length := by omega
          rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt] at h3
          rw [Nat.add_mod, ← Nat.mod_mod k L.length, ← Nat.add_mod, h3]
      by_cases hcond : (i + k) % L.length = t.val
      · have hcond' := hiff.mp hcond
        have hcond_symm : t.val = (i + k) % L.length := hcond.symm
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_symm),
          ite_eq_left_of_eq_true _ _ (eq_true hcond')]
        show L[t.val] + Pi.single a 1 = _ + Pi.single a 1
        congr 1
        rw [List.getElem_rotate]
        congr 1
        rw [hcond', hcond]
      · have hcond' : ¬((t.val + (L.length - k % L.length)) % L.length = i) :=
          fun h => hcond (hiff.mpr h)
        have hcond_symm : ¬(t.val = (i + k) % L.length) := fun h => hcond h.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond_symm),
          ite_eq_right_of_eq_false _ _ (eq_false hcond'), List.getElem_rotate]
  have hsum_rot : ∀ (L : List (Fin 3 → ℕ)) (k : ℕ),
      (∑ t : Fin (L.rotate k).length,
        univTrace ((L.rotate k).set t.val ((L.rotate k)[t] + Pi.single a 1))) =
      rotSign L.length k •
        ∑ t : Fin L.length, univTrace (L.set t.val (L[t] + Pi.single a 1)) := by
    intro L k
    by_cases hL : L = []
    · subst hL; simp
    · have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
      have hklt : k % L.length < L.length := Nat.mod_lt k hpos
      let e : Fin L.length ≃ Fin (L.rotate k).length :=
        { toFun := fun t => ⟨(t.val + (L.length - k % L.length)) % L.length, by
            rw [List.length_rotate]; exact Nat.mod_lt _ hpos⟩
          invFun := fun s => ⟨(s.val + k % L.length) % L.length, Nat.mod_lt _ hpos⟩
          left_inv := fun t => by
            apply Fin.ext; dsimp only
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h4 : t.val + (L.length - k % L.length) + k % L.length = t.val + L.length := by omega
            rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
          right_inv := fun s => by
            apply Fin.ext; dsimp only
            have hslt : s.val < L.length := by simpa [List.length_rotate] using s.isLt
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h4 : s.val + k % L.length + (L.length - k % L.length) = s.val + L.length := by omega
            rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt hslt] }
      rw [Finset.smul_sum]
      symm
      refine Fintype.sum_equiv e _ _ fun t => ?_
      have hr := univTrace_rotate (L.set t.val (L[t] + Pi.single a 1)) k
      rw [List.length_set] at hr
      rw [← hr, hset_rot L k t]
      rfl
  by_cases hcz : IsCyclicZero w
  · rw [show univTrace w = 0 by simp [univTrace, (wordToNecklace_eq_none_iff w).mpr hcz], map_zero]
    rcases hcz with rfl | ⟨k, hrot, hodd⟩
    · simp
    · have hsum := hsum_rot w k.val
      rw [hsum_congr hrot] at hsum
      have hsgn : rotSign w.length k.val = -1 := by simp [rotSign, hodd]
      rw [hsgn, neg_one_smul] at hsum
      set S := ∑ t : Fin w.length, univTrace (w.set t.val (w[t] + Pi.single a 1))
      have h2 : (2 : ℂ) • S = 0 := by
        rw [two_smul]
        calc S + S = S + (-S) := by conv_rhs => rw [← hsum]
          _ = 0 := add_neg_cancel S
      exact ((smul_eq_zero.mp h2).resolve_left (by norm_num)).symm
  · rcases exists_necklace_of_not_isCyclicZero hcz with ⟨n, k, hk⟩
    have hw : wordToNecklace w = some (rotSign w.length k.val, n) :=
      (wordToNecklace_eq_some_iff w _ n).mpr ⟨k.val, hk, rfl⟩
    have hsum := hsum_rot w k.val
    rw [hsum_congr hk] at hsum
    rw [show univTrace w = rotSign w.length k.val • univGen (.trace n) by simp [univTrace, hw],
      map_smul, derivUniv_trace, hsum, smul_smul, rotSign_mul_self, one_smul]

theorem evalMatWordFun_deriv (A : TracedSuperAlg) (a : Fin 3) (w : List (Fin 3 → ℕ)) :
    ∀ idx : A.Index,
      (derivatives (bcovOdd A) 3).D a (evalMatWordFun A w idx) =
        ∑ t : Fin w.length, evalMatWordFun A (w.set t.val (w[t] + Pi.single a 1)) idx := by
  induction w with
  | nil => intro idx; simp [evalMatWordFun]
  | cons q rest ih =>
    cases rest with
    | nil =>
      intro idx
      simp [evalMatWordFun, step]
    | cons q' tail =>
      intro idx
      have hleib_mat : ∀ (M N : MatAlg A) (i : A.Index),
          (derivatives (bcovOdd A) 3).D a (matMul A M N i) =
            matMul A (matDeriv A a M) N i + matMul A M (matDeriv A a N) i := fun M N i =>
        congrFun (matDeriv_matMul A a M N) i
      change (derivatives (bcovOdd A) 3).D a
        (matMul A (evalMatWordFun A [q]) (evalMatWordFun A (q' :: tail)) idx) =
        ∑ t : Fin ((q' :: tail).length + 1),
          evalMatWordFun A ((q :: q' :: tail).set t.val ((q :: q' :: tail)[t] + Pi.single a 1)) idx
      rw [hleib_mat, Fin.sum_univ_succ]
      congr 1
      · have hm1 : matDeriv A a (evalMatWordFun A [q]) = evalMatWordFun A [q + Pi.single a 1] := by
          funext b; simp [matDeriv, evalMatWordFun, step]
        rw [hm1]; rfl
      · have hrest : matDeriv A a (evalMatWordFun A (q' :: tail)) =
            fun b => ∑ t : Fin (q' :: tail).length,
              evalMatWordFun A ((q' :: tail).set t.val ((q' :: tail)[t] + Pi.single a 1)) b := by
          funext b; exact ih b
        rw [hrest]
        unfold matMul
        simp_rw [Finset.mul_sum, Finset.smul_sum]
        trans ∑ b : A.Index, ∑ t : Fin (q' :: tail).length, ∑ c : A.Index,
            (A.basis.repr (A.basis b * A.basis c) idx) •
              (matAct A c (evalMatWordFun A [q] b) *
                evalMatWordFun A ((q' :: tail).set t.val ((q' :: tail)[t] + Pi.single a 1)) c)
        · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hcons_set : ((q :: q' :: tail).set t.succ.val
              ((q :: q' :: tail)[t.succ] + Pi.single a 1)) =
              q :: ((q' :: tail).set t.val ((q' :: tail)[t] + Pi.single a 1)) := by
            simp
          rw [hcons_set]
          have hne_set : (q' :: tail).set t.val ((q' :: tail)[t] + Pi.single a 1) ≠ [] := by
            intro hnil
            have := congrArg List.length hnil
            simp at this
          cases hset : (q' :: tail).set t.val ((q' :: tail)[t] + Pi.single a 1) with
          | nil => exact (hne_set hset).elim
          | cons q'' tail'' => rfl

theorem evalTraceAlgFun_deriv (A : TracedSuperAlg) (a : Fin 3) (w : List (Fin 3 → ℕ)) :
    (derivatives (bcovOdd A) 3).D a (evalTraceAlgFun A w) =
      ∑ t : Fin w.length, evalTraceAlgFun A (w.set t.val (w[t] + Pi.single a 1)) := by
  unfold evalTraceAlgFun matStr
  rw [map_sum]
  simp_rw [map_smul, evalMatWordFun_deriv A a w, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem evalUnivAlg_derivUniv (K : ℕ) (a : Fin 3) (x : UnivAlg) :
    evalUnivAlg K (derivUniv a x) = (derivatives (bcovOdd (glSuper K)) 3).D a (evalUnivAlg K x) := by
  induction x using Operator.induction univOdd with
  | c z => rw [derivUniv_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    cases g with
    | closed I k p =>
      change evalUnivAlg K (derivUniv a (univGen (.closed I k p))) =
        (derivatives (bcovOdd (glSuper K)) 3).D a (evalUnivAlg K (univGen (.closed I k p)))
      rw [derivUniv_closed, evalUnivAlg_closed, evalUnivAlg_closed, step]
    | trace n =>
      change evalUnivAlg K (derivUniv a (univGen (.trace n))) =
        (derivatives (bcovOdd (glSuper K)) 3).D a (evalUnivAlg K (univGen (.trace n)))
      rw [derivUniv_trace, map_sum, evalUnivAlg_trace, evalTraceAlgFun_deriv]
      refine Finset.sum_congr rfl fun t _ => evalUnivAlg_univTrace K _
  | mul u v hu hv =>
    rw [derivUniv_mul, map_add, map_mul, map_mul, hu, hv, map_mul, Derivatives.leibniz]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

theorem constant_derivUniv (a : Fin 3) (x : UnivAlg) :
    constant univOdd 0 (derivUniv a x) = 0 := by
  induction x using Operator.induction univOdd with
  | c z => rw [derivUniv_scalar, map_zero]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    cases g with
    | closed I k p =>
      change constant univOdd 0 (derivUniv a (univGen (.closed I k p))) = 0
      rw [derivUniv_closed, univGen, constant_jet]
    | trace n =>
      change constant univOdd 0 (derivUniv a (univGen (.trace n))) = 0
      rw [derivUniv_trace, map_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      unfold univTrace
      cases wordToNecklace _ <;> simp [univGen, constant_jet]
  | mul u v hu hv =>
    rw [derivUniv_mul, map_add, map_mul, map_mul, hu, hv, zero_mul, mul_zero, add_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]

theorem derivUniv_closedToUniv (a : Fin 3) (c : Alg (bcovOdd (glSuper 0)) 3) :
    derivUniv a (closedToUniv c) = closedToUniv ((derivatives (bcovOdd (glSuper 0)) 3).D a c) := by
  induction c using Operator.induction (bcovOdd (glSuper 0)) with
  | c z => rw [AlgHom.commutes, derivUniv_scalar, derivative_scalar, map_zero]
  | j i p =>
    cases i with
    | openF b => exact (glSuper_zero_index_empty b).elim
    | closed I k => rw [closedToUniv_jet, derivUniv_closed, step, closedToUniv_jet]
  | mul u v hu hv =>
    rw [map_mul, derivUniv_mul, hu, hv, Derivatives.leibniz, map_add, map_mul, map_mul]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

/-- The derivative of the elements without constant term. -/
def derivUnivOp (a : Fin 3) : UnivOp →ₗ[ℂ] UnivOp :=
  LinearMap.codRestrict (positive univOdd 0)
    ((derivUniv a).comp (positive univOdd 0).subtype)
    (fun x => constant_derivUniv a x.val)

/-- The total derivatives. -/
def totalsUniv : Submodule ℂ UnivOp :=
  ⨆ a : Fin 3, LinearMap.range (derivUnivOp a)

/-- **The local functionals of the universal algebra**: the elements without constant term modulo total derivatives. -/
abbrev UnivIn := UnivOp ⧸ totalsUniv

/-- The local functional of an element: its constant term is removed, and then its class modulo total derivatives is taken. -/
def algToUnivIn : UnivAlg →ₗ[ℂ] UnivIn :=
  totalsUniv.mkQ.comp (remove univOdd 0)

theorem algToUnivIn_derivUniv (a : Fin 3) (x : UnivAlg) :
    algToUnivIn (derivUniv a x) = 0 := by
  change totalsUniv.mkQ (remove univOdd 0 (derivUniv a x)) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hrm : remove univOdd 0 (derivUniv a x) = derivUnivOp a (remove univOdd 0 x) := by
    apply Subtype.ext
    change (remove univOdd 0 (derivUniv a x)).val = derivUniv a (remove univOdd 0 x).val
    rw [remove_val, remove_val, constant_derivUniv, map_zero, sub_zero, map_sub,
      derivUniv_scalar, sub_zero]
  rw [hrm]
  exact Submodule.mem_iSup_of_mem a ⟨remove univOdd 0 x, rfl⟩

/-- The evaluation of the elements without constant term. -/
def evalUnivOp (K : ℕ) : UnivOp →ₗ[ℂ] Op (bcovOdd (glSuper K)) 3 :=
  LinearMap.codRestrict (positive (bcovOdd (glSuper K)) 3)
    ((evalUnivAlg K).toLinearMap.comp (positive univOdd 0).subtype)
    (fun x => by
      change constant (bcovOdd (glSuper K)) 3 (evalUnivAlg K x.val) = 0
      rw [constant_evalUnivAlg]; exact x.prop)

def evalUnivIn (K : ℕ) : UnivIn →ₗ[ℂ] In (bcovOdd (glSuper K)) 3 :=
  totalsUniv.mapQ (totalsOp (bcovOdd (glSuper K)) 3) (evalUnivOp K) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : evalUnivOp K (derivUnivOp a x) = partialOp (bcovOdd (glSuper K)) a (evalUnivOp K x) := by
      apply Subtype.ext; exact evalUnivAlg_derivUniv K a x.val
    rw [h]
    exact Submodule.mem_iSup_of_mem a ⟨evalUnivOp K x, rfl⟩)

theorem evalUnivIn_algToUnivIn (K : ℕ) (x : UnivAlg) :
    evalUnivIn K (algToUnivIn x) = algToIn (bcovOdd (glSuper K)) 3 (evalUnivAlg K x) := by
  change (totalsOp (bcovOdd (glSuper K)) 3).mkQ (evalUnivOp K (remove univOdd 0 x)) =
    (totalsOp (bcovOdd (glSuper K)) 3).mkQ (remove (bcovOdd (glSuper K)) 3 (evalUnivAlg K x))
  congr 1; apply Subtype.ext
  change evalUnivAlg K (remove univOdd 0 x).val =
    (remove (bcovOdd (glSuper K)) 3 (evalUnivAlg K x)).val
  rw [remove_val, remove_val, map_sub, AlgHom.commutes, constant_evalUnivAlg]

theorem glRestrictIn_evalUnivIn (K m : ℕ) (x : UnivIn) :
    glRestrictIn K m (evalUnivIn (K + m) x) = evalUnivIn K x := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change (totalsOp (bcovOdd (glSuper K)) 3).mkQ (glRestrictOp K m (evalUnivOp (K + m) y)) =
    (totalsOp (bcovOdd (glSuper K)) 3).mkQ (evalUnivOp K y)
  congr 1; apply Subtype.ext
  exact glRestrictAlg_evalUnivAlg K m y.val

/-! ### The number of open letters -/

/-- The number of letters `A`: the length of a trace, and zero for a closed field. -/
def univOpenDegWeight : Jet UnivGen 0 → ℕ
  | (.closed _ _ _, _) => 0
  | (.trace n, _) => n.word.length

/-- The projection to the terms with `p` letters `A`. -/
def univOpenDegProj (p : ℕ) : UnivAlg →ₗ[ℂ] UnivAlg :=
  gradeProjAlg univOdd 0 univOpenDegWeight p

theorem univOpenDegProj_derivUniv (p : ℕ) (a : Fin 3) (x : UnivAlg) :
    univOpenDegProj p (derivUniv a x) = derivUniv a (univOpenDegProj p x) := by
  -- Prove for every `d : ℕ`, `derivUniv a` preserves the `d`-homogeneous subspace.
  have hhomog : ∀ (d : ℕ) (u : UnivAlg),
      univOpenDegProj d u = u → univOpenDegProj d (derivUniv a u) = derivUniv a u := by
    have hmul : ∀ (d₁ d₂ : ℕ) (u v : UnivAlg),
        univOpenDegProj d₁ u = u → univOpenDegProj d₂ v = v →
        univOpenDegProj d₁ (derivUniv a u) = derivUniv a u →
        univOpenDegProj d₂ (derivUniv a v) = derivUniv a v →
        univOpenDegProj (d₁ + d₂) (derivUniv a (u * v)) = derivUniv a (u * v) := by
      intro d₁ d₂ u v hu hv hdu hdv
      unfold univOpenDegProj at hu hv hdu hdv ⊢
      rw [derivUniv_mul, map_add,
        gradeProjAlg_mul_homog univOdd 0 univOpenDegWeight hdu hv,
        gradeProjAlg_mul_homog univOdd 0 univOpenDegWeight hu hdv]
    have hgen : ∀ (g : UnivGen),
        univOpenDegProj (univOpenDegWeight (g, Fin.elim0)) (derivUniv a (univGen g)) =
          derivUniv a (univGen g) := by
      intro g
      cases g with
      | closed I k r =>
        rw [derivUniv_closed]
        exact gradeProjAlg_jet univOdd 0 univOpenDegWeight (.closed I k (r + Pi.single a 1)) Fin.elim0
      | trace n =>
        rw [derivUniv_trace, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        unfold univTrace
        cases h : wordToNecklace (n.word.set t.val (n.word[t] + Pi.single a 1)) with
        | none => simp
        | some cn =>
          rcases cn with ⟨c, n'⟩
          rcases (wordToNecklace_eq_some_iff _ c n').mp h with ⟨r, hr, _⟩
          have hlen : n'.word.length = n.word.length := by
            rw [← hr, List.length_rotate, List.length_set]
          rw [map_smul]
          congr 1
          change univOpenDegProj n.word.length (jet univOdd (.trace n') Fin.elim0) =
            jet univOdd (.trace n') Fin.elim0
          rw [← hlen]
          exact gradeProjAlg_jet univOdd 0 univOpenDegWeight (.trace n') Fin.elim0
    have hmono : ∀ m : SuperMono univOdd 0,
        univOpenDegProj (monoWeight univOdd 0 univOpenDegWeight m) (derivUniv a (monoToAlg univOdd 0 m)) =
          derivUniv a (monoToAlg univOdd 0 m) := by
      intro ⟨e, s⟩
      let _ := evenJetLinearOrder univOdd 0
      let _ := oddJetLinearOrder univOdd 0
      have hpow : ∀ (j : EvenJet univOdd 0) (k : ℕ),
          univOpenDegProj (k • univOpenDegWeight j.1) (jet univOdd j.1.1 j.1.2 ^ k) =
            jet univOdd j.1.1 j.1.2 ^ k ∧
          univOpenDegProj (k • univOpenDegWeight j.1) (derivUniv a (jet univOdd j.1.1 j.1.2 ^ k)) =
            derivUniv a (jet univOdd j.1.1 j.1.2 ^ k) := by
        intro j k
        induction k with
        | zero =>
          simp only [zero_smul, pow_zero]
          exact ⟨gradeProjAlg_one _ _ _, by
            rw [show (1 : UnivAlg) = algebraMap ℂ UnivAlg 1 from (map_one _).symm,
              derivUniv_scalar, map_zero]⟩
        | succ k ih =>
          rw [pow_succ, add_smul, one_smul]
          have hj_g : univOpenDegProj (univOpenDegWeight j.1) (jet univOdd j.1.1 j.1.2) =
              jet univOdd j.1.1 j.1.2 := gradeProjAlg_jet _ _ _ j.1.1 j.1.2
          have hj_dg : univOpenDegProj (univOpenDegWeight j.1) (derivUniv a (jet univOdd j.1.1 j.1.2)) =
              derivUniv a (jet univOdd j.1.1 j.1.2) := by
            rcases j with ⟨⟨g, q⟩, _⟩
            have hq : q = Fin.elim0 := Subsingleton.elim _ _
            subst hq; exact hgen g
          exact ⟨gradeProjAlg_mul_homog _ _ _ ih.1 hj_g, hmul _ _ _ _ ih.1 hj_g ih.2 hj_dg⟩
      have hev : ∀ L : List (EvenJet univOdd 0),
          univOpenDegProj (L.map fun j => e j • univOpenDegWeight j.1).sum
              ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ e j).prod) =
            (L.map fun j => jet univOdd j.1.1 j.1.2 ^ e j).prod ∧
          univOpenDegProj (L.map fun j => e j • univOpenDegWeight j.1).sum
              (derivUniv a ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ e j).prod)) =
            derivUniv a ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ e j).prod) := by
        intro L
        induction L with
        | nil =>
          simp only [List.map_nil, List.sum_nil, List.prod_nil]
          exact ⟨gradeProjAlg_one _ _ _, by
            rw [show (1 : UnivAlg) = algebraMap ℂ UnivAlg 1 from (map_one _).symm,
              derivUniv_scalar, map_zero]⟩
        | cons b l ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
          exact ⟨gradeProjAlg_mul_homog _ _ _ (hpow b (e b)).1 ih.1,
            hmul _ _ _ _ (hpow b (e b)).1 ih.1 (hpow b (e b)).2 ih.2⟩
      have hodd : ∀ L : List (OddJet univOdd 0),
          univOpenDegProj (L.map fun j => univOpenDegWeight j.1).sum
              ((L.map fun j => jet univOdd j.1.1 j.1.2).prod) =
            (L.map fun j => jet univOdd j.1.1 j.1.2).prod ∧
          univOpenDegProj (L.map fun j => univOpenDegWeight j.1).sum
              (derivUniv a ((L.map fun j => jet univOdd j.1.1 j.1.2).prod)) =
            derivUniv a ((L.map fun j => jet univOdd j.1.1 j.1.2).prod) := by
        intro L
        induction L with
        | nil =>
          simp only [List.map_nil, List.sum_nil, List.prod_nil]
          exact ⟨gradeProjAlg_one _ _ _, by
            rw [show (1 : UnivAlg) = algebraMap ℂ UnivAlg 1 from (map_one _).symm,
              derivUniv_scalar, map_zero]⟩
        | cons b l ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
          have hb_g := gradeProjAlg_jet univOdd 0 univOpenDegWeight b.1.1 b.1.2
          have hb_dg : univOpenDegProj (univOpenDegWeight b.1) (derivUniv a (jet univOdd b.1.1 b.1.2)) =
              derivUniv a (jet univOdd b.1.1 b.1.2) := by
            rcases b with ⟨⟨g, q⟩, _⟩
            have hq : q = Fin.elim0 := Subsingleton.elim _ _
            subst hq; exact hgen g
          exact ⟨gradeProjAlg_mul_homog _ _ _ hb_g ih.1, hmul _ _ _ _ hb_g ih.1 hb_dg ih.2⟩
      have hlist_sum : ∀ {α : Type} (L : List α) (_ : L.Nodup) (f : α → ℕ),
          (L.map f).sum = ∑ k ∈ L.toFinset, f k := by
        intro α L hnd f
        induction L with
        | nil => simp
        | cons b l ih =>
          rcases List.nodup_cons.mp hnd with ⟨hb, hl⟩
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (by simpa [List.mem_toFinset] using hb), ih hl]
      have hwe : (List.map (fun j => e j • univOpenDegWeight j.1) (e.support.sort (· ≤ ·))).sum =
          e.sum fun j k => k • univOpenDegWeight j.1 := by
        rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq, Finsupp.sum]
      have hws : (List.map (fun j => univOpenDegWeight j.1) (s.sort (· ≤ ·))).sum =
          ∑ j ∈ s, univOpenDegWeight j.1 := by
        rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq]
      unfold monoToAlg evenAlgProd monoWeight
      have hres := hmul _ _ _ _
        (hev (e.support.sort (· ≤ ·))).1 (hodd (s.sort (· ≤ ·))).1
        (hev (e.support.sort (· ≤ ·))).2 (hodd (s.sort (· ≤ ·))).2
      simpa only [hwe, hws] using hres
    intro d u hu
    have hu_sum : u = ∑ mn ∈ (algToSuperSym univOdd 0 u).toFinsupp.support,
        ((algToSuperSym univOdd 0 u).toFinsupp mn) • monoToAlg univOdd 0 mn := by
      have hinv := (superSymToAlg_algToSuperSym univOdd 0 u).symm
      simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
    have hsupp : ∀ mn ∈ (algToSuperSym univOdd 0 u).toFinsupp.support,
        monoWeight univOdd 0 univOpenDegWeight mn = d := by
      intro mn hmn
      have hc := congrArg (fun z => (algToSuperSym univOdd 0 z).toFinsupp mn) hu
      simp only [univOpenDegProj, gradeProjAlg, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        algToSuperSym_superSymToAlg, gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.filter_apply] at hc
      by_contra hne
      simp only [hne, ↓reduceIte] at hc
      exact Finsupp.mem_support_iff.mp hmn hc.symm
    conv_lhs => rw [hu_sum]
    conv_rhs => rw [hu_sum]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun mn hmn => ?_
    rw [← hsupp mn hmn, hmono mn]
  have hsum := gradeProjAlg_sum_eq univOdd 0 univOpenDegWeight x
  conv_lhs => rw [← hsum]
  rw [map_sum, map_sum]
  by_cases hp : p ∈ (algToSuperSym univOdd 0 x).toFinsupp.support.image
      (monoWeight univOdd 0 univOpenDegWeight)
  · rw [Finset.sum_eq_single p]
    · exact hhomog p _ (gradeProjAlg_idempotent univOdd 0 univOpenDegWeight p x)
    · intro d _ hdp
      have hd := hhomog d _ (gradeProjAlg_idempotent univOdd 0 univOpenDegWeight d x)
      rw [← hd]
      exact gradeProjAlg_of_ne univOdd 0 univOpenDegWeight (Ne.symm hdp) _
    · intro hnot
      exact (hnot (by convert hp)).elim
  · have hpx : univOpenDegProj p x = 0 := by
      apply algToSuperSym_injective univOdd 0
      unfold univOpenDegProj gradeProjAlg
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, algToSuperSym_superSymToAlg, map_zero]
      ext mn
      simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
        SuperSym.toFinsupp_zero, Finsupp.zero_apply]
      by_cases hmn : mn ∈ (algToSuperSym univOdd 0 x).toFinsupp.support
      · have hne : monoWeight univOdd 0 univOpenDegWeight mn ≠ p := fun heq =>
          hp (Finset.mem_image.mpr ⟨mn, hmn, heq⟩)
        simp [hne]
      · simp [Finsupp.notMem_support_iff.mp hmn]
    rw [hpx, map_zero]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdp : d ≠ p := fun heq => hp (by convert (heq ▸ hd))
    have hdd := hhomog d _ (gradeProjAlg_idempotent univOdd 0 univOpenDegWeight d x)
    rw [← hdd]
    exact gradeProjAlg_of_ne univOdd 0 univOpenDegWeight (Ne.symm hdp) _

/-- The projection to `p` letters `A`, for the elements without constant term. -/
def univOpenDegProjOp (p : ℕ) : UnivOp →ₗ[ℂ] UnivOp :=
  gradeProjOp univOdd 0 univOpenDegWeight p

def univOpenDegProjIn (p : ℕ) : UnivIn →ₗ[ℂ] UnivIn :=
  totalsUniv.mapQ totalsUniv (univOpenDegProjOp p) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : univOpenDegProjOp p (derivUnivOp a x) = derivUnivOp a (univOpenDegProjOp p x) := by
      apply Subtype.ext; exact univOpenDegProj_derivUniv p a x.val
    rw [h]
    exact Submodule.mem_iSup_of_mem a ⟨univOpenDegProjOp p x, rfl⟩)

theorem univOpenDegProjIn_algToUnivIn (p : ℕ) (x : UnivAlg) :
    univOpenDegProjIn p (algToUnivIn x) = algToUnivIn (univOpenDegProj p x) := by
  change totalsUniv.mkQ (univOpenDegProjOp p (remove univOdd 0 x)) =
    totalsUniv.mkQ (remove univOdd 0 (univOpenDegProj p x))
  congr 1; apply Subtype.ext
  change univOpenDegProj p (remove univOdd 0 x).val = (remove univOdd 0 (univOpenDegProj p x)).val
  have hrm_c : constant univOdd 0 (univOpenDegProj p (remove univOdd 0 x).val) = 0 :=
    constant_gradeProjAlg univOdd 0 univOpenDegWeight p (remove univOdd 0 x).val (remove univOdd 0 x).prop
  rw [remove_val, map_sub] at hrm_c
  rw [remove_val, remove_val, map_sub]
  by_cases hp : p = 0
  · subst hp
    have h1 : univOpenDegProj 0 (algebraMap ℂ UnivAlg (constant univOdd 0 x)) =
        algebraMap ℂ UnivAlg (constant univOdd 0 x) := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, univOpenDegProj, gradeProjAlg_one]
    rw [h1] at hrm_c ⊢
    rw [map_sub, AlgHom.commutes] at hrm_c
    have hcx : constant univOdd 0 (univOpenDegProj 0 x) = constant univOdd 0 x :=
      sub_eq_zero.mp hrm_c
    rw [hcx]
  · have h1 : univOpenDegProj p (algebraMap ℂ UnivAlg (constant univOdd 0 x)) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
      have h0 := gradeProjAlg_one univOdd 0 univOpenDegWeight
      have hne := gradeProjAlg_of_ne univOdd 0 univOpenDegWeight hp (1 : UnivAlg)
      rw [h0] at hne
      rw [univOpenDegProj, hne, smul_zero]
    rw [h1, sub_zero] at hrm_c ⊢
    rw [hrm_c, map_zero, sub_zero]

/-- The projection to `p` letters `A`, for the local functionals of `gl(K|K)`. -/
def openDegProjIn (K p : ℕ) : In (bcovOdd (glSuper K)) 3 →ₗ[ℂ] In (bcovOdd (glSuper K)) 3 :=
  gradeProjIn (bcovOdd (glSuper K)) 3 (openCount K) p

theorem evalUnivAlg_univOpenDegProj (K p : ℕ) (x : UnivAlg) :
    openDegProj K p (evalUnivAlg K x) = evalUnivAlg K (univOpenDegProj p x) := by
  have htrace_w : ∀ (w : List (Fin 3 → ℕ)),
      openDegProj K w.length (evalTraceAlgFun (glSuper K) w) = evalTraceAlgFun (glSuper K) w := by
    intro w
    have hword : ∀ (L : List (Fin 3 → ℕ)) (a : (glSuper K).Index),
        openDegProj K L.length (evalMatWordFun (glSuper K) L a) = evalMatWordFun (glSuper K) L a := by
      intro L
      induction L with
      | nil => intro a; simp [evalMatWordFun]
      | cons q rest ih =>
        have hj : ∀ a : (glSuper K).Index,
            openDegProj K 1 (jet (bcovOdd (glSuper K)) (.openF a) q) =
              jet (bcovOdd (glSuper K)) (.openF a) q := fun a =>
          gradeProjAlg_jet (bcovOdd (glSuper K)) 3 (fun j => openCount K j.1) (.openF a) q
        cases rest with
        | nil => intro a; simpa [evalMatWordFun] using hj a
        | cons q' tail =>
          intro ⟨i, j⟩
          simp only [List.length_cons, evalMatWordFun, matMul_glSuper_apply, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hact : openDegProj K 1
              (matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q)) =
              matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q) := by
            unfold matAct; split_ifs
            · rw [reflect_jet, map_smul, hj (i, k)]
            · exact hj (i, k)
          have hmul := gradeProjAlg_mul_homog (bcovOdd (glSuper K)) 3 (fun j => openCount K j.1)
            hact (ih (k, j))
          change gradeProjAlg (bcovOdd (glSuper K)) 3 (fun j => openCount K j.1)
              (tail.length + 1 + 1) _ = _
          rw [add_comm (tail.length + 1) 1]
          exact hmul
    unfold evalTraceAlgFun
    rw [matStr_glSuper_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, hword w (i, i)]
  have hmono : ∀ m : SuperMono univOdd 0,
      openDegProj K (monoWeight univOdd 0 univOpenDegWeight m)
          (evalUnivAlg K (monoToAlg univOdd 0 m)) =
        evalUnivAlg K (monoToAlg univOdd 0 m) := by
    intro ⟨e, s⟩
    let _ := evenJetLinearOrder univOdd 0
    let _ := oddJetLinearOrder univOdd 0
    have hgen : ∀ g : UnivGen,
        openDegProj K (univOpenDegWeight (g, Fin.elim0)) (evalUnivAlg K (univGen g)) =
          evalUnivAlg K (univGen g) := by
      intro g; cases g with
      | closed I k r =>
        rw [evalUnivAlg_closed]
        exact gradeProjAlg_jet (bcovOdd (glSuper K)) 3 (fun j => openCount K j.1) (.closed I k) r
      | trace n =>
        rw [evalUnivAlg_trace]; exact htrace_w n.word
    have hpow : ∀ (j : EvenJet univOdd 0) (k : ℕ),
        openDegProj K (k • univOpenDegWeight j.1) (evalUnivAlg K (jet univOdd j.1.1 j.1.2 ^ k)) =
          evalUnivAlg K (jet univOdd j.1.1 j.1.2 ^ k) := by
      intro j k
      induction k with
      | zero => simp [openDegProj, gradeProjAlg_one]
      | succ k ih =>
        rw [pow_succ, map_mul, add_smul, one_smul]
        have hj : openDegProj K (univOpenDegWeight j.1) (evalUnivAlg K (jet univOdd j.1.1 j.1.2)) =
            evalUnivAlg K (jet univOdd j.1.1 j.1.2) := by
          rcases j with ⟨⟨g, q⟩, _⟩
          have hq : q = Fin.elim0 := Subsingleton.elim _ _
          subst hq; exact hgen g
        exact gradeProjAlg_mul_homog _ _ _ ih hj
    have hev : ∀ L : List (EvenJet univOdd 0),
        openDegProj K (L.map fun j => e j • univOpenDegWeight j.1).sum
            (evalUnivAlg K ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ e j).prod)) =
          evalUnivAlg K ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ e j).prod) := by
      intro L
      induction L with
      | nil => simp [openDegProj, gradeProjAlg_one]
      | cons b l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, map_mul]
        exact gradeProjAlg_mul_homog _ _ _ (hpow b (e b)) ih
    have hodd : ∀ L : List (OddJet univOdd 0),
        openDegProj K (L.map fun j => univOpenDegWeight j.1).sum
            (evalUnivAlg K ((L.map fun j => jet univOdd j.1.1 j.1.2).prod)) =
          evalUnivAlg K ((L.map fun j => jet univOdd j.1.1 j.1.2).prod) := by
      intro L
      induction L with
      | nil => simp [openDegProj, gradeProjAlg_one]
      | cons b l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, map_mul]
        have hb : openDegProj K (univOpenDegWeight b.1) (evalUnivAlg K (jet univOdd b.1.1 b.1.2)) =
            evalUnivAlg K (jet univOdd b.1.1 b.1.2) := by
          rcases b with ⟨⟨g, q⟩, _⟩
          have hq : q = Fin.elim0 := Subsingleton.elim _ _
          subst hq; exact hgen g
        exact gradeProjAlg_mul_homog _ _ _ hb ih
    have hlist_sum : ∀ {α : Type} (L : List α) (_ : L.Nodup) (f : α → ℕ),
        (L.map f).sum = ∑ k ∈ L.toFinset, f k := by
      intro α L hnd f
      induction L with
      | nil => simp
      | cons b l ih =>
        rcases List.nodup_cons.mp hnd with ⟨hb, hl⟩
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa [List.mem_toFinset] using hb), ih hl]
    have hwe : (List.map (fun j => e j • univOpenDegWeight j.1) (e.support.sort (· ≤ ·))).sum =
        e.sum fun j k => k • univOpenDegWeight j.1 := by
      rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq, Finsupp.sum]
    have hws : (List.map (fun j => univOpenDegWeight j.1) (s.sort (· ≤ ·))).sum =
        ∑ j ∈ s, univOpenDegWeight j.1 := by
      rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq]
    unfold monoToAlg evenAlgProd monoWeight
    rw [map_mul]
    have hres := gradeProjAlg_mul_homog (bcovOdd (glSuper K)) 3 (fun j => openCount K j.1)
      (hev (e.support.sort (· ≤ ·))) (hodd (s.sort (· ≤ ·)))
    unfold openDegProj
    simpa only [hwe, hws] using hres
  have hx_sum : x = ∑ mn ∈ (algToSuperSym univOdd 0 x).toFinsupp.support,
      ((algToSuperSym univOdd 0 x).toFinsupp mn) • monoToAlg univOdd 0 mn := by
    have hinv := (superSymToAlg_algToSuperSym univOdd 0 x).symm
    simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
  conv_lhs => rw [hx_sum]
  conv_rhs => rw [hx_sum]
  simp only [map_sum, map_smul, univOpenDegProj, gradeProjAlg_monoToAlg]
  refine Finset.sum_congr rfl fun mn _ => ?_
  by_cases hmw : monoWeight univOdd 0 univOpenDegWeight mn = p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hmw), ← hmw, hmono mn]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hmw), map_zero, smul_zero]
    rw [← hmono mn]
    have h0 := gradeProjAlg_of_ne (bcovOdd (glSuper K)) 3 (fun j => openCount K j.1)
      (Ne.symm hmw) (evalUnivAlg K (monoToAlg univOdd 0 mn))
    change _ • gradeProjAlg (bcovOdd (glSuper K)) 3 (fun j => openCount K j.1) p
        (gradeProjAlg (bcovOdd (glSuper K)) 3 (fun j => openCount K j.1)
          (monoWeight univOdd 0 univOpenDegWeight mn) _) = 0
    rw [h0, smul_zero]

theorem evalUnivIn_univOpenDegProjIn (K p : ℕ) (x : UnivIn) :
    openDegProjIn K p (evalUnivIn K x) = evalUnivIn K (univOpenDegProjIn p x) := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change (totalsOp (bcovOdd (glSuper K)) 3).mkQ
      (gradeProjOp (bcovOdd (glSuper K)) 3 (fun j => openCount K j.1) p (evalUnivOp K y)) =
    (totalsOp (bcovOdd (glSuper K)) 3).mkQ (evalUnivOp K (univOpenDegProjOp p y))
  congr 1; apply Subtype.ext
  exact evalUnivAlg_univOpenDegProj K p y.val

end BCOV
end

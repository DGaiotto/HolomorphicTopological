module

public import BCOV.Recursion.Dictionary

/-!
# Contractions of the universal algebra with vector fields

Let `v` be a vector field on `ℂ³` with polynomial coefficients. The contraction of the forms and cyclic words with `v`
(`HTProof.Graded.fieldContraction`) extends to an odd derivation `contraction lam v` of the universal algebra
(`contraction_toUniv`). It maps

* a closed field to a closed field with one more descendant,
* a trace to a trace with one letter less, and, if it has at most three letters, to a closed field without descendants.

It is linear in `v`. With the leading differential `D` the Lie derivative is `lie lam v = D I(v) + I(v) D`. This is **Cartan's formula**: on
the generators it is the Lie derivative of the polynomials (`lie_toUniv`).
-/

@[expose] public section
noncomputable section

namespace BCOV.Recursion

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg
open HTProof.Graded (Cochain form average turn cyclicSpace formDegree Generator generatorSpace PolyField formContraction wordContraction
  wordClass)
open scoped Classical

/-! ### Derivations are determined by their values on the generators -/

theorem univ_induction {P : UnivAlg → Prop} (scalar : ∀ z : ℂ, P (algebraMap ℂ UnivAlg z)) (gen : ∀ g, P (univGen g))
    (mul : ∀ x y, P x → P y → P (x * y)) (add : ∀ x y, P x → P y → P (x + y)) (x : UnivAlg) : P x := by
  induction x using Operator.induction univOdd with
  | c z => exact scalar z
  | j g p => rw [show p = Fin.elim0 from Subsingleton.elim _ _]; exact gen g
  | mul x y hx hy => exact mul x y hx hy
  | add x y hx hy => exact add x y hx hy

/-- Two derivations with the same twist `s` are equal if they agree on the generators. -/
theorem derivation_ext {s : UnivAlg → UnivAlg} {A B : UnivAlg →ₗ[ℂ] UnivAlg} (hA0 : ∀ z : ℂ, A (algebraMap ℂ UnivAlg z) = 0)
    (hB0 : ∀ z : ℂ, B (algebraMap ℂ UnivAlg z) = 0) (hA : ∀ x y, A (x * y) = A x * y + s x * A y)
    (hB : ∀ x y, B (x * y) = B x * y + s x * B y) (h : ∀ g, A (univGen g) = B (univGen g)) : A = B := LinearMap.ext fun x => by
  induction x using univ_induction with
  | scalar z => rw [hA0, hB0]
  | gen g => exact h g
  | mul x y hx hy => rw [hA, hB, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-! ### Cyclic words and necklaces -/

theorem wordMono_turn {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) :
    turn n (wordMono w) = (-1 : ℂ) ^ n • wordMono (w.rotate 1) := by
  rw [← fromMv_toMv (HTProof.Graded.vectors_momentum (HTProof.Graded.turn_vectors (wordMono_mem hw))), toMv_turn hw, map_smul]
  rfl

theorem average_rotate {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) (k : ℕ) :
    average n (wordMono (w.rotate k)) = rotSign (n + 1) k • average n (wordMono w) := by
  induction k with
  | zero => rw [List.rotate_zero, rotSign_zero, one_smul]
  | succ k ih =>
    have h1 : (w.rotate k).length = n + 1 := by rw [List.length_rotate, hw]
    have h2 := HTProof.Graded.average_turn (wordMono_mem h1)
    rw [wordMono_turn h1, map_smul, List.rotate_rotate] at h2
    rw [rotSign_add, rotSign_one, mul_comm, mul_smul, ← ih, ← h2, smul_smul, ← mul_pow]
    norm_num

/-- **The cyclic word of a word** with `n + 1` letters: the mean of its rotations. -/
def cyclicMono (n : ℕ) (w : List (Fin 3 → ℕ)) : Cochain 3 := ((n + 1 : ℕ) : ℂ)⁻¹ • average n (wordMono w)

theorem cyclicMono_mem {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) : cyclicMono n w ∈ cyclicSpace n :=
  Submodule.smul_mem _ _ ⟨HTProof.Graded.average_vectors (wordMono_mem hw), HTProof.Graded.turn_average (wordMono_mem hw)⟩

theorem ofWord_cyclicMono {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) : ofWord n (cyclicMono n w) = univTrace w := by
  rw [cyclicMono, map_smul, ofWord_average (wordMono_mem hw), inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero), ofWord_wordMono hw]

/-- A word is zero as a cyclic word and as a trace, or both are multiples of those of a necklace. -/
theorem cyclicMono_necklace {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) : (cyclicMono n w = 0 ∧ univTrace w = 0) ∨
    ∃ (m : Necklace) (c : ℂ), m.word.length = n + 1 ∧ cyclicMono n w = c • cyclicMono n m.word ∧ univTrace w = c • univGen (.trace m) := by
  by_cases h : IsCyclicZero w
  · left
    have h0 : univTrace w = 0 := by unfold univTrace; rw [(wordToNecklace_eq_none_iff w).mpr h]
    refine ⟨?_, h0⟩
    rcases h with h | ⟨k, hk, hodd⟩
    · rw [h] at hw; simp at hw
    · have h1 := average_rotate hw k.val
      have h2 : rotSign (n + 1) k.val = -1 := by rw [rotSign, ← hw, ite_eq_left hodd]
      rw [hk, h2, neg_one_smul] at h1
      rw [cyclicMono, HTProof.Graded.eq_zero_of_eq_neg h1, smul_zero]
  · right
    obtain ⟨m, ⟨k, hkl⟩, hk⟩ := exists_necklace_of_not_isCyclicZero h
    change w.rotate k = m.word at hk
    refine ⟨m, rotSign (n + 1) k, by rw [← hk, List.length_rotate, hw], ?_, ?_⟩
    · rw [cyclicMono, cyclicMono, ← hk, average_rotate hw, smul_comm, smul_smul (rotSign _ _), rotSign_mul_self, one_smul]
    · rw [← univTrace_necklace, ← hk, univTrace_rotate, hw, smul_smul, rotSign_mul_self, one_smul]

/-! ### The generators as polynomials -/

/-- **Every generator is the element of a polynomial**: of a form, or of a cyclic word. -/
theorem exists_toUniv {lam : ℂ} (hlam : lam ≠ 0) (g : UnivGen) :
    ∃ (γ : Generator) (Z : Cochain 3), Z ∈ generatorSpace γ ∧ toUniv lam γ Z = univGen g := by
  cases g with
  | closed I k p =>
    obtain ⟨Z, hZ, h⟩ := exists_ofForm I p
    refine ⟨.form k, (genFactor I k)⁻¹ • Z, Submodule.smul_mem _ _ hZ, ?_⟩
    rw [toUniv_form, map_smul, h, univGen_closed_eq]
  | trace m =>
    have hm : m.word.length = m.word.length - 1 + 1 := (Nat.sub_add_cancel m.length_pos).symm
    refine ⟨.word (m.word.length - 1), (wordFactor lam (m.word.length - 1))⁻¹ • cyclicMono _ m.word,
      Submodule.smul_mem _ _ (cyclicMono_mem hm), ?_⟩
    rw [map_smul, toUniv_word, inv_smul_smul₀ (wordFactor_ne_zero hlam _), ofWord_cyclicMono hm, univTrace_necklace]

/-! ### Parities -/

theorem reflect_ofWord (n : ℕ) (Z : Cochain 3) : reflectFields univOdd 0 (ofWord n Z) = (-1 : ℂ) ^ (n + 1) • ofWord n Z := by
  have h : (reflectFields univOdd 0).toLinearMap ∘ₗ traceMv n = (-1 : ℂ) ^ (n + 1) • traceMv n :=
    (MvPolynomial.basisMonomials (ℕ × Fin 3) ℂ).ext fun m => by
      rw [LinearMap.comp_apply, LinearMap.smul_apply, traceMv, Module.Basis.constr_basis]
      refine (univTrace_reflect _).trans (congrArg (· • _) ?_)
      rw [readWord, List.length_ofFn]
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with h | h
      · rw [ite_eq_right (by omega), (Nat.even_iff.mpr h).neg_one_pow]
      · rw [ite_eq_left h, (Nat.odd_iff.mpr h).neg_one_pow]
  exact LinearMap.congr_fun h (toMv Z)

theorem reflect_toUniv_form (lam : ℂ) (l : ℕ) {d : ℕ} {Z : Cochain 3} (hZ : HTProof.Graded.IsHomogeneous formDegree (d : ℤ) Z) :
    reflectFields univOdd 0 (toUniv lam (.form l) Z) = -((-1 : ℂ) ^ d • toUniv lam (.form l) Z) := by
  have h := HTProof.Graded.mem_parts.mp (HTProof.Graded.parts_of_formDegree hZ)
  rw [toUniv_form, reflect_toGen, ← ofForm_twist, h, HTProof.Graded.sign_natCast, map_smul, map_smul]

/-! ### The contraction on the polynomials and on the generators -/

/-- **The contraction of the polynomials for a generator**, as an element of the universal algebra. -/
def contractUniv (lam : ℂ) (v : PolyField 3) : Generator → Cochain 3 →ₗ[ℂ] UnivAlg
  | .form l => toUniv lam (.form (l + 1)) ∘ₗ formContraction v
  | .word 0 => toUniv lam (.form 0) ∘ₗ formContraction v ∘ₗ wordClass 0
  | .word (n + 1) => toUniv lam (.form 0) ∘ₗ formContraction v ∘ₗ wordClass (n + 1) + toUniv lam (.word n) ∘ₗ wordContraction n v

/-- **The contraction of a generator** of the universal algebra. -/
def genContraction (lam : ℂ) (v : PolyField 3) : UnivGen → UnivAlg
  | .closed I k p => toGen (k + 1) (closedContraction v ((genFactor I k)⁻¹ • sym I p))
  | .trace m => (wordFactor lam (m.word.length - 1))⁻¹ • contractUniv lam v (.word (m.word.length - 1)) (cyclicMono (m.word.length - 1) m.word)

theorem flip_closedContraction (v : PolyField 3) (x : ClosedSpan) : flip (closedContraction v x) = -closedContraction v (flip x) := by
  have hm (a : Fin 3) (x : ClosedSpan) : flip (delMom a x) = delMom a (flip x) := by
    refine LinearMap.congr_fun (f := flip ∘ₗ delMom a) (g := delMom a ∘ₗ flip) (sym_ext fun I p => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, delMom_sym, map_smul, flip_sym, flip_sym, map_smul, delMom_sym, smul_comm]
  have hf (a : Fin 3) (x : ClosedSpan) : flip (mulForm a x) = -mulForm a (flip x) := by
    refine LinearMap.congr_fun (f := flip ∘ₗ mulForm a) (g := -(mulForm a ∘ₗ flip)) (sym_ext fun I p => ?_) x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, mulForm_sym, flip_sym, map_smul]
    split_ifs with h
    · rw [map_smul, flip_sym, smul_comm, ← neg_smul, ← Finset.card_erase_add_one h, pow_succ (-1 : ℂ) ((I.erase a).card + 1)]
      congr 1
      ring
    · rw [map_zero, smul_zero, neg_zero]
  have hp (f : MvPolynomial (Fin 3) ℂ) (x : ClosedSpan) : flip (delPoly f x) = delPoly f (flip x) :=
    HTProof.Graded.commutingPolynomial_comm delMom_comm delMom_comm hm f x
  simp only [closedContraction_apply, map_sum, hf, hp, Finset.sum_neg_distrib]

theorem reflect_contractUniv_word (lam : ℂ) (v : PolyField 3) {n : ℕ} {Z : Cochain 3} (hZ : Z ∈ cyclicSpace n) :
    reflectFields univOdd 0 (contractUniv lam v (.word n) Z) = (-1 : ℂ) ^ n • contractUniv lam v (.word n) Z := by
  have h1 (n : ℕ) {Z : Cochain 3} (hZ : Z ∈ cyclicSpace n) : reflectFields univOdd 0 (toUniv lam (.form 0) (formContraction v (wordClass n Z))) =
      (-1 : ℂ) ^ n • toUniv lam (.form 0) (formContraction v (wordClass n Z)) := by
    have h2 : HTProof.Graded.IsHomogeneous formDegree ((n + 1 : ℕ) : ℤ) (formContraction v (wordClass n Z)) :=
      ((HTProof.Graded.formContraction_formDegree v).homogeneous (HTProof.Graded.wordClass_homogeneous hZ.1)).cast (by push_cast; ring)
    rw [reflect_toUniv_form lam 0 h2, ← neg_smul, pow_succ, mul_neg_one, neg_neg]
  cases n with
  | zero => exact h1 0 hZ
  | succ n =>
    change reflectFields univOdd 0 (toUniv lam (.form 0) (formContraction v (wordClass (n + 1) Z)) +
      toUniv lam (.word n) (wordContraction n v Z)) = (-1 : ℂ) ^ (n + 1) • (toUniv lam (.form 0) (formContraction v (wordClass (n + 1) Z)) +
        toUniv lam (.word n) (wordContraction n v Z))
    rw [map_add, h1 (n + 1) hZ, smul_add, toUniv_word, map_smul, reflect_ofWord, smul_comm]

theorem reflect_genContraction (lam : ℂ) (v : PolyField 3) (g : UnivGen) :
    reflectFields univOdd 0 (genContraction lam v g) = -fieldSign univOdd g • genContraction lam v g := by
  cases g with
  | closed I k p =>
    change reflectFields univOdd 0 (toGen (k + 1) (closedContraction v _)) = _ • toGen (k + 1) (closedContraction v _)
    rw [reflect_toGen, flip_closedContraction, map_neg, neg_neg, map_smul flip, flip_sym, smul_comm, map_smul, map_smul]
    congr 1
    rw [pow_succ, mul_neg_one]
    unfold fieldSign univOdd
    rcases Nat.mod_two_eq_zero_or_one I.card with h | h
    · rw [(Nat.even_iff.mpr h).neg_one_pow]; simp [h]
    · rw [(Nat.odd_iff.mpr h).neg_one_pow]; simp [h]
  | trace m =>
    have hm : m.word.length = m.word.length - 1 + 1 := (Nat.sub_add_cancel m.length_pos).symm
    change reflectFields univOdd 0 (_ • contractUniv lam v (.word (m.word.length - 1)) _) = _
    rw [map_smul, reflect_contractUniv_word lam v (cyclicMono_mem hm), smul_comm]
    refine congrArg (· • genContraction lam v (.trace m)) ?_
    unfold fieldSign univOdd
    rcases Nat.mod_two_eq_zero_or_one (m.word.length - 1) with h | h
    · rw [(Nat.even_iff.mpr h).neg_one_pow]
      simp [show m.word.length % 2 = 1 by omega]
    · rw [(Nat.odd_iff.mpr h).neg_one_pow]
      simp [show ¬ m.word.length % 2 = 1 by omega]

/-! ### The contraction of the universal algebra -/

/-- **The contraction of the universal algebra** with the vector field `v`, an odd derivation. -/
def contraction (lam : ℂ) (v : PolyField 3) : UnivAlg →ₗ[ℂ] UnivAlg :=
  superDerivAlg (odd := univOdd) (H := 0) true (fun g _ => genContraction lam v g) fun g _ => by
    rw [ite_eq_left rfl]
    exact reflect_genContraction lam v g

theorem contraction_gen (lam : ℂ) (v : PolyField 3) (g : UnivGen) : contraction lam v (univGen g) = genContraction lam v g :=
  superDerivAlg_jet true _ _ g Fin.elim0

theorem contraction_scalar (lam : ℂ) (v : PolyField 3) (z : ℂ) : contraction lam v (algebraMap ℂ UnivAlg z) = 0 :=
  superDerivAlg_scalar true _ _ z

theorem contraction_mul (lam : ℂ) (v : PolyField 3) (x y : UnivAlg) :
    contraction lam v (x * y) = contraction lam v x * y + reflectFields univOdd 0 x * contraction lam v y := by
  unfold contraction
  simpa [parityTwist] using superDerivAlg_mul (odd := univOdd) (H := 0) true _ _ x y

theorem contraction_reflect (lam : ℂ) (v : PolyField 3) (x : UnivAlg) :
    reflectFields univOdd 0 (contraction lam v x) = -contraction lam v (reflectFields univOdd 0 x) := by
  unfold contraction
  simpa using superDerivAlg_reflect (odd := univOdd) (H := 0) true _ _ x

/-- **The contraction of the elements of polynomials**: of forms and of cyclic words. -/
theorem contraction_toUniv {lam : ℂ} (hlam : lam ≠ 0) (v : PolyField 3) (γ : Generator) {Z : Cochain 3} (hZ : Z ∈ generatorSpace γ) :
    contraction lam v (toUniv lam γ Z) = contractUniv lam v γ Z := by
  cases γ with
  | form l =>
    change contraction lam v (toGen l (ofForm Z)) = toGen (l + 1) (ofForm (formContraction v Z))
    rw [ofForm_formContraction]
    generalize ofForm Z = x
    refine LinearMap.congr_fun (f := contraction lam v ∘ₗ toGen l) (g := toGen (l + 1) ∘ₗ closedContraction v) (sym_ext fun I p => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, toGen_sym, map_smul, contraction_gen, genContraction, ← map_smul, ← map_smul,
      smul_inv_smul₀ (genFactor_ne_zero I l)]
  | word n =>
    have h1 : ∀ w : List (Fin 3 → ℕ), w.length = n + 1 →
        contraction lam v (toUniv lam (.word n) (cyclicMono n w)) = contractUniv lam v (.word n) (cyclicMono n w) := fun w hw => by
      rw [toUniv_word, ofWord_cyclicMono hw, map_smul]
      rcases cyclicMono_necklace hw with ⟨h, h'⟩ | ⟨m, c, hm, h, h'⟩
      · rw [h, h', map_zero, map_zero, smul_zero]
      · have hm' : m.word.length - 1 = n := by omega
        rw [h, h', map_smul, map_smul, contraction_gen, genContraction, hm', smul_comm c, smul_inv_smul₀ (wordFactor_ne_zero hlam n)]
    have h2 : Z = ((n + 1 : ℕ) : ℂ)⁻¹ • average n Z := by
      rw [HTProof.Graded.average_of_turn hZ.2, inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero)]
    have h3 := words_ext (A := contraction lam v ∘ₗ toUniv lam (.word n) ∘ₗ (((n + 1 : ℕ) : ℂ)⁻¹ • average n))
      (B := contractUniv lam v (.word n) ∘ₗ (((n + 1 : ℕ) : ℂ)⁻¹ • average n)) (fun w hw => h1 w hw) hZ.1
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h3
    rwa [← h2] at h3

end BCOV.Recursion
end

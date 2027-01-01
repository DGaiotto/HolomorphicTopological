module

public import BCOV.ChernSimonsDifferential
public import HTProof.Contraction.Algebra.GeneratorComplex
public import HTProof.Contraction.Algebra.OperatorPolynomials

/-!
# Traces of words as polynomials in several momenta

The trace `Str (∂^(w_0) A ⋯ ∂^(w_n) A)` is written as the monomial `y_0^(w_0) ⋯ y_n^(w_n)` in the
momenta of the gauge fields.

* `toMv` and `fromMv` compare the polynomials in the momenta inside `Cochain 3` with the commutative
  polynomials. `wordPoly j w` is the monomial of the word `w`, with the momenta `y_j, y_(j+1), …`.
* `ofWord n` maps the polynomials in `y_0, …, y_n` to traces of words with `n + 1` letters. It is
  invariant under the signed rotations (`ofWord_turn`).
* It maps the products of neighbours to the Chern–Simons differential (`univHcsDerivAlg_ofWord`), and
  the product with the total momentum to the derivatives (`derivUniv_ofWord`).
-/

@[expose] public section
noncomputable section

namespace BCOV.Recursion

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg
open HTProof.Graded (Cochain ChainLetter mom form lettersIn even_mul_comm mom_mem turn rotate average merge openD commutingPolynomial
  momentumHom)
open MvPolynomial (X)
open scoped Classical

/-! ### Commutative polynomials in the momenta -/

/-- The polynomials in the components of the momenta `y_j`. -/
abbrev Momenta := MvPolynomial (ℕ × Fin 3) ℂ

theorem mulLeft_mom_comm (x y : ℕ × Fin 3) :
    Commute (LinearMap.mulLeft ℂ (mom (H := 3) x.1 x.2)) (LinearMap.mulLeft ℂ (mom y.1 y.2)) := LinearMap.ext fun Z => by
  change mom x.1 x.2 * (mom y.1 y.2 * Z) = mom y.1 y.2 * (mom x.1 x.2 * Z)
  rw [← mul_assoc, even_mul_comm (mom_mem x.1 x.2), mul_assoc]

/-- A commutative polynomial in the momenta as an element of `Cochain 3`. -/
def fromMv : Momenta →ₗ[ℂ] Cochain 3 := LinearMap.applyₗ 1 ∘ₗ (commutingPolynomial mulLeft_mom_comm).toLinearMap

theorem fromMv_X_mul (x : ℕ × Fin 3) (f : Momenta) : fromMv (X x * f) = mom x.1 x.2 * fromMv f :=
  HTProof.Graded.commutingPolynomial_X_mul mulLeft_mom_comm x f 1

theorem fromMv_C (z : ℂ) : fromMv (MvPolynomial.C z) = z • 1 := HTProof.Graded.commutingPolynomial_C mulLeft_mom_comm z 1

theorem fromMv_one : fromMv 1 = 1 := by rw [← MvPolynomial.C_1, fromMv_C, one_smul]

theorem fromMv_mul (f g : Momenta) : fromMv (f * g) = fromMv f * fromMv g := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [← MvPolynomial.smul_eq_C_mul, map_smul, fromMv_C, smul_mul_assoc, one_mul]
  | add f f' hf hf' => rw [add_mul, map_add, map_add, hf, hf', add_mul]
  | mul_X f x hf => rw [mul_comm f, mul_assoc, fromMv_X_mul, fromMv_X_mul, hf, mul_assoc]

/-- The odd letters are put to zero. -/
def toMv : Cochain 3 →ₐ[ℂ] Momenta :=
  HTProof.Graded.lift (fun
    | .mom j a => X (j, a)
    | .form _ => 0) fun x y => by
      cases x <;> cases y <;> dsimp only
      · change _ = HTProof.Graded.sign (0 * 0) • _
        rw [zero_mul, HTProof.Graded.sign_zero, one_smul, mul_comm]
      all_goals simp

theorem toMv_mom (j : ℕ) (a : Fin 3) : toMv (mom j a) = X (j, a) := HTProof.Graded.lift_var _ _

theorem toMv_form (a : Fin 3) : toMv (form a) = 0 := HTProof.Graded.lift_var _ _

theorem toMv_fromMv (f : Momenta) : toMv (fromMv f) = f := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [fromMv_C, map_smul, map_one, MvPolynomial.smul_eq_C_mul, mul_one]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f x hf => rw [mul_comm, fromMv_X_mul, map_mul, hf, toMv_mom]

theorem fromMv_toMv {Z : Cochain 3} (hZ : Z ∈ lettersIn _ ChainLetter.IsMomentum) : fromMv (toMv Z) = Z := by
  induction hZ using HTProof.Graded.lettersIn_induction with
  | one => rw [map_one, fromMv_one]
  | cons x hx Z _ ih =>
    match x with
    | .mom j a =>
      change fromMv (toMv (mom j a * Z)) = mom j a * Z
      rw [map_mul, toMv_mom, fromMv_X_mul, ih]
    | .form a => exact hx.elim
  | add Y Z _ _ hY hZ => rw [map_add, map_add, hY, hZ]
  | smul z Z _ hZ => rw [map_smul, map_smul, hZ]

theorem toMv_momentumHom {f : ℕ → Fin 3 → Cochain 3} (hf : ∀ j a, f j a ∈ HTProof.Graded.parts _ 0) (Z : Cochain 3) :
    toMv (momentumHom f hf Z) = MvPolynomial.aeval (fun x : ℕ × Fin 3 => toMv (f x.1 x.2)) (toMv Z) := by
  refine AlgHom.congr_fun (φ₁ := toMv.comp (momentumHom f hf))
    (φ₂ := (MvPolynomial.aeval fun x : ℕ × Fin 3 => toMv (f x.1 x.2)).comp toMv) (HTProof.Graded.algHom_ext fun x => ?_) Z
  match x with
  | .mom j a =>
    change toMv (momentumHom f hf (mom j a)) = MvPolynomial.aeval _ (toMv (mom j a))
    rw [HTProof.Graded.momentumHom_mom, toMv_mom, MvPolynomial.aeval_X]
  | .form a =>
    change toMv (momentumHom f hf (form a)) = MvPolynomial.aeval _ (toMv (form a))
    rw [HTProof.Graded.momentumHom_form, toMv_form, map_zero]

/-! ### Monomials of words -/

/-- The monomial `y_j^q`. -/
def letterPoly (j : ℕ) (q : Fin 3 → ℕ) : Momenta := ∏ a, X (j, a) ^ q a

theorem letterPoly_zero (j : ℕ) : letterPoly j 0 = 1 := by simp [letterPoly]

theorem X_mul_letterPoly (j : ℕ) (a : Fin 3) (q : Fin 3 → ℕ) : X (j, a) * letterPoly j q = letterPoly j (q + Pi.single a 1) := by
  unfold letterPoly
  have h1 (r : Fin 3 → ℕ) : ∏ b, (X (j, b) : Momenta) ^ r b = X (j, a) ^ r a * ∏ b ∈ Finset.univ.erase a, X (j, b) ^ r b :=
    (Finset.mul_prod_erase Finset.univ (fun b => (X (j, b) : Momenta) ^ r b) (Finset.mem_univ a)).symm
  rw [h1, h1, ← mul_assoc, Pi.add_apply, Pi.single_eq_same, pow_succ']
  congr 1
  exact Finset.prod_congr rfl fun b hb => by rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hb), add_zero]

/-- **The monomial of a word**, with the momenta `y_j, y_(j+1), …` of its letters. -/
def wordPoly : ℕ → List (Fin 3 → ℕ) → Momenta
  | _, [] => 1
  | j, q :: w => letterPoly j q * wordPoly (j + 1) w

theorem wordPoly_append (j : ℕ) (u v : List (Fin 3 → ℕ)) : wordPoly j (u ++ v) = wordPoly j u * wordPoly (j + u.length) v := by
  induction u generalizing j with
  | nil => simp [wordPoly]
  | cons q u ih =>
    rw [List.cons_append, wordPoly, ih, wordPoly, mul_assoc, List.length_cons, show j + 1 + u.length = j + (u.length + 1) by omega]

theorem wordPoly_replicate (j n : ℕ) : wordPoly j (List.replicate n 0) = 1 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, wordPoly, ih, letterPoly_zero, one_mul]

/-- The product with a component of the momentum of a letter. -/
theorem X_mul_wordPoly (j : ℕ) (w : List (Fin 3 → ℕ)) (t : Fin w.length) (a : Fin 3) :
    X (j + t, a) * wordPoly j w = wordPoly j (w.set t (w[t] + Pi.single a 1)) := by
  induction w generalizing j with
  | nil => exact t.elim0
  | cons q w ih =>
    cases t using Fin.cases with
    | zero =>
      change X (j + 0, a) * (letterPoly j q * wordPoly (j + 1) w) = letterPoly j (q + Pi.single a 1) * wordPoly (j + 1) w
      rw [← mul_assoc, add_zero, X_mul_letterPoly]
    | succ t =>
      change X (j + (t + 1), a) * (letterPoly j q * wordPoly (j + 1) w) =
        letterPoly j q * wordPoly (j + 1) (w.set t (w[t] + Pi.single a 1))
      rw [← ih (j + 1) t, mul_left_comm, show j + ((t : ℕ) + 1) = j + 1 + t by omega]

/-- The exponents of the monomial of a word. -/
def wordExponents : ℕ → List (Fin 3 → ℕ) → (ℕ × Fin 3 →₀ ℕ)
  | _, [] => 0
  | j, q :: w => ∑ a, Finsupp.single (j, a) (q a) + wordExponents (j + 1) w

theorem wordPoly_eq_monomial (j : ℕ) (w : List (Fin 3 → ℕ)) : wordPoly j w = MvPolynomial.monomial (wordExponents j w) 1 := by
  induction w generalizing j with
  | nil => rfl
  | cons q w ih =>
    rw [wordPoly, wordExponents, ih, letterPoly, ← one_mul (1 : ℂ), ← MvPolynomial.monomial_mul_monomial, one_mul]
    congr 1
    rw [MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun a _ => MvPolynomial.X_pow_eq_monomial

theorem wordExponents_lt (j : ℕ) (w : List (Fin 3 → ℕ)) {k : ℕ} (h : k < j) (a : Fin 3) : wordExponents j w (k, a) = 0 := by
  induction w generalizing j with
  | nil => rfl
  | cons q w ih =>
    rw [wordExponents, Finsupp.add_apply, ih (j + 1) (by omega), add_zero, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (by simp; omega)

theorem wordExponents_apply (j : ℕ) (w : List (Fin 3 → ℕ)) (t : Fin w.length) (a : Fin 3) : wordExponents j w (j + t, a) = w[t] a := by
  induction w generalizing j with
  | nil => exact t.elim0
  | cons q w ih =>
    rw [wordExponents, Finsupp.add_apply, Finsupp.finsetSum_apply]
    cases t using Fin.cases with
    | zero =>
      change ∑ b, (Finsupp.single (j, b) (q b)) (j + 0, a) + wordExponents (j + 1) w (j + 0, a) = q a
      rw [add_zero, wordExponents_lt (j + 1) w (Nat.lt_succ_self j), add_zero, Finset.sum_eq_single a]
      · rw [Finsupp.single_eq_same]
      · intro b _ hb
        exact Finsupp.single_eq_of_ne (by simpa using Ne.symm hb)
      · exact fun h => (h (Finset.mem_univ a)).elim
    | succ t =>
      change ∑ b, (Finsupp.single (j, b) (q b)) (j + (t + 1), a) + wordExponents (j + 1) w (j + (t + 1), a) = w[t] a
      rw [Finset.sum_eq_zero, zero_add, show j + ((t : ℕ) + 1) = j + 1 + t by omega, ih]
      intro b _
      exact Finsupp.single_eq_of_ne (by simp)

/-! ### Traces -/

/-- The word with `n + 1` letters of some exponents. -/
def readWord (n : ℕ) (m : ℕ × Fin 3 →₀ ℕ) : List (Fin 3 → ℕ) := List.ofFn fun i : Fin (n + 1) => fun a => m (i, a)

theorem readWord_wordExponents {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) : readWord n (wordExponents 0 w) = w := by
  refine List.ext_getElem (by rw [readWord, List.length_ofFn, hw]) fun i h1 h2 => ?_
  have h3 : (readWord n (wordExponents 0 w))[i] = fun a => wordExponents 0 w (i, a) := by simp only [readWord, List.getElem_ofFn]
  rw [h3]
  funext a
  have h := wordExponents_apply 0 w ⟨i, h2⟩ a
  rw [zero_add] at h
  exact h

/-- The trace of the word with `n + 1` letters of a monomial. -/
def traceMv (n : ℕ) : Momenta →ₗ[ℂ] UnivAlg := (MvPolynomial.basisMonomials (ℕ × Fin 3) ℂ).constr ℂ fun m => univTrace (readWord n m)

theorem traceMv_wordPoly {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) : traceMv n (wordPoly 0 w) = univTrace w := by
  have h := (MvPolynomial.basisMonomials (ℕ × Fin 3) ℂ).constr_basis ℂ (fun m => univTrace (readWord n m)) (wordExponents 0 w)
  rw [MvPolynomial.coe_basisMonomials] at h
  rw [wordPoly_eq_monomial]
  exact h.trans (by rw [readWord_wordExponents hw])

/-- **The traces of words with `n + 1` letters**, for polynomials in the momenta `y_0, …, y_n`. -/
def ofWord (n : ℕ) : Cochain 3 →ₗ[ℂ] UnivAlg := traceMv n ∘ₗ toMv.toLinearMap

theorem ofWord_apply (n : ℕ) (Z : Cochain 3) : ofWord n Z = traceMv n (toMv Z) := rfl

/-- The monomial of a word as an element of `Cochain 3`. -/
def wordMono (w : List (Fin 3 → ℕ)) : Cochain 3 := fromMv (wordPoly 0 w)

theorem toMv_wordMono (w : List (Fin 3 → ℕ)) : toMv (wordMono w) = wordPoly 0 w := toMv_fromMv _

theorem ofWord_wordMono {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) : ofWord n (wordMono w) = univTrace w := by
  rw [ofWord_apply, toMv_wordMono, traceMv_wordPoly hw]

theorem fromMv_wordPoly_mem {m : ℕ} (j : ℕ) (w : List (Fin 3 → ℕ)) (h : j + w.length ≤ m) :
    fromMv (wordPoly j w) ∈ lettersIn _ (ChainLetter.VectorsUpto (H := 3) m) := by
  induction w generalizing j with
  | nil => rw [wordPoly, fromMv_one]; exact Subalgebra.one_mem _
  | cons q w ih =>
    rw [List.length_cons] at h
    rw [wordPoly, fromMv_mul]
    refine Subalgebra.mul_mem _ ?_ (ih (j + 1) (by omega))
    have h1 (a : Fin 3) (k : ℕ) : fromMv (X (j, a) ^ k) ∈ lettersIn _ (ChainLetter.VectorsUpto (H := 3) m) := by
      induction k with
      | zero => rw [pow_zero, fromMv_one]; exact Subalgebra.one_mem _
      | succ k ih => rw [pow_succ', fromMv_X_mul]; exact Subalgebra.mul_mem _ (HTProof.Graded.mom_vectors (by omega) a) ih
    rw [letterPoly, Fin.prod_univ_three, fromMv_mul, fromMv_mul]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (h1 0 _) (h1 1 _)) (h1 2 _)

theorem wordMono_mem {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) :
    wordMono w ∈ lettersIn _ (ChainLetter.VectorsUpto (H := 3) (n + 1)) := fromMv_wordPoly_mem 0 w (by omega)

/-- **Linear maps which agree on the monomials of words** with `n + 1` letters agree on all polynomials in `y_0, …, y_n`. -/
theorem words_ext {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ} {A B : Cochain 3 →ₗ[ℂ] M}
    (h : ∀ w : List (Fin 3 → ℕ), w.length = n + 1 → A (wordMono w) = B (wordMono w)) {Z : Cochain 3}
    (hZ : Z ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) : A Z = B Z := by
  let N : Submodule ℂ Momenta := Submodule.span ℂ {f | ∃ w : List (Fin 3 → ℕ), w.length = n + 1 ∧ f = wordPoly 0 w}
  have h1 : toMv Z ∈ N := by
    induction hZ using HTProof.Graded.lettersIn_induction with
    | one => exact Submodule.subset_span ⟨List.replicate (n + 1) 0, List.length_replicate, by rw [map_one, wordPoly_replicate]⟩
    | cons x hx Z _ ih =>
      match x with
      | .mom j a =>
        change toMv (mom j a * Z) ∈ N
        rw [map_mul, toMv_mom]
        have h2 : N ≤ N.comap (LinearMap.mulLeft ℂ (X (j, a))) := Submodule.span_le.mpr fun f hf => by
          obtain ⟨w, hw, rfl⟩ := hf
          refine Submodule.subset_span ⟨w.set j (w[j]'(hw ▸ hx.1) + Pi.single a 1), by rw [List.length_set, hw], ?_⟩
          have h3 := X_mul_wordPoly 0 w ⟨j, hw ▸ hx.1⟩ a
          rw [zero_add] at h3
          exact h3
        exact h2 ih
      | .form a => exact hx.2.elim
    | add Y Z _ _ hY hZ => rw [map_add]; exact N.add_mem hY hZ
    | smul z Z _ hZ => rw [map_smul]; exact N.smul_mem z hZ
  have h2 : ∀ f ∈ N, A (fromMv f) = B (fromMv f) := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨w, hw, rfl⟩ := hf; exact h w hw
    | zero => rw [map_zero, map_zero, map_zero]
    | add f g _ _ hf hg => rw [map_add, map_add, map_add, hf, hg]
    | smul z f _ hf => rw [map_smul, map_smul, map_smul, hf]
  have h3 := h2 _ h1
  rwa [fromMv_toMv (HTProof.Graded.vectors_momentum hZ)] at h3

/-! ### Rotations -/

/-- Homomorphisms which rename the momentum `y_j`. -/
theorem map_letterPoly {φ : Momenta →ₐ[ℂ] Momenta} {j k : ℕ} (h : ∀ a, φ (X (j, a)) = X (k, a)) (q : Fin 3 → ℕ) :
    φ (letterPoly j q) = letterPoly k q := by
  rw [letterPoly, map_prod]
  exact Finset.prod_congr rfl fun a _ => by rw [map_pow, h]

/-- Homomorphisms which rename the momenta `y_j, y_(j+1), …`. -/
theorem map_wordPoly {φ : Momenta →ₐ[ℂ] Momenta} {j k : ℕ} (w : List (Fin 3 → ℕ))
    (h : ∀ i < w.length, ∀ a, φ (X (j + i, a)) = X (k + i, a)) : φ (wordPoly j w) = wordPoly k w := by
  induction w generalizing j k with
  | nil => exact map_one φ
  | cons q w ih =>
    rw [wordPoly, map_mul, map_letterPoly (j := j) (k := k) (fun a => h 0 (Nat.succ_pos _) a), ih (k := k + 1) fun i hi a => ?_]
    · rfl
    · have h1 := h (i + 1) (by rw [List.length_cons]; omega) a
      rwa [show j + (i + 1) = j + 1 + i by omega, show k + (i + 1) = k + 1 + i by omega] at h1

theorem toMv_turn {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) :
    toMv (turn n (wordMono w)) = (-1 : ℂ) ^ n • wordPoly 0 (w.rotate 1) := by
  cases w with
  | nil => simp at hw
  | cons q w =>
    have hw' : w.length = n := Nat.succ_injective hw
    let φ : Momenta →ₐ[ℂ] Momenta :=
      MvPolynomial.aeval fun x : ℕ × Fin 3 => toMv (if x.1 = 0 then mom n x.2 else mom (x.1 - 1) x.2)
    have h0 : φ (letterPoly 0 q) = letterPoly n q := map_letterPoly (fun a => by
      change MvPolynomial.aeval _ _ = _
      rw [MvPolynomial.aeval_X, ite_eq_left rfl, toMv_mom]) q
    have h1 : φ (wordPoly (0 + 1) w) = wordPoly 0 w := map_wordPoly w fun i _ a => by
      change MvPolynomial.aeval _ _ = _
      rw [MvPolynomial.aeval_X, ite_eq_right (by simp only; omega), toMv_mom]
      congr 2
      simp only
      omega
    rw [HTProof.Graded.turn_apply, map_smul, rotate, toMv_momentumHom, toMv_wordMono, List.rotate_cons_succ, List.rotate_zero,
      wordPoly_append]
    refine congrArg _ ((map_mul φ (letterPoly 0 q) (wordPoly (0 + 1) w)).trans ?_)
    rw [h0, h1, mul_comm, zero_add, hw', wordPoly, wordPoly, mul_one]

theorem rotSign_one (n : ℕ) : rotSign (n + 1) 1 = (-1 : ℂ) ^ n := by
  rw [rotSign, mul_one, Nat.add_sub_cancel]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [ite_eq_right (by omega), (Nat.even_iff.mpr h).neg_one_pow]
  · rw [ite_eq_left h, (Nat.odd_iff.mpr h).neg_one_pow]

/-- **Traces are invariant under the signed rotations.** -/
theorem ofWord_turn {n : ℕ} {Z : Cochain 3} (hZ : Z ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    ofWord n (turn n Z) = ofWord n Z := by
  refine words_ext (A := ofWord n ∘ₗ turn n) (B := ofWord n) (fun w hw => ?_) hZ
  rw [LinearMap.comp_apply, ofWord_apply, toMv_turn hw, map_smul, traceMv_wordPoly (by rw [List.length_rotate, hw]), univTrace_rotate, hw,
    rotSign_one, smul_smul, ← mul_pow, ofWord_wordMono hw]
  norm_num

theorem ofWord_average {n : ℕ} {Z : Cochain 3} (hZ : Z ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    ofWord n (average n Z) = ((n + 1 : ℕ) : ℂ) • ofWord n Z := by
  have h (k : ℕ) : ofWord n ((turn n ^ k) Z) = ofWord n Z := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ofWord_turn (HTProof.Graded.turn_pow_vectors hZ k), ih]
  rw [HTProof.Graded.average_apply, map_sum, Finset.sum_congr rfl fun k _ => h k, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

/-! ### Derivatives -/

/-- **The derivatives of traces** are the products with the total momentum. -/
theorem derivUniv_ofWord (a : Fin 3) {n : ℕ} {Z : Cochain 3} (hZ : Z ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    derivUniv a (ofWord n Z) = ofWord n (HTProof.Graded.totalMomentum (.word n) a * Z) := by
  refine words_ext (A := derivUniv a ∘ₗ ofWord n) (B := ofWord n ∘ₗ LinearMap.mulLeft ℂ (HTProof.Graded.totalMomentum (.word n) a))
    (fun w hw => ?_) hZ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ofWord_wordMono hw, derivUniv_univTrace, LinearMap.mulLeft_apply, ofWord_apply, map_mul,
    toMv_wordMono]
  have h1 : toMv (HTProof.Graded.totalMomentum (.word n) a) = ∑ t : Fin (n + 1), X ((t : ℕ), a) := by
    change toMv (mom 0 a + HTProof.Graded.laterSum n a) = _
    rw [map_add, HTProof.Graded.laterSum, map_sum, toMv_mom, Fin.sum_univ_succ, Finset.sum_range]
    simp only [toMv_mom]
    rfl
  rw [h1, Finset.sum_mul, map_sum]
  refine Fintype.sum_equiv (finCongr hw) _ _ fun t => ?_
  have h2 := X_mul_wordPoly 0 w t a
  rw [zero_add] at h2
  rw [finCongr_apply, Fin.val_cast, h2, traceMv_wordPoly (by rw [List.length_set, hw])]

/-! ### Products of neighbours -/

/-- The product of two neighbouring letters. -/
def mergeMv (i : ℕ) : Momenta →ₐ[ℂ] Momenta :=
  MvPolynomial.aeval fun x : ℕ × Fin 3 => if x.1 < i then X x else if x.1 = i then X (i, x.2) + X (i + 1, x.2) else X (x.1 + 1, x.2)

theorem toMv_merge (i : ℕ) (Z : Cochain 3) : toMv (merge i Z) = mergeMv i (toMv Z) := by
  rw [merge, toMv_momentumHom, mergeMv]
  congr 2
  funext x
  split_ifs <;> simp [toMv_mom]

theorem mergeMv_letterPoly (i : ℕ) (q : Fin 3 → ℕ) : mergeMv i (letterPoly i q) =
    ∑ r ∈ splitBox q, multiChoose q r • (letterPoly i r * letterPoly (i + 1) (q - r)) := by
  have h (a : Fin 3) : mergeMv i (X (i, a) ^ q a) =
      ∑ k ∈ Finset.range (q a + 1), ((q a).choose k : ℂ) • (X (i, a) ^ k * X (i + 1, a) ^ (q a - k)) := by
    rw [map_pow, mergeMv, MvPolynomial.aeval_X, ite_eq_right (lt_irrefl i), ite_eq_left rfl, add_pow]
    exact Finset.sum_congr rfl fun k _ => by rw [MvPolynomial.smul_eq_C_mul, mul_comm, map_natCast]
  rw [letterPoly, map_prod, Finset.prod_congr rfl fun a _ => h a, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_smul, Finset.prod_mul_distrib]
  rfl

theorem mergeMv_wordPoly (j : ℕ) (w : List (Fin 3 → ℕ)) (t : Fin w.length) : mergeMv (j + t) (wordPoly j w) =
    ∑ r ∈ splitBox w[t], multiChoose w[t] r • wordPoly j (wordSplit w t r) := by
  induction w generalizing j with
  | nil => exact t.elim0
  | cons q w ih =>
    cases t using Fin.cases with
    | zero =>
      change mergeMv (j + 0) (letterPoly j q * wordPoly (j + 1) w) = ∑ r ∈ splitBox q, multiChoose q r • wordPoly j (wordSplit (q :: w) ⟨0, _⟩ r)
      rw [add_zero, map_mul, mergeMv_letterPoly, map_wordPoly (k := j + 2) w fun i _ a => ?_, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [wordSplit_cons_zero, wordPoly, wordPoly, smul_mul_assoc, mul_assoc]
      · rw [mergeMv, MvPolynomial.aeval_X, ite_eq_right (by simp only; omega), ite_eq_right (by simp only; omega)]
        congr 2
        simp only
        omega
    | succ t =>
      change mergeMv (j + (t + 1)) (letterPoly j q * wordPoly (j + 1) w) =
        ∑ r ∈ splitBox w[t], multiChoose w[t] r • wordPoly j (wordSplit (q :: w) t.succ r)
      rw [map_mul, map_letterPoly (k := j) fun a => ?_, show j + ((t : ℕ) + 1) = j + 1 + t by omega, ih, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [wordSplit_cons_succ, wordPoly, mul_smul_comm]
      · rw [mergeMv, MvPolynomial.aeval_X, ite_eq_left (by simp only; omega)]

/-- **The Chern–Simons differential of traces** is minus the sum over the products of neighbours. -/
theorem univHcsDerivAlg_ofWord {n : ℕ} {Z : Cochain 3} (hZ : Z ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    univHcsDerivAlg (ofWord n Z) = -ofWord (n + 1) (openD n Z) := by
  refine words_ext (A := univHcsDerivAlg ∘ₗ ofWord n) (B := -(ofWord (n + 1) ∘ₗ openD n)) (fun w hw => ?_) hZ
  rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, ofWord_wordMono hw, univHcsDerivAlg_univTrace, univHcsTrace,
    HTProof.Graded.openD_apply, map_sum, Finset.sum_range]
  refine congrArg Neg.neg (Fintype.sum_equiv (finCongr hw) _ _ fun t => ?_)
  have h := mergeMv_wordPoly 0 w t
  rw [zero_add] at h
  rw [map_smul, finCongr_apply, Fin.val_cast, ofWord_apply, toMv_merge, toMv_wordMono, h, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  rw [map_smul, traceMv_wordPoly (by rw [wordSplit_length, hw])]

end BCOV.Recursion
end

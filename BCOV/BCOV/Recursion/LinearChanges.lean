module

public import BCOV.Recursion.Casimir
public import HTProof.Contraction.Algebra.MatrixChanges

/-!
# Linear changes of the coordinates and the Casimir element

An endomorphism `T` of the universal algebra **realizes** a matrix `A` if it acts on the elements of forms and cyclic words by the linear
change `A` of the coordinates (`Realizes`). Let `T` also commute with the leading differential, and let `A` be invertible. Then `T`
commutes with the contraction `S` with the Casimir element of `sl(4)`, because this element is invariant (`Realizes.casimir`).

The scaling automorphisms realize the multiples of the unit matrix (`realizes_scaled`).
-/

@[expose] public section
noncomputable section

namespace BCOV.Recursion

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg
open HTProof.Graded (Cochain form Generator generatorSpace PolyField formContraction wordContraction wordClass vectorChange
  fieldContraction contractionEntry)
open MvPolynomial (X)
open scoped Classical

/-- **`T` realizes the matrix `A`**: it acts on the elements of polynomials by the linear change `A` of the coordinates. -/
def Realizes (lam : ℂ) (T : UnivAlg →ₐ[ℂ] UnivAlg) (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ (γ : Generator) (Z : Cochain 3), Z ∈ generatorSpace γ → T (toUniv lam γ Z) = toUniv lam γ (vectorChange A Z)

/-- Two linear maps which satisfy the same rule for products are equal if they agree on the generators. -/
theorem rule_ext {φ ψ : UnivAlg → UnivAlg} {P Q : UnivAlg →ₗ[ℂ] UnivAlg} (h0 : ∀ z : ℂ, P (algebraMap ℂ UnivAlg z) = Q (algebraMap ℂ UnivAlg z))
    (hP : ∀ x y, P (x * y) = P x * φ y + ψ x * P y) (hQ : ∀ x y, Q (x * y) = Q x * φ y + ψ x * Q y)
    (h : ∀ g, P (univGen g) = Q (univGen g)) (x : UnivAlg) : P x = Q x := by
  induction x using univ_induction with
  | scalar z => exact h0 z
  | gen g => exact h g
  | mul x y hx hy => rw [hP, hQ, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The parity of the element of a polynomial. -/
theorem reflect_toUniv (lam : ℂ) (γ : Generator) {Z : Cochain 3} (hZ : Z ∈ generatorSpace γ) : reflectFields univOdd 0 (toUniv lam γ Z) =
    HTProof.Graded.sign γ.slotParity • toUniv lam γ (HTProof.Graded.twist _ 1 Z) := by
  cases γ with
  | form l =>
    change _ = HTProof.Graded.sign 1 • toUniv lam (.form l) _
    rw [toUniv_form, toUniv_form, reflect_toGen, ofForm_twist, HTProof.Graded.sign_one, neg_one_smul]
  | word n =>
    change _ = HTProof.Graded.sign ((n + 1 : ℕ) : ZMod 2) • toUniv lam (.word n) _
    have h := HTProof.Graded.mem_parts.mp (HTProof.Graded.even_of_momentum (HTProof.Graded.vectors_momentum hZ.1))
    rw [HTProof.Graded.sign_zero, one_smul] at h
    rw [h, toUniv_word, map_smul, reflect_ofWord, HTProof.Graded.sign_natCast, smul_comm]

namespace Realizes

variable {lam : ℂ} (hlam : lam ≠ 0) {T : UnivAlg →ₐ[ℂ] UnivAlg} {A : Matrix (Fin 3) (Fin 3) ℂ} (hT : Realizes lam T A)
include hlam hT

theorem reflect (x : UnivAlg) : T (reflectFields univOdd 0 x) = reflectFields univOdd 0 (T x) := by
  induction x using univ_induction with
  | scalar z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | gen g =>
    obtain ⟨γ, Z, hZ, h⟩ := exists_toUniv hlam g
    have h1 : HTProof.Graded.twist _ 1 Z ∈ generatorSpace (H := 3) γ := by
      cases γ with
      | form l => exact HTProof.Graded.algHom_mem_lettersIn (fun x hx => by
          rw [HTProof.Graded.twist_var]; exact Subalgebra.smul_mem _ (HTProof.Graded.var_mem_lettersIn hx) _) hZ
      | word n =>
        have h := HTProof.Graded.mem_parts.mp (HTProof.Graded.even_of_momentum (HTProof.Graded.vectors_momentum hZ.1))
        rw [HTProof.Graded.sign_zero, one_smul] at h
        rw [h]; exact hZ
    rw [← h, reflect_toUniv lam γ hZ, map_smul, hT γ _ h1, hT γ Z hZ, reflect_toUniv lam γ (HTProof.Graded.vectorChange_mem A hZ),
      HTProof.Graded.twist_map (HTProof.Graded.vectorChange_parity A)]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- **The contraction** becomes the one with the image of the vector field. -/
theorem contraction {v w : PolyField 3} (h : v.IsImage A w) (x : UnivAlg) :
    T (Recursion.contraction lam v x) = Recursion.contraction lam w (T x) := by
  refine rule_ext (P := T.toLinearMap ∘ₗ Recursion.contraction lam v) (Q := Recursion.contraction lam w ∘ₗ T.toLinearMap) (φ := T)
    (ψ := fun x => reflectFields univOdd 0 (T x)) (fun z => ?_) (fun x y => ?_) (fun x y => ?_) (fun g => ?_) x
  · change T (Recursion.contraction lam v _) = Recursion.contraction lam w (T _)
    rw [contraction_scalar, map_zero, AlgHom.commutes, contraction_scalar]
  · change T (Recursion.contraction lam v _) = T (Recursion.contraction lam v _) * _ + _ * T (Recursion.contraction lam v _)
    rw [contraction_mul, map_add, map_mul, map_mul, hT.reflect hlam]
  · change Recursion.contraction lam w (T _) = Recursion.contraction lam w (T _) * _ + _ * Recursion.contraction lam w (T _)
    rw [map_mul, contraction_mul]
  · obtain ⟨γ, Z, hZ, hg⟩ := exists_toUniv hlam g
    change T (Recursion.contraction lam v _) = Recursion.contraction lam w (T _)
    rw [← hg, hT γ Z hZ, contraction_toUniv hlam v γ hZ, contraction_toUniv hlam w γ (HTProof.Graded.vectorChange_mem A hZ)]
    have h1 (Y : Cochain 3) : vectorChange A (formContraction v Y) = formContraction w (vectorChange A Y) := by
      have h := HTProof.Graded.vectorChange_fieldContraction A h (.form 1) (.form 0) Y
      simpa [fieldContraction, contractionEntry] using h
    have h2 (n : ℕ) (hZ : Z ∈ generatorSpace (.word n)) : T (toUniv lam (.form 0) (formContraction v (wordClass n Z))) =
        toUniv lam (.form 0) (formContraction w (wordClass n (vectorChange A Z))) := by
      rw [hT (.form 0) _ (HTProof.Graded.formContraction_upto v (HTProof.Graded.wordClass_upto hZ.1)), h1, HTProof.Graded.vectorChange_wordClass]
    match γ with
    | .form l =>
      change T (toUniv lam (.form (l + 1)) (formContraction v Z)) = toUniv lam (.form (l + 1)) (formContraction w (vectorChange A Z))
      rw [hT (.form (l + 1)) _ (HTProof.Graded.formContraction_upto v hZ), h1]
    | .word 0 => exact h2 0 hZ
    | .word (n + 1) =>
      change T (toUniv lam (.form 0) (formContraction v (wordClass (n + 1) Z)) + toUniv lam (.word n) (wordContraction n v Z)) =
        toUniv lam (.form 0) (formContraction w (wordClass (n + 1) (vectorChange A Z))) +
          toUniv lam (.word n) (wordContraction n w (vectorChange A Z))
      have h3 : vectorChange A (wordContraction n v Z) = wordContraction n w (vectorChange A Z) := by
        have h := HTProof.Graded.vectorChange_fieldContraction A h (.word n) (.word (n + 1)) Z
        simpa [fieldContraction, contractionEntry] using h
      rw [map_add, h2 (n + 1) hZ, hT (.word n) _ (HTProof.Graded.wordContraction_mem v n hZ.1), h3]

variable (hD : ∀ x, T (dCL_Alg lam x) = dCL_Alg lam (T x))
include hD

/-- **The Lie derivative** becomes the one along the image of the vector field. -/
theorem lie {v w : PolyField 3} (h : v.IsImage A w) (x : UnivAlg) : T (Recursion.lie lam v x) = Recursion.lie lam w (T x) := by
  rw [lie_apply, lie_apply, map_add, hD, hT.contraction hlam h, hT.contraction hlam h, hD]

end Realizes

/-! ### The Casimir element is invariant -/

/-- The pairing `I(v) L(w)` of two vector fields, as a bilinear map. -/
def pairing {lam : ℂ} (hlam : lam ≠ 0) : PolyField 3 →ₗ[ℂ] PolyField 3 →ₗ[ℂ] Module.End ℂ UnivAlg :=
  (LinearMap.mul ℂ (Module.End ℂ UnivAlg)).compl₁₂ (contractionHom hlam) (lieHom hlam)

/-- The images of the vector fields `x_b ∂/∂x_a` and `x_a e` under an invertible matrix. -/
theorem isImage_linear {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : B * A = 1) (a b : Fin 3) :
    (PolyField.single a (X b)).IsImage A (∑ d, A d a • ∑ c, B b c • PolyField.single d (X c)) := fun k => by
  have h1 : (∑ d, A d a • ∑ c, B b c • PolyField.single d (X c : MvPolynomial (Fin 3) ℂ)) k = ∑ c, (A k a * B b c) • (X c : MvPolynomial (Fin 3) ℂ) := by
    simp only [Finset.sum_apply, Pi.smul_apply, PolyField.single, Pi.single_apply]
    rw [Finset.sum_eq_single k (fun d _ hd => by simp [Ne.symm hd]) fun h => (h (Finset.mem_univ k)).elim]
    simp only [ite_true, Finset.smul_sum, smul_smul]
  have h2 : (∑ a', A k a' • PolyField.single a (X b : MvPolynomial (Fin 3) ℂ) a') = A k a • X b := by
    rw [Finset.sum_eq_single a (fun d _ hd => by simp [PolyField.single, hd]) fun h => (h (Finset.mem_univ a)).elim]
    simp [PolyField.single]
  have h3 := HTProof.Graded.sum_matrix_smul h (fun c => (X c : MvPolynomial (Fin 3) ℂ)) b
  rw [h1, h2, map_sum, ← h3, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, MvPolynomial.aeval_X, smul_smul]

theorem isImage_mulEuler' {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : B * A = 1) (a : Fin 3) :
    (PolyField.mulEuler a).IsImage A (∑ c, B a c • PolyField.mulEuler c) := fun k => by
  have h1 : (∑ c, B a c • PolyField.mulEuler c : PolyField 3) k = ∑ c, B a c • (X c * X k : MvPolynomial (Fin 3) ℂ) := by
    simp only [Finset.sum_apply, Pi.smul_apply, PolyField.mulEuler]
  have h3 := HTProof.Graded.sum_matrix_smul h (fun c => (X c : MvPolynomial (Fin 3) ℂ)) a
  have h4 : ∑ a', A k a' • PolyField.mulEuler a a' = X a * ∑ a', A k a' • (X a' : MvPolynomial (Fin 3) ℂ) := by
    simp only [PolyField.mulEuler, Finset.mul_sum, mul_smul_comm]
  rw [h1, h4, map_sum, ← h3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, smul_mul_assoc]

/-- **The element** `∑_(a,b) u a b ⊗ u b a` **is invariant** under the changes of `u a b` by a matrix and its inverse. For the vector fields
`u a b = x_b ∂/∂x_a` this is a part of the Casimir element. -/
theorem pairing_linear {M P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P] (β : M →ₗ[ℂ] M →ₗ[ℂ] P)
    {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : A * B = 1) (u : Fin 3 → Fin 3 → M) :
    ∑ a, ∑ b, β (∑ d, A d a • ∑ c, B b c • u d c) (∑ d, A d b • ∑ c, B a c • u d c) = ∑ a, ∑ b, β (u a b) (u b a) := by
  -- first the indices of the two elements which are paired by `a`, then the others
  have h4 (b : Fin 3) : ∑ a, β (∑ d, A d a • ∑ c, B b c • u d c) (∑ d, A d b • ∑ c, B a c • u d c) =
      ∑ a, β (∑ c, B b c • u a c) (∑ d, A d b • u d a) := by
    have h5 (a : Fin 3) : ∑ d, A d b • ∑ c, B a c • u d c = ∑ c, B a c • ∑ d, A d b • u d c := by
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => smul_comm _ _ _
    simp only [h5]
    exact HTProof.Graded.sum_matrix_pairing β h (fun d => ∑ c, B b c • u d c) fun c => ∑ d, A d b • u d c
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => h4 b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h6 := HTProof.Graded.sum_matrix_pairing β.flip h (fun d => u d a) fun c => u a c
  simpa only [LinearMap.flip_apply] using h6

/-- The pairing `I(v) L(w) x` for a fixed element `x`. -/
def pairingAt {lam : ℂ} (hlam : lam ≠ 0) (x : UnivAlg) : PolyField 3 →ₗ[ℂ] PolyField 3 →ₗ[ℂ] UnivAlg :=
  (pairing hlam).compr₂ (LinearMap.applyₗ x)

theorem pairingAt_apply {lam : ℂ} (hlam : lam ≠ 0) (v w : PolyField 3) (x : UnivAlg) :
    pairingAt hlam x v w = contraction lam v (lie lam w x) := rfl

theorem casimir_eq_pairingAt {lam : ℂ} (hlam : lam ≠ 0) (x : UnivAlg) : casimir lam x = pairingAt hlam x .euler .euler +
    ∑ a, ∑ b, pairingAt hlam x (.single a (X b)) (.single b (X a)) -
      (∑ a, pairingAt hlam x (.mulEuler a) (.single a 1) + ∑ a, pairingAt hlam x (.single a 1) (.mulEuler a)) := by
  simp only [casimir_apply, pairingAt_apply, Finset.sum_add_distrib]

/-- **The contraction with the Casimir element commutes with the invertible linear changes of the coordinates.** -/
theorem Realizes.casimir {lam : ℂ} (hlam : lam ≠ 0) {T : UnivAlg →ₐ[ℂ] UnivAlg} {A B : Matrix (Fin 3) (Fin 3) ℂ} (hT : Realizes lam T A)
    (hD : ∀ x, T (dCL_Alg lam x) = dCL_Alg lam (T x)) (h : B * A = 1) (x : UnivAlg) :
    T (Recursion.casimir lam x) = Recursion.casimir lam (T x) := by
  have h' : A * B = 1 := mul_eq_one_comm.mp h
  have hP {v v' w w' : PolyField 3} (hv : v.IsImage A v') (hw : w.IsImage A w') : T (pairingAt hlam x v w) = pairingAt hlam (T x) v' w' := by
    rw [pairingAt_apply, pairingAt_apply, hT.contraction hlam hv, hT.lie hlam hD hw]
  have he := hP (PolyField.isImage_euler A) (PolyField.isImage_euler A)
  have hl := fun a b => hP (isImage_linear h a b) (isImage_linear h b a)
  have hm := fun a => hP (isImage_mulEuler' h a) (PolyField.isImage_translation A a)
  have hm' := fun a => hP (PolyField.isImage_translation A a) (isImage_mulEuler' h a)
  rw [casimir_eq_pairingAt hlam, casimir_eq_pairingAt hlam, map_sub, map_add, map_add, he, map_sum, map_sum, map_sum]
  generalize pairingAt hlam (T x) = β at he hl hm hm' ⊢
  have h1 : ∑ a, β (∑ b, A b a • .single b 1) (∑ c, B a c • .mulEuler c) = ∑ a, β (.single a 1) (.mulEuler a) :=
    HTProof.Graded.sum_matrix_pairing β h' (fun b => .single b 1) PolyField.mulEuler
  have h2 := HTProof.Graded.sum_matrix_pairing β.flip h' (fun b => PolyField.single b 1) PolyField.mulEuler
  simp only [LinearMap.flip_apply] at h2
  rw [Finset.sum_congr rfl fun a _ => (map_sum T _ _).trans (Finset.sum_congr rfl fun b _ => hl a b),
    pairing_linear β h' fun a b => .single a (X b),
    Finset.sum_congr rfl fun a _ => hm a, Finset.sum_congr rfl fun a _ => hm' a, h1, h2]

end BCOV.Recursion
end

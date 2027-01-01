module

public import BCOV.Recursion.Contractions

/-!
# The contraction with the Casimir element

Let `D` be the leading differential of the master equation on the universal algebra, and let `I(v)` be the contraction with a vector field
`v` on `ℂ³` with polynomial coefficients. The Lie derivative `L(v) = D I(v) + I(v) D` is an even derivation. On the elements of forms and
cyclic words it is the Lie derivative of the polynomials (`lie_toUniv`), so `L(∂_a)` is the total derivative `∂_a` (`lie_translation`).

The vector fields `∂_a`, `x_a ∂_b` and `x_a e`, with the Euler field `e = ∑_a x_a ∂_a`, come from the projective transformations of
`ℙ³ ⊃ ℂ³`. They form the Lie algebra `sl(4)`. Let `∑_k v_k ⊗ v^k` be its Casimir element for the trace form. The operator

  `S = ∑_k I(v_k) L(v^k)`   (`casimir`)

commutes with the total derivatives, because the Casimir element is invariant under translations (`casimir_derivUniv`). So it acts on the
local functionals. There

  `D S + S D = ∑_k L(v_k) L(v^k)`   (`dCL_casimir`).

On a functional with `L(x_a ∂_b) u = δ_ab w u` the right side is the number `12 w (w - 1)` (`casimirIn_homotopy`), because total derivatives are zero.
-/

@[expose] public section
noncomputable section

namespace BCOV.Recursion

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg
open HTProof.Graded (Cochain ChainLetter mom lettersIn cyclicD cyclicSpace contract closedWord formPart formToWord formDegree Generator
  generatorSpace totalMomentum PolyField formContraction wordContraction wordClass fieldLie fieldContraction)
open scoped Classical

/-! ### Cartan's formula -/

/-- **The Lie derivative** along `v`: the anticommutator of the leading differential and the contraction. -/
def lie (lam : ℂ) (v : PolyField 3) : UnivAlg →ₗ[ℂ] UnivAlg := dCL_Alg lam ∘ₗ contraction lam v + contraction lam v ∘ₗ dCL_Alg lam

theorem lie_apply (lam : ℂ) (v : PolyField 3) (x : UnivAlg) :
    lie lam v x = dCL_Alg lam (contraction lam v x) + contraction lam v (dCL_Alg lam x) := rfl

theorem lie_scalar (lam : ℂ) (v : PolyField 3) (z : ℂ) : lie lam v (algebraMap ℂ UnivAlg z) = 0 := by
  rw [lie_apply, contraction_scalar, dCL_Alg_scalar, map_zero, map_zero, add_zero]

/-- The Lie derivative is an even derivation. -/
theorem lie_mul (lam : ℂ) (v : PolyField 3) (x y : UnivAlg) : lie lam v (x * y) = lie lam v x * y + x * lie lam v y := by
  rw [lie_apply, contraction_mul, dCL_Alg_mul, map_add, map_add, dCL_Alg_mul, dCL_Alg_mul, contraction_mul, contraction_mul,
    contraction_reflect, dCL_Alg_reflect, reflect_twice, lie_apply, lie_apply]
  simp only [add_mul, mul_add, neg_mul]
  abel

/-- The differential commutes with the Lie derivatives. -/
theorem dCL_lie (lam : ℂ) (v : PolyField 3) (x : UnivAlg) : dCL_Alg lam (lie lam v x) = lie lam v (dCL_Alg lam x) := by
  rw [lie_apply, lie_apply, map_add, dCL_Alg_sq_zero, dCL_Alg_sq_zero, map_zero, zero_add, add_zero]

/-- **Cartan's formula** on the elements of polynomials: the Lie derivative is that of the forms and of the cyclic words. -/
theorem lie_toUniv {lam : ℂ} (hlam : lam ≠ 0) (v : PolyField 3) (γ : Generator) {Z : Cochain 3} (hZ : Z ∈ generatorSpace γ) :
    lie lam v (toUniv lam γ Z) = toUniv lam γ (fieldLie v γ Z) := by
  have hI {γ : Generator} {Z : Cochain 3} (hZ : Z ∈ generatorSpace γ) := contraction_toUniv hlam v γ hZ
  rw [lie_apply, hI hZ]
  match γ with
  | .form (l + 1) =>
    change dCL_Alg lam (toUniv lam (.form (l + 1 + 1)) (formContraction v Z)) + _ = _
    have h1 : contract (mom 0) Z ∈ generatorSpace (H := 3) (.form l) := HTProof.Graded.contract_upto one_pos hZ
    rw [dCL_toUniv_form_succ, dCL_toUniv_form_succ, hI h1, ← HTProof.Graded.contract_formContraction v (l + 1) Z, map_add]
    rfl
  | .form 0 =>
    change dCL_Alg lam (toUniv lam (.form (0 + 1)) (formContraction v Z)) + _ = _
    have h1 (n : ℕ) : formToWord n Z ∈ generatorSpace (H := 3) (.word n) := HTProof.Graded.formToWord_mem n hZ
    have h2 := HTProof.Graded.contract_upto (H := 3) one_pos hZ
    have h3 (n : ℕ) : contraction lam v (toUniv lam (.word n) (formToWord n Z)) =
        toUniv lam (.form 0) (formContraction v (formPart n (contract (mom 0) Z))) := by
      have h4 : wordClass n (formToWord n Z) = formPart n (contract (mom 0) Z) :=
        HTProof.Graded.wordClass_closedWord (HTProof.Graded.formPart_upto n h2) (HTProof.Graded.formPart_homogeneous n _)
      rw [hI (h1 n)]
      cases n with
      | zero =>
        change toUniv lam (.form 0) (formContraction v (wordClass 0 (formToWord 0 Z))) = _
        rw [h4]
      | succ n =>
        change toUniv lam (.form 0) (formContraction v (wordClass (n + 1) (formToWord (n + 1) Z))) +
          toUniv lam (.word n) (wordContraction n v (formToWord (n + 1) Z)) = _
        rw [h4, HTProof.Graded.wordContraction_formToWord v n hZ, map_zero, add_zero]
    -- forms of degree three are not contracted with the momentum
    have h5 : formPart 3 (contract (mom 0) Z) = 0 := by
      have h6 := HTProof.Graded.degreePart_shift (HTProof.Graded.contract_formDegree (H := 3) 0) 4 Z
      have h7 : HTProof.Graded.degreePart formDegree 4 Z = 0 :=
        HTProof.Graded.eq_zero_of_formDegree (n := 4) (by norm_num) (HTProof.Graded.degreePart_homogeneous _ _ _)
      rw [h7, map_zero] at h6
      exact h6
    rw [dCL_toUniv_form_succ, dCL_toUniv_form_zero lam hZ, map_sum, Finset.sum_congr rfl fun n _ => h3 n, ← map_sum, ← map_sum,
      show ∑ n ∈ Finset.range 3, formPart n (contract (mom 0) Z) = contract (mom 0) Z by
        conv_rhs => rw [← HTProof.Graded.sum_formPart (contract (mom 0) Z), Finset.sum_range_succ, h5, add_zero],
      ← HTProof.Graded.contract_formContraction v 0 Z, map_add]
  | .word 0 =>
    change dCL_Alg lam (toUniv lam (.form 0) (formContraction v (wordClass 0 Z))) + _ = _
    have h1 : formContraction v (wordClass 0 Z) ∈ lettersIn _ (ChainLetter.Upto (H := 3) 1) :=
      HTProof.Graded.formContraction_upto v (HTProof.Graded.wordClass_upto hZ.1)
    have h2 : HTProof.Graded.IsHomogeneous formDegree ((0 : ℕ) : ℤ) (contract (mom 0) (formContraction v (wordClass 0 Z))) :=
      ((HTProof.Graded.contract_formDegree 0).homogeneous ((HTProof.Graded.formContraction_formDegree v).homogeneous
        (HTProof.Graded.wordClass_homogeneous hZ.1))).cast (by ring)
    have h3 (n : ℕ) : formToWord n (formContraction v (wordClass 0 Z)) =
        if 0 = n then closedWord n (contract (mom 0) (formContraction v (wordClass 0 Z))) else 0 := by
      change closedWord n (formPart n (contract (mom 0) _)) = _
      rw [HTProof.Graded.formPart_of_homogeneous h2]
      split_ifs
      · rfl
      · exact map_zero _
    rw [dCL_toUniv_form_zero lam h1, dCL_toUniv_word lam 0 hZ, HTProof.Graded.cyclicD_one_letter hZ.1, map_zero, map_zero, add_zero,
      Finset.sum_eq_single 0 (fun n _ hn => by rw [h3, ite_eq_right (Ne.symm hn), map_zero]) (fun h => (h (by simp)).elim), h3,
      ite_eq_left rfl, HTProof.Graded.wordContraction_one_letter v hZ.1, HTProof.Graded.fieldLie_cyclic v hZ]
  | .word (n + 1) =>
    change dCL_Alg lam (toUniv lam (.form 0) (formContraction v (wordClass (n + 1) Z)) + toUniv lam (.word n) (wordContraction n v Z)) + _ = _
    have h1 : formContraction v (wordClass (n + 1) Z) ∈ lettersIn _ (ChainLetter.Upto (H := 3) 1) :=
      HTProof.Graded.formContraction_upto v (HTProof.Graded.wordClass_upto hZ.1)
    have h2 : HTProof.Graded.IsHomogeneous formDegree ((n + 1 : ℕ) : ℤ) (contract (mom 0) (formContraction v (wordClass (n + 1) Z))) :=
      ((HTProof.Graded.contract_formDegree 0).homogeneous ((HTProof.Graded.formContraction_formDegree v).homogeneous
        (HTProof.Graded.wordClass_homogeneous hZ.1))).cast (by ring)
    have h3 (m : ℕ) : formToWord m (formContraction v (wordClass (n + 1) Z)) =
        if n + 1 = m then closedWord m (contract (mom 0) (formContraction v (wordClass (n + 1) Z))) else 0 := by
      change closedWord m (formPart m (contract (mom 0) _)) = _
      rw [HTProof.Graded.formPart_of_homogeneous h2]
      split_ifs
      · rfl
      · exact map_zero _
    -- words with more than three letters have no form
    have h4 : 3 ≤ n + 1 → formContraction v (wordClass (n + 1) Z) = 0 := fun hn =>
      HTProof.Graded.eq_zero_of_formDegree (n := n + 2) (by omega) (((HTProof.Graded.formContraction_formDegree v).homogeneous
        (HTProof.Graded.wordClass_homogeneous hZ.1)).cast (by push_cast; ring))
    have h5 : ∑ m ∈ Finset.range 3, toUniv lam (.word m) (formToWord m (formContraction v (wordClass (n + 1) Z))) =
        toUniv lam (.word (n + 1)) (closedWord (n + 1) (contract (mom 0) (formContraction v (wordClass (n + 1) Z)))) := by
      by_cases hn : n + 1 < 3
      · rw [Finset.sum_eq_single (n + 1) (fun m _ hm => by rw [h3, ite_eq_right (Ne.symm hm), map_zero])
          (fun h => (h (Finset.mem_range.mpr hn)).elim), h3, ite_eq_left rfl]
      · rw [h4 (by omega), map_zero, map_zero, map_zero]
        exact Finset.sum_eq_zero fun m _ => by rw [map_zero, map_zero]
    have h6 : wordContraction n v Z ∈ cyclicSpace n := HTProof.Graded.wordContraction_mem v n hZ.1
    have h7 : cyclicD (n + 1) Z ∈ generatorSpace (H := 3) (.word (n + 1 + 1)) := HTProof.Graded.cyclicD_mem hZ
    rw [map_add, dCL_toUniv_form_zero lam h1, h5, dCL_toUniv_word lam n h6, dCL_toUniv_word lam (n + 1) hZ, hI h7]
    change _ + (toUniv lam (.form 0) (formContraction v (wordClass (n + 1 + 1) (cyclicD (n + 1) Z))) +
      toUniv lam (.word (n + 1)) (wordContraction (n + 1) v (cyclicD (n + 1) Z))) = _
    rw [HTProof.Graded.wordClass_cyclicD hZ.1, map_zero, map_zero, zero_add, ← map_add, ← map_add,
      HTProof.Graded.fieldLie_cyclic v hZ, add_assoc, HTProof.Graded.wordContraction_homotopy v n hZ.1, add_sub_cancel]

/-! ### Translations -/

theorem totalMomentum_mul_mem {γ : Generator} {Z : Cochain 3} (hZ : Z ∈ generatorSpace γ) (b : Fin 3) :
    totalMomentum γ b * Z ∈ generatorSpace γ := by
  rw [← HTProof.Graded.generatorPart_of_mem hZ, ← HTProof.Graded.generatorPart_momentum]
  exact HTProof.Graded.generatorPart_mem γ _

theorem derivUniv_reflect (a : Fin 3) (x : UnivAlg) : reflectFields univOdd 0 (derivUniv a x) = derivUniv a (reflectFields univOdd 0 x) := by
  unfold derivUniv
  simpa using superDerivAlg_reflect (odd := univOdd) (H := 0) false _ _ x

/-- **The Lie derivative along a translation** is the total derivative. -/
theorem lie_translation {lam : ℂ} (hlam : lam ≠ 0) (a : Fin 3) : lie lam (.single a 1) = derivUniv a := by
  refine derivation_ext (s := id) (lie_scalar lam _) (derivUniv_scalar a) (lie_mul lam _) (derivUniv_mul a) fun g => ?_
  obtain ⟨γ, Z, hZ, h⟩ := exists_toUniv hlam g
  rw [← h, lie_toUniv hlam _ γ hZ, HTProof.Graded.fieldLie_translation, derivUniv_toUniv lam a γ hZ]

/-- The commutator of the contraction of polynomials with the total momentum. -/
theorem contractUniv_momentum (lam : ℂ) (v : PolyField 3) (b : Fin 3) (γ : Generator) {Z : Cochain 3} (hZ : Z ∈ generatorSpace γ) :
    contractUniv lam v γ (totalMomentum γ b * Z) = derivUniv b (contractUniv lam v γ Z) + contractUniv lam (v.deriv b) γ Z := by
  have h1 (Y : Cochain 3) : formContraction v (mom 0 b * Y) = mom 0 b * formContraction v Y + formContraction (v.deriv b) Y := by
    have h := HTProof.Graded.fieldContraction_momentum v b (.form 1) (.form 0) Y
    simpa [fieldContraction, HTProof.Graded.contractionEntry, totalMomentum] using h
  have h2 (n : ℕ) : wordContraction n v (totalMomentum (.word (n + 1)) b * Z) =
      totalMomentum (.word n) b * wordContraction n v Z + wordContraction n (v.deriv b) Z := by
    have h := HTProof.Graded.fieldContraction_momentum v b (.word n) (.word (n + 1)) Z
    simpa [fieldContraction, HTProof.Graded.contractionEntry] using h
  have h3 (l : ℕ) {Y : Cochain 3} (hY : Y ∈ lettersIn _ (ChainLetter.Upto 1)) :
      derivUniv b (toUniv lam (.form l) Y) = toUniv lam (.form l) (mom 0 b * Y) := derivUniv_toUniv lam b (.form l) hY
  have h4 (n : ℕ) (hZ : Z ∈ generatorSpace (.word n)) : toUniv lam (.form 0) (formContraction v (wordClass n (totalMomentum (.word n) b * Z))) =
      derivUniv b (toUniv lam (.form 0) (formContraction v (wordClass n Z))) + toUniv lam (.form 0) (formContraction (v.deriv b) (wordClass n Z)) := by
    rw [HTProof.Graded.wordClass_totalMomentum, h1, map_add, h3 0 (HTProof.Graded.formContraction_upto v (HTProof.Graded.wordClass_upto hZ.1))]
  match γ with
  | .form l =>
    change toUniv lam (.form (l + 1)) (formContraction v (mom 0 b * Z)) = derivUniv b (toUniv lam (.form (l + 1)) (formContraction v Z)) +
      toUniv lam (.form (l + 1)) (formContraction (v.deriv b) Z)
    rw [h1, map_add, h3 (l + 1) (HTProof.Graded.formContraction_upto v hZ)]
  | .word 0 => exact h4 0 hZ
  | .word (n + 1) =>
    change toUniv lam (.form 0) (formContraction v (wordClass (n + 1) (totalMomentum (.word (n + 1)) b * Z))) +
      toUniv lam (.word n) (wordContraction n v (totalMomentum (.word (n + 1)) b * Z)) =
        derivUniv b (toUniv lam (.form 0) (formContraction v (wordClass (n + 1) Z)) + toUniv lam (.word n) (wordContraction n v Z)) +
          (toUniv lam (.form 0) (formContraction (v.deriv b) (wordClass (n + 1) Z)) + toUniv lam (.word n) (wordContraction n (v.deriv b) Z))
    have h5 : wordContraction n v Z ∈ generatorSpace (H := 3) (.word n) := HTProof.Graded.wordContraction_mem v n hZ.1
    rw [h4 (n + 1) hZ, h2, map_add, map_add, derivUniv_toUniv lam b (.word n) h5]
    abel

/-- **The commutator of the contraction with a total derivative** is the contraction with the derivative of the vector field. -/
theorem contraction_derivUniv {lam : ℂ} (hlam : lam ≠ 0) (v : PolyField 3) (b : Fin 3) (x : UnivAlg) :
    contraction lam v (derivUniv b x) = derivUniv b (contraction lam v x) + contraction lam (v.deriv b) x := by
  have h : contraction lam v ∘ₗ derivUniv b - derivUniv b ∘ₗ contraction lam v = contraction lam (v.deriv b) := by
    refine derivation_ext (s := reflectFields univOdd 0) (fun z => ?_) (contraction_scalar lam _) (fun x y => ?_) (contraction_mul lam _)
      fun g => ?_
    · rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, derivUniv_scalar, contraction_scalar, map_zero, map_zero, sub_zero]
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, derivUniv_mul, contraction_mul, map_add, derivUniv_reflect, sub_mul, mul_sub]
      abel
    · obtain ⟨γ, Z, hZ, h⟩ := exists_toUniv hlam g
      rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← h, derivUniv_toUniv lam b γ hZ,
        contraction_toUniv hlam v γ (totalMomentum_mul_mem hZ b), contraction_toUniv hlam v γ hZ, contraction_toUniv hlam _ γ hZ,
        contractUniv_momentum lam v b γ hZ, add_sub_cancel_left]
  have h1 := LinearMap.congr_fun h x
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, sub_eq_iff_eq_add] at h1
  rw [h1, add_comm]

/-- **The commutator of the Lie derivative with a total derivative.** -/
theorem lie_derivUniv {lam : ℂ} (hlam : lam ≠ 0) (v : PolyField 3) (b : Fin 3) (x : UnivAlg) :
    lie lam v (derivUniv b x) = derivUniv b (lie lam v x) + lie lam (v.deriv b) x := by
  simp only [lie_apply, contraction_derivUniv hlam, dCL_Alg_derivUniv, map_add]
  abel

/-! ### The contraction is linear in the vector field -/

theorem contractUniv_add (lam : ℂ) (v w : PolyField 3) (γ : Generator) (Z : Cochain 3) :
    contractUniv lam (v + w) γ Z = contractUniv lam v γ Z + contractUniv lam w γ Z := by
  match γ with
  | .form l => simp only [contractUniv, LinearMap.comp_apply, map_add, LinearMap.add_apply]
  | .word 0 => simp only [contractUniv, LinearMap.comp_apply, map_add, LinearMap.add_apply]
  | .word (n + 1) => simp only [contractUniv, LinearMap.comp_apply, map_add, LinearMap.add_apply]; abel

theorem contractUniv_smul (lam z : ℂ) (v : PolyField 3) (γ : Generator) (Z : Cochain 3) :
    contractUniv lam (z • v) γ Z = z • contractUniv lam v γ Z := by
  match γ with
  | .form l => simp only [contractUniv, LinearMap.comp_apply, map_smul, LinearMap.smul_apply]
  | .word 0 => simp only [contractUniv, LinearMap.comp_apply, map_smul, LinearMap.smul_apply]
  | .word (n + 1) => simp only [contractUniv, LinearMap.comp_apply, map_smul, LinearMap.smul_apply, LinearMap.add_apply, smul_add]

/-- **The contraction as a linear function of the vector field.** -/
def contractionHom {lam : ℂ} (hlam : lam ≠ 0) : PolyField 3 →ₗ[ℂ] Module.End ℂ UnivAlg where
  toFun := contraction lam
  map_add' v w := derivation_ext (s := reflectFields univOdd 0) (contraction_scalar lam _) (fun z => by
      rw [LinearMap.add_apply, contraction_scalar, contraction_scalar, add_zero]) (contraction_mul lam _) (fun x y => by
        simp only [LinearMap.add_apply, contraction_mul, add_mul, mul_add]; abel) fun g => by
      obtain ⟨γ, Z, hZ, h⟩ := exists_toUniv hlam g
      rw [LinearMap.add_apply, ← h, contraction_toUniv hlam _ γ hZ, contraction_toUniv hlam _ γ hZ, contraction_toUniv hlam _ γ hZ,
        contractUniv_add]
  map_smul' z v := derivation_ext (s := reflectFields univOdd 0) (contraction_scalar lam _) (fun z' => by
      rw [LinearMap.smul_apply, contraction_scalar, smul_zero]) (contraction_mul lam _) (fun x y => by
        simp only [RingHom.id_apply, LinearMap.smul_apply, contraction_mul, smul_add, smul_mul_assoc, mul_smul_comm]) fun g => by
      obtain ⟨γ, Z, hZ, h⟩ := exists_toUniv hlam g
      rw [RingHom.id_apply, LinearMap.smul_apply, ← h, contraction_toUniv hlam _ γ hZ, contraction_toUniv hlam _ γ hZ, contractUniv_smul]

/-- **The Lie derivative as a linear function of the vector field.** -/
def lieHom {lam : ℂ} (hlam : lam ≠ 0) : PolyField 3 →ₗ[ℂ] Module.End ℂ UnivAlg where
  toFun := lie lam
  map_add' v w := LinearMap.ext fun x => by
    have h := fun y => LinearMap.congr_fun ((contractionHom hlam).map_add v w) y
    change ∀ y, contraction lam (v + w) y = contraction lam v y + contraction lam w y at h
    simp only [LinearMap.add_apply, lie_apply, h, map_add]
    abel
  map_smul' z v := LinearMap.ext fun x => by
    have h := fun y => LinearMap.congr_fun ((contractionHom hlam).map_smul z v) y
    change ∀ y, contraction lam (z • v) y = z • contraction lam v y at h
    simp only [RingHom.id_apply, LinearMap.smul_apply, lie_apply, h, map_smul, smul_add]

/-! ### The Casimir element -/

open MvPolynomial (X)

/-- **The contraction with the Casimir element** of the Lie algebra `sl(4)` of the vector fields `∂_a`, `x_a ∂_b` and `x_a e`:
`∑_k I(v_k) L(v^k) = I(e) L(e) + ∑_(a,b) I(x_b ∂_a) L(x_a ∂_b) - ∑_a (I(x_a e) L(∂_a) + I(∂_a) L(x_a e))`. -/
def casimir (lam : ℂ) : UnivAlg →ₗ[ℂ] UnivAlg :=
  contraction lam .euler ∘ₗ lie lam .euler + ∑ a, ∑ b, contraction lam (.single a (X b)) ∘ₗ lie lam (.single b (X a)) -
    ∑ a, (contraction lam (.mulEuler a) ∘ₗ lie lam (.single a 1) + contraction lam (.single a 1) ∘ₗ lie lam (.mulEuler a))

theorem casimir_apply (lam : ℂ) (x : UnivAlg) : casimir lam x = contraction lam .euler (lie lam .euler x) +
    ∑ a, ∑ b, contraction lam (.single a (X b)) (lie lam (.single b (X a)) x) -
      ∑ a, (contraction lam (.mulEuler a) (lie lam (.single a 1) x) + contraction lam (.single a 1) (lie lam (.mulEuler a) x)) := by
  simp only [casimir, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply]

theorem casimir_scalar (lam : ℂ) (z : ℂ) : casimir lam (algebraMap ℂ UnivAlg z) = 0 := by
  simp only [casimir_apply, lie_scalar, map_zero, Finset.sum_const_zero, add_zero, sub_zero]

/-- **The contraction with the Casimir element commutes with the total derivatives**, because the Casimir element is invariant under
translations. -/
theorem casimir_derivUniv {lam : ℂ} (hlam : lam ≠ 0) (b : Fin 3) (x : UnivAlg) :
    casimir lam (derivUniv b x) = derivUniv b (casimir lam x) := by
  have hI (v w : PolyField 3) (y : UnivAlg) : contraction lam (v + w) y = contraction lam v y + contraction lam w y :=
    LinearMap.congr_fun ((contractionHom hlam).map_add v w) y
  have hI' (z : ℂ) (v : PolyField 3) (y : UnivAlg) : contraction lam (z • v) y = z • contraction lam v y :=
    LinearMap.congr_fun ((contractionHom hlam).map_smul z v) y
  have hI0 (y : UnivAlg) : contraction lam 0 y = 0 := LinearMap.congr_fun (contractionHom hlam).map_zero y
  have hL (v w : PolyField 3) (y : UnivAlg) : lie lam (v + w) y = lie lam v y + lie lam w y := LinearMap.congr_fun ((lieHom hlam).map_add v w) y
  have hL' (z : ℂ) (v : PolyField 3) (y : UnivAlg) : lie lam (z • v) y = z • lie lam v y := LinearMap.congr_fun ((lieHom hlam).map_smul z v) y
  have hL0 (y : UnivAlg) : lie lam 0 y = 0 := LinearMap.congr_fun (lieHom hlam).map_zero y
  simp only [casimir_apply, lie_derivUniv hlam, contraction_derivUniv hlam, PolyField.deriv_translation, PolyField.deriv_linear,
    PolyField.deriv_euler, PolyField.deriv_mulEuler, map_add, map_sub, map_sum, map_smul, hI, hI', hI0, hL, hL', hL0, map_zero,
    Finset.sum_add_distrib]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ite_true]
  abel

/-- **The homotopy formula for the Casimir element**: `D S + S D = ∑_k L(v_k) L(v^k)`. -/
theorem dCL_casimir (lam : ℂ) (x : UnivAlg) : dCL_Alg lam (casimir lam x) + casimir lam (dCL_Alg lam x) =
    lie lam .euler (lie lam .euler x) + ∑ a, ∑ b, lie lam (.single a (X b)) (lie lam (.single b (X a)) x) -
      ∑ a, (lie lam (.mulEuler a) (lie lam (.single a 1) x) + lie lam (.single a 1) (lie lam (.mulEuler a) x)) := by
  have h (v w : PolyField 3) : dCL_Alg lam (contraction lam v (lie lam w x)) + contraction lam v (lie lam w (dCL_Alg lam x)) =
      lie lam v (lie lam w x) := by rw [← dCL_lie, ← lie_apply]
  simp only [casimir_apply, map_sub, map_add, map_sum, ← h, Finset.sum_add_distrib]
  abel

/-! ### Local functionals -/

/-- **Operators on the local functionals.** An operator which maps total derivatives to sums of total derivatives acts on the local
functionals. -/
def onFunctionals (T : UnivAlg →ₗ[ℂ] UnivAlg) (h : ∀ a x, algToUnivIn (T (derivUniv a x)) = 0) : UnivIn →ₗ[ℂ] UnivIn :=
  totalsUniv.liftQ (algToUnivIn ∘ₗ T ∘ₗ (positive univOdd 0).subtype) (show totalsUniv ≤ _ from iSup_le fun a => by
    rintro _ ⟨x, rfl⟩
    exact h a x.val)

theorem onFunctionals_apply {T : UnivAlg →ₗ[ℂ] UnivAlg} (h : ∀ a x, algToUnivIn (T (derivUniv a x)) = 0)
    (h0 : ∀ z : ℂ, T (algebraMap ℂ UnivAlg z) = 0) (x : UnivAlg) : onFunctionals T h (algToUnivIn x) = algToUnivIn (T x) := by
  refine (Submodule.liftQ_apply totalsUniv _ (remove univOdd 0 x)).trans ?_
  change algToUnivIn (T (remove univOdd 0 x).val) = _
  rw [remove_val, map_sub, h0, sub_zero]

theorem algToUnivIn_surjective (u : UnivIn) : ∃ x : UnivAlg, constant univOdd 0 x = 0 ∧ algToUnivIn x = u := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective u
  refine ⟨y.val, y.prop, ?_⟩
  change totalsUniv.mkQ (remove univOdd 0 y.val) = totalsUniv.mkQ y
  congr 1
  apply Subtype.ext
  have hy : constant univOdd 0 y.val = 0 := y.prop
  rw [remove_val, hy, map_zero, sub_zero]

/-- **The contraction with the Casimir element on local functionals.** -/
def casimirIn {lam : ℂ} (hlam : lam ≠ 0) : UnivIn →ₗ[ℂ] UnivIn :=
  onFunctionals (casimir lam) fun a x => by rw [casimir_derivUniv hlam, algToUnivIn_derivUniv]

theorem casimirIn_apply {lam : ℂ} (hlam : lam ≠ 0) (x : UnivAlg) : casimirIn hlam (algToUnivIn x) = algToUnivIn (casimir lam x) :=
  onFunctionals_apply _ (casimir_scalar lam) x

/-- **The Lie derivative along the linear vector field** `x_a ∂/∂x_b` on local functionals. -/
def linearIn {lam : ℂ} (hlam : lam ≠ 0) (a b : Fin 3) : UnivIn →ₗ[ℂ] UnivIn :=
  onFunctionals (lie lam (.single b (X a))) fun c x => by
    rw [lie_derivUniv hlam, map_add, algToUnivIn_derivUniv, zero_add, PolyField.deriv_linear]
    have h := LinearMap.congr_fun ((lieHom hlam).map_smul (if a = c then (1 : ℂ) else 0) (PolyField.single b 1)) x
    change lie lam ((if a = c then (1 : ℂ) else 0) • PolyField.single b 1) x = (if a = c then (1 : ℂ) else 0) • lie lam (.single b 1) x at h
    rw [h, lie_translation hlam, map_smul, algToUnivIn_derivUniv, smul_zero]

theorem linearIn_apply {lam : ℂ} (hlam : lam ≠ 0) (a b : Fin 3) (x : UnivAlg) :
    linearIn hlam a b (algToUnivIn x) = algToUnivIn (lie lam (.single b (X a)) x) := onFunctionals_apply _ (lie_scalar lam _) x

/-- **Covariant functionals of the weight `w`**: a linear change `A` of the coordinates multiplies them by `det(A)^w`. This is the
infinitesimal form. -/
def IsCovariant {lam : ℂ} (hlam : lam ≠ 0) (w : ℂ) (u : UnivIn) : Prop := ∀ a b, linearIn hlam a b u = if a = b then w • u else 0

/-- **The homotopy formula on covariant functionals**: `D S + S D = 12 w (w - 1)`. -/
theorem casimirIn_homotopy {lam : ℂ} (hlam : lam ≠ 0) {w : ℂ} {u : UnivIn} (hu : IsCovariant hlam w u) :
    dCL_In lam (casimirIn hlam u) + casimirIn hlam (dCL_In lam u) = (12 * w * (w - 1)) • u := by
  obtain ⟨x, -, rfl⟩ := algToUnivIn_surjective u
  have hE (y : UnivAlg) : lie lam .euler y = ∑ a, lie lam (.single a (X a)) y := by
    have h := LinearMap.congr_fun (congrArg (lieHom hlam) PolyField.euler_eq_sum) y
    rw [map_sum, LinearMap.sum_apply] at h
    exact h
  have h1 (a b : Fin 3) : algToUnivIn (lie lam (.single b (X a)) x) = if a = b then w • algToUnivIn x else 0 := by
    rw [← linearIn_apply hlam, hu a b]
  have h2 (a b : Fin 3) (y : UnivAlg) : algToUnivIn (lie lam (.single b (X a)) y) = linearIn hlam a b (algToUnivIn y) :=
    (linearIn_apply hlam a b y).symm
  -- the Euler field
  have h3 : algToUnivIn (lie lam .euler x) = (3 * w) • algToUnivIn x := by
    rw [hE, map_sum]
    simp only [h1, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have h4 : algToUnivIn (lie lam .euler (lie lam .euler x)) = (3 * w * (3 * w)) • algToUnivIn x := by
    rw [hE, map_sum]
    simp only [h2, h3, map_smul, hu _ _, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    push_cast
    ring
  have h5 : algToUnivIn (∑ a, ∑ b, lie lam (.single a (X b)) (lie lam (.single b (X a)) x)) = (3 * w * w) • algToUnivIn x := by
    simp only [map_sum, h2, hu _ _]
    simp only [apply_ite, map_smul, map_zero, hu _ _, ite_true, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    push_cast
    ring
  have h6 : algToUnivIn (∑ a, (lie lam (.mulEuler a) (lie lam (.single a 1) x) + lie lam (.single a 1) (lie lam (.mulEuler a) x))) =
      (12 * w) • algToUnivIn x := by
    have h7 (a : Fin 3) : algToUnivIn (lie lam (.mulEuler a) (lie lam (.single a 1) x) + lie lam (.single a 1) (lie lam (.mulEuler a) x)) =
        (4 * w) • algToUnivIn x := by
      have h8 (v v' : PolyField 3) (y : UnivAlg) : lie lam (v + v') y = lie lam v y + lie lam v' y :=
        LinearMap.congr_fun ((lieHom hlam).map_add v v') y
      rw [lie_translation hlam, lie_derivUniv hlam, PolyField.deriv_mulEuler, ite_eq_left rfl, one_smul, h8, map_add, map_add, map_add,
        algToUnivIn_derivUniv, zero_add, add_zero, h3, h1, ite_eq_left rfl, ← add_smul]
      congr 1
      ring
    rw [map_sum, Finset.sum_congr rfl fun a _ => h7 a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    congr 1
    push_cast
    ring
  rw [casimirIn_apply, dCL_In_algToUnivIn, dCL_In_algToUnivIn, casimirIn_apply, ← map_add, dCL_casimir, map_sub, map_add, h4, h5, h6,
    ← add_smul, ← sub_smul]
  congr 1
  ring

end BCOV.Recursion
end

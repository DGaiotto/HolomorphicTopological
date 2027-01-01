module

public import HTProof.Contraction.Algebra.WordRotations
public import Mathlib.Data.Matrix.Diagonal

/-!
# Words and linear changes of the coordinates

Layer A. A matrix `A` acts on the polynomials in vectors and forms by `y_j^a ↦ ∑_b A_ba y_j^b` and `θ_a ↦ ∑_b A_ba θ_b` (`vectorChange`).
This homomorphism commutes with the operators which are defined without the use of coordinates. These are

* the choice of letters and the degrees, if they do not depend on the component of a letter (`vectorChange_keep`, `vectorChange_shifts`),
* the substitutions of sums of the vectors `y_j` for these vectors (`vectorChange_momentumHom`), like the product of neighbours in a word,
* the exterior derivative in a vector and the contraction of the forms with a vector (`vectorChange_exteriorD`, `vectorChange_contract`),
* and what is built from them: the sums over the rotations, the products of neighbours in a cyclic word, the form of a word, the word of a
  form, and the homotopy for words (`vectorChange_wordHomotopy`).

The proofs compare the values on the letters, because homomorphisms and derivations are determined by these values.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {H : ℕ}

/-! ### Linear changes of the coordinates -/

/-- **A linear change of the coordinates**: `y_j^a ↦ ∑_b A_ba y_j^b` and `θ_a ↦ ∑_b A_ba θ_b`. -/
def vectorChange (A : Matrix (Fin H) (Fin H) ℂ) : Cochain H →ₐ[ℂ] Cochain H :=
  subst (fun
    | .mom j a => ∑ b, A b a • mom j b
    | .form a => ∑ b, A b a • form b) fun x => by
      cases x with
      | mom j a => exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (mom_mem j b)
      | form a => exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (form_mem b)

/-- **The derivation of a linear change of the coordinates**: `y_j^c ↦ y_j^d`, `θ_c ↦ θ_d`, and the other letters go to zero. -/
def linearDerivation (c d : Fin H) : Module.End ℂ (Cochain H) :=
  derivation 0 (fun
    | .mom j a => if a = c then mom j d else 0
    | .form a => if a = c then form d else 0) fun x => by
      rw [zero_add]
      cases x with
      | mom j a =>
        change (if a = c then mom j d else 0) ∈ parts _ _
        split
        exacts [mom_mem j d, Submodule.zero_mem _]
      | form a =>
        change (if a = c then form d else 0) ∈ parts _ _
        split
        exacts [form_mem d, Submodule.zero_mem _]

variable (A : Matrix (Fin H) (Fin H) ℂ)

/-! ### The letters -/

theorem vectorChange_mom (j : ℕ) (a : Fin H) : vectorChange A (mom j a) = ∑ b, A b a • mom j b := subst_var _ _

theorem vectorChange_form (a : Fin H) : vectorChange A (form a) = ∑ b, A b a • form b := subst_var _ _

theorem vectorChange_parity (x : ChainLetter H) : vectorChange A (var _ x) ∈ parts _ x.parity := subst_mem _ (var_mem x)

/-- **The letters which occur**, for properties of the letters which do not depend on the component. -/
theorem vectorChange_lettersIn {Q : ChainLetter H → Prop} (h : ∀ j a b, Q (.mom j a) → Q (.mom j b)) (h' : ∀ a b, Q (.form a) → Q (.form b))
    {Z : Cochain H} (hZ : Z ∈ lettersIn _ Q) : vectorChange A Z ∈ lettersIn _ Q :=
  algHom_mem_lettersIn (fun x hx => by
    cases x with
    | mom j a =>
      exact (vectorChange_mom A j a).symm ▸ Subalgebra.sum_mem _ fun b _ => Subalgebra.smul_mem _ (var_mem_lettersIn (h j a b hx)) _
    | form a =>
      exact (vectorChange_form A a).symm ▸ Subalgebra.sum_mem _ fun b _ => Subalgebra.smul_mem _ (var_mem_lettersIn (h' a b hx)) _) hZ

/-- **The choice of letters**, for properties of the letters which do not depend on the component. -/
theorem vectorChange_keep {Q : ChainLetter H → Prop} (h : ∀ j a b, Q (.mom j a) → Q (.mom j b)) (h' : ∀ a b, Q (.form a) → Q (.form b))
    (Z : Cochain H) : vectorChange A (keep _ Q Z) = keep _ Q (vectorChange A Z) := by
  refine (keep_algHom_comm (fun x hx => vectorChange_lettersIn A h h' (var_mem_lettersIn hx)) (fun x hx => ?_) Z).symm
  cases x with
  | mom j a =>
    have h1 (b : Fin H) : keep _ Q (mom j b) = 0 := (keep_var _ _).trans (ite_eq_right fun hb => hx (h j b a hb))
    exact (congrArg _ (vectorChange_mom A j a)).trans (by simp [h1])
  | form a =>
    have h1 (b : Fin H) : keep _ Q (form b) = 0 := (keep_var _ _).trans (ite_eq_right fun hb => hx (h' b a hb))
    exact (congrArg _ (vectorChange_form A a)).trans (by simp [h1])

/-- **The degrees**, if they do not depend on the component. -/
theorem vectorChange_shifts {deg : ChainLetter H → ℤ} (h : ∀ j a b, deg (.mom j a) = deg (.mom j b))
    (h' : ∀ a b, deg (.form a) = deg (.form b)) : ShiftsDegree deg deg 0 (vectorChange A).toLinearMap :=
  algHom_shifts fun x => by
    cases x with
    | mom j a =>
      exact (vectorChange_mom A j a).symm ▸ IsHomogeneous.sum fun b _ => ((homogeneous_var _).cast (h j b a)).smul _
    | form a =>
      exact (vectorChange_form A a).symm ▸ IsHomogeneous.sum fun b _ => ((homogeneous_var _).cast (h' b a)).smul _

/-! ### Substitutions of vectors -/

/-- **Substitutions of vectors** `f_j` for the `y_j` commute with a linear change of the coordinates, if it changes the `f_j` like the
`y_j`. -/
theorem vectorChange_momentumHom {f : ℕ → Fin H → Cochain H} {hf : ∀ j a, f j a ∈ parts _ 0}
    (h : ∀ j a, vectorChange A (f j a) = ∑ b, A b a • f j b) (Z : Cochain H) :
    vectorChange A (momentumHom f hf Z) = momentumHom f hf (vectorChange A Z) := by
  refine momentumHom_congr' (φ := (vectorChange A).comp (momentumHom f hf)) (ψ := (momentumHom f hf).comp (vectorChange A))
    (fun j a => ?_) (fun a => ?_) Z
  · simp only [AlgHom.comp_apply, momentumHom_mom, vectorChange_mom, map_sum, map_smul, h]
  · simp only [AlgHom.comp_apply, momentumHom_form, vectorChange_form, map_sum, map_smul]

theorem vectorChange_laterSum (n : ℕ) (a : Fin H) : vectorChange A (laterSum n a) = ∑ b, A b a • laterSum n b := by
  simp only [laterSum, map_sum, vectorChange_mom, Finset.smul_sum]
  exact Finset.sum_comm

theorem vectorChange_merge (i : ℕ) (Z : Cochain H) : vectorChange A (merge i Z) = merge i (vectorChange A Z) :=
  vectorChange_momentumHom A (fun j a => by split_ifs <;> simp [vectorChange_mom, Finset.sum_add_distrib]) Z

theorem vectorChange_rotate (n : ℕ) (Z : Cochain H) : vectorChange A (rotate n Z) = rotate n (vectorChange A Z) :=
  vectorChange_momentumHom A (fun j a => by split_ifs <;> exact vectorChange_mom A _ a) Z

theorem vectorChange_shear (n : ℕ) (Z : Cochain H) : vectorChange A (shear n Z) = shear n (vectorChange A Z) :=
  vectorChange_momentumHom A (fun j a => by
    split_ifs <;> simp [vectorChange_mom, vectorChange_laterSum, smul_sub, Finset.sum_sub_distrib]) Z

theorem vectorChange_unshear (n : ℕ) (Z : Cochain H) : vectorChange A (unshear n Z) = unshear n (vectorChange A Z) :=
  vectorChange_momentumHom A (fun j a => by split_ifs <;> simp [vectorChange_mom, vectorChange_laterSum, Finset.sum_add_distrib]) Z

theorem vectorChange_zeroPoint (Z : Cochain H) : vectorChange A (zeroPoint Z) = zeroPoint (vectorChange A Z) :=
  vectorChange_momentumHom A (fun j a => by split_ifs <;> simp [vectorChange_mom]) Z

/-! ### Derivatives and contractions -/

theorem vectorChange_exteriorD (Z : Cochain H) : vectorChange A (exteriorD Z) = exteriorD (vectorChange A Z) :=
  Rule.hom_derivation (vectorChange_parity A) (fun x => by
    cases x with
    | mom j a =>
      change vectorChange A (if j = 1 then form a else 0) = exteriorD (vectorChange A (mom j a))
      simp only [vectorChange_mom, map_sum, map_smul, exteriorD_mom]
      split_ifs <;> simp [vectorChange_form]
    | form a =>
      change vectorChange A 0 = exteriorD (vectorChange A (form a))
      simp [vectorChange_form, exteriorD_form]) Z

theorem vectorChange_contract (j : ℕ) (Z : Cochain H) : vectorChange A (contract (mom j) Z) = contract (mom j) (vectorChange A Z) := by
  obtain ⟨W, hW, h, h1, h2⟩ := exists_contract_derivation (isVector_mom (H := H) j)
  rw [h]
  refine Rule.hom_derivation (vectorChange_parity A) (fun x => ?_) Z
  rw [← h]
  cases x with
  | mom i a =>
    rw [h1, map_zero]
    change 0 = contract (mom j) (vectorChange A (mom i a))
    simp [vectorChange_mom, fun b => contract_of_momentum (mom (H := H) j) (isVector_mom i b)]
  | form a =>
    rw [h2]
    change vectorChange A (mom j a) = contract (mom j) (vectorChange A (form a))
    simp [vectorChange_mom, vectorChange_form, contract_form]

/-! ### Words and forms -/

theorem vectorChange_average (n : ℕ) (Z : Cochain H) : vectorChange A (average n Z) = average n (vectorChange A Z) := by
  have h (k : ℕ) : vectorChange A ((turn n ^ k) Z) = (turn n ^ k) (vectorChange A Z) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, turn_apply, map_smul, vectorChange_rotate, ih]; rfl
  rw [average_apply, map_sum, average_apply]
  exact Finset.sum_congr rfl fun k _ => h k

theorem vectorChange_wordClass (n : ℕ) (Z : Cochain H) : vectorChange A (wordClass n Z) = wordClass n (vectorChange A Z) := by
  rw [wordClass_apply, map_smul, wordClass_apply, ← vectorChange_shear]
  exact congrArg _ (cochainClass_comm (T := (vectorChange A).toLinearMap) (vectorChange_zeroPoint A) (vectorChange_exteriorD A) n _)

/-- **The homotopy for words and a linear change of the coordinates.** -/
theorem vectorChange_wordHomotopy (n : ℕ) (Z : Cochain H) : vectorChange A (wordHomotopy n Z) = wordHomotopy n (vectorChange A Z) := by
  have h (Z : Cochain H) : vectorChange A (pointHomotopy Z) = pointHomotopy (vectorChange A Z) := by
    rw [pointHomotopy_apply, vectorChange_contract]
    exact congrArg _ ((vectorChange_shifts A (fun _ _ _ => rfl) fun _ _ => rfl).comm _ Z).symm
  rw [wordHomotopy_apply, vectorChange_unshear, wordHomotopy_apply, ← vectorChange_shear]
  exact congrArg _ (cochainHomotopy_comm (T := (vectorChange A).toLinearMap) (vectorChange_zeroPoint A) (vectorChange_merge A 1)
    (vectorChange_exteriorD A) h n _)

/-- **The projections to the polynomials for the generators.** -/
theorem vectorChange_generatorPart (g : Generator) (Z : Cochain H) :
    vectorChange A (generatorPart g Z) = generatorPart g (vectorChange A Z) := by
  cases g with
  | form l => exact vectorChange_keep A (fun _ _ _ h => h) (fun _ _ h => h) Z
  | word n =>
    change vectorChange A (((n + 1 : ℕ) : ℂ)⁻¹ • average n (keep _ _ Z)) = ((n + 1 : ℕ) : ℂ)⁻¹ • average n (keep _ _ (vectorChange A Z))
    rw [map_smul, vectorChange_average, vectorChange_keep A (fun _ _ _ h => h) (fun _ _ h => h)]

theorem vectorChange_mem {g : Generator} {Z : Cochain H} (hZ : Z ∈ generatorSpace g) : vectorChange A Z ∈ generatorSpace g := by
  rw [← generatorPart_of_mem hZ, vectorChange_generatorPart]
  exact generatorPart_mem g _

end HTProof.Graded

end

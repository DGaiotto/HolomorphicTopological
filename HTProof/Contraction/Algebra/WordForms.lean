module

public import HTProof.Contraction.Algebra.CyclicForms

/-!
# Cyclic words and their forms

Layer A. A word with `n + 1` letters is **cyclic** if it is invariant under the signed rotations (`cyclicSpace`). The map `cyclicPart n` is
the projection to the cyclic words. The products of neighbours map cyclic words to cyclic words (`cyclicD_mem`). The word of a form is
cyclic if the contraction of the form with the total momentum is zero (`closedWord_mem`).

**The form of a word** with `n + 1` letters (`wordClass`) is its multilinear alternating part, as a form in the total momentum. It is zero
for the products of neighbours (`wordClass_cyclicD`), and it is `ω` for the word of the form `ω` (`wordClass_closedWord`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {H : ℕ}

/-! ### The degree in all letters -/

/-- All letters have the degree one. -/
def wordDegree (_ : ChainLetter H) : ℤ := 1

/-- **The operator of the degree** in all letters. -/
def degreeW : Module.End ℂ (Cochain H) := weightOperator wordDegree 0

/-! ### The space of cyclic words -/

/-- **The cyclic words** with `n + 1` letters: they are invariant under the signed rotations. -/
def cyclicSpace (n : ℕ) : Submodule ℂ (Cochain H) where
  carrier := {X | X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)) ∧ turn n X = X}
  add_mem' hX hY := ⟨Subalgebra.add_mem _ hX.1 hY.1, by rw [map_add, hX.2, hY.2]⟩
  zero_mem' := ⟨Subalgebra.zero_mem _, map_zero _⟩
  smul_mem' z X hX := ⟨Subalgebra.smul_mem _ hX.1 z, by rw [map_smul, hX.2]⟩

/-- **The projection to the cyclic words**: other letters are zero, and then all rotations are averaged. -/
def cyclicPart (n : ℕ) : Module.End ℂ (Cochain H) :=
  ((n + 1 : ℕ) : ℂ)⁻¹ • average n ∘ₗ (keep _ (ChainLetter.VectorsUpto (n + 1))).toLinearMap

theorem cyclicPart_mem (n : ℕ) (X : Cochain H) : cyclicPart n X ∈ cyclicSpace n := by
  have h := keep_mem_lettersIn (ChainLetter.VectorsUpto (n + 1)) X
  exact Submodule.smul_mem _ _ ⟨average_vectors h, turn_average h⟩

theorem cyclicPart_of_mem {n : ℕ} {X : Cochain H} (hX : X ∈ cyclicSpace n) : cyclicPart n X = X := by
  change ((n + 1 : ℕ) : ℂ)⁻¹ • average n (keep _ (ChainLetter.VectorsUpto (n + 1)) X) = X
  rw [keep_of_mem hX.1, average_of_turn hX.2, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]

theorem cyclicD_mem {n : ℕ} {X : Cochain H} (hX : X ∈ cyclicSpace n) : cyclicD n X ∈ cyclicSpace (n + 1) := by
  refine ⟨cyclicD_vectors hX.1, ?_⟩
  have h := cyclicD_turn hX.1
  rw [hX.2, sub_self, map_zero] at h
  exact (sub_eq_zero.mp h).symm

/-- The word of a form is cyclic if the contraction of the form with the total momentum is zero. -/
theorem closedWord_mem {n : ℕ} {ω : Cochain H} (hω : ω ∈ lettersIn _ (ChainLetter.Upto 1))
    (hd : IsHomogeneous formDegree (n : ℤ) ω) (h : contract (mom 0) ω = 0) : closedWord n ω ∈ cyclicSpace n :=
  ⟨closedWord_vectors hω hd, turn_closedWord hω h⟩

/-! ### The form of a word -/

/-- **The form of a word** with `n + 1` letters: its multilinear alternating part, as a form in the total momentum. -/
def wordClass (n : ℕ) : Module.End ℂ (Cochain H) := (n.factorial : ℂ)⁻¹ • cochainClass n ∘ₗ (shear n).toLinearMap

theorem wordClass_apply (n : ℕ) (X : Cochain H) : wordClass n X = (n.factorial : ℂ)⁻¹ • cochainClass n (shear n X) := rfl

section Words

variable {n : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)))

include hX

theorem wordClass_upto : wordClass n X ∈ lettersIn _ (ChainLetter.Upto (H := H) 1) :=
  Subalgebra.smul_mem _ (cochainClass_upto n (vectors_upto (shear_vectors hX))) _

theorem wordClass_homogeneous : IsHomogeneous formDegree (n : ℤ) (wordClass n X) :=
  (cochainClass_homogeneous n (vectors_momentum (shear_vectors hX))).smul _

/-- **The form of the products of neighbours is zero.** -/
theorem wordClass_cyclicD : wordClass (n + 1) (cyclicD n X) = 0 := by
  rw [wordClass_apply, shear_cyclicD, cochainClass_cochainD n (shear_vectors hX), smul_zero]

end Words

/-- **The form of the word of a form.** -/
theorem wordClass_closedWord {n : ℕ} {ω : Cochain H} (hω : ω ∈ lettersIn _ (ChainLetter.Upto 1))
    (hd : IsHomogeneous formDegree (n : ℤ) ω) : wordClass n (closedWord n ω) = ω := by
  rw [wordClass_apply, shear_closedWord, cochainClass_multilinear hω hd, inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

end HTProof.Graded

end

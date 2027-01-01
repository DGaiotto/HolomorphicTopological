module

public import BCOV.Recursion.Dictionary

/-!
# Matrices of determinant one on the odd letters

The polyvector components of the closed fields change under `SL(3)` by the matrix `sl3PolyMat`. In terms of the complementary odd
letters `θ_a` this is the change `θ_a ↦ ∑_b M_ab θ_b`. The only point which is not clear from the definitions is that the product with an
odd letter is compatible with it (`sl3PolyMat_mulForm`). This is a finite number of identities for the minors of `M`.
-/

@[expose] public section
noncomputable section

namespace BCOV.Recursion

open HTProof TracedSuperAlg
open scoped Classical

set_option linter.unusedSimpArgs false in
/-- **The product with an odd letter** and a matrix of determinant one. -/
theorem sl3PolyMat_mulForm (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M.det = 1) (I J : Finset (Fin 3)) (a : Fin 3) :
    (if a ∈ I then insertSign a (I.erase a) * sl3PolyMat M (I.erase a) J else 0) =
      ∑ b, if b ∈ J then 0 else M a b * insertSign b J * sl3PolyMat M I (insert b J) := by
  have hc : ∀ I : Finset (Fin 3), I = ∅ ∨ (∃ i, I = {i}) ∨ (∃ i, I = {i}ᶜ) ∨ I = Finset.univ := by decide
  -- the sets which occur
  have s1 : ({0, 1} : Finset (Fin 3)) = {2}ᶜ ∧ ({1, 0} : Finset (Fin 3)) = {2}ᶜ ∧ ({0, 2} : Finset (Fin 3)) = {1}ᶜ ∧
      ({2, 0} : Finset (Fin 3)) = {1}ᶜ ∧ ({1, 2} : Finset (Fin 3)) = {0}ᶜ ∧ ({2, 1} : Finset (Fin 3)) = {0}ᶜ := by decide
  have s2 : ∀ i : Fin 3, (insert i {i}ᶜ : Finset (Fin 3)) = Finset.univ := by decide
  have s3 : ∀ i : Fin 3, (Finset.univ : Finset (Fin 3)).erase i = {i}ᶜ := by decide
  have s4 : ({2}ᶜ : Finset (Fin 3)).erase 0 = {1} ∧ ({2}ᶜ : Finset (Fin 3)).erase 1 = {0} ∧ ({1}ᶜ : Finset (Fin 3)).erase 0 = {2} ∧
      ({1}ᶜ : Finset (Fin 3)).erase 2 = {0} ∧ ({0}ᶜ : Finset (Fin 3)).erase 1 = {2} ∧ ({0}ᶜ : Finset (Fin 3)).erase 2 = {1} := by decide
  have n1 : ∀ i j : Fin 3, ({i} : Finset (Fin 3)) ≠ {j}ᶜ := by decide
  have n2 : ∀ i : Fin 3, ({i} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have n3 : ∀ i : Fin 3, ({i}ᶜ : Finset (Fin 3)) ≠ Finset.univ := by decide
  have n4 : ∀ i : Fin 3, (∅ : Finset (Fin 3)) ≠ {i}ᶜ := by decide
  have n5 : (∅ : Finset (Fin 3)) ≠ Finset.univ := by decide
  -- the signs
  have z0 : ∀ a : Fin 3, insertSign a ∅ = 1 := fun a => by simp [insertSign]
  have z1 : ∀ a i : Fin 3, insertSign a {i} = if a = i then 0 else if i < a then -1 else 1 := fun a i => by
    have h : ∀ a i : Fin 3, insertSignZ a {i} = if a = i then 0 else if i < a then -1 else 1 := by decide
    rw [insertSign_eq, h]; split_ifs <;> simp
  have z2 : ∀ a i : Fin 3, insertSign a {i}ᶜ = if a ≠ i then 0 else if a = 1 then -1 else 1 := fun a i => by
    have h : ∀ a i : Fin 3, insertSignZ a {i}ᶜ = if a ≠ i then 0 else if a = 1 then -1 else 1 := by decide
    rw [insertSign_eq, h]; split_ifs <;> simp
  have z3 : ∀ i : Fin 3, shuffleSign {i} {i}ᶜ = if i = 1 then -1 else 1 := fun i => by
    have h : ∀ i : Fin 3, shuffleSignZ {i} {i}ᶜ = if i = 1 then -1 else 1 := by decide
    rw [shuffleSign_eq, h]; split_ifs <;> simp
  rw [Matrix.det_fin_three] at hM
  rcases hc I with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;> rcases hc J with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
  all_goals
    try fin_cases i
    all_goals try fin_cases j
    all_goals fin_cases a
    all_goals
      simp +decide [Fin.sum_univ_three, s1, s2, s3, s4, n1, n2, n3, n4, n5, Ne.symm (n1 _ _), Ne.symm (n2 _), Ne.symm (n3 _), Ne.symm (n4 _), Ne.symm n5,
        z0, z1, z2, z3, sl3PolyMat_empty, sl3PolyMat_univ, sl3PolyMat_singleton, sl3PolyMat_compl_singleton, Matrix.adjugate_fin_three]
    all_goals first | ring1 | linear_combination hM | linear_combination -hM

end BCOV.Recursion
end

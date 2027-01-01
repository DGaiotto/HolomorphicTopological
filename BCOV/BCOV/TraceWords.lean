module

public import BCOV.RankRestriction

/-!
# Supertraces of words

The product and the supertrace of `gl(K|K)` in terms of matrix units, and the supertrace `evalTraceAlgFun A w` of the word
`∂^{q_0} A ⋯ ∂^{q_m} A` for a list `w` of multi-indices.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing hiding blockSign
open HTProof.Pairing.Operator TracedSuperAlg
open scoped Classical

section GlAdjointAction

/-- The indices of the rows and columns of `gl(K|K)`. -/
abbrev GlIdx (K : ℕ) := Fin K ⊕ Fin K

/-- The product of `gl(K|K)` in terms of matrix units. -/
theorem matMul_glSuper_apply (K : ℕ) (M N : MatAlg (glSuper K)) (i j : GlIdx K) :
    matMul (glSuper K) M N (i, j) =
      ∑ k : GlIdx K, matAct (glSuper K) (k, j) (M (i, k)) * N (k, j) := by
  unfold matMul
  let ij : (glSuper K).Index := (i, j)
  have h1 : ∀ a : (glSuper K).Index,
      (∑ b : (glSuper K).Index,
        (glSuper K).basis.repr ((glSuper K).basis a * (glSuper K).basis b) ij •
          (matAct (glSuper K) b (M a) * N b)) =
      if a.1 = i then matAct (glSuper K) (a.2, j) (M (i, a.2)) * N (a.2, j) else 0 := by
    intro a
    rcases a with ⟨a1, a2⟩
    let a' : (glSuper K).Index := (a1, a2)
    let b0 : (glSuper K).Index := (a2, j)
    change ∑ b : (glSuper K).Index,
        (glSuper K).basis.repr ((glSuper K).basis a' * (glSuper K).basis b) ij •
          (matAct (glSuper K) b (M a') * N b) =
      if a1 = i then matAct (glSuper K) b0 (M (i, a2)) * N b0 else 0
    rw [Finset.sum_eq_single b0]
    · rw [glBasis_repr_mul]
      by_cases hai : a1 = i
      · subst hai; simp [a', b0, ij]
      · simp [a', b0, ij, hai]
    · intro b _ hne
      rw [glBasis_repr_mul]
      have hf : ¬(a'.2 = b.1 ∧ a'.1 = ij.1 ∧ b.2 = ij.2) := fun ⟨h1, _, h3⟩ =>
        hne (Prod.ext h1.symm h3)
      simp [hf]
    · intro h; exact (h (Finset.mem_univ _)).elim
  change ∑ a : (glSuper K).Index, ∑ b : (glSuper K).Index,
    (glSuper K).basis.repr ((glSuper K).basis a * (glSuper K).basis b) ij •
      (matAct (glSuper K) b (M a) * N b) = _
  simp_rw [h1]
  change ∑ a : GlIdx K × GlIdx K, _ = _
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'; simp [hi']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The supertrace of `gl(K|K)` in terms of matrix units. -/
theorem matStr_glSuper_apply (K : ℕ) (M : MatAlg (glSuper K)) :
    matStr (glSuper K) M = ∑ i : GlIdx K, blockSign K i • M (i, i) := by
  unfold matStr
  change ∑ a : GlIdx K × GlIdx K, _ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · change glStr K (glBasis K (i, i)) • M (i, i) = _
    congr 1
    unfold glStr
    simp only [LinearMap.coe_mk, AddHom.coe_mk, glBasis_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro j _ hji
    have h0 : (glSuper K).str ((glSuper K).basis (i, j)) = 0 := by
      change ∑ k : GlIdx K, blockSign K k * glBasis K (i, j) k k = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [glBasis_apply]
      have hne : ¬(i = k ∧ j = k) := fun ⟨h1, h2⟩ => hji (h2.trans h1.symm)
      simp [hne]
    rw [h0, zero_smul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The product `∂^{q_0} A ⋯ ∂^{q_m} A` for a list of multi-indices. -/
def evalMatWordFun (A : TracedSuperAlg) : List (Fin 3 → ℕ) → MatAlg A
  | [] => fun _ => 0
  | [p] => fun a => jet (bcovOdd A) (.openF a) p
  | p :: q :: rest => matMul A (fun a => jet (bcovOdd A) (.openF a) p) (evalMatWordFun A (q :: rest))

/-- The supertrace of this product. -/
def evalTraceAlgFun (A : TracedSuperAlg) (w : List (Fin 3 → ℕ)) : Alg (bcovOdd A) 3 :=
  matStr A (evalMatWordFun A w)

theorem evalMatWordFun_homog (A : TracedSuperAlg) (w : List (Fin 3 → ℕ)) :
    MatHomog A (decide (w.length % 2 = 1)) (evalMatWordFun A w) := by
  have hneg : ∀ b : Bool, (if (!b) = true then (-1 : ℂ) else 1) = -gradeSign b := by
    intro b; cases b <;> simp [gradeSign]
  induction w with
  | nil => intro a; simp [evalMatWordFun]
  | cons p rest ih =>
    cases rest with
    | nil =>
      intro a
      simp only [evalMatWordFun, List.length_singleton, Nat.one_mod,
        reflect_jet, fieldSign, bcovOdd]
      congr 1
      simpa using hneg (A.isOdd a)
    | cons q tail =>
      have h1 : MatHomog A true (fun a => jet (bcovOdd A) (.openF a) p) := by
        intro a
        simp only [↓reduceIte, reflect_jet, fieldSign, bcovOdd]
        congr 1
        exact hneg (A.isOdd a)
      have hmul := matMul_homog A h1 ih
      have hpar : (true != decide ((q :: tail).length % 2 = 1)) =
          decide ((p :: q :: tail).length % 2 = 1) := by
        simp only [List.length_cons]
        have := Nat.mod_two_eq_zero_or_one (tail.length + 1)
        rcases this with h | h <;> simp [h] <;> omega
      rwa [hpar] at hmul

end GlAdjointAction

end BCOV
end

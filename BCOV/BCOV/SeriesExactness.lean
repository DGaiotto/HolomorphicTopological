module

public import BCOV.Recursion.Primitive

/-!
# Closed series are exact, level by level

Let `O` be an invariant series of the level at least `M ≥ 3`, homogeneous for the ghost number, such that the leading operator `dSeries`
raises its level to `M + 1`. Then there is an invariant series `X` of the level at least `M` and with a ghost number which is lower by one,
such that `O + dSeries lam X` has the level at least `M + 1` (`series_exact`). The series `X` is given by the linear operator
`BCOV.Recursion.primSeries`, and its coefficient of `ε^a` depends only on the coefficients of `ε^a'` in `O` with `a' ≤ a + 3`
(`series_exact_op`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open scoped Classical

/-- **Closed series are exact, level by level**, and the primitive is given by a linear operator which is local in the power of `ε`. -/
theorem series_exact_op :
  ∀ lam : ℂ, lam ≠ 0 → ∀ (g : ℤ) (M : ℕ), 3 ≤ M → ∃ h : USeries →ₗ[ℂ] USeries,
    (∀ O : USeries, O.Typed (g + 1) M → (h O).Typed g M) ∧
    (∀ O : USeries, O.Typed (g + 1) M → O.Inv → (h O).Inv) ∧
    (∀ O : USeries, O.Typed (g + 1) M → O.Inv → (dSeries lam O).Typed (g + 2) (M + 1) →
      (O + dSeries lam (h O)).Typed (g + 1) (M + 1)) ∧
    ∀ a, ∃ A, ∀ O : USeries, (∀ a' ≤ A, ∀ b, O a' b = 0) → ∀ b, h O a b = 0 := by
  intro lam hlam g M hM
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  exact ⟨Recursion.primSeries hlam m, fun O hO => Recursion.primSeries_typed hlam m hO, fun O _ hinv => Recursion.primSeries_inv hlam m hinv,
    fun O hO hinv hcl => Recursion.primSeries_exact hlam (by omega) hO hinv hcl,
    fun a => ⟨a + 3, fun O hO b => Recursion.primSeries_local hlam m hO b⟩⟩

/-- **Closed series are exact, level by level.** -/
theorem series_exact :
  ∀ lam : ℂ, lam ≠ 0 → ∀ (g : ℤ) (M : ℕ), 3 ≤ M → ∀ O : USeries, O.Typed (g + 1) M → O.Inv →
    (dSeries lam O).Typed (g + 2) (M + 1) →
    ∃ X : USeries, X.Typed g M ∧ X.Inv ∧ (O + dSeries lam X).Typed (g + 1) (M + 1) := by
  intro lam hlam g M hM O hO hinv hcl
  obtain ⟨h, h1, h2, h3, -⟩ := series_exact_op lam hlam g M hM
  exact ⟨h O, h1 O hO, h2 O hO hinv, h3 O hO hinv hcl⟩

end BCOV
end

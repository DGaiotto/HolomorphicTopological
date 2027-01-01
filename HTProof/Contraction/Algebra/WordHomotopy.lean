module

public import HTProof.Contraction.Algebra.CochainHomotopy

/-!
# The homotopy for words with a marked letter

Layer A. A word with `n + 1` letters is a polynomial `f(y_0, …, y_n)` in vectors of `ℂ^H`. Let `b f` be the sum of the products of
neighbours in the cyclic word `f` (`cyclicD`), let `ε f` be the form of the word `f` (`wordClass`), and let `ω(X)` be the word of a form `X`
(`closedWord`). Here is an operator `K` from the words with `n + 2` letters to the words with `n + 1` letters (`wordHomotopy`), with

  `b K f + K b f = f - ω(ε f)`   (`wordHomotopy_homotopy`)   and   `K ω(X) = 0`   (`wordHomotopy_closedWord`).

This is true for all words `f` with at least two letters, they need not be invariant under rotations. So every word is the word of its form,
up to `b K + K b`. For words `f` with one letter `b f = 0` (`cyclicD_one_letter`).

**The formula.** Let `P = y_0 + … + y_n` be the total momentum. As a polynomial in `P, y_1, …, y_n` a word is an `n`-cochain with the
parameter `P`, and `b` is the differential of the cochains (`shear_cyclicD`). The operator `K` is the homotopy for the cochains in these
letters (`cochainHomotopy`). It can be written with the integrals which are explained, without a proof, in `CochainHomotopy.lean`. Then
`K f(y_0, …, y_n)` is the sum over `q ≤ min(H, n)` of the integrals over `0 ≤ s_1 ≤ … ≤ s_q ≤ 1` of

  `(-1)^q det(y_i · ∂/∂ξ_j)_(i, j ≤ q) f(y_0 + ∑_j ((1 - s_j) y_j - ξ_j), ξ_1, …, ξ_q, ∑_j s_j y_j, y_(q+1), …, y_n)`   at `ξ = 0`,

where the sums are over `j ≤ q`. The first letter is marked: the operator `K` does not commute with the rotations of the letters.

It commutes with the total momentum (`wordHomotopy_momentum`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {H : ℕ}

/-- **The homotopy for words** with a marked first letter, from `n + 2` to `n + 1` letters. It is the homotopy for the cochains, where the
total momentum is the parameter. -/
def wordHomotopy (n : ℕ) : Module.End ℂ (Cochain H) :=
  (unshear n).toLinearMap ∘ₗ cochainHomotopy n ∘ₗ (shear (n + 1)).toLinearMap

theorem wordHomotopy_apply (n : ℕ) (X : Cochain H) : wordHomotopy n X = unshear n (cochainHomotopy n (shear (n + 1) X)) := rfl

theorem wordHomotopy_vectors (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 2))) :
    wordHomotopy n X ∈ lettersIn _ (ChainLetter.VectorsUpto (H := H) (n + 1)) :=
  unshear_vectors (cochainHomotopy_vectors n (shear_vectors hX))

/-- **Every word is the word of its form**, up to `b K + K b`. -/
theorem wordHomotopy_homotopy (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 2))) :
    cyclicD n (wordHomotopy n X) + wordHomotopy (n + 1) (cyclicD (n + 1) X) = X - closedWord (n + 1) (wordClass (n + 1) X) := by
  have h := congrArg (unshear (n + 1)) (cochainHomotopy_homotopy n (shear_vectors hX))
  rwa [map_add, map_sub, unshear_shear, unshear_cochainD, ← shear_cyclicD, ← closedWord_eq] at h

/-- The products of neighbours in a word with one letter cancel. -/
theorem cyclicD_one_letter {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (0 + 1))) : cyclicD 0 X = 0 := by
  rw [← unshear_shear (0 + 1) (cyclicD 0 X), shear_cyclicD, cochainD_zero (vectors_upto (shear_vectors hX)), map_zero]

/-- **The homotopy is zero on the words of forms.** -/
theorem wordHomotopy_closedWord (n : ℕ) {ω : Cochain H} (hω : ω ∈ lettersIn _ (ChainLetter.Upto 1)) {N : ℤ}
    (hd : IsHomogeneous formDegree N ω) : wordHomotopy n (closedWord (n + 1) ω) = 0 := by
  rw [wordHomotopy_apply, shear_closedWord, cochainHomotopy_multilinear n hω hd, map_zero]

/-- **The homotopy commutes with the total momentum.** -/
theorem wordHomotopy_momentum (n : ℕ) (a : Fin H) (X : Cochain H) :
    wordHomotopy n ((mom 0 a + laterSum (n + 1) a) * X) = (mom 0 a + laterSum n a) * wordHomotopy n X := by
  rw [wordHomotopy_apply, map_mul, shear_momentum, cochainHomotopy_parameter, map_mul, unshear_zero, wordHomotopy_apply]

end HTProof.Graded

end

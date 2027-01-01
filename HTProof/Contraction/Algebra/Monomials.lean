module

public import HTProof.Contraction.Algebra.Contractions

/-!
# Polynomials as linear combinations of monomials

Layer A. Each polynomial in even and odd letters is a linear combination of monomials, that is of
products of letters.

* A property which passes to linear combinations holds for all polynomials if it holds for the
  monomials (`Poly.monomial_induction`). So two linear maps are equal if they agree on the monomials
  (`monomial_ext`).
* `lettersIn_induction` is the induction for the polynomials in the letters with a property `P`.
  Every polynomial contains only finitely many letters (`exists_letters`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {L : Type*} {p : L → ZMod 2}

/-! ### Monomials -/

/-- **Induction over monomials.** A property which passes to linear combinations holds for all
polynomials if it holds for all products of letters. -/
theorem Poly.monomial_induction {C : Poly p → Prop}
    (monomial : ∀ w : List L, C (w.map (var p)).prod) (add : ∀ X Y, C X → C Y → C (X + Y))
    (smul : ∀ (z : ℂ) X, C X → C (z • X)) (X : Poly p) : C X := by
  have h : ∀ w : List L, C ((w.map (var p)).prod * X) := by
    induction X using Poly.induction with
    | one => exact fun w => by rw [mul_one]; exact monomial w
    | cons x X ih =>
      intro w
      have h := ih (w ++ [x])
      rwa [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        mul_assoc] at h
    | add X Y hX hY => exact fun w => by rw [mul_add]; exact add _ _ (hX w) (hY w)
    | smul z X hX => exact fun w => by rw [mul_smul_comm]; exact smul z _ (hX w)
  simpa only [List.map_nil, List.prod_nil, one_mul] using h []

/-- **Two linear maps are equal if they agree on all monomials.** -/
theorem monomial_ext {N : Type*} [AddCommGroup N] [Module ℂ N] {Φ Ψ : Poly p →ₗ[ℂ] N}
    (h : ∀ w : List L, Φ (w.map (var p)).prod = Ψ (w.map (var p)).prod) : Φ = Ψ :=
  LinearMap.ext fun X => by
    induction X using Poly.monomial_induction with
    | monomial w => exact h w
    | add X Y hX hY => rw [map_add, map_add, hX, hY]
    | smul z X hX => rw [map_smul, map_smul, hX]

/-! ### Polynomials in some of the letters -/

section Letters

variable {P : L → Prop}

/-- A polynomial in the letters with the property `P` is kept if the other letters are mapped to
zero. -/
theorem keep_of_mem {X : Poly p} (hX : X ∈ lettersIn p P) : keep p P X = X := by
  induction hX using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨x, hx, rfl⟩ := h; rw [keep_var]; exact ite_eq_left hx
  | algebraMap z => exact AlgHom.commutes _ z
  | add X Y _ _ hX hY => rw [map_add, hX, hY]
  | mul X Y _ _ hX hY => rw [map_mul, hX, hY]

/-- **Induction** for the polynomials in the letters with the property `P`. -/
theorem lettersIn_induction {C : (X : Poly p) → X ∈ lettersIn p P → Prop}
    (one : C 1 (Subalgebra.one_mem _))
    (cons : ∀ x (hx : P x) X (hX : X ∈ lettersIn p P), C X hX →
      C (var p x * X) (Subalgebra.mul_mem _ (var_mem_lettersIn hx) hX))
    (add : ∀ X Y hX hY, C X hX → C Y hY → C (X + Y) (Subalgebra.add_mem _ hX hY))
    (smul : ∀ (z : ℂ) X hX, C X hX → C (z • X) (Subalgebra.smul_mem _ hX z)) {X : Poly p}
    (hX : X ∈ lettersIn p P) : C X hX := by
  have h0 {Y Z : Poly p} (e : Y = Z) (h : ∃ h, C Y h) : ∃ h, C Z h := by subst e; exact h
  have h1 (X : Poly p) : ∃ h, C (keep p P X) h := by
    induction X using Poly.induction with
    | one => exact h0 (map_one _).symm ⟨_, one⟩
    | cons x X ih =>
      obtain ⟨h, ih⟩ := ih
      by_cases hx : P x
      · exact h0 (by rw [map_mul, keep_var, ite_eq_left hx]) ⟨_, cons x hx _ h ih⟩
      · exact h0 (by rw [map_mul, keep_var, ite_eq_right hx, zero_mul, zero_smul])
          ⟨_, smul 0 1 _ one⟩
    | add X Y hX hY =>
      obtain ⟨h, hX⟩ := hX
      obtain ⟨h', hY⟩ := hY
      exact h0 (map_add _ _ _).symm ⟨_, add _ _ h h' hX hY⟩
    | smul z X hX =>
      obtain ⟨h, hX⟩ := hX
      exact h0 (map_smul _ _ _).symm ⟨_, smul z _ h hX⟩
  obtain ⟨h, h2⟩ := h1 X
  simp only [keep_of_mem hX] at h2
  exact h2

/-- **A polynomial contains only finitely many letters.** -/
theorem exists_letters (X : Poly p) : ∃ S : Finset L, X ∈ lettersIn p (· ∈ S) := by
  induction X using Poly.induction with
  | one => exact ⟨∅, Subalgebra.one_mem _⟩
  | cons x X ih =>
    obtain ⟨S, hS⟩ := ih
    exact ⟨insert x S, Subalgebra.mul_mem _ (var_mem_lettersIn (Finset.mem_insert_self x S))
      (lettersIn_mono (fun _ h => Finset.mem_insert_of_mem h) hS)⟩
  | add X Y hX hY =>
    obtain ⟨S, hS⟩ := hX
    obtain ⟨S', hS'⟩ := hY
    exact ⟨S ∪ S', Subalgebra.add_mem _ (lettersIn_mono (fun _ => Finset.mem_union_left _) hS)
      (lettersIn_mono (fun _ => Finset.mem_union_right _) hS')⟩
  | smul z X hX => exact hX.imp fun S hS => Subalgebra.smul_mem _ hS z

end Letters

end HTProof.Graded

end

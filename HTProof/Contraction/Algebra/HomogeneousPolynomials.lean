module

public import HTProof.Contraction.Algebra.PartialDerivatives

/-!
# Homogeneous polynomials

Layer A. Let the even and odd letters have integers as degrees.

* **Operators on the terms of each degree.** `scaleTerms deg f` multiplies the terms of the degree `d` by the number `f d`. A linear map
  adds `e` to the degrees (`ShiftsDegree`) if it commutes with these operators, up to the shift by `e`. For homomorphisms and derivations it
  is enough to look at the letters (`algHom_shifts`, `derivation_shifts`).
* **Homogeneous polynomials.** All terms of `X` have the degree `d` if `scaleTerms deg f X = f d • X` for all `f` (`IsHomogeneous`). The
  degrees of the factors of a product add up (`IsHomogeneous.mul`). The part of the degree `d` of a polynomial is `degreePart deg d`.
* **Letters of the degree zero.** Polynomials in such letters have the degree zero (`homogeneous_of_letters`). If the letters have no
  negative degrees, then there are no polynomials of a negative degree (`eq_zero_of_negative`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {L : Type*} {p : L → ZMod 2}

/-! ### Operators on the terms of each degree -/

/-- **The linear map which multiplies the terms of the degree `d` by `f d`.** -/
def scaleTerms (deg : L → ℤ) (f : ℤ → ℂ) : Poly p →ₗ[ℂ] Poly p :=
  Finsupp.lsum ℂ (fun d => f d • LinearMap.id) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap ∘ₗ (sortTerms p deg).toLinearMap

theorem scaleTerms_prod (deg : L → ℤ) (f : ℤ → ℂ) (w : List L) :
    scaleTerms deg f (w.map (var p)).prod = f (w.map deg).sum • (w.map (var p)).prod := by
  rw [scaleTerms, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, sortTerms_prod]
  exact (Finsupp.lsum_single ℂ _ _ _)

theorem scaleTerms_comp (deg : L → ℤ) (f g : ℤ → ℂ) (X : Poly p) :
    scaleTerms deg f (scaleTerms deg g X) = scaleTerms deg (fun d => f d * g d) X := by
  refine LinearMap.congr_fun (f := scaleTerms deg f ∘ₗ scaleTerms deg g) (monomial_ext fun w => ?_) X
  rw [LinearMap.comp_apply, scaleTerms_prod, map_smul, scaleTerms_prod, scaleTerms_prod, smul_smul, mul_comm]

theorem scaleTerms_one (deg : L → ℤ) (X : Poly p) : scaleTerms deg (fun _ => 1) X = X :=
  LinearMap.congr_fun (g := LinearMap.id) (monomial_ext fun w => by
    rw [scaleTerms_prod, one_smul]; rfl) X

theorem scaleTerms_sub (deg : L → ℤ) (f g : ℤ → ℂ) (X : Poly p) :
    scaleTerms deg (fun d => f d - g d) X = scaleTerms deg f X - scaleTerms deg g X := by
  refine LinearMap.congr_fun (g := scaleTerms deg f - scaleTerms deg g) (monomial_ext fun w => ?_) X
  rw [LinearMap.sub_apply, scaleTerms_prod, scaleTerms_prod, scaleTerms_prod, sub_smul]

/-- The operators for two degrees commute. -/
theorem scaleTerms_comm (deg deg' : L → ℤ) (f g : ℤ → ℂ) (X : Poly p) :
    scaleTerms deg f (scaleTerms deg' g X) = scaleTerms deg' g (scaleTerms deg f X) := by
  refine LinearMap.congr_fun (f := scaleTerms deg f ∘ₗ scaleTerms deg' g) (g := scaleTerms deg' g ∘ₗ scaleTerms deg f)
    (monomial_ext fun w => ?_) X
  rw [LinearMap.comp_apply, LinearMap.comp_apply, scaleTerms_prod, scaleTerms_prod, map_smul, map_smul, scaleTerms_prod,
    scaleTerms_prod, smul_comm]

/-- **Induction over monomials** in some of the letters. -/
theorem words_induction {P : L → Prop} {C : Poly p → Prop}
    (word : ∀ w : List L, (∀ x ∈ w, P x) → C (w.map (var p)).prod) (add : ∀ X Y, C X → C Y → C (X + Y))
    (smul : ∀ (z : ℂ) X, C X → C (z • X)) {X : Poly p} (hX : X ∈ lettersIn p P) : C X := by
  have h (w : List L) (hw : ∀ x ∈ w, P x) : C ((w.map (var p)).prod * X) := by
    induction hX using lettersIn_induction generalizing w with
    | one => rw [mul_one]; exact word w hw
    | cons x hx X _ ih =>
      have h := ih (w ++ [x]) fun y hy => (List.mem_append.mp hy).elim (hw y) fun h =>
        List.mem_singleton.mp h ▸ hx
      rwa [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc] at h
    | add X Y _ _ hX hY => rw [mul_add]; exact add _ _ (hX w hw) (hY w hw)
    | smul z X _ hX => rw [mul_smul_comm]; exact smul z _ (hX w hw)
  simpa only [List.map_nil, List.prod_nil, one_mul] using h [] (by simp)

/-- The letters of the terms do not change. -/
theorem scaleTerms_lettersIn (deg : L → ℤ) (f : ℤ → ℂ) {P : L → Prop} {X : Poly p} (hX : X ∈ lettersIn p P) :
    scaleTerms deg f X ∈ lettersIn p P := by
  refine words_induction (C := fun X => scaleTerms deg f X ∈ lettersIn p P) (fun w hw => ?_)
    (fun X Y hX hY => ?_) (fun z X hX => ?_) hX
  · rw [scaleTerms_prod]
    refine Subalgebra.smul_mem _ (Subalgebra.list_prod_mem _ fun Y hY => ?_) _
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hY
    exact var_mem_lettersIn (hw x hx)
  · rw [map_add]; exact Subalgebra.add_mem _ hX hY
  · rw [map_smul]; exact Subalgebra.smul_mem _ hX z

/-- Only the degrees of the letters of a polynomial matter. -/
theorem scaleTerms_congr {deg deg' : L → ℤ} {P : L → Prop} (h : ∀ x, P x → deg x = deg' x) (f : ℤ → ℂ) {X : Poly p}
    (hX : X ∈ lettersIn p P) : scaleTerms deg f X = scaleTerms deg' f X := by
  refine words_induction (C := fun X => scaleTerms deg f X = scaleTerms deg' f X) (fun w hw => ?_)
    (fun X Y hX hY => by rw [map_add, map_add, hX, hY]) (fun z X hX => by rw [map_smul, map_smul, hX]) hX
  rw [scaleTerms_prod, scaleTerms_prod, List.map_congr_left fun x hx => h x (hw x hx)]

/-! ### Linear maps which shift the degrees -/

/-- **Linear maps which add `e` to the degrees.** -/
def ShiftsDegree {L' : Type*} {p' : L' → ZMod 2} (deg : L → ℤ) (deg' : L' → ℤ) (e : ℤ)
    (T : Poly p →ₗ[ℂ] Poly p') : Prop :=
  ∀ (f : ℤ → ℂ) (X : Poly p), scaleTerms deg' f (T X) = T (scaleTerms deg (fun d => f (d + e)) X)

section Shifts

variable {L' : Type*} {p' : L' → ZMod 2} {deg : L → ℤ} {deg' : L' → ℤ}

/-- Linear maps which do not change the degrees commute with the operators on the terms of each degree. -/
theorem ShiftsDegree.comm {T : Poly p →ₗ[ℂ] Poly p'} (hT : ShiftsDegree deg deg' 0 T) (f : ℤ → ℂ) (X : Poly p) :
    scaleTerms deg' f (T X) = T (scaleTerms deg f X) := by
  simpa only [add_zero] using hT f X

theorem ShiftsDegree.comp {L'' : Type*} {p'' : L'' → ZMod 2} {deg'' : L'' → ℤ} {e e' : ℤ}
    {T : Poly p →ₗ[ℂ] Poly p'} {T' : Poly p' →ₗ[ℂ] Poly p''} (hT' : ShiftsDegree deg' deg'' e' T')
    (hT : ShiftsDegree deg deg' e T) : ShiftsDegree deg deg'' (e + e') (T' ∘ₗ T) := by
  intro f X
  rw [LinearMap.comp_apply, hT', hT, LinearMap.comp_apply]
  simp only [add_assoc]

theorem ShiftsDegree.cast {e e' : ℤ} {T : Poly p →ₗ[ℂ] Poly p'} (hT : ShiftsDegree deg deg' e T) (h : e = e') :
    ShiftsDegree deg deg' e' T := h ▸ hT

theorem ShiftsDegree.add {e : ℤ} {T T' : Poly p →ₗ[ℂ] Poly p'} (hT : ShiftsDegree deg deg' e T)
    (hT' : ShiftsDegree deg deg' e T') : ShiftsDegree deg deg' e (T + T') := by
  intro f X
  rw [LinearMap.add_apply, map_add, hT, hT', LinearMap.add_apply]

theorem ShiftsDegree.zero {e : ℤ} : ShiftsDegree deg deg' e (0 : Poly p →ₗ[ℂ] Poly p') := by
  intro f X
  rw [LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

theorem ShiftsDegree.sum {ι : Type*} {s : Finset ι} {e : ℤ} {T : ι → Poly p →ₗ[ℂ] Poly p'}
    (hT : ∀ i ∈ s, ShiftsDegree deg deg' e (T i)) : ShiftsDegree deg deg' e (∑ i ∈ s, T i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ShiftsDegree.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hT i (Finset.mem_insert_self i s)).add (ih fun j hj => hT j (Finset.mem_insert_of_mem hj))

end Shifts

/-! ### Homogeneous polynomials -/

section Homogeneous

variable {L' : Type*} {p' : L' → ZMod 2} {deg : L → ℤ} {deg' : L' → ℤ}

/-- **All terms have the degree** `d`. -/
def IsHomogeneous (deg : L → ℤ) (d : ℤ) (X : Poly p) : Prop :=
  ∀ f : ℤ → ℂ, scaleTerms deg f X = f d • X

theorem isHomogeneous_word (deg : L → ℤ) (w : List L) : IsHomogeneous deg (w.map deg).sum (w.map (var p)).prod :=
  fun f => scaleTerms_prod deg f w

theorem ShiftsDegree.homogeneous {e d : ℤ} {T : Poly p →ₗ[ℂ] Poly p'} (hT : ShiftsDegree deg deg' e T) {X : Poly p}
    (hX : IsHomogeneous deg d X) : IsHomogeneous deg' (d + e) (T X) := fun f => by rw [hT, hX, map_smul]

variable {d e : ℤ} {X Y : Poly p}

theorem IsHomogeneous.cast (hX : IsHomogeneous deg d X) (h : d = e) : IsHomogeneous deg e X := h ▸ hX

theorem IsHomogeneous.zero : IsHomogeneous deg d (0 : Poly p) := fun f => by rw [map_zero, smul_zero]

theorem IsHomogeneous.add (hX : IsHomogeneous deg d X) (hY : IsHomogeneous deg d Y) : IsHomogeneous deg d (X + Y) := fun f => by
  rw [map_add, hX, hY, smul_add]

theorem IsHomogeneous.smul (hX : IsHomogeneous deg d X) (z : ℂ) : IsHomogeneous deg d (z • X) := fun f => by
  rw [map_smul, hX, smul_comm]

theorem IsHomogeneous.sum {ι : Type*} {s : Finset ι} {X : ι → Poly p} (hX : ∀ i ∈ s, IsHomogeneous deg d (X i)) :
    IsHomogeneous deg d (∑ i ∈ s, X i) := fun f => by
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => hX i hi f

/-- The part of a given degree. -/
def degreePart (deg : L → ℤ) (d : ℤ) : Poly p →ₗ[ℂ] Poly p := scaleTerms deg fun e => if e = d then 1 else 0

theorem degreePart_homogeneous (deg : L → ℤ) (d : ℤ) (X : Poly p) : IsHomogeneous deg d (degreePart deg d X) := fun f => by
  refine LinearMap.congr_fun (f := scaleTerms deg f ∘ₗ degreePart deg d) (g := f d • degreePart deg d) (monomial_ext fun w => ?_) X
  rw [LinearMap.comp_apply, LinearMap.smul_apply, degreePart, scaleTerms_prod, map_smul, scaleTerms_prod]
  split
  · next h => rw [h, smul_comm]
  · rw [zero_smul, zero_smul, smul_zero]

theorem IsHomogeneous.degreePart (hX : IsHomogeneous deg d X) : degreePart deg d X = X := by
  rw [Graded.degreePart, hX, ite_eq_left rfl, one_smul]

/-- A homogeneous factor on the left side. -/
theorem scaleTerms_homogeneous_mul {X : Poly p} (hX : IsHomogeneous deg d X) (f : ℤ → ℂ) (Y : Poly p) :
    scaleTerms deg f (X * Y) = X * scaleTerms deg (fun e => f (d + e)) Y := by
  have h1 (X Y : Poly p) : scaleTerms deg f (degreePart deg d X * Y) =
      degreePart deg d X * scaleTerms deg (fun e => f (d + e)) Y := by
    induction X using Poly.monomial_induction with
    | add X X' hX hX' => rw [map_add, add_mul, map_add, hX, hX', add_mul]
    | smul z X hX => rw [map_smul, smul_mul_assoc, map_smul, hX, smul_mul_assoc]
    | monomial w =>
      induction Y using Poly.monomial_induction with
      | add Y Y' hY hY' => rw [mul_add, map_add, hY, hY', map_add, mul_add]
      | smul z Y hY => rw [mul_smul_comm, map_smul, hY, map_smul, mul_smul_comm]
      | monomial w' =>
        rw [degreePart, scaleTerms_prod, scaleTerms_prod, smul_mul_assoc, smul_mul_smul_comm, map_smul,
          ← List.prod_append, ← List.map_append, scaleTerms_prod, smul_smul, List.map_append, List.sum_append]
        by_cases h : (w.map deg).sum = d
        · rw [h]
        · rw [ite_eq_right h, zero_mul, zero_mul]
  rw [← hX.degreePart]
  exact h1 X Y

theorem IsHomogeneous.mul (hX : IsHomogeneous deg d X) (hY : IsHomogeneous deg e Y) : IsHomogeneous deg (d + e) (X * Y) := fun f => by
  rw [scaleTerms_homogeneous_mul hX, hY, mul_smul_comm]

end Homogeneous

/-! ### Letters and products -/

section Letters

variable {q : L → ZMod 2} {deg : L → ℤ}

theorem homogeneous_var (y : L) : IsHomogeneous deg (deg y) (var q y) := by
  have h := isHomogeneous_word (p := q) deg [y]
  simpa using h

/-- Polynomials without a letter have the degree zero in it. -/
theorem homogeneous_of_letters {X : Poly p} (hX : X ∈ lettersIn p fun x => deg x = 0) : IsHomogeneous deg 0 X := fun f => by
  refine words_induction (C := fun X => scaleTerms deg f X = f 0 • X) (fun w hw => ?_)
    (fun X Y hX hY => by rw [map_add, hX, hY, smul_add]) (fun z X hX => by rw [map_smul, hX, smul_comm]) hX
  rw [scaleTerms_prod]
  refine congrArg (f · • _) (List.sum_eq_zero fun d hd => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  exact hw x hx

/-- **The terms of the degree zero** contain only letters of the degree zero, if the letters have no negative degrees. -/
theorem degreePart_zero_letters {P : L → Prop} (h : ∀ x, P x → 0 ≤ deg x) {X : Poly p} (hX : X ∈ lettersIn p P) :
    degreePart deg 0 X ∈ lettersIn p fun x => P x ∧ deg x = 0 := by
  refine words_induction (C := fun X => degreePart deg 0 X ∈ lettersIn p _) (fun w hw => ?_)
    (fun X Y hX hY => by rw [map_add]; exact Subalgebra.add_mem _ hX hY)
      (fun z X hX => by rw [map_smul]; exact Subalgebra.smul_mem _ hX z) hX
  rw [degreePart, scaleTerms_prod]
  split
  · next h1 =>
    have h2 : ∀ d ∈ w.map deg, 0 ≤ d := List.forall_mem_map.mpr fun x hx => h x (hw x hx)
    refine Subalgebra.smul_mem _ (Subalgebra.list_prod_mem _ fun Y hY => ?_) _
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hY
    exact var_mem_lettersIn ⟨hw x hx, List.all_zero_of_le_zero_le_of_sum_eq_zero h2 h1 (List.mem_map_of_mem hx)⟩
  · rw [zero_smul]; exact Subalgebra.zero_mem _

/-- **There are no polynomials of a negative degree**, if the letters have no negative degrees. -/
theorem eq_zero_of_negative {d : L → ℤ} (hd : ∀ y, 0 ≤ d y) {s : ℤ} (hs : s < 0) {X : Poly p} (hX : IsHomogeneous d s X) : X = 0 := by
  rw [← hX.degreePart]
  refine LinearMap.congr_fun (f := degreePart d s) (g := 0) (monomial_ext fun w => ?_) X
  have h : 0 ≤ (w.map d).sum := List.sum_nonneg (List.forall_mem_map.mpr fun y _ => hd y)
  rw [degreePart, scaleTerms_prod, LinearMap.zero_apply, ite_eq_right (by omega), zero_smul]

theorem mulLeft_shifts {d : ℤ} {X : Poly q} (hX : IsHomogeneous deg d X) : ShiftsDegree deg deg d (LinearMap.mulLeft ℂ X) :=
  fun f Y => by
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, scaleTerms_homogeneous_mul hX]
    exact congrArg (fun F => X * scaleTerms deg F Y) (funext fun e => congrArg f (add_comm d e))

/-- Homogeneous parts and linear maps which shift the degree. -/
theorem degreePart_shift {L' : Type*} {q' : L' → ZMod 2} {deg' : L' → ℤ} {e : ℤ} {A : Poly q →ₗ[ℂ] Poly q'}
    (hA : ShiftsDegree deg deg' e A) (d : ℤ) (X : Poly q) : degreePart deg' (d + e) (A X) = A (degreePart deg d X) := by
  rw [degreePart, hA]
  exact congrArg (fun F => A (scaleTerms deg F X)) (funext fun x => by simp only [add_left_inj])

/-- **It is enough to look at the words.** -/
theorem shiftsDegree_of_words {L' : Type*} {q' : L' → ZMod 2} {deg' : L' → ℤ} {e : ℤ} {T : Poly q →ₗ[ℂ] Poly q'}
    (h : ∀ w : List L, IsHomogeneous deg' ((w.map deg).sum + e) (T (w.map (var q)).prod)) : ShiftsDegree deg deg' e T := fun f X => by
  refine LinearMap.congr_fun (f := scaleTerms deg' f ∘ₗ T) (g := T ∘ₗ scaleTerms deg fun d => f (d + e)) (monomial_ext fun w => ?_) X
  rw [LinearMap.comp_apply, LinearMap.comp_apply, scaleTerms_prod, map_smul, h w]

/-- **Homomorphisms which respect the degrees of the letters.** -/
theorem algHom_shifts {L' : Type*} {q' : L' → ZMod 2} {deg' : L' → ℤ} {f : Poly q →ₐ[ℂ] Poly q'}
    (h : ∀ y, IsHomogeneous deg' (deg y) (f (var q y))) : ShiftsDegree deg deg' 0 f.toLinearMap := shiftsDegree_of_words fun w => by
  rw [add_zero, AlgHom.toLinearMap_apply]
  induction w with
  | nil => exact (map_one f).symm ▸ isHomogeneous_word deg' []
  | cons y w ih => rw [List.map_cons, List.map_cons, List.prod_cons, map_mul, List.sum_cons]; exact (h y).mul ih

/-- **Derivations which add** `e` **to the degrees of the letters.** -/
theorem derivation_shifts {k : ZMod 2} {W : L → Poly q} (hW : ∀ x, W x ∈ parts q (k + q x)) {e : ℤ}
    (h : ∀ x, IsHomogeneous deg (deg x + e) (W x)) : ShiftsDegree deg deg e (derivation k W hW) := shiftsDegree_of_words fun w => by
  induction w with
  | nil => exact (derivation_one hW).symm ▸ .zero
  | cons x w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, derivation_cons]
    exact (((h x).mul (isHomogeneous_word deg w)).cast (by ring)).add ((((homogeneous_var x).mul ih).cast (by ring)).smul _)

end Letters

end HTProof.Graded

end

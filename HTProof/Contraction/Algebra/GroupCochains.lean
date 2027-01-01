module

public import HTProof.Contraction.Algebra.EulerHomotopy
public import HTProof.Contraction.Algebra.LetterIntegrals
public import Mathlib.Algebra.Module.Torsion.Field

/-!
# Polynomial cochains of a vector space

Layer A. The letters are the components of vectors `y_0, y_1, y_2, …` in `ℂ^H` and `H` odd letters `θ_a`. A polynomial
`f` in `y_0; y_1, …, y_n` is an `n`-cochain of the additive group `ℂ^H`, with the parameter `y_0`. Its differential is

  `(d f)(g_1, …, g_(n+1)) = f(g_2, …) - f(g_1 + g_2, …) + … ± f(g_1, …, g_n)`

(`cochainD`). The **class** of a cochain is its multilinear alternating part, written as a form in the `θ_a` with coefficients in the
parameter, up to a factorial (`cochainClass`). It is zero for a coboundary (`cochainClass_cochainD`).

**Steps down.** Let the first vector be a point `q`. Forms in `q` with values in the cochains have two differentials which commute:
`pointD` is the differential of the cochains with coefficients in the functions of `q`, and `exteriorD` is the exterior derivative in `q`.
For the first one the evaluation at `q = 0` is a homotopy (`zeroPoint_pointD`). One step down is the exterior derivative, and then the
evaluation at `q = 0` (`stepDown`). It maps `n + 1`-cochains to `n`-cochains with values in the forms of a degree which is higher by one.
The class of an `n`-cochain is what is left after `n` steps.
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

/-! ### General facts about homomorphisms and derivations -/

section General

variable {L L' : Type*} {p : L → ZMod 2} {p' : L' → ZMod 2}

/-- Two homomorphisms which agree on some letters agree on the polynomials in these letters. -/
theorem algHom_congr_letters {A : Type*} [Ring A] [Algebra ℂ A] {f g : Poly p →ₐ[ℂ] A} {P : L → Prop}
    (h : ∀ x, P x → f (var p x) = g (var p x)) {X : Poly p} (hX : X ∈ lettersIn p P) : f X = g X := by
  induction hX using lettersIn_induction with
  | one => rw [map_one, map_one]
  | cons x hx X _ ih => rw [map_mul, map_mul, h x hx, ih]
  | add X Y _ _ hX hY => rw [map_add, map_add, hX, hY]
  | smul z X _ hX => rw [map_smul, map_smul, hX]

/-- A derivation which vanishes on some letters vanishes on the polynomials in these letters. -/
theorem derivation_zero_on_letters {k : ZMod 2} {W : L → Poly p} (hW : ∀ x, W x ∈ parts p (k + p x))
    {P : L → Prop} (h : ∀ x, P x → W x = 0) {X : Poly p} (hX : X ∈ lettersIn p P) : derivation k W hW X = 0 := by
  induction hX using lettersIn_induction with
  | one => exact derivation_one hW
  | cons x hx X _ ih => rw [derivation_cons, ih, h x hx, zero_mul, mul_zero, smul_zero, add_zero]
  | add X Y _ _ hX hY => rw [map_add, hX, hY, add_zero]
  | smul z X _ hX => rw [map_smul, hX, smul_zero]

/-- An element which is equal to its negative is zero. -/
theorem eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℂ M] {x : M} (h : x = -x) : x = 0 :=
  (smul_eq_zero.mp ((two_smul ℂ x).trans (add_eq_zero_iff_eq_neg.mpr h))).resolve_left two_ne_zero

end General

/-! ### The letters -/

/-- **The letters**: the components of the vectors `y_j`, and the odd letters `θ_a`. -/
inductive ChainLetter (H : ℕ) : Type
  /-- The component `a` of the vector `y_j`. -/
  | mom (j : ℕ) (a : Fin H)
  /-- The odd letter `θ_a`. -/
  | form (a : Fin H)

variable {H : ℕ}

/-- The parities of the letters. -/
def ChainLetter.parity : ChainLetter H → ZMod 2
  | .mom _ _ => 0
  | .form _ => 1

/-- **The polynomials** in the vectors and in the odd letters. -/
abbrev Cochain (H : ℕ) := Poly (ChainLetter.parity (H := H))

/-- The component `a` of the vector `y_j`. -/
def mom (j : ℕ) (a : Fin H) : Cochain H := var _ (.mom j a)

/-- The odd letter `θ_a`. -/
def form (a : Fin H) : Cochain H := var _ (.form a)

theorem mom_mem (j : ℕ) (a : Fin H) : mom j a ∈ parts ChainLetter.parity 0 :=
  var_mem (p := ChainLetter.parity) (.mom j a)

theorem form_mem (a : Fin H) : form a ∈ parts ChainLetter.parity 1 := var_mem (p := ChainLetter.parity) (.form a)

/-- The vectors `y_j` with `j < m` occur. -/
def ChainLetter.Upto (m : ℕ) : ChainLetter H → Prop
  | .mom j _ => j < m
  | .form _ => True

/-- The letters without the `θ_a`. -/
def ChainLetter.IsMomentum : ChainLetter H → Prop
  | .mom _ _ => True
  | .form _ => False

/-- **Substitution of vectors** for the `y_j`. -/
def momentumHom (f : ℕ → Fin H → Cochain H) (hf : ∀ j a, f j a ∈ parts _ 0) : Cochain H →ₐ[ℂ] Cochain H :=
  subst (fun
    | .mom j a => f j a
    | .form a => form a) fun x => by
      cases x with
      | mom j a => exact hf j a
      | form a => exact form_mem a

section Substitution

variable {f g : ℕ → Fin H → Cochain H} (hf : ∀ j a, f j a ∈ parts _ 0) (hg : ∀ j a, g j a ∈ parts _ 0)

theorem momentumHom_mom (j : ℕ) (a : Fin H) : momentumHom f hf (mom j a) = f j a := subst_var _ _

theorem momentumHom_form (a : Fin H) : momentumHom f hf (form a) = form a := subst_var _ _

theorem momentumHom_mem (x : ChainLetter H) : momentumHom f hf (var _ x) ∈ parts _ x.parity := by
  cases x with
  | mom j a => exact (momentumHom_mom hf j a).symm ▸ hf j a
  | form a => exact (momentumHom_form hf a).symm ▸ form_mem a

/-- Two substitutions, or compositions of substitutions, agree if they agree on the vectors which occur. -/
theorem momentumHom_congr {φ ψ : Cochain H →ₐ[ℂ] Cochain H} {m : ℕ} (h : ∀ j < m, ∀ a, φ (mom j a) = ψ (mom j a))
    (h' : ∀ a, φ (form a) = ψ (form a)) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto m)) : φ X = ψ X :=
  algHom_congr_letters (fun x hx => by
    cases x with
    | mom j a => exact h j hx a
    | form a => exact h' a) hX

theorem momentumHom_congr' {φ ψ : Cochain H →ₐ[ℂ] Cochain H} (h : ∀ j a, φ (mom j a) = ψ (mom j a))
    (h' : ∀ a, φ (form a) = ψ (form a)) (X : Cochain H) : φ X = ψ X :=
  AlgHom.congr_fun (algHom_ext fun x => by
    cases x with
    | mom j a => exact h j a
    | form a => exact h' a) X

theorem momentumHom_lettersIn {m m' : ℕ} (h : ∀ j < m, ∀ a, f j a ∈ lettersIn _ (ChainLetter.Upto m'))
    {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto m)) :
    momentumHom f hf X ∈ lettersIn _ (ChainLetter.Upto m') :=
  algHom_mem_lettersIn (fun x hx => by
    cases x with
    | mom j a => exact (momentumHom_mom hf j a).symm ▸ h j hx a
    | form a =>
      exact (momentumHom_form hf a).symm ▸ var_mem_lettersIn (x := ChainLetter.form a) trivial) hX

end Substitution

theorem mom_mem_upto {j m : ℕ} (h : j < m) (a : Fin H) : mom j a ∈ lettersIn _ (ChainLetter.Upto (H := H) m) :=
  var_mem_lettersIn (x := ChainLetter.mom j a) h

theorem upto_mono {m m' : ℕ} (h : m ≤ m') {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto m)) :
    X ∈ lettersIn _ (ChainLetter.Upto m') :=
  lettersIn_mono (fun x hx => by
    cases x with
    | mom j a => exact lt_of_lt_of_le hx h
    | form a => trivial) hX

/-! ### The faces -/

/-- **The face `i`**: `(F_i φ)(y_0, …) = φ(…, y_i + y_(i+1), …)`. -/
def merge (i : ℕ) : Cochain H →ₐ[ℂ] Cochain H :=
  momentumHom (fun j a => if j < i then mom j a else if j = i then mom i a + mom (i + 1) a else mom (j + 1) a)
    fun j a => by
      split
      · exact mom_mem _ _
      · split
        · exact Submodule.add_mem _ (mom_mem _ _) (mom_mem _ _)
        · exact mom_mem _ _

theorem merge_lt {i j : ℕ} (h : j < i) (a : Fin H) : merge i (mom j a) = mom j a :=
  (momentumHom_mom _ _ _).trans (ite_eq_left h)

theorem merge_self (i : ℕ) (a : Fin H) : merge i (mom i a) = mom i a + mom (i + 1) a :=
  (momentumHom_mom _ _ _).trans ((ite_eq_right (lt_irrefl i)).trans (ite_eq_left rfl))

theorem merge_gt {i j : ℕ} (h : i < j) (a : Fin H) : merge i (mom j a) = mom (j + 1) a :=
  (momentumHom_mom _ _ _).trans ((ite_eq_right h.not_gt).trans (ite_eq_right h.ne'))

theorem merge_form (i : ℕ) (a : Fin H) : merge i (form a) = form a := momentumHom_form _ _

theorem merge_upto (i : ℕ) {m : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto m)) :
    merge i X ∈ lettersIn _ (ChainLetter.Upto (m + 1)) := by
  refine momentumHom_lettersIn _ (fun j hj a => ?_) hX
  split
  · exact mom_mem_upto (by omega) a
  · split
    · exact Subalgebra.add_mem _ (mom_mem_upto (by omega) a) (mom_mem_upto (by omega) a)
    · exact mom_mem_upto (by omega) a

/-- **The relations of the faces.** -/
theorem merge_merge {i j : ℕ} (h : j ≤ i) (X : Cochain H) : merge j (merge i X) = merge (i + 1) (merge j X) := by
  refine momentumHom_congr' (φ := (merge j).comp (merge i)) (ψ := (merge (i + 1)).comp (merge j)) (fun l a => ?_)
    (fun a => by simp only [AlgHom.comp_apply, merge_form]) X
  simp only [AlgHom.comp_apply]
  rcases lt_trichotomy l j with h1 | h1 | h1
  · rw [merge_lt (by omega : l < i), merge_lt h1, merge_lt (by omega)]
  · subst h1
    rcases h.lt_or_eq with h2 | h2
    · rw [merge_lt h2, merge_self, map_add, merge_lt (by omega), merge_lt (by omega)]
    · subst h2
      rw [merge_self, map_add, map_add, merge_self, merge_gt (by omega), merge_lt (by omega), merge_self, add_assoc]
  · rw [merge_gt h1]
    rcases lt_trichotomy l i with h2 | h2 | h2
    · rw [merge_lt h2, merge_gt h1, merge_lt (by omega)]
    · subst h2
      rw [merge_self, map_add, merge_gt h1, merge_gt (by omega), merge_self]
    · rw [merge_gt h2, merge_gt (by omega), merge_gt (by omega)]

/-- The faces which do not change `y_0`. -/
def faceSum (k : ℕ) : Module.End ℂ (Cochain H) :=
  ∑ i ∈ Finset.range k, (-1 : ℂ) ^ i • (merge (i + 1)).toLinearMap

theorem faceSum_apply (k : ℕ) (X : Cochain H) :
    faceSum k X = ∑ i ∈ Finset.range k, (-1 : ℂ) ^ i • merge (i + 1) X := by
  rw [faceSum, LinearMap.sum_apply]
  rfl

/-! ### The differential with values in the functions of a point -/

/-- **The differential of the cochains** with coefficients in the functions of the point `q = y_1`:
`F(q + g_1; g_2, …) - F(q; g_1 + g_2, …) + … ± F(q; g_1, …, g_n)`, where `g_i = y_(i+1)`. -/
def pointD (n : ℕ) : Module.End ℂ (Cochain H) := faceSum (n + 1) + (-1 : ℂ) ^ (n + 1) • LinearMap.id

theorem pointD_apply (n : ℕ) (X : Cochain H) :
    pointD n X = ∑ i ∈ Finset.range (n + 1), (-1 : ℂ) ^ i • merge (i + 1) X + (-1 : ℂ) ^ (n + 1) • X := by
  rw [pointD, LinearMap.add_apply, faceSum_apply]
  rfl

/-- **The point is put to zero**: `y_1 = 0`, and the other vectors are renamed. -/
def zeroPoint : Cochain H →ₐ[ℂ] Cochain H :=
  momentumHom (fun j a => if j = 0 then mom 0 a else if j = 1 then 0 else mom (j - 1) a) fun j a => by
    split
    · exact mom_mem _ _
    · split
      · exact Submodule.zero_mem _
      · exact mom_mem _ _

theorem zeroPoint_zero (a : Fin H) : zeroPoint (mom 0 a) = mom 0 a := (momentumHom_mom _ _ _).trans (ite_eq_left rfl)

theorem zeroPoint_one (a : Fin H) : zeroPoint (mom 1 a) = 0 :=
  (momentumHom_mom _ _ _).trans ((ite_eq_right one_ne_zero).trans (ite_eq_left rfl))

theorem zeroPoint_succ (j : ℕ) (a : Fin H) : zeroPoint (mom (j + 2) a) = mom (j + 1) a :=
  (momentumHom_mom _ _ _).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))

theorem zeroPoint_form (a : Fin H) : zeroPoint (form a) = form a := momentumHom_form _ _

theorem zeroPoint_upto {m : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto (m + 2))) :
    zeroPoint X ∈ lettersIn _ (ChainLetter.Upto (m + 1)) := by
  refine momentumHom_lettersIn _ (fun j hj a => ?_) hX
  split
  · exact mom_mem_upto (by omega) a
  · split
    · exact Subalgebra.zero_mem _
    · exact mom_mem_upto (by omega) a

theorem zeroPoint_merge_one (X : Cochain H) : zeroPoint (merge 1 X) = X := by
  refine momentumHom_congr' (φ := zeroPoint.comp (merge 1)) (ψ := AlgHom.id ℂ _) (fun j a => ?_)
    (fun a => by simp only [AlgHom.comp_apply, merge_form, zeroPoint_form, AlgHom.id_apply]) X
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  match j with
  | 0 => rw [merge_lt one_pos, zeroPoint_zero]
  | 1 => rw [merge_self, map_add, zeroPoint_one, zeroPoint_succ 0, zero_add]
  | j + 2 => rw [merge_gt (by omega), zeroPoint_succ (j + 1)]

theorem zeroPoint_merge (i : ℕ) (X : Cochain H) :
    zeroPoint (merge (i + 2) X) = merge (i + 1) (zeroPoint X) := by
  refine momentumHom_congr' (φ := zeroPoint.comp (merge (i + 2))) (ψ := (merge (i + 1)).comp zeroPoint)
    (fun j a => ?_) (fun a => by simp only [AlgHom.comp_apply, merge_form, zeroPoint_form]) X
  rw [AlgHom.comp_apply, AlgHom.comp_apply]
  match j with
  | 0 => rw [merge_lt (by omega), zeroPoint_zero, merge_lt (by omega)]
  | 1 => rw [merge_lt (by omega), zeroPoint_one, map_zero]
  | j + 2 =>
    rw [zeroPoint_succ]
    rcases lt_trichotomy j i with h | h | h
    · rw [merge_lt (by omega), zeroPoint_succ, merge_lt (by omega)]
    · subst h
      rw [merge_self, map_add, zeroPoint_succ, zeroPoint_succ (j + 1), merge_self]
    · rw [merge_gt (by omega), zeroPoint_succ (j + 1), merge_gt (by omega)]

/-- **The differential with coefficients in the functions of a point is exact**: the evaluation at the point zero is a homotopy. -/
theorem zeroPoint_pointD (n : ℕ) (X : Cochain H) :
    zeroPoint (pointD (n + 1) X) = X - pointD n (zeroPoint X) := by
  have h1 (i : ℕ) : zeroPoint ((-1 : ℂ) ^ (i + 1) • merge (i + 1 + 1) X) =
      -((-1 : ℂ) ^ i • merge (i + 1) (zeroPoint X)) := by
    rw [map_smul, zeroPoint_merge, pow_succ, mul_neg_one, neg_smul]
  have h2 : (-1 : ℂ) ^ (n + 1 + 1) • zeroPoint X = -((-1 : ℂ) ^ (n + 1) • zeroPoint X) := by
    rw [pow_succ, mul_neg_one, neg_smul]
  rw [pointD_apply, map_add, map_smul, map_sum, Finset.sum_range_succ', pointD_apply,
    Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_neg_distrib, h2, pow_zero, one_smul, zero_add,
    zeroPoint_merge_one]
  abel

theorem zeroPoint_pointD_zero (X : Cochain H) : zeroPoint (pointD 0 X) = X - zeroPoint X := by
  rw [pointD_apply]
  simp only [zero_add, Finset.sum_range_one, pow_zero, one_smul, pow_one, neg_smul, map_add, map_neg,
    zeroPoint_merge_one, sub_eq_add_neg]

/-! ### The exterior derivative in the point -/

/-- The values of the exterior derivative on the letters. -/
def pointForm : ChainLetter H → Cochain H
  | .mom j a => if j = 1 then form a else 0
  | .form _ => 0

theorem pointForm_mem (x : ChainLetter H) : pointForm x ∈ parts _ (1 + x.parity) := by
  cases x with
  | mom j a =>
    change (if j = 1 then form a else 0) ∈ parts _ 1
    split
    · exact form_mem a
    · exact Submodule.zero_mem _
  | form a => exact Submodule.zero_mem _

/-- **The exterior derivative** in the point `y_1`: `θ_a ∂/∂y_1^a`. -/
def exteriorD : Cochain H →ₗ[ℂ] Cochain H := derivation 1 pointForm pointForm_mem

theorem exteriorD_mom (j : ℕ) (a : Fin H) : exteriorD (mom j a) = if j = 1 then form a else 0 := derivation_var _ _

theorem exteriorD_form (a : Fin H) : exteriorD (form a) = 0 := derivation_var _ _

/-- The degree in the point and in the forms. -/
def pointDegree : ChainLetter H → ℤ
  | .mom j _ => if j = 1 then 1 else 0
  | .form _ => 1

/-- The degree of the forms. -/
def formDegree : ChainLetter H → ℤ
  | .mom _ _ => 0
  | .form _ => 1

theorem exteriorD_exteriorD (X : Cochain H) : exteriorD (exteriorD X) = 0 := by
  have h (x : ChainLetter H) : exteriorD (pointForm x) = 0 := by
    cases x with
    | mom j a =>
      change exteriorD (if j = 1 then form a else 0) = 0
      split
      exacts [exteriorD_form a, map_zero _]
    | form a => exact map_zero _
  have h1 : exteriorD (exteriorD X) = sign (1 * 1) • exteriorD (exteriorD X) :=
    derivation_comm pointForm_mem pointForm_mem (fun x => (h x).trans ((congrArg _ (h x)).trans (smul_zero _)).symm) X
  rw [mul_one, sign_one, neg_one_smul] at h1
  exact eq_zero_of_eq_neg h1

/-- The exterior derivative commutes with the faces. -/
theorem exteriorD_merge (i : ℕ) (X : Cochain H) : exteriorD (merge (i + 1) X) = merge (i + 1) (exteriorD X) := by
  refine (Rule.hom_derivation (momentumHom_mem _) (fun x => ?_) X).symm
  cases x with
  | form a => exact (map_zero _).trans ((congrArg exteriorD (merge_form (i + 1) a)).trans (exteriorD_form a)).symm
  | mom j a =>
    change merge (i + 1) (if j = 1 then form a else 0) = exteriorD (merge (i + 1) (mom j a))
    have h0 (j : ℕ) (hj : j ≠ 1) : exteriorD (mom j a) = 0 := (exteriorD_mom j a).trans (ite_eq_right hj)
    rcases lt_trichotomy j (i + 1) with h | h | h
    · rw [merge_lt h, exteriorD_mom]
      split
      · exact merge_form _ a
      · exact map_zero _
    · subst h
      rw [merge_self, map_add, h0 (i + 1 + 1) (by omega), add_zero, exteriorD_mom]
      split
      · exact merge_form _ a
      · exact map_zero _
    · rw [merge_gt h, h0 (j + 1) (by omega), ite_eq_right (by omega), map_zero]

theorem exteriorD_pointD (n : ℕ) (X : Cochain H) : exteriorD (pointD n X) = pointD n (exteriorD X) := by
  simp only [pointD_apply, map_add, map_smul, map_sum, exteriorD_merge]

theorem exteriorD_upto {m : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto m)) :
    exteriorD X ∈ lettersIn _ (ChainLetter.Upto m) :=
  Rule.derivation_mem_lettersIn (fun x hx => by
    cases x with
    | mom j a =>
      change (if j = 1 then form a else 0) ∈ _
      split
      · exact var_mem_lettersIn (x := ChainLetter.form a) (P := ChainLetter.Upto m) trivial
      · exact Subalgebra.zero_mem _
    | form a => exact Subalgebra.zero_mem _) hX

/-! ### The degree of the forms -/

/-- The terms without the letters `θ_a`. -/
def formless : Cochain H →ₗ[ℂ] Cochain H := degreePart formDegree 0

theorem momentumHom_degree {f : ℕ → Fin H → Cochain H} (hf : ∀ j a, f j a ∈ parts _ 0) {deg deg' : ChainLetter H → ℤ}
    (h : ∀ j a, IsHomogeneous deg' (deg (.mom j a)) (f j a)) (h' : ∀ a, deg' (.form a) = deg (.form a)) :
    ShiftsDegree deg deg' 0 (momentumHom f hf).toLinearMap :=
  algHom_shifts fun x => by
    cases x with
    | mom j a => exact (momentumHom_mom hf j a).symm ▸ h j a
    | form a => exact (momentumHom_form hf a).symm ▸ h' a ▸ homogeneous_var (ChainLetter.form a)

/-- The vectors have the degree zero. -/
theorem mom_degree (j : ℕ) (a : Fin H) : IsHomogeneous formDegree 0 (mom j a) := homogeneous_var (ChainLetter.mom j a)

theorem merge_formDegree (i : ℕ) : ShiftsDegree formDegree formDegree 0 (merge (H := H) i).toLinearMap :=
  momentumHom_degree _ (fun j a => by
    split_ifs
    exacts [mom_degree _ _, (mom_degree _ _).add (mom_degree _ _), mom_degree _ _]) fun _ => rfl

theorem zeroPoint_formDegree : ShiftsDegree formDegree formDegree 0 (zeroPoint (H := H)).toLinearMap :=
  momentumHom_degree _ (fun j a => by
    split_ifs
    exacts [mom_degree _ _, .zero, mom_degree _ _]) fun _ => rfl

theorem exteriorD_formDegree : ShiftsDegree formDegree formDegree 1 (exteriorD (H := H)) :=
  derivation_shifts pointForm_mem fun x => by
    cases x with
    | mom j a =>
      change IsHomogeneous formDegree 1 (if j = 1 then form a else 0)
      split
      exacts [homogeneous_var (ChainLetter.form a), .zero]
    | form a => exact .zero

theorem exteriorD_pointDegree : ShiftsDegree pointDegree pointDegree 0 (exteriorD (H := H)) :=
  derivation_shifts pointForm_mem fun x => by
    cases x with
    | mom j a =>
      change IsHomogeneous pointDegree ((if j = 1 then 1 else 0) + 0) (if j = 1 then form a else 0)
      split
      exacts [homogeneous_var (ChainLetter.form a), .zero]
    | form a => exact .zero

theorem formDegree_nonneg (w : List (ChainLetter H)) : 0 ≤ (w.map formDegree).sum :=
  List.sum_nonneg (List.forall_mem_map.mpr fun x _ => by cases x <;> simp [formDegree])

/-- Exterior derivatives have no terms without forms. -/
theorem formless_exteriorD (X : Cochain H) : formless (exteriorD X) = 0 := by
  have h : degreePart formDegree (-1) X = 0 :=
    eq_zero_of_negative (fun x => by cases x <;> simp [formDegree]) neg_one_lt_zero (degreePart_homogeneous _ _ X)
  have h1 := degreePart_shift exteriorD_formDegree (-1) X
  rwa [neg_add_cancel, h, map_zero] at h1

/-- Polynomials in the vectors have no forms. -/
theorem homogeneous_of_momentum {X : Cochain H} (hX : X ∈ lettersIn _ ChainLetter.IsMomentum) : IsHomogeneous formDegree 0 X :=
  homogeneous_of_letters (lettersIn_mono (fun x hx => by
    cases x with
    | mom j a => rfl
    | form a => exact hx.elim) hX)

theorem formless_of_momentum {X : Cochain H} (hX : X ∈ lettersIn _ ChainLetter.IsMomentum) : formless X = X :=
  (homogeneous_of_momentum hX).degreePart

/-- The letters `y_0, …, y_(m-1)`, without forms. -/
def ChainLetter.VectorsUpto (m : ℕ) (x : ChainLetter H) : Prop := x.Upto m ∧ x.IsMomentum

theorem vectors_upto {m : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto m)) :
    X ∈ lettersIn _ (ChainLetter.Upto m) := lettersIn_mono (fun _ h => h.1) hX

theorem vectors_momentum {m : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto m)) :
    X ∈ lettersIn _ ChainLetter.IsMomentum := lettersIn_mono (fun _ h => h.2) hX

/-- The terms without forms are polynomials in the vectors. -/
theorem formless_momentum {m : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto m)) :
    formless X ∈ lettersIn _ (ChainLetter.VectorsUpto m) :=
  lettersIn_mono (fun x hx => ⟨hx.1, by
    cases x with
    | mom j a => trivial
    | form a => exact one_ne_zero hx.2⟩) (degreePart_zero_letters (fun x _ => by cases x <;> simp [formDegree]) hX)

/-! ### Steps down -/

/-- **One step down**: the exterior derivative in the point, and then the point is put to zero. -/
def stepDown : Module.End ℂ (Cochain H) := zeroPoint.toLinearMap ∘ₗ exteriorD

theorem stepDown_apply (X : Cochain H) : stepDown X = zeroPoint (exteriorD X) := rfl

theorem stepDown_formDegree : ShiftsDegree formDegree formDegree 1 (stepDown (H := H)) :=
  (zeroPoint_formDegree.comp exteriorD_formDegree).cast (add_zero 1)

theorem stepDown_upto {m : ℕ} {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto (m + 2))) :
    stepDown X ∈ lettersIn _ (ChainLetter.Upto (H := H) (m + 1)) := zeroPoint_upto (exteriorD_upto hX)

theorem stepDown_exteriorD (X : Cochain H) : stepDown (exteriorD X) = 0 := by
  rw [stepDown_apply, exteriorD_exteriorD, map_zero]

theorem stepDown_pointD_zero (X : Cochain H) : stepDown (pointD 0 X) = exteriorD X - stepDown X := by
  rw [stepDown_apply, exteriorD_pointD, zeroPoint_pointD_zero, stepDown_apply]

/-- **A step down after the differential.** -/
theorem stepDown_pointD (n : ℕ) (X : Cochain H) : stepDown (pointD (n + 1) X) = exteriorD X - pointD n (stepDown X) := by
  rw [stepDown_apply, exteriorD_pointD, zeroPoint_pointD, stepDown_apply]

/-! ### Cochains of the additive group -/

/-- **The first vector after the parameter is left out**: `y_1` is not used, and the others are renamed. -/
def skip : Cochain H →ₐ[ℂ] Cochain H :=
  momentumHom (fun j a => if j = 0 then mom 0 a else mom (j + 1) a) fun j a => by
    split <;> exact mom_mem _ _

theorem skip_zero (a : Fin H) : skip (mom 0 a) = mom 0 a := (momentumHom_mom _ _ _).trans (ite_eq_left rfl)

theorem skip_succ (j : ℕ) (a : Fin H) : skip (mom (j + 1) a) = mom (j + 2) a :=
  (momentumHom_mom _ _ _).trans (ite_eq_right (Nat.succ_ne_zero j))

theorem skip_form (a : Fin H) : skip (form a) = form a := momentumHom_form _ _

theorem skip_parameter {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto 1)) : skip X = X :=
  momentumHom_congr (φ := skip) (ψ := AlgHom.id ℂ _) (m := 1) (fun j hj a => by
    obtain rfl : j = 0 := by omega
    exact skip_zero a) (fun a => skip_form a) hX

theorem zeroPoint_skip (X : Cochain H) : zeroPoint (skip X) = X := by
  refine momentumHom_congr' (φ := zeroPoint.comp skip) (ψ := AlgHom.id ℂ _) (fun j a => ?_)
    (fun a => by simp only [AlgHom.comp_apply, skip_form, zeroPoint_form, AlgHom.id_apply]) X
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  cases j with
  | zero => rw [skip_zero, zeroPoint_zero]
  | succ j => rw [skip_succ, zeroPoint_succ]

/-- **The differential of the cochains** of the additive group, on `n`-cochains in `y_1, …, y_n`. -/
def cochainD (n : ℕ) : Module.End ℂ (Cochain H) :=
  skip.toLinearMap - faceSum n - (-1 : ℂ) ^ n • LinearMap.id

theorem cochainD_apply (n : ℕ) (X : Cochain H) : cochainD n X = skip X - faceSum n X - (-1 : ℂ) ^ n • X := rfl

theorem cochainD_succ (n : ℕ) (X : Cochain H) : cochainD (n + 1) X = skip X - pointD n X := by
  rw [cochainD_apply, pointD, LinearMap.add_apply, sub_sub]
  rfl

/-- Cochains without arguments are closed. -/
theorem cochainD_zero {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto 1)) : cochainD 0 X = 0 := by
  rw [cochainD_apply, skip_parameter hX, faceSum_apply, Finset.sum_range_zero, pow_zero, one_smul, sub_zero, sub_self]

/-- A polynomial without forms and without the point is closed. -/
theorem exteriorD_skip {X : Cochain H} (hX : X ∈ lettersIn _ ChainLetter.IsMomentum) : exteriorD (skip X) = 0 := by
  refine derivation_zero_on_letters pointForm_mem (P := fun x => pointForm x = 0) (fun _ h => h) (algHom_mem_lettersIn (fun x hx => ?_) hX)
  match x with
  | .form a => exact hx.elim
  | .mom 0 a => exact (skip_zero a).symm ▸ var_mem_lettersIn (x := ChainLetter.mom 0 a) (ite_eq_right zero_ne_one)
  | .mom (j + 1) a => exact (skip_succ j a).symm ▸ var_mem_lettersIn (x := ChainLetter.mom (j + 2) a) (ite_eq_right (by omega))

/-! ### The class of a cochain -/

/-- **The class** of an `n`-cochain, after `n` steps down. It is `n!` times the multilinear alternating part of the cochain, as a form. -/
def cochainClass (n : ℕ) : Module.End ℂ (Cochain H) := stepDown ^ n

theorem cochainClass_upto (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto (n + 1))) :
    cochainClass n X ∈ lettersIn _ (ChainLetter.Upto (H := H) 1) := by
  induction n generalizing X with
  | zero => exact hX
  | succ n ih => rw [cochainClass, pow_succ, mul_apply_eq_comp]; exact ih (stepDown_upto hX)

/-- **Operators which commute with the steps down** commute with the class. -/
theorem cochainClass_comm {T : Module.End ℂ (Cochain H)} (h1 : ∀ X, T (zeroPoint X) = zeroPoint (T X))
    (h2 : ∀ X, T (exteriorD X) = exteriorD (T X)) (n : ℕ) (X : Cochain H) : T (cochainClass n X) = cochainClass n (T X) := by
  have h : Commute T stepDown := LinearMap.ext fun X => (h1 _).trans (congrArg zeroPoint (h2 X))
  exact LinearMap.congr_fun (h.pow_right n) X

/-- The exterior derivative commutes with the product with a component of the parameter. -/
theorem exteriorD_parameter (a : Fin H) (X : Cochain H) : exteriorD (mom 0 a * X) = mom 0 a * exteriorD X := by
  have h : exteriorD (mom 0 a * X) = exteriorD (mom 0 a) * X + sign (1 * 0) • (mom 0 a * exteriorD X) :=
    derivation_mul_of_mem pointForm_mem (mom_mem 0 a) X
  rw [h, exteriorD_mom, ite_eq_right zero_ne_one, zero_mul, zero_add, mul_zero, sign_zero, one_smul]

/-- The exterior derivative is zero if the point does not occur. -/
theorem exteriorD_upto_one {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto 1)) : exteriorD X = 0 :=
  derivation_zero_on_letters pointForm_mem (fun x hx => by
    cases x with
    | mom j a => exact ite_eq_right (by have : j < 1 := hx; omega)
    | form a => rfl) hX

theorem cochainClass_pointD (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto (n + 2))) :
    cochainClass (n + 2) (pointD n X) = 0 := by
  induction n generalizing X with
  | zero =>
    change stepDown (stepDown (pointD 0 X)) = 0
    rw [stepDown_pointD_zero, map_sub, stepDown_exteriorD, stepDown_apply (stepDown X), exteriorD_upto_one (stepDown_upto hX), map_zero,
      sub_zero]
  | succ n ih =>
    change (stepDown ^ (n + 1)) (stepDown (stepDown (pointD (n + 1) X))) = 0
    have h : (stepDown ^ (n + 1)) (stepDown (pointD n (stepDown X))) = 0 := ih (stepDown_upto hX)
    rw [stepDown_pointD, map_sub, stepDown_exteriorD, zero_sub, map_neg, h, neg_zero]

/-- **The class of a coboundary is zero.** -/
theorem cochainClass_cochainD (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    cochainClass (n + 1) (cochainD n X) = 0 := by
  cases n with
  | zero => rw [cochainD_zero (vectors_upto hX), map_zero]
  | succ n =>
    have h1 : cochainClass (n + 2) (skip X) = 0 := by
      change (stepDown ^ (n + 1)) (zeroPoint (exteriorD (skip X))) = 0
      rw [exteriorD_skip (vectors_momentum hX), map_zero, map_zero]
    rw [cochainD_succ, map_sub, h1, cochainClass_pointD n (vectors_upto hX), sub_zero]

end HTProof.Graded

end

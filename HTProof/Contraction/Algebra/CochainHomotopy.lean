module

public import HTProof.Contraction.Algebra.WordForms

/-!
# An explicit homotopy for the cochains of a vector space

Layer A. A polynomial `f(y_0; y_1, …, y_n)` in vectors of `ℂ^H` is an `n`-cochain of the additive group `ℂ^H` with the parameter `y_0`. The
differential `cochainD` of these cochains is defined in `GroupCochains.lean`. This file contains a formula for a homotopy `K` from the
`n + 1`-cochains to the `n`-cochains (`cochainHomotopy`), which satisfies

  `cochainD (K f) + K (cochainD f) = f - F f`   (`cochainHomotopy_homotopy`).

For an `n`-cochain `f` the cochain `F f = ω(y_1 ∧ … ∧ y_n) / n!` is the multilinear alternating part of `f`, where the form `ω` is the class
of `f` (`cochainClass`). If `f` is multilinear and alternating, then `F f = f` and `K f = 0` (`cochainHomotopy_multilinear`).

**The formula.** The first vector `y_1` is called the point, and we use differential forms in this point. Let `d` be the exterior derivative
(`exteriorD`), and let `h` be Poincaré's homotopy (`pointHomotopy`). For a form `α` of the degree `q > 0` in the point `y` it is
`(h α)(y) = ∫ t^(q-1) ι_y α(t y) dt` over `0 ≤ t ≤ 1`. There are two operators on the forms with values in the cochains:

* a step down is `(D α)(y_0; y_1, y_2, …) = (d α)(y_0; 0, y_1, y_2, …)` (`stepDown`),
* a step up is `(U α)(y_0; y_1, y_2, y_3, …) = (h α)(y_0; y_1 + y_2, y_3, …)` (`stepUp`).

Then `K f(y_0; y_1, …, y_n)` is the value of `f - U D f + U U D D f - …` at `(y_0; 0, y_1, …, y_n)`. The last term has `n` steps down and
up. The `q` integrals in `U^q D^q f` are an integral over a simplex, so `K f(y_0; y_1, …, y_n)` is also the sum over `q ≤ min(H, n)` of the
integrals over `0 ≤ s_1 ≤ … ≤ s_q ≤ 1` of

  `(-1)^q det(y_i · ∂/∂ξ_j)_(i, j ≤ q) f(y_0; ξ_1, …, ξ_q, s_1 y_1 + … + s_q y_q, y_(q+1), …, y_n)`   at `ξ = 0`.

This second formula is only an explanation. It is not used here, and it is not proved here.

**The proof.** Let `δ` be the differential of the cochains with coefficients in the functions of the point (`pointD`).

* The operator `δ - U d` (`stairD`) anticommutes with `U` on forms of positive degree (`stairD_stepUp`), and `D δ = d - δ D`
  (`stepDown_pointD`). Hence the sum `S_n = ∑_(q < n) (-1)^q U^q D^q` (`stairSum`) satisfies
  `(δ - U d) S_(n+1) = S_(n+2) δ - U^(n+1) D^(n+1)` (`stairD_stairSum`).
* If the point is zero, then `δ - U d` is the differential of the cochains, for polynomials without forms (`zeroPoint_stairD`).
* At the foot of the stairs `D^n f` is the class of the `n`-cochain `f`, and the steps up make a multilinear cochain of it (`stepUp_pow`).

Operators which commute with the steps commute with the homotopy (`cochainHomotopy_comm`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

variable {H : ℕ}

/-! ### Poincaré's homotopy in the point -/

/-- **Poincaré's homotopy** for the forms in the point `y_1`: the terms are divided by their degree in the point and the forms, and then
contracted with the point. -/
def pointHomotopy : Module.End ℂ (Cochain H) := contract (mom 1) ∘ₗ divideWeight pointDegree 0

theorem pointHomotopy_apply (X : Cochain H) : pointHomotopy X = contract (mom 1) (divideWeight pointDegree 0 X) := rfl

/-- **The homotopy formula** `d h + h d = 1`, up to the terms without the point and without forms. -/
theorem exteriorD_pointHomotopy (X : Cochain H) :
    exteriorD (pointHomotopy X) + pointHomotopy (exteriorD X) = X - weightZero pointDegree 0 X :=
  divideWeight_homotopy exteriorD_pointDegree exteriorD_contract X

theorem weightZero_letters (X : Cochain H) : weightZero pointDegree 0 X ∈ lettersIn _ fun x : ChainLetter H => pointDegree x = 0 := by
  have h := degreePart_zero_letters (deg := pointDegree) (P := fun _ => True) (fun x _ => ?_) (Rule.mem_lettersIn_true X)
  · simpa only [weightZero, degreePart, add_zero, true_and] using h
  · cases x with
    | mom j a => change (0 : ℤ) ≤ if j = 1 then 1 else 0; split <;> simp
    | form a => exact zero_le_one

/-- For forms of positive degree `d h + h d = 1`. -/
theorem exteriorD_pointHomotopy_of_formless {X : Cochain H} (h : formless X = 0) :
    exteriorD (pointHomotopy X) + pointHomotopy (exteriorD X) = X := by
  have h1 : weightZero pointDegree 0 X ∈ lettersIn _ (ChainLetter.IsMomentum (H := H)) := lettersIn_mono (fun x hx => by
    cases x with
    | mom j a => trivial
    | form a => exact one_ne_zero hx) (weightZero_letters X)
  rw [exteriorD_pointHomotopy, ← formless_of_momentum h1, formless, degreePart, weightZero, scaleTerms_comm, ← degreePart, ← formless, h,
    map_zero, sub_zero]

/-- Contractions with the point are zero at the point zero. -/
theorem zeroPoint_contract (X : Cochain H) : zeroPoint (contract (mom 1) X) = 0 := by
  refine (momentumHom_contract _ zeroPoint_isVector (mom 1) X).trans ?_
  rw [show (fun a => momentumHom _ _ (mom (H := H) 1 a)) = 0 from funext zeroPoint_one, contract_zero]

/-- **The value of a polynomial at the point zero**: `f(0) = f - h d f` for polynomials without forms. -/
theorem skip_zeroPoint_eq {X : Cochain H} (hX : X ∈ lettersIn _ ChainLetter.IsMomentum) :
    skip (zeroPoint X) = X - pointHomotopy (exteriorD X) := by
  -- the terms without the point
  have h1 : X - pointHomotopy (exteriorD X) = weightZero pointDegree 0 X := by
    have h : pointHomotopy X = 0 := contract_of_momentum _ (scaleTerms_lettersIn _ _ hX)
    rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, ← exteriorD_pointHomotopy, h, map_zero, zero_add]
  have h2 : zeroPoint X = zeroPoint (weightZero pointDegree 0 X) := by
    rw [← h1, map_sub, pointHomotopy_apply, zeroPoint_contract, sub_zero]
  rw [h1, h2]
  refine algHom_congr_letters (f := skip.comp zeroPoint) (g := AlgHom.id ℂ _) (fun x hx => ?_) (weightZero_letters X)
  match x with
  | .form a => exact (one_ne_zero hx).elim
  | .mom 0 a => exact (congrArg skip (zeroPoint_zero a)).trans (skip_zero a)
  | .mom 1 a => exact (one_ne_zero hx).elim
  | .mom (j + 2) a => exact (congrArg skip (zeroPoint_succ j a)).trans (skip_succ j a)

/-- **Poincaré's homotopy commutes with the faces** which do not change the point. -/
theorem pointHomotopy_merge (i : ℕ) (X : Cochain H) : pointHomotopy (merge (i + 2) X) = merge (i + 2) (pointHomotopy X) := by
  have h0 {j : ℕ} (hj : j ≠ 1) (a : Fin H) : IsHomogeneous pointDegree 0 (mom j a) := (homogeneous_var _).cast (ite_eq_right hj)
  have h1 : ShiftsDegree pointDegree pointDegree 0 (merge (H := H) (i + 2)).toLinearMap := algHom_shifts fun x => by
    cases x with
    | form a => exact (merge_form (i + 2) a).symm ▸ homogeneous_var _
    | mom j a =>
      change IsHomogeneous pointDegree (if j = 1 then 1 else 0) (merge (i + 2) (mom j a))
      rcases lt_trichotomy j (i + 2) with h | rfl | h
      · rw [merge_lt h]; exact homogeneous_var _
      · rw [merge_self, ite_eq_right (by omega)]; exact (h0 (by omega) a).add (h0 (by omega) a)
      · rw [merge_gt h, ite_eq_right (by omega)]; exact h0 (by omega) a
  have h2 : merge (i + 2) (pointHomotopy X) = contract (mom 1) (merge (i + 2) (divideWeight pointDegree 0 X)) :=
    (momentumHom_contract _ (merge_isVector (i + 2)) (mom 1) _).trans (congrArg (contract · _) (funext fun a => merge_lt (by omega) a))
  rw [h2]
  exact congrArg _ (h1.comm _ X)

/-! ### The stairs -/

/-- **One step up**: Poincaré's homotopy, and then the point is replaced by the sum of the point and the next vector. -/
def stepUp : Module.End ℂ (Cochain H) := (merge 1).toLinearMap ∘ₗ pointHomotopy

/-- **The sum over the stairs** with less than `n` steps: `1 - U D + U U D D - …`, where `D` is a step down and `U` a step up. -/
def stairSum : ℕ → Module.End ℂ (Cochain H)
  | 0 => 0
  | n + 1 => LinearMap.id - stepUp ∘ₗ stairSum n ∘ₗ stepDown

/-- **The operator** `δ - U d`, where `δ` is the differential of the cochains with coefficients in the functions of the point, `d` is the
exterior derivative in the point, and `U` is a step up. -/
def stairD (n : ℕ) : Module.End ℂ (Cochain H) := pointD n - stepUp ∘ₗ exteriorD

theorem stepUp_apply (X : Cochain H) : stepUp X = merge 1 (pointHomotopy X) := rfl

theorem stairSum_zero (X : Cochain H) : stairSum 0 X = 0 := rfl

theorem stairSum_succ (n : ℕ) (X : Cochain H) : stairSum (n + 1) X = X - stepUp (stairSum n (stepDown X)) := rfl

theorem stairD_apply (n : ℕ) (X : Cochain H) : stairD n X = pointD n X - stepUp (exteriorD X) := rfl

theorem stepUp_formDegree : ShiftsDegree formDegree formDegree (-1) (stepUp (H := H)) := by
  have h : ShiftsDegree formDegree formDegree (-1) (pointHomotopy (H := H)) := fun f X => by
    rw [pointHomotopy_apply, contract_formDegree 1, divideWeight, scaleTerms_comm]
    rfl
  exact ((merge_formDegree 1).comp h).cast (add_zero _)

theorem stairSum_formDegree (n : ℕ) : ShiftsDegree formDegree formDegree 0 (stairSum (H := H) n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact fun f X => by simpa [stairSum_succ] using stepUp_formDegree.comp (ih.comp stepDown_formDegree) f X

/-- The sums over the stairs preserve the degree of the forms. -/
theorem formless_stairSum (n : ℕ) (X : Cochain H) : formless (stairSum n X) = stairSum n (formless X) := (stairSum_formDegree n).comm _ X

theorem formless_stepDown (X : Cochain H) : formless (stepDown X) = 0 :=
  (zeroPoint_formDegree.comm _ _).trans ((congrArg zeroPoint (formless_exteriorD X)).trans (map_zero _))

theorem stairSum_exteriorD (n : ℕ) (X : Cochain H) : stairSum (n + 1) (exteriorD X) = exteriorD X := by
  rw [stairSum_succ, stepDown_exteriorD, map_zero, map_zero, sub_zero]

/-- **The differential after a step up.** -/
theorem pointD_stepUp (n : ℕ) (X : Cochain H) : pointD (n + 1) (stepUp X) = stepUp (merge 1 X - pointD n X) := by
  -- the faces which do not change the point
  have h1 (X : Cochain H) : merge 1 X - pointD n X = ∑ i ∈ Finset.range n, (-1 : ℂ) ^ i • merge (i + 2) X + (-1 : ℂ) ^ n • X := by
    rw [pointD_apply, Finset.sum_range_succ']
    simp only [pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, zero_add, pow_zero, one_smul]
    abel
  have h2 : pointHomotopy (merge 1 X - pointD n X) = merge 1 (pointHomotopy X) - pointD n (pointHomotopy X) := by
    simp only [h1, map_add, map_sum, map_smul, pointHomotopy_merge]
  have h3 (X : Cochain H) : pointD (n + 1) (merge 1 X) = merge 1 (merge 1 X - pointD n X) := by
    have h4 (i : ℕ) : (-1 : ℂ) ^ (i + 1) • merge (i + 1 + 1) (merge 1 X) = -merge 1 ((-1 : ℂ) ^ i • merge (i + 1) X) := by
      rw [← merge_merge (by omega : 1 ≤ i + 1), pow_succ, mul_neg_one, neg_smul, map_smul]
    rw [pointD_apply, Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => h4 i, pointD_apply, map_sub, map_add, map_sum, map_smul,
      Finset.sum_neg_distrib, pow_succ _ (n + 1), mul_neg_one, neg_smul, pow_zero, one_smul]
    abel
  rw [stepUp_apply, h3, stepUp_apply, h2]

/-- **The operator** `δ - U d` **anticommutes with the steps up** on forms of positive degree. -/
theorem stairD_stepUp (n : ℕ) {X : Cochain H} (h : formless X = 0) : stairD (n + 1) (stepUp X) = -stepUp (stairD n X) := by
  have h1 : exteriorD (stepUp X) = merge 1 X - stepUp (exteriorD X) := by
    rw [stepUp_apply, exteriorD_merge 0, eq_sub_of_add_eq (exteriorD_pointHomotopy_of_formless h), map_sub, stepUp_apply]
  rw [stairD_apply, pointD_stepUp, h1, ← map_sub, ← map_neg, stairD_apply]
  exact congrArg stepUp (by abel)

/-- **The operator** `δ - U d` **and the sum over the stairs.** -/
theorem stairD_stairSum (n : ℕ) (X : Cochain H) :
    stairD n (stairSum (n + 1) X) = stairSum (n + 2) (pointD n X) - (stepUp ^ (n + 1)) ((stepDown ^ (n + 1)) X) := by
  induction n generalizing X with
  | zero =>
    rw [stairSum_succ 1, stepDown_pointD_zero, stairSum_succ 0, stairSum_succ 0, stairSum_zero, stairSum_zero, map_zero, sub_zero, sub_zero,
      map_sub, stairD_apply, zero_add, pow_one, pow_one]
    abel
  | succ n ih =>
    have h : formless (stairSum (n + 1) (stepDown X)) = 0 := by rw [formless_stairSum, formless_stepDown, map_zero]
    rw [stairSum_succ (n + 1), map_sub, stairD_stepUp n h, ih, stairSum_succ (n + 2), stepDown_pointD, map_sub (stairSum (n + 2)),
      stairSum_exteriorD, stairD_apply, pow_succ' stepUp (n + 1), pow_succ stepDown (n + 1), mul_apply_eq_comp, mul_apply_eq_comp, map_sub,
      map_sub]
    abel

/-! ### The steps for multilinear cochains -/

/-- Poincaré's homotopy is zero on contractions with the point. -/
theorem pointHomotopy_contract (X : Cochain H) : pointHomotopy (contract (mom 1) X) = 0 := by
  have h : ShiftsDegree pointDegree pointDegree 0 (contract (mom (H := H) 1)) := contract_degree fun _ => rfl
  rw [pointHomotopy_apply, divideWeight, h.comm, contract_self (isVector_mom 1)]

section Multilinear

variable {ω : Cochain H} (hω : ω ∈ lettersIn _ (ChainLetter.Upto 1)) {N : ℤ} (hd : IsHomogeneous formDegree N ω)

include hω hd

theorem pointHomotopy_multilinear (k : ℕ) : pointHomotopy (contractAt (List.range' 2 k) ω) =
    ((N : ℂ) - k)⁻¹ • contractAt (List.range' 1 (k + 1)) ω := by
  rw [pointHomotopy_apply, divideWeight, scaleTerms_congr (fun _ h => h) _ (multilinear_letters hω k), contractAt_homogeneous hd, map_smul,
    List.length_range', add_zero, Int.cast_sub, Int.cast_natCast, List.range'_succ]
  rfl

/-- **The steps up** make a multilinear cochain of a form. -/
theorem stepUp_pow (k : ℕ) :
    pointHomotopy ((stepUp ^ k) ω) = (∏ i ∈ Finset.range (k + 1), ((N : ℂ) - i))⁻¹ • contractAt (List.range' 1 (k + 1)) ω := by
  induction k with
  | zero => rw [Finset.prod_range_one]; exact pointHomotopy_multilinear hω hd 0
  | succ k ih =>
    have h : merge 1 (contractAt (List.range' 1 (k + 1)) ω) = contract (mom 1) (contractAt (List.range' 3 k) ω) +
        contractAt (List.range' 2 (k + 1)) ω := merge_multilinear hω (Nat.succ_pos k)
    rw [pow_succ' stepUp, mul_apply_eq_comp, stepUp_apply, ih, map_smul, map_smul, h, map_add, pointHomotopy_contract, zero_add,
      pointHomotopy_multilinear hω hd, smul_smul, Finset.prod_range_succ _ (k + 1), mul_inv]

end Multilinear

/-! ### The homotopy -/

/-- **The homotopy for the cochains**, from `n + 1`-cochains to `n`-cochains: the value of `f - U D f + U U D D f - …` at the point zero. -/
def cochainHomotopy (n : ℕ) : Module.End ℂ (Cochain H) := zeroPoint.toLinearMap ∘ₗ stairSum (n + 1)

theorem cochainHomotopy_apply (n : ℕ) (X : Cochain H) : cochainHomotopy n X = zeroPoint (stairSum (n + 1) X) := rfl

theorem zeroPoint_stepUp (X : Cochain H) : zeroPoint (stepUp X) = pointHomotopy X := zeroPoint_merge_one _

/-- **The operator** `δ - U d` **for the point zero** is the differential of the cochains. -/
theorem zeroPoint_stairD (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ ChainLetter.IsMomentum) :
    zeroPoint (stairD n X) = cochainD n (zeroPoint X) := by
  rw [stairD_apply, map_sub, zeroPoint_stepUp]
  cases n with
  | zero =>
    rw [cochainD_apply, faceSum_apply, Finset.sum_range_zero, pow_zero, one_smul, sub_zero, skip_zeroPoint_eq hX, zeroPoint_pointD_zero]
    abel
  | succ n =>
    rw [cochainD_succ, skip_zeroPoint_eq hX, zeroPoint_pointD]
    abel

theorem stairSum_upto (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto (n + 1))) :
    stairSum n X ∈ lettersIn _ (ChainLetter.Upto (H := H) (n + 1)) := by
  induction n generalizing X with
  | zero => exact Subalgebra.zero_mem _
  | succ n ih =>
    rw [stairSum_succ]
    refine Subalgebra.sub_mem _ hX ?_
    cases n with
    | zero => rw [stairSum_zero, map_zero]; exact Subalgebra.zero_mem _
    | succ n => exact merge_upto 1 (contract_upto (by omega) (scaleTerms_lettersIn _ _ (ih (stepDown_upto hX))))

theorem stairSum_vectors (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
    stairSum n X ∈ lettersIn _ (ChainLetter.VectorsUpto (H := H) (n + 1)) := by
  rw [← formless_of_momentum (vectors_momentum hX), ← formless_stairSum]
  exact formless_momentum (stairSum_upto n (vectors_upto hX))

theorem cochainHomotopy_vectors (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 2))) :
    cochainHomotopy n X ∈ lettersIn _ (ChainLetter.VectorsUpto (H := H) (n + 1)) :=
  momentumHom_vectors _ (fun j hj a => by
    split_ifs
    · exact mom_vectors (by omega) a
    · exact Subalgebra.zero_mem _
    · exact mom_vectors (by omega) a) (stairSum_vectors (n + 1) hX)

/-- **The homotopy for the cochains**: up to `cochainD K + K cochainD` an `n + 1`-cochain is equal to its multilinear alternating part. This
is the cochain `ω(y_1 ∧ … ∧ y_(n+1))` for its class `ω`, divided by `(n + 1)!`. -/
theorem cochainHomotopy_homotopy (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 2))) :
    cochainD n (cochainHomotopy n X) + cochainHomotopy (n + 1) (cochainD (n + 1) X) =
      X - contractAt (List.range' 1 (n + 1)) (((n + 1).factorial : ℂ)⁻¹ • cochainClass (n + 1) X) := by
  have h1 : stairSum (n + 2) (skip X) = skip X := by
    rw [stairSum_succ, stepDown_apply, exteriorD_skip (vectors_momentum hX), map_zero, map_zero, map_zero, sub_zero]
  have h2 : pointHomotopy ((stepUp ^ n) ((stepDown ^ (n + 1)) X)) =
      contractAt (List.range' 1 (n + 1)) (((n + 1).factorial : ℂ)⁻¹ • cochainClass (n + 1) X) := by
    rw [map_smul, ← prod_range_sub]
    exact stepUp_pow (cochainClass_upto (n + 1) (vectors_upto hX)) (cochainClass_homogeneous (n + 1) (vectors_momentum hX)) n
  rw [cochainHomotopy_apply, cochainHomotopy_apply, ← zeroPoint_stairD n (vectors_momentum (stairSum_vectors (n + 1) hX)), stairD_stairSum,
    cochainD_succ, map_sub, map_sub, h1, map_sub, zeroPoint_skip, pow_succ' stepUp, mul_apply_eq_comp, zeroPoint_stepUp, h2]
  abel

/-- **The homotopy is zero on the multilinear alternating cochains.** -/
theorem cochainHomotopy_multilinear (n : ℕ) {ω : Cochain H} (hω : ω ∈ lettersIn _ (ChainLetter.Upto 1)) {N : ℤ}
    (hd : IsHomogeneous formDegree N ω) : cochainHomotopy n (contractAt (List.range' 1 (n + 1)) ω) = 0 := by
  have h1 (k : ℕ) : contractAt (List.range' 1 (k + 1)) ω = contract (mom 1) (contractAt (List.range' 2 k) ω) := by
    rw [List.range'_succ]; rfl
  have h2 (k : ℕ) : pointHomotopy (stairSum k (contractAt (List.range' 1 k) ω)) = 0 := by
    induction k with
    | zero => rw [stairSum_zero, map_zero]
    | succ k ih =>
      rw [stairSum_succ, stepDown_multilinear hω hd, map_smul, map_smul, stepUp_apply, ih, map_zero, smul_zero, sub_zero, h1,
        pointHomotopy_contract]
  rw [cochainHomotopy_apply, stairSum_succ, map_sub, zeroPoint_stepUp, stepDown_multilinear hω hd, map_smul, map_smul, h2, smul_zero,
    sub_zero, h1, zeroPoint_contract]

/-! ### Operators which commute with the homotopy -/

/-- **Operators which commute with the steps** and with the evaluation at the point zero commute with the homotopy. -/
theorem cochainHomotopy_comm {T : Module.End ℂ (Cochain H)} (h1 : ∀ X, T (zeroPoint X) = zeroPoint (T X))
    (h2 : ∀ X, T (merge 1 X) = merge 1 (T X)) (h3 : ∀ X, T (exteriorD X) = exteriorD (T X))
    (h4 : ∀ X, T (pointHomotopy X) = pointHomotopy (T X)) (n : ℕ) (X : Cochain H) : T (cochainHomotopy n X) = cochainHomotopy n (T X) := by
  have h (n : ℕ) (X : Cochain H) : T (stairSum n X) = stairSum n (T X) := by
    induction n generalizing X with
    | zero => exact map_zero _
    | succ n ih => rw [stairSum_succ, map_sub, stepUp_apply, h2, h4, ih, stepDown_apply, h1, h3]; rfl
  rw [cochainHomotopy_apply, h1, h]
  rfl

/-- **The homotopy commutes with the product** with a component of the parameter `y_0`. -/
theorem cochainHomotopy_parameter (n : ℕ) (a : Fin H) (X : Cochain H) :
    cochainHomotopy n (mom 0 a * X) = mom 0 a * cochainHomotopy n X := by
  refine (cochainHomotopy_comm (T := LinearMap.mulLeft ℂ (mom 0 a)) (fun X => ?_) (fun X => ?_) (fun X => (exteriorD_parameter a X).symm)
    (fun X => ?_) n X).symm
  · rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, map_mul, zeroPoint_zero]
  · rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, map_mul, merge_lt one_pos]
  · have h := scaleTerms_homogeneous_mul (homogeneous_var (deg := pointDegree) (ChainLetter.mom 0 a)) (fun d => ((d + 0 : ℤ) : ℂ)⁻¹) X
    simp only [show pointDegree (H := H) (.mom 0 a) = 0 from ite_eq_right zero_ne_one, zero_add] at h
    exact (contract_even_mul (isVector_mom 1) (isVector_mom 0 a) _).symm.trans (congrArg _ h.symm)

end HTProof.Graded

end

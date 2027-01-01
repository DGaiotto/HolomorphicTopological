module

public import BCOV.Quantization
public import BCOV.LinearizedSymmetry
public import BCOV.PolynomialFamilies

/-!
# Uniqueness of the quantization up to homotopy

Two quantizations `F`, `F'` with the same nonzero disk coupling are joined by a path of
quantizations `G(t)` with `G'(t) = Q_{G(t)} Y(t)`. Here `Q_G` is the master operator linearized at
`G`, the series `Y(t)` has ghost number 2, and the coefficients of `G` and `Y` are polynomials in
`t`.

The path is built level by level. At level `M` there are families `G`, `Y`, with the right ends for
`G`, whose defect `E(t)` and whose deviation from the flow `H(t) = G'(t) - Q_{G(t)} Y(t)` have level
at least `M`. The operator `dSeries` is the leading part of `Q_G`, and it has a primitive for the
leading part of every closed series (`series_exact_op`).

* The leading part of `E` is closed, and `E` vanishes at `t = 0` and `t = 1`. A correction of `G` by
  a multiple of `t (t - 1)` removes this leading part and keeps the ends.
* After this correction the leading part of `H` is closed, because `Q_G² Y` is as small as the
  defect. A correction of `Y` removes it.

The corrections at level `M` do not change the coefficients of `ε^a` for `a + 2 < M`, so the
families converge.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Levels -/

/-- The power of `u` is bounded by the power of `ε`. -/
private theorem USeries.Typed.eq_zero' {g : ℤ} {M : ℕ} {F : USeries} (hF : F.Typed g M) {a b : ℕ}
    (h : a + 2 < b) : F a b = 0 :=
  (Submodule.mem_bot ℂ).mp
    (TL_map_mem (f := LinearMap.id) (S := ⊥) (fun L _ h1 _ _ _ => by omega) (hF a b))

/-! ### Polynomial families -/

/-- The coefficient of `ε^a u^b` in a value depends on the coefficients of `ε^a u^b` only. -/
private theorem valueAt_congr {G G' : ℕ → USeries} {a b : ℕ} (h : ∀ i, G i a b = G' i a b)
    (t : ℂ) : valueAt G t a b = valueAt G' t a b := by
  unfold valueAt
  simp only [h]

private theorem PolyFam.neg {G : ℕ → USeries} (hG : PolyFam G) : PolyFam (-G) := by
  intro a b
  obtain ⟨N, hN⟩ := hG a b
  refine ⟨N, fun i hi => ?_⟩
  change -(G i a b) = 0
  rw [hN i hi, neg_zero]

private theorem valueAt_zero (G : ℕ → USeries) : valueAt G 0 = G 0 := by
  funext a b
  unfold valueAt
  rw [finsum_eq_single _ 0 (fun i hi => by rw [zero_pow hi, zero_smul]), pow_zero, one_smul]

/-- The series whose coefficient of `ε^a u^b` lies in `S a b`. -/
private def series (S : ℕ → ℕ → Submodule ℂ UnivIn) : Submodule ℂ USeries where
  carrier := {F | ∀ a b, F a b ∈ S a b}
  add_mem' := fun hF hG a b => (S a b).add_mem (hF a b) (hG a b)
  zero_mem' := fun a b => (S a b).zero_mem
  smul_mem' := fun c _ hF a b => (S a b).smul_mem c (hF a b)

/-- The series of ghost number `g` and level at least `M`. -/
private def typedSub (g : ℤ) (M : ℕ) : Submodule ℂ USeries := series fun a b => TL g M a b

/-- The invariant local functionals of scaling weight `-3b`. -/
private def invIn (b : ℕ) : Submodule ℂ UnivIn where
  carrier := {x | (∀ N : Matrix (Fin 3) (Fin 3) ℂ, N.det = 1 → univSl3In N x = x) ∧
    ∀ s : ℂˣ, univScaleIn s x = ((s ^ (-3 * (b : ℤ)) : ℂˣ) : ℂ) • x}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨fun N hN => by rw [map_add, hx N hN, hy N hN],
      fun s => by rw [map_add, hx' s, hy' s, smul_add]⟩
  zero_mem' := ⟨fun N _ => map_zero _, fun s => by rw [map_zero, smul_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨fun N hN => by rw [map_smul, hx N hN], fun s => by rw [map_smul, hx' s, smul_comm]⟩

/-- The invariant series. -/
private def invSub : Submodule ℂ USeries := series fun _ b => invIn b

private theorem mem_invSub {F : USeries} : F ∈ invSub ↔ F.Inv :=
  ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩

/-- If the coefficient of `ε^a u^b` vanishes at every `t`, then it vanishes in every member of the
family. -/
private theorem coeff_eq_zero {G : ℕ → USeries} (hG : PolyFam G) {a b : ℕ}
    (h : ∀ t, valueAt G t a b = 0) (i : ℕ) : G i a b = 0 := by
  refine coeff_eq_of_valueAt (H := 0) hG (fun _ _ => ⟨0, fun _ _ => rfl⟩) (fun t => ?_) i
  rw [h t, valueAt_eq_sum (N := 0) fun _ _ => rfl, Finset.sum_range_zero]

/-! ### The operator `dSeries` on families -/

/-- `dSeries` as a linear map. -/
private def dLin (lam : ℂ) : USeries →ₗ[ℂ] USeries where
  toFun := dSeries lam
  map_add' X Y := by
    funext a b
    change dSeries lam (X + Y) a b = dSeries lam X a b + dSeries lam Y a b
    unfold dSeries dSeries₀
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, smul_add]
    split_ifs <;> abel
  map_smul' c X := by
    funext a b
    change dSeries lam (c • X) a b = c • dSeries lam X a b
    unfold dSeries dSeries₀
    simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, smul_add, smul_comm lam c, smul_ite,
      smul_zero]

/-- The coefficient of `ε^a u^b` in `dSeries X` depends on finitely many coefficients of `X`. -/
private theorem dSeries_local {lam : ℂ} {X : USeries} {a b : ℕ}
    (h : ∀ a' ≤ a, ∀ b' ≤ b, X a' b' = 0) : dSeries lam X a b = 0 := by
  unfold dSeries dSeries₀
  rw [h a le_rfl b le_rfl, h (a - 1) (Nat.sub_le _ _) b le_rfl, Finset.sum_eq_zero, map_zero,
    map_zero, smul_zero, ite_self, ite_self, add_zero, add_zero]
  intro a' ha'
  rw [h a' (Finset.mem_range.mp ha').le (b - 1) (Nat.sub_le _ _), map_zero, map_zero]

/-- Finitely many coefficients of a polynomial family have a common degree bound. -/
private theorem PolyFam.bound {G : ℕ → USeries} (hG : PolyFam G) (a b : ℕ) :
    ∃ N, ∀ i, N ≤ i → ∀ a' ≤ a, ∀ b' ≤ b, G i a' b' = 0 := by
  choose N hN using hG
  refine ⟨(Finset.range (a + 1) ×ˢ Finset.range (b + 1)).sup fun p => N p.1 p.2,
    fun i hi a' ha' b' hb' => hN a' b' i (le_trans ?_ hi)⟩
  exact Finset.le_sup (f := fun p : ℕ × ℕ => N p.1 p.2) (b := (a', b'))
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha'),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hb')⟩)

private theorem PolyFam.dSeries {G : ℕ → USeries} (hG : PolyFam G) (lam : ℂ) :
    PolyFam fun i => dSeries lam (G i) := by
  intro a b
  obtain ⟨N, hN⟩ := hG.bound a b
  exact ⟨N, fun i hi => dSeries_local (hN i hi)⟩

private theorem dSeries_valueAt {G : ℕ → USeries} (hG : PolyFam G) (lam t : ℂ) :
    dSeries lam (valueAt G t) = valueAt (fun i => dSeries lam (G i)) t := by
  funext a b
  obtain ⟨N, hN⟩ := hG.bound a b
  have h1 : dSeries lam (valueAt G t - ∑ i ∈ Finset.range N, t ^ i • G i) a b = 0 := by
    refine dSeries_local fun a' ha' b' hb' => ?_
    change valueAt G t a' b' - (∑ i ∈ Finset.range N, t ^ i • G i) a' b' = 0
    rw [valueAt_eq_sum fun i hi => hN i hi a' ha' b' hb', Finset.sum_apply, Finset.sum_apply]
    exact sub_self _
  have h2 : dSeries lam (valueAt G t - ∑ i ∈ Finset.range N, t ^ i • G i) =
      dSeries lam (valueAt G t) - ∑ i ∈ Finset.range N, t ^ i • dSeries lam (G i) := by
    change dLin lam _ = dLin lam _ - ∑ i ∈ Finset.range N, t ^ i • dLin lam (G i)
    rw [map_sub, map_sum]
    simp only [map_smul]
  rw [h2] at h1
  rw [valueAt_eq_sum (N := N) fun i hi => dSeries_local (hN i hi)]
  have h3 := sub_eq_zero.mp h1
  rw [h3, Finset.sum_apply, Finset.sum_apply]
  rfl

/-- A linear operator that is local in the power of `ε` preserves polynomial families of typed
series. -/
private theorem PolyFam.map_local {G : ℕ → USeries} (hG : PolyFam G) {g : ℤ} {M : ℕ}
    (hT : ∀ i, (G i).Typed g M) {h : USeries →ₗ[ℂ] USeries}
    (hloc : ∀ a, ∃ A, ∀ O : USeries, (∀ a' ≤ A, ∀ b, O a' b = 0) → ∀ b, h O a b = 0) :
    PolyFam fun i => h (G i) := by
  intro a b
  obtain ⟨A, hA⟩ := hloc a
  obtain ⟨N, hN⟩ := hG.bound A (A + 2)
  refine ⟨N, fun i hi => hA (G i) (fun a' ha' b' => ?_) b⟩
  by_cases hb : b' ≤ A + 2
  · exact hN i hi a' ha' b' hb
  · exact (hT i).eq_zero' (by omega)

private theorem derivFam_mem {S : Submodule ℂ USeries} {G : ℕ → USeries} (h : ∀ i, G i ∈ S)
    (i : ℕ) : derivFam G i ∈ S := S.smul_mem _ (h (i + 1))

private theorem dSeries_derivFam (lam : ℂ) (G : ℕ → USeries) (i : ℕ) :
    dSeries lam (derivFam G i) = derivFam (fun j => dSeries lam (G j)) i :=
  (dLin lam).map_smul _ _

/-! ### Multiples of `t (t - 1)` -/

/-- The coefficients of `t (t - 1) X(t)`. -/
private def mulEnds (X : ℕ → USeries) : ℕ → USeries
  | 0 => 0
  | 1 => -X 0
  | i + 2 => X i - X (i + 1)

/-- The coefficients of `E(t) / (t (t - 1))`. -/
private def divEnds (E : ℕ → USeries) : ℕ → USeries := fun i =>
  -∑ j ∈ Finset.range (i + 1), E (j + 1)

private theorem mulEnds_divEnds {E : ℕ → USeries} (h0 : E 0 = 0) : mulEnds (divEnds E) = E := by
  funext i
  match i with
  | 0 => exact h0.symm
  | 1 =>
    change - -∑ j ∈ Finset.range (0 + 1), E (j + 1) = E 1
    rw [neg_neg, Finset.sum_range_one]
  | i + 2 =>
    change -∑ j ∈ Finset.range (i + 1), E (j + 1) - -∑ j ∈ Finset.range (i + 1 + 1), E (j + 1) =
      E (i + 2)
    rw [Finset.sum_range_succ _ (i + 1)]
    abel

private theorem mulEnds_mem {S : Submodule ℂ USeries} {X : ℕ → USeries} (h : ∀ i, X i ∈ S) :
    ∀ i, mulEnds X i ∈ S
  | 0 => S.zero_mem
  | 1 => S.neg_mem (h 0)
  | i + 2 => S.sub_mem (h i) (h (i + 1))

private theorem divEnds_mem {S : Submodule ℂ USeries} {E : ℕ → USeries} (h : ∀ i, E i ∈ S) (i : ℕ) :
    divEnds E i ∈ S := S.neg_mem (S.sum_mem fun j _ => h (j + 1))

private theorem mulEnds_add_dSeries (lam : ℂ) (X Y : ℕ → USeries) :
    ∀ i, mulEnds X i + dSeries lam (mulEnds Y i) = mulEnds (fun j => X j + dSeries lam (Y j)) i
  | 0 => by
    change (0 : USeries) + dLin lam 0 = 0
    rw [map_zero, add_zero]
  | 1 => by
    change -X 0 + dLin lam (-Y 0) = -(X 0 + dLin lam (Y 0))
    rw [map_neg, neg_add]
  | i + 2 => by
    change X i - X (i + 1) + dLin lam (Y i - Y (i + 1)) =
      X i + dLin lam (Y i) - (X (i + 1) + dLin lam (Y (i + 1)))
    rw [map_sub]
    abel

private theorem PolyFam.mulEnds {X : ℕ → USeries} (hX : PolyFam X) : PolyFam (mulEnds X) := by
  intro a b
  obtain ⟨N, hN⟩ := hX a b
  refine ⟨N + 2, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  change X j a b - X (j + 1) a b = 0
  rw [hN j (by omega), hN (j + 1) (by omega), sub_zero]

private theorem valueAt_mulEnds_zero (X : ℕ → USeries) : valueAt (mulEnds X) 0 = 0 := valueAt_zero _

private theorem valueAt_mulEnds_one {X : ℕ → USeries} (hX : PolyFam X) :
    valueAt (mulEnds X) 1 = 0 := by
  funext a b
  obtain ⟨N, hN⟩ := hX a b
  have h1 : ∀ i, N + 2 ≤ i → BCOV.mulEnds X i a b = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    change X j a b - X (j + 1) a b = 0
    rw [hN j (by omega), hN (j + 1) (by omega), sub_zero]
  rw [valueAt_eq_sum h1, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, one_smul]
  change ∑ i ∈ Finset.range N, (X i a b - X (i + 1) a b) + -(X 0 a b) + 0 = 0
  rw [Finset.sum_range_sub', hN N le_rfl]
  abel

private theorem PolyFam.divEnds {E : ℕ → USeries} (hE : PolyFam E) (h0 : E 0 = 0)
    (h1 : valueAt E 1 = 0) : PolyFam (divEnds E) := by
  intro a b
  obtain ⟨N, hN⟩ := hE a b
  refine ⟨N, fun i hi => ?_⟩
  have h2 : ∀ j, i + 2 ≤ j → E j a b = 0 := fun j hj => hN j (by omega)
  have h3 := congrFun (congrFun h1 a) b
  rw [valueAt_eq_sum h2, Finset.sum_range_succ'] at h3
  simp only [one_pow, one_smul] at h3
  rw [h0] at h3
  change -(∑ j ∈ Finset.range (i + 1), E (j + 1)) a b = 0
  rw [Finset.sum_apply, Finset.sum_apply]
  change _ + (0 : UnivIn) = 0 at h3
  rw [add_zero] at h3
  rw [h3, neg_zero]

/-! ### The linearized operator -/

private theorem USeries.Var.add {F X Y V W : USeries} (hX : F.Var X V) (hY : F.Var Y W) :
    F.Var (X + Y) (V + W) := by
  intro K B k g hg
  rw [USeries.trunc_add, USeries.trunc_add, map_add, map_add, map_add, hX K B k g hg, hY K B k g hg]

private theorem USeries.Var.sub {F X Y V W : USeries} (hX : F.Var X V) (hY : F.Var Y W) :
    F.Var (X - Y) (V - W) := by
  intro K B k g hg
  rw [USeries.trunc_sub, USeries.trunc_sub, map_sub, map_sub, map_sub, hX K B k g hg, hY K B k g hg]

private theorem USeries.Var.zero (F : USeries) : F.Var 0 0 := by
  intro K B k g _
  rw [USeries.trunc_zero, map_zero, map_zero]

/-- The family `F + t X`. -/
private def lineFam (F X : USeries) : ℕ → USeries
  | 0 => F
  | 1 => X
  | _ + 2 => 0

private theorem polyFam_lineFam (F X : USeries) : PolyFam (lineFam F X) := by
  intro a b
  refine ⟨2, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  rfl

private theorem valueAt_lineFam (F X : USeries) (t : ℂ) :
    valueAt (lineFam F X) t = F + t • X := by
  funext a b
  have h : ∀ i, 2 ≤ i → lineFam F X i a b = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    rfl
  rw [valueAt_eq_sum h, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one]
  rfl

private theorem derivFam_lineFam_zero (F X : USeries) : derivFam (lineFam F X) 0 = X := by
  change ((0 + 1 : ℕ) : ℂ) • X = X
  rw [zero_add, Nat.cast_one, one_smul]

private theorem derivFam_lineFam_succ (F X : USeries) (i : ℕ) :
    derivFam (lineFam F X) (i + 1) = 0 := smul_zero _

private theorem lineFam_mem {S : Submodule ℂ USeries} {F X : USeries} (hF : F ∈ S) (hX : X ∈ S) :
    ∀ i, lineFam F X i ∈ S
  | 0 => hF
  | 1 => hX
  | _ + 2 => S.zero_mem

/-- On a series of ghost number 3 without constant term, the linearized operator is given by a
series. -/
private theorem var_exists {F X : USeries} (hF : F.Typed 3 0)
    (hF0 : F 0 0 = 0) (hX : X.Typed 3 0) (hX0 : X 0 0 = 0) : ∃ V : USeries, F.Var X V := by
  have h00 : ∀ i, lineFam F X i 0 0 = 0
    | 0 => hF0
    | 1 => hX0
    | _ + 2 => rfl
  obtain ⟨E, -, -, hE⟩ := poly_defect (lineFam F X) (polyFam_lineFam F X)
    (lineFam_mem (S := typedSub 3 0) hF hX) h00
  have h := (hE 0).2
  rw [valueAt_lineFam, zero_smul, add_zero, valueAt_zero, derivFam_lineFam_zero] at h
  exact ⟨_, h⟩

/-! ### The induction -/

/-- A path `G` from `F` to `F'` whose defect `E` and whose deviation `G' - W` from the flow of the
gauge transformation `Y`, with `W = Q_G Y`, have level at least `M`. -/
private structure ApproxPath (lam : ℂ) (F F' : USeries) (M : ℕ) where
  G : ℕ → USeries
  Y : ℕ → USeries
  E : ℕ → USeries
  W : ℕ → USeries
  polyG : PolyFam G
  polyY : PolyFam Y
  polyE : PolyFam E
  polyW : PolyFam W
  ext : ∀ t, (valueAt G t - baseSeries lam).Typed 3 3
  invG : ∀ i, (G i).Inv
  typedY : ∀ i, (Y i).Typed 2 3
  invY : ∀ i, (Y i).Inv
  typedE : ∀ i, (E i).Typed 4 M
  defect : ∀ t, (valueAt G t).Defect (valueAt E t)
  varG : ∀ t, (valueAt G t).Var (valueAt (derivFam G) t) (valueAt (derivFam E) t)
  varY : ∀ t, (valueAt G t).Var (valueAt Y t) (valueAt W t)
  typedH : ∀ i, (derivFam G i - W i).Typed 3 M
  zero : valueAt G 0 = F
  one : valueAt G 1 = F'

/-- The coefficients of a family of extensions of the classical action are couplings. -/
private theorem typed_of_ext {lam : ℂ} {G : ℕ → USeries} (hG : PolyFam G)
    (h : ∀ t, (valueAt G t - baseSeries lam).Typed 3 3) :
    (∀ i, (G i).Typed 3 0) ∧ ∀ i, G i 0 0 = 0 :=
  ⟨typed_of_valueAt hG fun t => (typed_of_sub (h t)).1,
    coeff_eq_zero hG fun t => (typed_of_sub (h t)).2⟩

/-- The straight path from `F` to `F'`, with `Y = 0`. -/
private theorem path_base {lam : ℂ} {F F' : USeries} (hF : IsQuantization lam F)
    (hF' : IsQuantization lam F') : Nonempty (ApproxPath lam F F' 3) := by
  have hX : (F' - F).Typed 3 3 := by
    have h := hF'.ext.sub hF.ext
    rwa [sub_sub_sub_cancel_right] at h
  have hext : ∀ t, (valueAt (lineFam F (F' - F)) t - baseSeries lam).Typed 3 3 := by
    intro t
    rw [valueAt_lineFam, add_sub_right_comm]
    exact hF.ext.add ((typedSub 3 3).smul_mem t hX)
  have hpoly := polyFam_lineFam F (F' - F)
  obtain ⟨hT, h00⟩ := typed_of_ext hpoly hext
  obtain ⟨E, hE, hET, hEV⟩ := poly_defect _ hpoly hT h00
  have hET' : ∀ i, (E i).Typed 4 3 := by
    refine typed_of_valueAt hE fun t => ?_
    have hd := (hEV t).1
    rw [valueAt_lineFam] at hd
    have hX' : (t • (F' - F)).Typed 3 3 := (typedSub 3 3).smul_mem t hX
    have h := defect_step lam 3 le_rfl F (t • (F' - F)) 0 (valueAt E t) hF.ext hX' hF.defect hd
    have h2 := (h.mono (Nat.le_succ 3)).add (dSeries_typed lam 3 3 _ hX')
    rwa [sub_zero, sub_add_cancel] at h2
  refine ⟨⟨lineFam F (F' - F), 0, E, 0, hpoly, fun _ _ => ⟨0, fun _ _ => rfl⟩, hE,
    fun _ _ => ⟨0, fun _ _ => rfl⟩, hext, ?_, fun _ => (typedSub 2 3).zero_mem, ?_, hET',
    fun t => (hEV t).1, fun t => (hEV t).2, ?_, ?_, ?_, ?_⟩⟩
  · exact fun i => mem_invSub.mp
      (lineFam_mem (mem_invSub.mpr hF.inv)
        (invSub.sub_mem (mem_invSub.mpr hF'.inv) (mem_invSub.mpr hF.inv)) i)
  · exact fun _ => mem_invSub.mp invSub.zero_mem
  · intro t
    have h0 : valueAt (0 : ℕ → USeries) t = 0 := by
      funext a b
      rw [valueAt_eq_sum (N := 0) fun _ _ => rfl]
      rfl
    rw [h0]
    exact USeries.Var.zero _
  · rintro (_ | i)
    · rw [derivFam_lineFam_zero]
      change (F' - F - 0).Typed 3 3
      rwa [sub_zero]
    · rw [derivFam_lineFam_succ]
      exact (typedSub 3 3).sub_mem (typedSub 3 3).zero_mem (typedSub 3 3).zero_mem
  · rw [valueAt_lineFam, zero_smul, add_zero]
  · rw [valueAt_lineFam, one_smul, add_sub_cancel]

section Step

variable {lam : ℂ} {F F' : USeries} {M : ℕ}

/-- The leading part of the defect of a path is closed. -/
private theorem ApproxPath.closed_defect (hM : 3 ≤ M)
    (A : ApproxPath lam F F' M) (i : ℕ) : (dSeries lam (A.E i)).Typed 5 (M + 1) := by
  refine typed_of_valueAt (A.polyE.dSeries lam) (fun t => ?_) i
  rw [← dSeries_valueAt A.polyE]
  exact defect_closed lam M hM _ _ (A.ext t) (typed_valueAt A.typedE t) (A.defect t)

private theorem ApproxPath.typedW
    (A : ApproxPath lam F F' M) (t : ℂ) : (valueAt A.W t).Typed 3 3 := by
  have hY := typed_valueAt A.typedY t
  have h := (var_lead lam 2 3 le_rfl _ _ _ (A.ext t) hY (A.varY t)).mono (Nat.le_succ 3)
  have h2 := h.add (dSeries_typed lam 2 3 _ hY)
  rwa [sub_add_cancel] at h2

/-- The leading part of the deviation from the flow is closed up to the derivative of the
defect. -/
private theorem ApproxPath.closed_flow (hM : 3 ≤ M) (A : ApproxPath lam F F' M) (i : ℕ) :
    (dSeries lam (derivFam A.G i - A.W i) - derivFam A.E i).Typed 4 (M + 1) := by
  have hH : PolyFam (derivFam A.G - A.W) := A.polyG.derivFam.sub A.polyW
  refine typed_of_valueAt (G := (fun i => dSeries lam ((derivFam A.G - A.W) i)) - derivFam A.E)
    ((hH.dSeries lam).sub A.polyE.derivFam) (fun t => ?_) i
  rw [valueAt_sub (hH.dSeries lam) A.polyE.derivFam, ← dSeries_valueAt hH]
  obtain ⟨hg, hg0⟩ := typed_of_sub (A.ext t)
  have hW := A.typedW t
  obtain ⟨V, hV⟩ := var_exists hg hg0 (hW.mono (Nat.zero_le 3)) (hW.eq_zero (by norm_num))
  have hV4 := var_square lam M hM _ _ _ _ V (A.ext t) (A.defect t) (typed_valueAt A.typedE t)
    (typed_valueAt A.typedY t) hW (A.varY t) hV
  have hvar := (A.varG t).sub hV
  rw [← valueAt_sub A.polyG.derivFam A.polyW] at hvar
  have h := var_lead lam 3 M hM _ _ _ (A.ext t)
    (typed_valueAt (G := derivFam A.G - A.W) A.typedH t) hvar
  have h2 := (typedSub 4 (M + 1)).sub_mem ((typedSub 4 (M + 1)).neg_mem h) hV4
  have he : -(valueAt (derivFam A.E) t - V - dSeries lam (valueAt (derivFam A.G - A.W) t)) - V =
      dSeries lam (valueAt (derivFam A.G - A.W) t) - valueAt (derivFam A.E) t := by abel
  rw [he] at h2
  exact h2

/-- The correction of the path that removes the leading part of its defect and fixes its ends. -/
private theorem ApproxPath.correction (hlam : lam ≠ 0) (hF : IsQuantization lam F)
    (hF' : IsQuantization lam F') (hM : 3 ≤ M) (A : ApproxPath lam F F' M) :
    ∃ x : ℕ → USeries, PolyFam x ∧ (∀ i, (x i).Typed 3 M) ∧ (∀ i, (x i).Inv) ∧
      (∀ i, (A.E i + dSeries lam (x i)).Typed 4 (M + 1)) ∧ valueAt x 0 = 0 ∧ valueAt x 1 = 0 := by
  have hend : ∀ {t : ℂ} {F₁ : USeries}, valueAt A.G t = F₁ → IsQuantization lam F₁ →
      valueAt A.E t = 0 := by
    intro t F₁ h1 h2
    obtain ⟨hT, h0⟩ := typed_of_sub h2.ext
    exact defect_unique F₁ _ 0 hT h0 (h1 ▸ A.defect t) h2.defect
  have hE1 := hend A.one hF'
  have hE0 : A.E 0 = 0 := by rw [← valueAt_zero A.E]; exact hend A.zero hF
  have hinv : ∀ i, (A.E i).Inv := inv_of_valueAt A.polyE fun t => by
    obtain ⟨hT, h0⟩ := typed_of_sub (A.ext t)
    exact defect_inv _ _ hT h0 (inv_valueAt A.invG t) (A.defect t)
  have hD4 : ∀ i, (divEnds A.E i).Typed 4 M := divEnds_mem (S := typedSub 4 M) A.typedE
  have hDi : ∀ i, (divEnds A.E i).Inv := fun i =>
    mem_invSub.mp (divEnds_mem (fun j => mem_invSub.mpr (hinv j)) i)
  have hD5 : ∀ i, (dSeries lam (divEnds A.E i)).Typed 5 (M + 1) := divEnds_mem
    (S := (typedSub 5 (M + 1)).comap (dLin lam)) (A.closed_defect hM)
  obtain ⟨h, h1, h2, h3, h4⟩ := series_exact_op lam hlam 3 M hM
  refine ⟨mulEnds fun i => h (divEnds A.E i), ?_, ?_, ?_, ?_, valueAt_mulEnds_zero _, ?_⟩
  · exact ((A.polyE.divEnds hE0 hE1).map_local hD4 h4).mulEnds
  · exact mulEnds_mem (S := typedSub 3 M) fun i => h1 _ (hD4 i)
  · exact fun i => mem_invSub.mp
      (mulEnds_mem (fun j => mem_invSub.mpr (h2 _ (hD4 j) (hDi j))) i)
  · intro i
    have h5 := mulEnds_add_dSeries lam (divEnds A.E) (fun i => h (divEnds A.E i)) i
    rw [mulEnds_divEnds hE0] at h5
    rw [h5]
    exact mulEnds_mem (S := typedSub 4 (M + 1)) (fun j => h3 _ (hD4 j) (hDi j) (hD5 j)) i
  · exact valueAt_mulEnds_one ((A.polyE.divEnds hE0 hE1).map_local hD4 h4)

/-- The correction of the gauge transformation that removes the leading part of the deviation from
the flow. -/
private theorem ApproxPath.gauge (hlam : lam ≠ 0) (hM : 3 ≤ M)
    (A : ApproxPath lam F F' M) {x : ℕ → USeries} (hxP : PolyFam x) (hxT : ∀ i, (x i).Typed 3 M)
    (hxI : ∀ i, (x i).Inv) (hxE : ∀ i, (A.E i + dSeries lam (x i)).Typed 4 (M + 1)) :
    ∃ y : ℕ → USeries, PolyFam y ∧ (∀ i, (y i).Typed 2 M) ∧ (∀ i, (y i).Inv) ∧
      ∀ i, (derivFam A.G i - A.W i + derivFam x i - dSeries lam (y i)).Typed 3 (M + 1) := by
  have hWI : ∀ i, (A.W i).Inv := inv_of_valueAt A.polyW fun t => by
    obtain ⟨hT, h0⟩ := typed_of_sub (A.ext t)
    exact USeries.Var.inv hT h0 (inv_valueAt A.invG t) (inv_valueAt A.invY t) (A.varY t)
  have hOP : PolyFam (derivFam A.G - A.W + derivFam x) :=
    (A.polyG.derivFam.sub A.polyW).add hxP.derivFam
  have hOT : ∀ i, (derivFam A.G i - A.W i + derivFam x i).Typed 3 M := fun i =>
    (A.typedH i).add (derivFam_mem (S := typedSub 3 M) hxT i)
  have hOI : ∀ i, (derivFam A.G i - A.W i + derivFam x i).Inv := fun i => mem_invSub.mp
    (invSub.add_mem (invSub.sub_mem (derivFam_mem (fun j => mem_invSub.mpr (A.invG j)) i)
      (mem_invSub.mpr (hWI i))) (derivFam_mem (fun j => mem_invSub.mpr (hxI j)) i))
  have hOd : ∀ i, (dSeries lam (derivFam A.G i - A.W i + derivFam x i)).Typed 4 (M + 1) := by
    intro i
    have h1 := (A.closed_flow hM i).add
      (derivFam_mem (S := typedSub 4 (M + 1)) hxE i)
    have h2 : derivFam (fun j => A.E j + dSeries lam (x j)) i =
        derivFam A.E i + dSeries lam (derivFam x i) := by
      rw [dSeries_derivFam]
      exact smul_add _ _ _
    have h3 : dSeries lam (derivFam A.G i - A.W i + derivFam x i) =
        dSeries lam (derivFam A.G i - A.W i) + dSeries lam (derivFam x i) :=
      (dLin lam).map_add _ _
    rw [h2] at h1
    rw [h3]
    have he : dSeries lam (derivFam A.G i - A.W i) - derivFam A.E i +
        (derivFam A.E i + dSeries lam (derivFam x i)) =
        dSeries lam (derivFam A.G i - A.W i) + dSeries lam (derivFam x i) := by abel
    rwa [he] at h1
  obtain ⟨h, h1, h2, h3, h4⟩ := series_exact_op lam hlam 2 M hM
  refine ⟨-fun i => h ((derivFam A.G - A.W + derivFam x) i), (hOP.map_local hOT h4).neg,
    fun i => (typedSub 2 M).neg_mem (h1 _ (hOT i)),
    fun i => mem_invSub.mp (invSub.neg_mem (mem_invSub.mpr (h2 _ (hOT i) (hOI i)))), fun i => ?_⟩
  have h5 := h3 _ (hOT i) (hOI i) (hOd i)
  have h6 : dSeries lam ((-fun j => h ((derivFam A.G - A.W + derivFam x) j)) i) =
      -dSeries lam (h (derivFam A.G i - A.W i + derivFam x i)) := (dLin lam).map_neg _
  rw [h6, sub_neg_eq_add]
  exact h5

/-- One step: remove the leading part of the defect, then the leading part of the deviation from
the flow. -/
private theorem path_step (hlam : lam ≠ 0) (hF : IsQuantization lam F)
    (hF' : IsQuantization lam F') (hM : 3 ≤ M) (A : ApproxPath lam F F' M) :
    ∃ A' : ApproxPath lam F F' (M + 1), (∀ i, (A'.G i - A.G i).Typed 3 M) ∧
      ∀ i, (A'.Y i - A.Y i).Typed 2 M := by
  obtain ⟨x, hxP, hxT, hxI, hxE, hx0, hx1⟩ := A.correction hlam hF hF' hM
  have hxT' := typed_valueAt hxT
  -- the new path and its defect
  have hG'P : PolyFam (A.G + x) := A.polyG.add hxP
  have hG'v : ∀ t, valueAt (A.G + x) t = valueAt A.G t + valueAt x t := valueAt_add A.polyG hxP
  have hext : ∀ t, (valueAt (A.G + x) t - baseSeries lam).Typed 3 3 := fun t => by
    rw [hG'v, add_sub_right_comm]
    exact (A.ext t).add ((hxT' t).mono hM)
  obtain ⟨hG'T, hG'0⟩ := typed_of_ext hG'P hext
  obtain ⟨E', hE'P, hE'T, hE'V⟩ := poly_defect _ hG'P hG'T hG'0
  have hE' : ∀ i, (E' i).Typed 4 (M + 1) := by
    refine typed_of_valueAt hE'P fun t => ?_
    have hd := (hE'V t).1
    rw [hG'v] at hd
    have h1 := defect_step lam M hM _ _ _ _ (A.ext t) (hxT' t) (A.defect t) hd
    have h2 := typed_valueAt (G := A.E + fun i => dSeries lam (x i)) hxE t
    rw [valueAt_add A.polyE (hxP.dSeries lam), ← dSeries_valueAt hxP] at h2
    have h3 := h1.add h2
    have he : valueAt E' t - valueAt A.E t - dSeries lam (valueAt x t) +
        (valueAt A.E t + dSeries lam (valueAt x t)) = valueAt E' t := by abel
    rwa [he] at h3
  -- the new gauge transformation
  obtain ⟨y, hyP, hyT, hyI, hyO⟩ := A.gauge hlam hM hxP hxT hxI hxE
  obtain ⟨W₁, hW₁P, -, hW₁V⟩ := poly_var _ A.Y hG'P hG'T hG'0 A.polyY A.typedY
  obtain ⟨W₂, hW₂P, -, hW₂V⟩ := poly_var _ y hG'P hG'T hG'0 hyP fun i => (hyT i).mono hM
  have hH' : ∀ i, (derivFam (A.G + x) i - (W₁ + W₂) i).Typed 3 (M + 1) := by
    refine typed_of_valueAt (G := derivFam (A.G + x) - (W₁ + W₂))
      (hG'P.derivFam.sub (hW₁P.add hW₂P)) fun t => ?_
    have h1 : (valueAt W₁ t - valueAt A.W t).Typed 3 (M + 1) := by
      have hv := hW₁V t
      rw [hG'v] at hv
      exact var_base lam M hM _ _ _ _ _ (A.ext t) (hxT' t) (typed_valueAt A.typedY t) (A.varY t) hv
    have h2 : (valueAt W₂ t - dSeries lam (valueAt y t)).Typed 3 (M + 1) :=
      var_lead lam 2 M hM _ _ _ (hext t) (typed_valueAt hyT t) (hW₂V t)
    have h3 := typed_valueAt
      (G := derivFam A.G - A.W + derivFam x - fun i => dSeries lam (y i)) hyO t
    rw [valueAt_sub ((A.polyG.derivFam.sub A.polyW).add hxP.derivFam) (hyP.dSeries lam),
      valueAt_add (A.polyG.derivFam.sub A.polyW) hxP.derivFam,
      valueAt_sub A.polyG.derivFam A.polyW, ← dSeries_valueAt hyP] at h3
    have h4 := (h3.sub h1).sub h2
    have h5 : derivFam (A.G + x) = derivFam A.G + derivFam x := by
      funext i
      exact smul_add _ _ _
    rw [h5, valueAt_sub (A.polyG.derivFam.add hxP.derivFam) (hW₁P.add hW₂P),
      valueAt_add A.polyG.derivFam hxP.derivFam, valueAt_add hW₁P hW₂P]
    have he : valueAt (derivFam A.G) t - valueAt A.W t + valueAt (derivFam x) t -
        dSeries lam (valueAt y t) - (valueAt W₁ t - valueAt A.W t) -
        (valueAt W₂ t - dSeries lam (valueAt y t)) =
        valueAt (derivFam A.G) t + valueAt (derivFam x) t - (valueAt W₁ t + valueAt W₂ t) := by
      abel
    rwa [he] at h4
  refine ⟨⟨A.G + x, A.Y + y, E', W₁ + W₂, hG'P, A.polyY.add hyP, hE'P, hW₁P.add hW₂P, hext,
    fun i => ?_, fun i => (A.typedY i).add ((hyT i).mono hM), fun i => ?_, hE',
    fun t => (hE'V t).1, fun t => (hE'V t).2, fun t => ?_, hH', ?_, ?_⟩, fun i => ?_, fun i => ?_⟩
  · exact (A.invG i).add (hxI i)
  · exact (A.invY i).add (hyI i)
  · rw [valueAt_add A.polyY hyP, valueAt_add hW₁P hW₂P]
    exact (hW₁V t).add (hW₂V t)
  · rw [hG'v, hx0, add_zero]
    exact A.zero
  · rw [hG'v, hx1, add_zero]
    exact A.one
  · change (A.G i + x i - A.G i).Typed 3 M
    rw [add_sub_cancel_left]
    exact hxT i
  · change (A.Y i + y i - A.Y i).Typed 2 M
    rw [add_sub_cancel_left]
    exact hyT i

end Step

/-! ### The limit -/

/-- The paths at all levels, each extending the previous one. -/
private def pathSeq {lam : ℂ} {F F' : USeries} (A₀ : ApproxPath lam F F' 3)
    (step : ∀ n (A : ApproxPath lam F F' (3 + n)), ∃ A' : ApproxPath lam F F' (3 + n + 1),
      (∀ i, (A'.G i - A.G i).Typed 3 (3 + n)) ∧ ∀ i, (A'.Y i - A.Y i).Typed 2 (3 + n)) :
    ∀ n, ApproxPath lam F F' (3 + n)
  | 0 => A₀
  | n + 1 => Classical.choose (step n (pathSeq A₀ step n))

/-- The coefficients of `ε^a` do not change after step `a`. -/
private theorem pathSeq_stable {lam : ℂ} {F F' : USeries} (A₀ : ApproxPath lam F F' 3)
    (step : ∀ n (A : ApproxPath lam F F' (3 + n)), ∃ A' : ApproxPath lam F F' (3 + n + 1),
      (∀ i, (A'.G i - A.G i).Typed 3 (3 + n)) ∧ ∀ i, (A'.Y i - A.Y i).Typed 2 (3 + n))
    {a n : ℕ} (h : a ≤ n) (i b : ℕ) :
    (pathSeq A₀ step n).G i a b = (pathSeq A₀ step a).G i a b ∧
      (pathSeq A₀ step n).Y i a b = (pathSeq A₀ step a).Y i a b := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ n hn ih =>
    obtain ⟨h1, h2⟩ := Classical.choose_spec (step n (pathSeq A₀ step n))
    rw [← ih.1, ← ih.2]
    exact ⟨sub_eq_zero.mp ((h1 i).eq_zero (a := a) (b := b) (by omega)),
      sub_eq_zero.mp ((h2 i).eq_zero (a := a) (b := b) (by omega))⟩

/-- **Uniqueness up to homotopy.** Any two quantizations with the same nonzero disk coupling are
joined by a path of quantizations that moves by infinitesimal gauge transformations. -/
theorem homotopy_exists :
  ∀ lam : ℂ, lam ≠ 0 → ∀ F F' : USeries, IsQuantization lam F → IsQuantization lam F' →
    Nonempty (Homotopy lam F F') := by
  intro lam hlam F F' hF hF'
  obtain ⟨A₀⟩ := path_base hF hF'
  have step : ∀ n (A : ApproxPath lam F F' (3 + n)), ∃ A' : ApproxPath lam F F' (3 + n + 1),
      (∀ i, (A'.G i - A.G i).Typed 3 (3 + n)) ∧ ∀ i, (A'.Y i - A.Y i).Typed 2 (3 + n) :=
    fun n A => path_step hlam hF hF' (Nat.le_add_right 3 n) A
  let A := pathSeq A₀ step
  let G : ℕ → USeries := fun i a b => (A a).G i a b
  let Y : ℕ → USeries := fun i a b => (A a).Y i a b
  have hG : ∀ {a B : ℕ}, a ≤ B → ∀ i b, G i a b = (A B).G i a b := fun h i b =>
    (pathSeq_stable A₀ step h i b).1.symm
  have hY : ∀ {a B : ℕ}, a ≤ B → ∀ i b, Y i a b = (A B).Y i a b := fun h i b =>
    (pathSeq_stable A₀ step h i b).2.symm
  have hGv : ∀ (t : ℂ) (B a : ℕ), a < B → ∀ b, valueAt G t a b = valueAt (A B).G t a b :=
    fun t B a h b => valueAt_congr (fun i => hG h.le i b) t
  have hYv : ∀ (t : ℂ) (B a : ℕ), a < B → ∀ b, valueAt Y t a b = valueAt (A B).Y t a b :=
    fun t B a h b => valueAt_congr (fun i => hY h.le i b) t
  have hGd : ∀ (t : ℂ) (B a : ℕ), a < B → ∀ b,
      valueAt (derivFam G) t a b = valueAt (derivFam (A B).G) t a b :=
    fun t B a h b => valueAt_congr (G := derivFam G) (G' := derivFam (A B).G)
      (fun i => congrArg (((i + 1 : ℕ) : ℂ) • ·) (hG h.le (i + 1) b)) t
  have hGI : ∀ i, (G i).Inv := fun i =>
    ⟨fun a b => ((A a).invG i).1 a b, fun a b => ((A a).invG i).2 a b⟩
  have hpres : ∀ (t : ℂ) (K B k : ℕ)
      (g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0)),
      (valueAt G t).Presents g → (valueAt (A B).G t).Presents g := by
    intro t K B k g hg
    rw [USeries.Presents, ← USeries.trunc_congr fun a ha b _ => hGv t B a ha b]
    exact hg
  refine ⟨⟨G, Y, fun a b => (A a).polyG a b, fun a b => (A a).polyY a b,
    fun i a b => (A a).typedY i a b,
    fun i => ⟨fun a b => ((A a).invY i).1 a b, fun a b => ((A a).invY i).2 a b⟩, ?_, ?_,
    fun t => .of_ext (fun a b => ?_) (inv_valueAt hGI t) ?_, ?_⟩⟩
  · funext a b
    rw [hGv 0 (a + 1) a (Nat.lt_succ_self a), (A (a + 1)).zero]
  · funext a b
    rw [hGv 1 (a + 1) a (Nat.lt_succ_self a), (A (a + 1)).one]
  · have h := (A (a + 1)).ext t a b
    change valueAt G t a b - baseSeries lam a b ∈ TL 3 3 a b
    rw [hGv t (a + 1) a (Nat.lt_succ_self a)]
    exact h
  · intro K B k g hg
    have h := (A B).defect t K B k g (hpres t K B k g hg)
    have h0 : (valueAt (A B).E t).trunc B k = (0 : USeries).trunc B k :=
      USeries.trunc_congr fun a ha b _ => (typed_valueAt (A B).typedE t).eq_zero (by omega)
    rw [USeries.Presents, h0] at h
    exact h
  · intro t K B k g hg
    rw [USeries.trunc_congr fun a ha b _ => hYv t B a ha b,
      USeries.trunc_congr fun a ha b _ => hGd t B a ha b,
      (A B).varY t K B k g (hpres t K B k g hg)]
    refine congrArg _ (USeries.trunc_congr fun a ha b _ => ?_)
    have h := (typed_valueAt (G := derivFam (A B).G - (A B).W) (A B).typedH t).eq_zero
      (a := a) (b := b) (by omega)
    rw [valueAt_sub (A B).polyG.derivFam (A B).polyW] at h
    exact (sub_eq_zero.mp h).symm

end BCOV
end

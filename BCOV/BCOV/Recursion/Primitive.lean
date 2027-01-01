module

public import BCOV.SeriesLevels
public import BCOV.Recursion.Covariance
public import BCOV.Recursion.Gradings

/-!
# The explicit primitive

Let `O` be an invariant series of level at least `m + 2` such that `dSeries` raises its level. Its leading part `R` has the weight
`w = (m + 2) / 2` under the linear changes of the coordinates, and `D R = 0`. By the homotopy formula `D S + S D = 12 w (w - 1)` the
functional `- S R / (12 w (w - 1))` is a primitive of `- R`. Here `S = ∑ I(v_k) L(v^k)` is the contraction with the Casimir element of
`sl(4)`, and `12 w (w - 1) = 3 m (m + 2)`. So the primitive is given by an explicit formula (`primSeries`), which removes at most three
open letters.
-/

@[expose] public section
noncomputable section

namespace BCOV.Recursion

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg
open scoped Classical

/-! ### The differential and the number of open letters -/

/-- The leading differential does not remove open letters. -/
theorem openDeg_dCL_In (lam : ℂ) (q : ℕ) (u : UnivIn) : univOpenDegProjIn q (dCL_In lam u) =
    univOpenDegProjIn q (dCL_In lam (∑ p ∈ Finset.range (q + 1), univOpenDegProjIn p u)) := by
  refine LinearMap.congr_fun (f := univOpenDegProjIn q ∘ₗ dCL_In lam)
    (g := univOpenDegProjIn q ∘ₗ dCL_In lam ∘ₗ ∑ p ∈ Finset.range (q + 1), univOpenDegProjIn p) (univIn_ext fun L hL => ?_) u |>.trans ?_
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply]
    simp only [monoIn_openDeg]
    by_cases h : L.nO < q + 1
    · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr h)]
    · have hx : univOpenDegProjIn L.nO (monoIn L) = monoIn L := by rw [monoIn_openDeg, ite_eq_left rfl]
      rw [Finset.sum_ite_eq, ite_eq_right (fun h1 => h (Finset.mem_range.mp h1)), map_zero, map_zero, dCL_In, LinearMap.add_apply,
        LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add, map_smul, openDeg_univTDivIn, monoIn_openDeg, ite_eq_right (by omega),
        map_zero, ← openDeg_univHcsDerivIn hx, openDeg_openDeg, ite_eq_right (by omega), openDeg_univDisk1ClosedDerivIn (by omega) hx,
        smul_zero, add_zero, add_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply]

theorem gh_openDeg (g : ℤ) (p : ℕ) (x : UnivIn) : univGhProjIn g (univOpenDegProjIn p x) = univOpenDegProjIn p (univGhProjIn g x) := by
  refine LinearMap.congr_fun (f := univGhProjIn g ∘ₗ univOpenDegProjIn p) (g := univOpenDegProjIn p ∘ₗ univGhProjIn g) (univIn_ext fun L _ => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, monoIn_openDeg, monoIn_gh, apply_ite (univGhProjIn g), apply_ite (univOpenDegProjIn p), map_zero,
    map_zero, monoIn_gh, monoIn_openDeg]
  split_ifs <;> rfl

/-! ### Symmetries -/

theorem univSl3In_openDeg (N : Matrix (Fin 3) (Fin 3) ℂ) (p : ℕ) (x : UnivIn) :
    univSl3In N (univOpenDegProjIn p x) = univOpenDegProjIn p (univSl3In N x) := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change totalsUniv.mkQ (univSl3Op N (univOpenDegProjOp p y)) = totalsUniv.mkQ (univOpenDegProjOp p (univSl3Op N y))
  congr 1; apply Subtype.ext
  exact (univOpenDegProj_univSl3Alg p N y.val).symm

theorem scaledUnivIn_openDeg (s : ℂˣ) (p : ℕ) (x : UnivIn) : scaledUnivIn s (univOpenDegProjIn p x) = univOpenDegProjIn p (scaledUnivIn s x) := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change totalsUniv.mkQ (scaledUnivOp s (univOpenDegProjOp p y)) = totalsUniv.mkQ (univOpenDegProjOp p (scaledUnivOp s y))
  congr 1; apply Subtype.ext
  exact (scaledUnivAlg_gradeProjAlg univOpenDegWeight s p y.val).symm

theorem casimirIn_sl3 {lam : ℂ} (hlam : lam ≠ 0) {N : Matrix (Fin 3) (Fin 3) ℂ} (hN : N.det = 1) (u : UnivIn) :
    univSl3In N (casimirIn hlam u) = casimirIn hlam (univSl3In N u) := by
  obtain ⟨x, -, rfl⟩ := algToUnivIn_surjective u
  rw [casimirIn_apply, sl3_functional', sl3_functional', casimirIn_apply, casimir_sl3 hlam hN]

theorem casimirIn_scaled {lam : ℂ} (hlam : lam ≠ 0) (s : ℂˣ) (u : UnivIn) :
    scaledUnivIn s (casimirIn hlam u) = casimirIn hlam (scaledUnivIn s u) := by
  obtain ⟨x, -, rfl⟩ := algToUnivIn_surjective u
  rw [casimirIn_apply, scaled_functional', scaled_functional', casimirIn_apply, casimir_scaled hlam]

/-! ### The primitive -/

/-- **The number in the recursion** at the level `m + 2`: `12 w (w - 1)` with the weight `w = (m + 2) / 2`. -/
def levelNumber (m : ℕ) : ℂ := 3 * m * (m + 2)

theorem levelNumber_ne_zero {m : ℕ} (hm : 1 ≤ m) : levelNumber m ≠ 0 := by
  have h1 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m + 1))
  exact mul_ne_zero (mul_ne_zero three_ne_zero h1) h2

/-- **The explicit primitive**: the component with `q` open letters of `- S R / (3 m (m + 2))`, where `R` is the part of the level `m + 2`. -/
def primComp {lam : ℂ} (hlam : lam ≠ 0) (m q : ℕ) : USeries →ₗ[ℂ] UnivIn :=
  -(levelNumber m)⁻¹ • ∑ p ∈ Finset.range (q + 4), univOpenDegProjIn q ∘ₗ casimirIn hlam ∘ₗ leadComp m p

theorem primComp_apply {lam : ℂ} (hlam : lam ≠ 0) (m q : ℕ) (O : USeries) : primComp hlam m q O =
    -(levelNumber m)⁻¹ • univOpenDegProjIn q (casimirIn hlam (∑ p ∈ Finset.range (q + 4), leadComp m p O)) := by
  rw [primComp, LinearMap.smul_apply, LinearMap.sum_apply, map_sum, map_sum]
  rfl

/-- **The linear operator which produces the primitive** at the level `m + 2`. -/
def primSeries {lam : ℂ} (hlam : lam ≠ 0) (m : ℕ) : USeries →ₗ[ℂ] USeries where
  toFun O := homSeries m fun q => primComp hlam m q O
  map_add' O O' := by
    funext a b
    change homSeries m _ a b = homSeries m _ a b + homSeries m _ a b
    simp only [homSeries, map_add]
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' c O := by
    funext a b
    change homSeries m _ a b = c • homSeries m _ a b
    simp only [homSeries, map_smul]
    split_ifs
    · rfl
    · rw [smul_zero]

theorem primSeries_apply {lam : ℂ} (hlam : lam ≠ 0) (m : ℕ) (O : USeries) :
    primSeries hlam m O = homSeries m fun q => primComp hlam m q O := rfl

/-! #### Gradings of the primitive -/

theorem openDeg_primComp {lam : ℂ} (hlam : lam ≠ 0) (m q : ℕ) (O : USeries) :
    univOpenDegProjIn q (primComp hlam m q O) = primComp hlam m q O := by rw [primComp_apply, map_smul, openDeg_openDeg, ite_eq_left rfl]

theorem gh_primComp {lam : ℂ} (hlam : lam ≠ 0) (m q : ℕ) {g : ℤ} {O : USeries} (hO : O.Typed (g + 1) (m + 2)) :
    univGhProjIn g (primComp hlam m q O) = primComp hlam m q O := by
  rw [primComp_apply, map_smul, gh_openDeg, casimirIn_gh, map_sum, Finset.sum_congr rfl fun p _ => gh_leadComp hO p]

/-- The part with `r + 1` closed letters and traces is not zero only for `m + 2 = 4 γ + 2 r` with a genus `γ`. -/
theorem letters_primComp_eq_zero {lam : ℂ} (hlam : lam ≠ 0) {m r : ℕ} (q : ℕ) {g : ℤ} {O : USeries} (hO : O.Typed g (m + 2))
    (hr : ¬∃ γ : ℕ, m + 2 = 4 * γ + 2 * r) : univLetterProjIn (r + 1) (primComp hlam m q O) = 0 := by
  have h0 (p : ℕ) : univLetterProjIn (r + 1) (leadComp m p O) = 0 := by
    rw [leadComp_apply, map_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb' := Finset.mem_range.mp hb
    refine TL_ext (f := (univLetterProjIn (r + 1)).comp (univClosedDegProjIn (m + 2 - b))) (f' := 0) (fun L _ ⟨γ, h2⟩ _ _ => ?_)
      (hO (m + p) b)
    rw [LinearMap.comp_apply, monoIn_closedDeg, LinearMap.zero_apply]
    split_ifs with h
    · rw [monoIn_letters, ite_eq_right fun h' => hr ⟨γ, by omega⟩]
    · exact map_zero _
  rw [primComp_apply, map_smul, ← openDeg_letters, casimirIn_letters, map_sum, Finset.sum_eq_zero fun p _ => h0 p, map_zero, map_zero, smul_zero]

/-- The primitive is the sum of its parts with `1, …, m / 2 + 2` closed letters and traces. -/
theorem letters_primComp {lam : ℂ} (hlam : lam ≠ 0) (m q : ℕ) {g : ℤ} {O : USeries} (hO : O.Typed g (m + 2)) :
    ∑ r ∈ Finset.range (m / 2 + 2), univLetterProjIn (r + 1) (primComp hlam m q O) = primComp hlam m q O := by
  simp only [primComp_apply, map_smul, ← openDeg_letters, casimirIn_letters]
  rw [← Finset.smul_sum, ← map_sum, ← map_sum]
  congr 3
  simp only [map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => letters_leadComp hO p

theorem closedDeg_primComp {lam : ℂ} (hlam : lam ≠ 0) (m q : ℕ) {g : ℤ} {O : USeries} (hO : O.Typed g (m + 2)) :
    univClosedDegProjIn (m + 3) (primComp hlam m q O) = 0 := by
  rw [← letters_primComp hlam m q hO, map_sum]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_range] at hr
  exact closedDeg_letters_eq_zero (by omega) _

/-- **The primitive has the same level and a ghost number which is lower by one.** -/
theorem primSeries_typed {lam : ℂ} (hlam : lam ≠ 0) (m : ℕ) {g : ℤ} {O : USeries} (hO : O.Typed (g + 1) (m + 2)) :
    (primSeries hlam m O).Typed g (m + 2) := fun a b => by
  rw [primSeries_apply, homSeries]
  split_ifs with h
  · obtain ⟨ha, hb⟩ := h
    rw [← letters_primComp hlam m _ hO, map_sum]
    refine Submodule.sum_mem _ fun r hr => ?_
    rw [Finset.mem_range] at hr
    by_cases hγ : ∃ γ : ℕ, m + 2 = 4 * γ + 2 * r
    swap
    · rw [letters_primComp_eq_zero hlam _ hO hγ, map_zero]
      exact Submodule.zero_mem _
    obtain ⟨γ, hγ⟩ := hγ
    by_cases hc : r + 1 < m + 2 - b
    · rw [closedDeg_letters_eq_zero hc]
      exact Submodule.zero_mem _
    · refine typeSpan_le_TL (γ := γ) (by omega) (by omega) (by omega) (mem_typeSpan_of_proj (o := a - m) (c := m + 2 - b) (R := r + 1) ?_ ?_ ?_ ?_)
      · rw [openDeg_closedDeg, openDeg_letters, openDeg_primComp]
      · rw [closedDeg_closedDeg, ite_eq_left rfl]
      · rw [← closedDeg_letters, letters_letters, ite_eq_left rfl]
      · rw [gh_closedDeg, gh_letters, gh_primComp hlam m _ hO]
  · exact Submodule.zero_mem _

/-! #### Symmetries of the primitive -/

theorem sl3_primComp {lam : ℂ} (hlam : lam ≠ 0) (m q : ℕ) {O : USeries} (hO : O.Inv) {N : Matrix (Fin 3) (Fin 3) ℂ} (hN : N.det = 1) :
    univSl3In N (primComp hlam m q O) = primComp hlam m q O := by
  rw [primComp_apply, map_smul, univSl3In_openDeg, casimirIn_sl3 hlam hN, map_sum, Finset.sum_congr rfl fun p _ => sl3_leadComp hO m p hN]

theorem scaled_primComp {lam : ℂ} (hlam : lam ≠ 0) (m q : ℕ) {O : USeries} (hO : O.Inv) (s : ℂˣ) :
    scaledUnivIn s (primComp hlam m q O) = ((s ^ (-3 * ((m + 2 : ℕ) : ℤ)) : ℂˣ) : ℂ) • primComp hlam m q O := by
  rw [primComp_apply, map_smul, scaledUnivIn_openDeg, casimirIn_scaled, map_sum, Finset.sum_congr rfl fun p _ => scaled_leadComp hO m p s,
    ← Finset.smul_sum, map_smul, map_smul, smul_comm]

/-- **The primitive is invariant** if the series is. -/
theorem primSeries_inv {lam : ℂ} (hlam : lam ≠ 0) (m : ℕ) {O : USeries} (hO : O.Inv) : (primSeries hlam m O).Inv := by
  have hz (s : ℂˣ) (i j : ℤ) : ((s ^ i : ℂˣ) : ℂ) * ((s ^ j : ℂˣ) : ℂ) = ((s ^ (i + j) : ℂˣ) : ℂ) := by rw [← Units.val_mul, ← zpow_add]
  constructor
  · intro a b N hN
    rw [primSeries_apply, homSeries]
    split_ifs
    · rw [univSl3In_closedDeg, sl3_primComp hlam m _ hO hN]
    · exact map_zero _
  · intro a b s
    rw [primSeries_apply, homSeries]
    split_ifs with h
    · have h1 := scaledUnivIn_eq_smul_univScaleIn s (m + 2 - b) (u := univClosedDegProjIn (m + 2 - b) (primComp hlam m (a - m) O))
        (by rw [closedDeg_closedDeg, ite_eq_left rfl])
      rw [scaledUnivIn_closedDeg, scaled_primComp hlam m _ hO, map_smul] at h1
      have h2 := congrArg (fun x => ((s ^ (3 * ((m + 2 - b : ℕ) : ℤ)) : ℂˣ) : ℂ) • x) h1
      simp only [smul_smul, hz] at h2
      rw [show 3 * ((m + 2 - b : ℕ) : ℤ) + -3 * ((m + 2 - b : ℕ) : ℤ) = 0 by ring, zpow_zero, Units.val_one, one_smul] at h2
      rw [← h2]
      congr 3
      have h3 : ((m + 2 - b : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) - b := by omega
      rw [h3]; ring
    · rw [map_zero, smul_zero]

/-! #### The primitive solves the equation -/

/-- The part of the level `m + 2` of an invariant series has the weight `(m + 2) / 2`. -/
theorem isCovariant_leadComp {lam : ℂ} (hlam : lam ≠ 0) {O : USeries} (hO : O.Inv) (m p : ℕ) :
    IsCovariant hlam (((m + 2 : ℕ) : ℂ) / 2) (leadComp m p O) := isCovariant hlam (fun _ hN => sl3_leadComp hO m p hN) (scaled_leadComp hO m p)

theorem IsCovariant.sum {lam : ℂ} {hlam : lam ≠ 0} {w : ℂ} {ι : Type*} {s : Finset ι} {u : ι → UnivIn} (h : ∀ i ∈ s, IsCovariant hlam w (u i)) :
    IsCovariant hlam w (∑ i ∈ s, u i) := fun a b => by
  rw [map_sum, Finset.sum_congr rfl fun i hi => h i hi a b]
  split_ifs
  · rw [Finset.smul_sum]
  · exact Finset.sum_const_zero

/-- **The differential of the primitive** is minus the leading component. -/
theorem openSeriesDiff_primComp {lam : ℂ} (hlam : lam ≠ 0) {m : ℕ} (hm : 1 ≤ m) {g g' : ℤ} {O : USeries} (hO : O.Typed g (m + 2))
    (hinv : O.Inv) (hcl : (dSeries lam O).Typed g' (m + 3)) (q : ℕ) :
    openSeriesDiff lam (fun p => primComp hlam m p O) q = -leadComp m q O := by
  -- the components with at most `q + 3` open letters
  let W : UnivIn := ∑ p ∈ Finset.range (q + 4), leadComp m p O
  have hW {r : ℕ} (hr : r < q + 4) : univOpenDegProjIn r W = leadComp m r O := by
    rw [map_sum, Finset.sum_eq_single r (fun p _ hp => by rw [← openDeg_leadComp hO p, openDeg_openDeg, ite_eq_right hp]) fun h =>
      (h (Finset.mem_range.mpr hr)).elim, openDeg_leadComp hO]
  have h1 {p : ℕ} (hp : p < q + 1) : primComp hlam m p O = -(levelNumber m)⁻¹ • univOpenDegProjIn p (casimirIn hlam W) := by
    have h0 : ∑ r ∈ Finset.range (p + 4), leadComp m r O = ∑ r ∈ Finset.range (p + 4), univOpenDegProjIn r W :=
      Finset.sum_congr rfl fun r hr => (hW (by rw [Finset.mem_range] at hr; omega)).symm
    rw [primComp_apply, casimirIn_openDeg hlam p W, h0]
  have h2 : openSeriesDiff lam (fun p => primComp hlam m p O) q =
      -(levelNumber m)⁻¹ • univOpenDegProjIn q (dCL_In lam (casimirIn hlam W)) := by
    rw [openDeg_dCL_In lam q (casimirIn hlam W), map_sum, map_sum, Finset.smul_sum, openSeriesDiff]
    exact Finset.sum_congr rfl fun p hp => by rw [h1 (Finset.mem_range.mp hp), map_smul, map_smul]
  -- the differential of the leading component
  have h3 : univOpenDegProjIn q (casimirIn hlam (dCL_In lam W)) = 0 := by
    have h4 {r : ℕ} (hr : r < q + 4) : univOpenDegProjIn r (dCL_In lam W) = 0 := by
      rw [openDeg_dCL_In, ← openSeriesDiff_leadComp hO hcl r, openSeriesDiff, map_sum, map_sum]
      exact Finset.sum_congr rfl fun p hp => by rw [hW (by rw [Finset.mem_range] at hp; omega)]
    rw [casimirIn_openDeg, Finset.sum_eq_zero fun r hr => h4 (Finset.mem_range.mp hr), map_zero, map_zero]
  have h5 : IsCovariant hlam (((m + 2 : ℕ) : ℂ) / 2) W := IsCovariant.sum fun p _ => isCovariant_leadComp hlam hinv m p
  have h6 : dCL_In lam (casimirIn hlam W) = levelNumber m • W - casimirIn hlam (dCL_In lam W) := by
    rw [eq_sub_iff_add_eq, casimirIn_homotopy hlam h5, levelNumber]
    congr 1
    push_cast
    ring
  rw [h2, h6, map_sub, h3, sub_zero, map_smul, hW (by omega), neg_smul, inv_smul_smul₀ (levelNumber_ne_zero hm)]

/-- **Adding** `dSeries` **of the primitive raises the level** of a closed series. -/
theorem primSeries_exact {lam : ℂ} (hlam : lam ≠ 0) {m : ℕ} (hm : 1 ≤ m) {g g' : ℤ} {O : USeries} (hO : O.Typed g (m + 2)) (hinv : O.Inv)
    (hcl : (dSeries lam O).Typed g' (m + 3)) : (O + dSeries lam (primSeries hlam m O)).Typed g (m + 3) := by
  have hd : dSeries lam (primSeries hlam m O) = homSeries m fun q => -leadComp m q O := by
    rw [primSeries_apply, dSeries_homSeries lam m (fun q => openDeg_primComp hlam m q O) (fun q => closedDeg_primComp hlam m q hO)]
    exact congrArg (homSeries m) (funext fun q => openSeriesDiff_primComp hlam hm hO hinv hcl q)
  intro a b
  rw [hd]
  change O a b + homSeries m (fun q => -leadComp m q O) a b ∈ TL g (m + 3) a b
  rw [homSeries]
  split_ifs with h
  · rw [map_neg, closedDeg_leadComp m _ O h.2, show m + (a - m) = a by omega, ← sub_eq_add_neg]
    exact sub_closedDeg_mem_TL (hO a b)
  · rw [add_zero]
    by_cases hb : b ≤ m + 2
    · rw [hO.eq_zero (by omega)]
      exact Submodule.zero_mem _
    · exact mem_TL_succ (by omega) (hO a b)

/-- **The coefficient of** `ε^a` **in the primitive** depends only on the coefficients of `ε^a'` with `a' ≤ a + 3`. -/
theorem primSeries_local {lam : ℂ} (hlam : lam ≠ 0) (m : ℕ) {a : ℕ} {O : USeries} (hO : ∀ a' ≤ a + 3, ∀ b, O a' b = 0) (b : ℕ) :
    primSeries hlam m O a b = 0 := by
  rw [primSeries_apply, homSeries]
  split_ifs with h
  · have h0 {p : ℕ} (hp : p ∈ Finset.range (a - m + 4)) : leadComp m p O = 0 := by
      rw [Finset.mem_range] at hp
      rw [leadComp_apply]
      exact Finset.sum_eq_zero fun b' _ => by rw [hO (m + p) (by omega) b', map_zero]
    rw [primComp_apply, Finset.sum_eq_zero fun p hp => h0 hp, map_zero, map_zero, smul_zero, map_zero]
  · rfl

end BCOV.Recursion
end

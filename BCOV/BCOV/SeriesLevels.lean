module

public import BCOV.OddDerivations

/-!
# Levels of formal series

A formal series `O` of local functionals has the level at least `M` if every `O a b` is a combination of multi-trace monomials with
`n_O + n_C + b = a + 2`, `b + 2 = 4 γ + 2 n_H + n_C` for a genus `γ ≥ 0`, and `b + n_C ≥ M`. This file studies the part of the level `M`.
A number of letters without qualification counts closed letters and traces, as in `univLetterProjIn`; `Mono.letters` counts open and closed
letters.

* A monomial `monoIn L` is an eigenvector of the projections to a given number of open letters (`monoIn_openDeg`), of closed letters
  (`monoIn_closedDeg`), of closed letters and traces together (`monoIn_letters`), and to a given ghost number (`monoIn_gh`). The monomials
  span all local functionals (`monoIn_span`), so a functional fixed by the four projections is a combination of monomials of that type
  (`mem_typeSpan_of_proj`).
* The part of the level `M` of `O a b` is its component with `M - b` closed letters. It has `a + 2 - M` open letters, and `M / 2 + 1 - 2γ`
  letters for a genus `γ`, so at most `M / 2 + 1`. The sum over `b` of these parts is the component with `a + 2 - M` open letters of a formal
  series (`leadComp`).
* The operator `dSeries` preserves the level, and on the part of the level `M` it is the differential `dCL_In` (`closedDeg_dSeries`,
  `dSeries_homSeries`).
* The part of the level `M` of an invariant series is invariant under `SL(3)`, and its scaling weight is `-3 M` (`sl3_leadComp`,
  `scaled_leadComp`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct

open scoped Classical

/-! ### The differential and the gradings -/

private theorem univDisk1ClosedDerivIn_closedDeg_zero (x : UnivIn) :
    univDisk1ClosedDerivIn (univClosedDegProjIn 0 x) = 0 := by
  refine eq_zero_of_closedDeg fun c => ?_
  rw [closedDeg_univDisk1ClosedDerivIn, closedDeg_closedDeg, ite_eq_right (by omega), map_zero]

/-! ### Symmetries and the gradings -/

theorem univSl3In_closedDeg (N : Matrix (Fin 3) (Fin 3) ℂ) (c : ℕ) (x : UnivIn) :
    univSl3In N (univClosedDegProjIn c x) = univClosedDegProjIn c (univSl3In N x) := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change totalsUniv.mkQ (univSl3Op N (univClosedDegProjOp c y)) =
    totalsUniv.mkQ (univClosedDegProjOp c (univSl3Op N y))
  congr 1; apply Subtype.ext
  exact (univClosedDegProj_univSl3Alg c N y.val).symm

theorem univScaleIn_closedDeg (s : ℂˣ) (c : ℕ) (x : UnivIn) :
    univScaleIn s (univClosedDegProjIn c x) = univClosedDegProjIn c (univScaleIn s x) := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change totalsUniv.mkQ (univScaleOp s (univClosedDegProjOp c y)) =
    totalsUniv.mkQ (univClosedDegProjOp c (univScaleOp s y))
  congr 1; apply Subtype.ext
  exact (gradeProjAlg_algHom_of_pres univClosedDegWeight (univScaleAlg s) (fun g => by
    rw [univScaleAlg_gen, map_smul, gradeProjAlg_univGen]) c y.val).symm

theorem scaledUnivIn_closedDeg (s : ℂˣ) (c : ℕ) (x : UnivIn) :
    scaledUnivIn s (univClosedDegProjIn c x) = univClosedDegProjIn c (scaledUnivIn s x) := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change totalsUniv.mkQ (scaledUnivOp s (univClosedDegProjOp c y)) =
    totalsUniv.mkQ (univClosedDegProjOp c (scaledUnivOp s y))
  congr 1; apply Subtype.ext
  exact (scaledUnivAlg_gradeProjAlg univClosedDegWeight s c y.val).symm

/-! ### Levels -/

/-- Removing the component with `M - b` closed letters raises the level. -/
theorem sub_closedDeg_mem_TL {g : ℤ} {M a b : ℕ} {x : UnivIn} (hx : x ∈ TL g M a b) :
    x - univClosedDegProjIn (M - b) x ∈ TL g (M + 1) a b := by
  refine TL_map_mem (f := LinearMap.id - univClosedDegProjIn (M - b))
    (fun L hL h1 h2 h3 h4 => ?_) hx
  rw [LinearMap.sub_apply, LinearMap.id_apply, monoIn_closedDeg]
  split_ifs with h
  · rw [sub_self]; exact Submodule.zero_mem _
  · rw [sub_zero]
    exact Submodule.subset_span ⟨L, hL, h1, h2, h3, by omega, rfl⟩

/-- For `b > M` the level is at least `M + 1`. -/
theorem mem_TL_succ {g : ℤ} {M a b : ℕ} (hb : M < b) {x : UnivIn} (hx : x ∈ TL g M a b) :
    x ∈ TL g (M + 1) a b :=
  TL_map_mem (f := LinearMap.id) (S := TL g (M + 1) a b)
    (fun L hL h1 h2 h3 _ => Submodule.subset_span ⟨L, hL, h1, h2, h3, by omega, rfl⟩) hx

/-- A functional of level at least `M + 1` has no component of level `M`. -/
theorem closedDeg_eq_zero_of_mem_TL {g : ℤ} {M a b : ℕ} (hb : b ≤ M) {x : UnivIn}
    (hx : x ∈ TL g (M + 1) a b) : univClosedDegProjIn (M - b) x = 0 :=
  TL_ext (f := univClosedDegProjIn (M - b)) (f' := 0) (fun L _ _ _ h4 => by
    rw [monoIn_closedDeg, ite_eq_right (by omega), LinearMap.zero_apply]) hx

/-- The component of level `M` has `a + 2 - M` open letters. -/
theorem openDeg_of_mem_TL {g : ℤ} {M a b : ℕ} (hb : b ≤ M) {x : UnivIn} (hx : x ∈ TL g M a b) :
    univOpenDegProjIn (a + 2 - M) (univClosedDegProjIn (M - b) x) =
      univClosedDegProjIn (M - b) x :=
  TL_ext (f := (univOpenDegProjIn (a + 2 - M)).comp (univClosedDegProjIn (M - b)))
    (f' := univClosedDegProjIn (M - b)) (fun L h1 _ _ _ => by
      rw [LinearMap.comp_apply, monoIn_closedDeg]
      split_ifs with h
      · rw [monoIn_openDeg, ite_eq_left (by omega)]
      · exact map_zero _) hx

theorem gh_of_mem_TL {g : ℤ} {M a b : ℕ} {x : UnivIn} (hx : x ∈ TL g M a b) :
    univGhProjIn g x = x :=
  TL_ext (f := univGhProjIn g) (f' := LinearMap.id) (fun L _ _ h3 _ => by
    rw [monoIn_gh, ite_eq_left h3, LinearMap.id_apply]) hx

/-- The component of level `M` is the sum of its parts with `1, …, M / 2 + 1` closed letters and
traces. -/
theorem letters_of_mem_TL {g : ℤ} {M a b : ℕ} (hb : b ≤ M) {x : UnivIn} (hx : x ∈ TL g M a b) :
    ∑ r ∈ Finset.range (M / 2 + 1), univLetterProjIn (r + 1) (univClosedDegProjIn (M - b) x) =
      univClosedDegProjIn (M - b) x := by
  have h := TL_ext
    (f := (∑ r ∈ Finset.range (M / 2 + 1), univLetterProjIn (r + 1)).comp
      (univClosedDegProjIn (M - b)))
    (f' := univClosedDegProjIn (M - b)) (fun L _ h2 _ _ => ?_) hx
  · rwa [LinearMap.comp_apply, LinearMap.sum_apply] at h
  · obtain ⟨γ, h2⟩ := h2
    rw [LinearMap.comp_apply, monoIn_closedDeg]
    split_ifs with h
    · by_cases hL : L = []
      · rw [hL, monoIn_nil, map_zero]
      · have hlen : 0 < L.length := List.length_pos_of_ne_nil hL
        have hn := Mono.nC_add_nH L
        rw [LinearMap.sum_apply, Finset.sum_eq_single (L.length - 1)]
        · rw [monoIn_letters, ite_eq_left (by omega)]
        · intro r _ hr
          rw [monoIn_letters, ite_eq_right (by omega)]
        · intro hr
          rw [Finset.mem_range] at hr
          omega
    · exact map_zero _

theorem typeSpan_le_TL {g : ℤ} {M a b o c h γ : ℕ} (h1 : o + c + b = a + 2)
    (h2 : b + 2 = 4 * γ + 2 * h + c) (h3 : M ≤ b + c) : typeSpan o c h g ≤ TL g M a b := by
  refine Submodule.span_mono ?_
  rintro x ⟨L, hL, ho, hc, hh, hg, hx⟩
  exact ⟨L, hL, by omega, ⟨γ, by omega⟩, hg, by omega, hx⟩

/-! ### The leading operator preserves the level -/

theorem closedDeg_totProjIn (N c : ℕ) (x : UnivIn) :
    univClosedDegProjIn c (totProjIn N x) = totProjIn N (univClosedDegProjIn c x) := by
  unfold totProjIn
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← openDeg_closedDeg, closedDeg_closedDeg,
    closedDeg_closedDeg]
  by_cases h : c' = c
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- On functionals with `c` closed letters `totProjIn N` is the projection to `N - c` open
letters. -/
theorem totProjIn_closedDeg {N c : ℕ} (hc : c ≤ N) (x : UnivIn) :
    totProjIn N (univClosedDegProjIn c x) =
      univOpenDegProjIn (N - c) (univClosedDegProjIn c x) := by
  unfold totProjIn
  rw [LinearMap.sum_apply, Finset.sum_eq_single c]
  · rw [LinearMap.comp_apply, closedDeg_closedDeg, ite_eq_left rfl]
  · intro c' _ hc'
    rw [LinearMap.comp_apply, closedDeg_closedDeg, ite_eq_right (Ne.symm hc'), map_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The component of level `M` of a series of level at least `M`. -/
def USeries.lead (M : ℕ) (O : USeries) : USeries := fun a b =>
  if b ≤ M then univClosedDegProjIn (M - b) (O a b) else 0

/-- For `b ≤ M` the component of level `M` of `dSeries lam O` is `dSeries lam` of the component of
level `M` of `O`. -/
theorem closedDeg_dSeries (lam : ℂ) {M a b : ℕ} (hb : b ≤ M) (O : USeries) :
    univClosedDegProjIn (M - b) (dSeries lam O a b) = dSeries lam (O.lead M) a b := by
  simp only [dSeries, dSeries₀, USeries.lead]
  rw [map_add, map_add, closedDeg_univTDivIn, ite_eq_left hb]
  congr 2
  · split_ifs
    · rw [closedDeg_univHcsDerivIn]
    · exact map_zero _
  · split_ifs with h1 h2
    · rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [closedDeg_totProjIn, closedDeg_univDisk1ClosedDerivIn,
        show M - b + 1 = M - (b - 1) by omega]
    · omega
    · exact map_zero _

/-! ### Homogeneous series -/

/-- The series of level `m + 2` whose component with `p` open letters is `V p`: the coefficient of
`ε^(m + p) u^b` is the component of `V p` with `m + 2 - b` closed letters. -/
def homSeries (m : ℕ) (V : ℕ → UnivIn) : USeries := fun a b =>
  if m ≤ a ∧ b ≤ m + 2 then univClosedDegProjIn (m + 2 - b) (V (a - m)) else 0

/-- The differential `dCL_In` on formal series in the number of open letters: the component of the
result with `q` open letters. -/
def openSeriesDiff (lam : ℂ) (V : ℕ → UnivIn) (q : ℕ) : UnivIn :=
  ∑ p ∈ Finset.range (q + 1), univOpenDegProjIn q (dCL_In lam (V p))

private theorem homSeries_add (m : ℕ) (V : ℕ → UnivIn) (p : ℕ) {b : ℕ} (hb : b ≤ m + 2) :
    homSeries m V (m + p) b = univClosedDegProjIn (m + 2 - b) (V p) := by
  rw [homSeries, ite_eq_left ⟨Nat.le_add_right m p, hb⟩, Nat.add_sub_cancel_left]

private theorem homSeries_eq_zero (m : ℕ) (V : ℕ → UnivIn) {a b : ℕ} (h : ¬(m ≤ a ∧ b ≤ m + 2)) :
    homSeries m V a b = 0 :=
  ite_eq_right h

/-- The three parts of `dCL_In` change the number of open letters by `0`, by `1`, and by at least
`1`. -/
private theorem openSeriesDiff_eq (lam : ℂ) {V : ℕ → UnivIn}
    (hV : ∀ p, univOpenDegProjIn p (V p) = V p) (q : ℕ) :
    openSeriesDiff lam V q = univTDivIn (V q) +
      ((if 1 ≤ q then univHcsDerivIn (V (q - 1)) else 0) +
        lam • ∑ p ∈ Finset.range q, univOpenDegProjIn q (univDisk1ClosedDerivIn (V p))) := by
  have hT : ∀ p, univOpenDegProjIn q (univTDivIn (V p)) =
      if p = q then univTDivIn (V q) else 0 := fun p => by
    rw [openDeg_univTDivIn, ← hV p, openDeg_openDeg]
    split_ifs with h
    · rw [h, hV]
    · exact map_zero _
  have hH : ∀ p, univOpenDegProjIn q (univHcsDerivIn (V p)) =
      if p + 1 = q then univHcsDerivIn (V p) else 0 := fun p => by
    rw [← openDeg_univHcsDerivIn (hV p), openDeg_openDeg]
    split_ifs with h
    · rw [h]
    · rfl
  have hterm : ∀ p, univOpenDegProjIn q (dCL_In lam (V p)) =
      (if p = q then univTDivIn (V q) else 0) + (if p + 1 = q then univHcsDerivIn (V p) else 0) +
        lam • univOpenDegProjIn q (univDisk1ClosedDerivIn (V p)) := fun p => by
    rw [dCL_In, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add,
      map_smul, hT, hH]
  unfold openSeriesDiff
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, ← add_assoc]
  congr 1
  · congr 1
    · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    · split_ifs with h
      · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
        rw [Finset.sum_eq_single p]
        · rw [ite_eq_left rfl, Nat.add_sub_cancel]
        · intro p' _ hp'
          rw [ite_eq_right (by omega)]
        · intro hp
          exact absurd (Finset.mem_range.mpr (by omega)) hp
      · refine Finset.sum_eq_zero fun p _ => ?_
        rw [ite_eq_right (by omega)]
  · rw [Finset.sum_range_succ, openDeg_univDisk1ClosedDerivIn le_rfl (hV q), add_zero]

/-- On a homogeneous series the operator `dSeries` is the differential of the vanishing theorem,
applied to the components. -/
theorem dSeries_homSeries (lam : ℂ) (m : ℕ) {V : ℕ → UnivIn}
    (hV : ∀ p, univOpenDegProjIn p (V p) = V p)
    (hV' : ∀ p, univClosedDegProjIn (m + 3) (V p) = 0) :
    dSeries lam (homSeries m V) = homSeries m (openSeriesDiff lam V) := by
  funext a b
  by_cases h : m ≤ a ∧ b ≤ m + 2
  · obtain ⟨hma, hb⟩ := h
    obtain ⟨q, rfl⟩ : ∃ q, a = m + q := ⟨a - m, by omega⟩
    rw [homSeries_add m _ q hb, openSeriesDiff_eq lam hV, map_add, map_add, closedDeg_univTDivIn,
      map_smul, map_sum, dSeries, dSeries₀, homSeries_add m V q hb]
    congr 2
    · by_cases hq : 1 ≤ q
      · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
        rw [ite_eq_left (by omega), ite_eq_left hq, show m + (p + 1) - 1 = m + p by omega,
          homSeries_add m V p hb, closedDeg_univHcsDerivIn, Nat.add_sub_cancel]
      · obtain rfl : q = 0 := by omega
        rw [ite_eq_right hq, map_zero]
        split_ifs with h1
        · rw [homSeries_eq_zero m V (by omega), map_zero]
        · rfl
    · split_ifs with h1
      · congr 1
        rw [Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [homSeries_add m V p (by omega), show m + 2 - (b - 1) = m + 2 - b + 1 by omega,
            ← closedDeg_univDisk1ClosedDerivIn, totProjIn_closedDeg (by omega), openDeg_closedDeg,
            show m + q + 2 - b - (m + 2 - b) = q by omega]
        · intro a' ha'
          rw [Finset.mem_range] at ha'
          rw [homSeries_eq_zero m V (by omega), map_zero, map_zero]
      · obtain rfl : b = 0 := by omega
        rw [Finset.sum_eq_zero, smul_zero]
        intro p _
        rw [← openDeg_closedDeg, closedDeg_univDisk1ClosedDerivIn, Nat.sub_zero, hV', map_zero,
          map_zero]
  · rw [homSeries_eq_zero m _ h, dSeries, dSeries₀, homSeries_eq_zero m V h, map_zero, zero_add]
    have h1 : (if 1 ≤ a then univHcsDerivIn (homSeries m V (a - 1) b) else 0) = 0 := by
      split_ifs
      · rw [homSeries_eq_zero m V (by omega), map_zero]
      · rfl
    rw [h1, zero_add]
    split_ifs with hb
    · rw [Finset.sum_eq_zero, smul_zero]
      intro a' ha'
      rw [Finset.mem_range] at ha'
      by_cases h2 : m ≤ a' ∧ b - 1 ≤ m + 2
      · rw [homSeries, ite_eq_left h2, show m + 2 - (b - 1) = 0 by omega,
          univDisk1ClosedDerivIn_closedDeg_zero, map_zero]
      · rw [homSeries_eq_zero m V h2, map_zero, map_zero]
    · rfl

/-! ### The leading component of a series -/

/-- The part of level `m + 2` with `p` open letters of a series, summed over the powers of `u`. -/
def leadComp (m p : ℕ) : USeries →ₗ[ℂ] UnivIn where
  toFun O := ∑ b ∈ Finset.range (m + 3), univClosedDegProjIn (m + 2 - b) (O (m + p) b)
  map_add' O O' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => map_add _ _ _
  map_smul' c O := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => (univClosedDegProjIn (m + 2 - b)).map_smul c _

theorem leadComp_apply (m p : ℕ) (O : USeries) :
    leadComp m p O = ∑ b ∈ Finset.range (m + 3), univClosedDegProjIn (m + 2 - b) (O (m + p) b) :=
  rfl

theorem closedDeg_leadComp (m p : ℕ) (O : USeries) {b : ℕ} (hb : b ≤ m + 2) :
    univClosedDegProjIn (m + 2 - b) (leadComp m p O) =
      univClosedDegProjIn (m + 2 - b) (O (m + p) b) := by
  rw [leadComp_apply, map_sum, Finset.sum_eq_single b]
  · rw [closedDeg_closedDeg, ite_eq_left rfl]
  · intro b' hb' hne
    rw [Finset.mem_range] at hb'
    rw [closedDeg_closedDeg, ite_eq_right (by omega)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem closedDeg_leadComp_eq_zero (m p : ℕ) (O : USeries) {c : ℕ} (hc : m + 2 < c) :
    univClosedDegProjIn c (leadComp m p O) = 0 := by
  rw [leadComp_apply, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [closedDeg_closedDeg, ite_eq_right (by omega)]

section Typed

variable {g : ℤ} {m : ℕ} {O : USeries} (hO : O.Typed g (m + 2))
include hO

theorem openDeg_leadComp (p : ℕ) : univOpenDegProjIn p (leadComp m p O) = leadComp m p O := by
  rw [leadComp_apply, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h := openDeg_of_mem_TL (by have := Finset.mem_range.mp hb; omega) (hO (m + p) b)
  rwa [show m + p + 2 - (m + 2) = p by omega] at h

theorem gh_leadComp (p : ℕ) : univGhProjIn g (leadComp m p O) = leadComp m p O := by
  rw [leadComp_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [gh_closedDeg, gh_of_mem_TL (hO (m + p) b)]

theorem letters_leadComp (p : ℕ) :
    ∑ r ∈ Finset.range (m / 2 + 2), univLetterProjIn (r + 1) (leadComp m p O) = leadComp m p O := by
  simp only [leadComp_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h := letters_of_mem_TL (by have := Finset.mem_range.mp hb; omega) (hO (m + p) b)
  rwa [show (m + 2) / 2 + 1 = m / 2 + 2 by omega] at h

/-- The part of level `m + 2` of a series is the homogeneous series of its components. -/
theorem lead_eq_homSeries : O.lead (m + 2) = homSeries m fun p => leadComp m p O := by
  funext a b
  rw [USeries.lead, homSeries]
  by_cases hb : b ≤ m + 2
  · rw [ite_eq_left hb]
    by_cases ha : m ≤ a
    · rw [ite_eq_left ⟨ha, hb⟩, closedDeg_leadComp m _ O hb, show m + (a - m) = a by omega]
    · rw [ite_eq_right (fun h => ha h.1), hO.eq_zero (by omega), map_zero]
  · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.2)]

/-- When `dSeries` raises the level, the leading component of the series is a cocycle. -/
theorem openSeriesDiff_leadComp {lam : ℂ} {g' : ℤ} (hcl : (dSeries lam O).Typed g' (m + 3))
    (q : ℕ) : openSeriesDiff lam (fun p => leadComp m p O) q = 0 := by
  refine eq_zero_of_closedDeg fun c => ?_
  by_cases hc : c ≤ m + 2
  · obtain ⟨b, hb, rfl⟩ : ∃ b, b ≤ m + 2 ∧ c = m + 2 - b := ⟨m + 2 - c, by omega, by omega⟩
    have h1 := closedDeg_eq_zero_of_mem_TL hb (hcl (m + q) b)
    rwa [closedDeg_dSeries lam hb, lead_eq_homSeries hO,
      dSeries_homSeries lam m (openDeg_leadComp hO)
        (fun p => closedDeg_leadComp_eq_zero m p O (by omega)), homSeries_add m _ q hb] at h1
  · unfold openSeriesDiff
    rw [map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h0 : univClosedDegProjIn c (dCL_In lam (leadComp m p O)) = 0 := by
      rw [dCL_In, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add,
        map_smul, closedDeg_univTDivIn, closedDeg_univHcsDerivIn, closedDeg_univDisk1ClosedDerivIn,
        closedDeg_leadComp_eq_zero m p O (by omega), closedDeg_leadComp_eq_zero m p O (by omega),
        map_zero, map_zero, map_zero, smul_zero, add_zero, add_zero]
    rw [← openDeg_closedDeg, h0, map_zero]

end Typed

theorem sl3_leadComp {O : USeries} (hO : O.Inv) (m p : ℕ) {N : Matrix (Fin 3) (Fin 3) ℂ}
    (hN : N.det = 1) : univSl3In N (leadComp m p O) = leadComp m p O := by
  rw [leadComp_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [univSl3In_closedDeg, hO.1 _ b N hN]

private theorem unit_zpow_mul (s : ℂˣ) (i j : ℤ) :
    ((s ^ i : ℂˣ) : ℂ) * ((s ^ j : ℂˣ) : ℂ) = ((s ^ (i + j) : ℂˣ) : ℂ) := by
  rw [← Units.val_mul, ← zpow_add]

/-- The part of level `m + 2` of an invariant series has scaling weight `-3 (m + 2)`. -/
theorem scaled_leadComp {O : USeries} (hO : O.Inv) (m p : ℕ) (s : ℂˣ) :
    scaledUnivIn s (leadComp m p O) =
      ((s ^ (-3 * ((m + 2 : ℕ) : ℤ)) : ℂˣ) : ℂ) • leadComp m p O := by
  rw [leadComp_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := Finset.mem_range.mp hb
  rw [scaledUnivIn_eq_smul_univScaleIn s (m + 2 - b)
      (by rw [closedDeg_closedDeg, ite_eq_left rfl]), univScaleIn_closedDeg, hO.2 _ b s, map_smul,
    smul_smul, unit_zpow_mul]
  congr 3
  have h : ((m + 2 - b : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) - b := by omega
  rw [h]; ring

end BCOV
end

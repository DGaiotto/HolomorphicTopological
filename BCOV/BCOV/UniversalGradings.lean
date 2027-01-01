module

public import BCOV.DiskDifferential

/-!
# Gradings and the leading differential of the universal algebra

The universal algebra is graded by the number of closed letters and traces together (`univLetterProj`), by the number of closed letters
(`univClosedDegProj`) and by the ghost number (`univGhProj`). The automorphisms `scaledUnivAlg s` scale the coordinates.

The leading differential `dCL_Alg lam` is the sum of `D_{t∂}`, of the Chern–Simons differential and of `lam` times the differential of the
disk. It squares to zero (`dCL_Alg_sq_zero`). It commutes with the total derivatives, with `SL(3)` and with the scaling. These operators are
also defined on local functionals, where the differential is `dCL_In lam`.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator MvPolynomial TensorProduct

open scoped Classical DirectSum

/-! ### Gradings and derivations -/

theorem gradeProjAlg_mono_homog {M : Type} [AddCommMonoid M]
    (w : Jet UnivGen 0 → M) {d : M} {x : UnivAlg}
    (hx : gradeProjAlg univOdd 0 w d x = x) :
    ∀ m ∈ (algToSuperSym univOdd 0 x).toFinsupp.support, monoWeight univOdd 0 w m = d := by
  intro m hm
  have hcoef := congrArg (fun z => (algToSuperSym univOdd 0 z).toFinsupp m) hx
  simp only [gradeProjAlg, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    algToSuperSym_superSymToAlg, gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.filter_apply] at hcoef
  by_contra hne
  simp only [hne, ↓reduceIte] at hcoef
  exact Finsupp.mem_support_iff.mp hm hcoef.symm

theorem gradeProjAlg_univGen {M : Type} [AddCommMonoid M]
    (w : Jet UnivGen 0 → M) (g : UnivGen) :
    gradeProjAlg univOdd 0 w (w (g, Fin.elim0)) (univGen g) = univGen g :=
  gradeProjAlg_jet univOdd 0 w g Fin.elim0

/-- A homomorphism which preserves the weights of the generators commutes with the projections to a given weight. -/
theorem gradeProjAlg_algHom_of_pres {M : Type} [AddCommMonoid M]
    (w : Jet UnivGen 0 → M) (F : UnivAlg →ₐ[ℂ] UnivAlg)
    (hgen : ∀ g : UnivGen, gradeProjAlg univOdd 0 w (w (g, Fin.elim0)) (F (univGen g)) = F (univGen g))
    (d : M) (x : UnivAlg) :
    gradeProjAlg univOdd 0 w d (F x) = F (gradeProjAlg univOdd 0 w d x) := by
  have hmono : ∀ m : SuperMono univOdd 0,
      gradeProjAlg univOdd 0 w (monoWeight univOdd 0 w m) (F (monoToAlg univOdd 0 m)) =
        F (monoToAlg univOdd 0 m) := by
    intro ⟨e, s⟩
    let _ := evenJetLinearOrder univOdd 0
    let _ := oddJetLinearOrder univOdd 0
    have hpow : ∀ (j : EvenJet univOdd 0) (n : ℕ),
        gradeProjAlg univOdd 0 w (n • w j.1) (F (jet univOdd j.1.1 j.1.2 ^ n)) =
          F (jet univOdd j.1.1 j.1.2 ^ n) := by
      intro j n
      induction n with
      | zero => simp only [zero_smul, pow_zero, map_one]; exact gradeProjAlg_one univOdd 0 w
      | succ n ih =>
        rw [add_smul, one_smul, pow_succ, map_mul]
        have hj : jet univOdd j.1.1 j.1.2 = univGen j.1.1 := by
          unfold univGen; congr 1; exact Subsingleton.elim _ _
        have hwj : w j.1 = w (j.1.1, Fin.elim0) :=
          congrArg w (Prod.ext rfl (Subsingleton.elim _ _))
        rw [hj, hwj] at ih ⊢
        exact gradeProjAlg_mul_homog univOdd 0 w ih (hgen j.1.1)
    have heven : ∀ L : List (EvenJet univOdd 0),
        gradeProjAlg univOdd 0 w (L.map fun j => (e j) • w j.1).sum
          (F ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ (e j)).prod)) =
          F ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ (e j)).prod) := by
      intro L; induction L with
      | nil => simp only [List.map_nil, List.sum_nil, List.prod_nil, map_one]; exact gradeProjAlg_one univOdd 0 w
      | cons b l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, map_mul]
        exact gradeProjAlg_mul_homog univOdd 0 w (hpow b (e b)) ih
    have hodd : ∀ L : List (OddJet univOdd 0),
        gradeProjAlg univOdd 0 w (L.map fun j => w j.1).sum
          (F ((L.map fun j => jet univOdd j.1.1 j.1.2).prod)) =
          F ((L.map fun j => jet univOdd j.1.1 j.1.2).prod) := by
      intro L; induction L with
      | nil => simp only [List.map_nil, List.sum_nil, List.prod_nil, map_one]; exact gradeProjAlg_one univOdd 0 w
      | cons b l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, map_mul]
        have hb : jet univOdd b.1.1 b.1.2 = univGen b.1.1 := by
          unfold univGen; congr 1; exact Subsingleton.elim _ _
        have hwb : w b.1 = w (b.1.1, Fin.elim0) :=
          congrArg w (Prod.ext rfl (Subsingleton.elim _ _))
        rw [hb, hwb]
        exact gradeProjAlg_mul_homog univOdd 0 w (hgen b.1.1) ih
    have hlist_sum : ∀ {α : Type} (L : List α) (_ : L.Nodup) (f : α → M),
        (L.map f).sum = ∑ a ∈ L.toFinset, f a := by
      intro α L; induction L with
      | nil => intros; simp
      | cons a l ih =>
        intro hnd f
        rcases List.nodup_cons.mp hnd with ⟨ha, hl⟩
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa [List.mem_toFinset] using ha), ih hl]
    have hsum_e : ((e.support.sort (· ≤ ·)).map fun j => (e j) • w j.1).sum =
        e.sum fun j k => k • w j.1 := by
      rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq, Finsupp.sum]
    have hsum_s : ((s.sort (· ≤ ·)).map fun j => w j.1).sum = ∑ j ∈ s, w j.1 := by
      rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq]
    unfold monoToAlg evenAlgProd monoWeight
    rw [map_mul, ← hsum_e, ← hsum_s]
    exact gradeProjAlg_mul_homog univOdd 0 w (heven _) (hodd _)
  have hpres : ∀ (d' : M) (y : UnivAlg),
      gradeProjAlg univOdd 0 w d' y = y → gradeProjAlg univOdd 0 w d' (F y) = F y := by
    intro d' y hy
    have hy_sum : y = ∑ m ∈ (algToSuperSym univOdd 0 y).toFinsupp.support,
        ((algToSuperSym univOdd 0 y).toFinsupp m) • monoToAlg univOdd 0 m := by
      have hinv := (superSymToAlg_algToSuperSym univOdd 0 y).symm
      simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
    have hsupp := gradeProjAlg_mono_homog w hy
    conv_lhs => rw [hy_sum]
    conv_rhs => rw [hy_sum]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun m hm => by rw [← hsupp m hm, hmono m]
  conv_lhs => rw [← gradeProjAlg_sum_eq univOdd 0 w x]
  rw [map_sum, map_sum]
  by_cases hmem : d ∈ (algToSuperSym univOdd 0 x).toFinsupp.support.image (monoWeight univOdd 0 w)
  · rw [Finset.sum_eq_single d]
    · exact hpres d _ (gradeProjAlg_idempotent univOdd 0 w d x)
    · intro d' _ hd'
      rw [← hpres d' _ (gradeProjAlg_idempotent univOdd 0 w d' x),
        gradeProjAlg_of_ne univOdd 0 w (Ne.symm hd')]
    · intro h; exact (h hmem).elim
  · have hzero : gradeProjAlg univOdd 0 w d x = 0 := by
      apply algToSuperSym_injective univOdd 0
      unfold gradeProjAlg
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, algToSuperSym_superSymToAlg, map_zero]
      ext m
      simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
        SuperSym.toFinsupp_zero, Finsupp.zero_apply]
      split_ifs with hm
      · by_contra hnz
        exact hmem (Finset.mem_image.mpr ⟨m, Finsupp.mem_support_iff.mpr hnz, hm⟩)
      · rfl
    rw [hzero, map_zero]
    refine Finset.sum_eq_zero fun d' hd' => ?_
    have hne : d ≠ d' := fun heq => hmem (heq ▸ hd')
    rw [← hpres d' _ (gradeProjAlg_idempotent univOdd 0 w d' x), gradeProjAlg_of_ne univOdd 0 w hne]

theorem gradeProjAlg_reflect {M : Type} [AddCommMonoid M]
    (w : Jet UnivGen 0 → M) (d : M) (x : UnivAlg) :
    gradeProjAlg univOdd 0 w d (reflectFields univOdd 0 x) =
      reflectFields univOdd 0 (gradeProjAlg univOdd 0 w d x) :=
  gradeProjAlg_algHom_of_pres w (reflectFields univOdd 0) (fun g => by
    rw [univGen, reflect_jet, map_smul, ← univGen, gradeProjAlg_univGen]) d x

/-- A derivation which shifts the weights of the generators by `δ` maps elements of the weight `d` to elements of the weight `d + δ`. -/
theorem gradeProjAlg_superDeriv_homog {M : Type} [AddCommMonoid M]
    (w : Jet UnivGen 0 → M) (isOdd : Bool) (δ : M) (D : UnivAlg →ₗ[ℂ] UnivAlg)
    (h1 : D 1 = 0)
    (hmul : ∀ u v, D (u * v) = D u * v + (if isOdd then reflectFields univOdd 0 u else u) * D v)
    (hgen : ∀ g : UnivGen, gradeProjAlg univOdd 0 w (w (g, Fin.elim0) + δ) (D (univGen g)) = D (univGen g))
    {d : M} {x : UnivAlg} (hx : gradeProjAlg univOdd 0 w d x = x) :
    gradeProjAlg univOdd 0 w (d + δ) (D x) = D x := by
  have hrefl : ∀ {d' : M} {u : UnivAlg},
      gradeProjAlg univOdd 0 w d' u = u →
      gradeProjAlg univOdd 0 w d' (if isOdd then reflectFields univOdd 0 u else u) =
        (if isOdd then reflectFields univOdd 0 u else u) := by
    intro d' u hu; split_ifs
    · rw [gradeProjAlg_reflect, hu]
    · exact hu
  have hD_mul : ∀ {d₁ d₂ : M} {u v : UnivAlg},
      gradeProjAlg univOdd 0 w d₁ u = u → gradeProjAlg univOdd 0 w d₂ v = v →
      gradeProjAlg univOdd 0 w (d₁ + δ) (D u) = D u →
      gradeProjAlg univOdd 0 w (d₂ + δ) (D v) = D v →
      gradeProjAlg univOdd 0 w ((d₁ + d₂) + δ) (D (u * v)) = D (u * v) := by
    intro d₁ d₂ u v hu hv hDu hDv
    rw [hmul, map_add]
    have h1' : (d₁ + d₂) + δ = (d₁ + δ) + d₂ := by abel
    have h2' : (d₁ + d₂) + δ = d₁ + (d₂ + δ) := by abel
    congr 1
    · rw [h1']; exact gradeProjAlg_mul_homog univOdd 0 w hDu hv
    · rw [h2']; exact gradeProjAlg_mul_homog univOdd 0 w (hrefl hu) hDv
  have hmono : ∀ m : SuperMono univOdd 0,
      gradeProjAlg univOdd 0 w (monoWeight univOdd 0 w m + δ) (D (monoToAlg univOdd 0 m)) =
        D (monoToAlg univOdd 0 m) := by
    intro ⟨e, s⟩
    let _ := evenJetLinearOrder univOdd 0
    let _ := oddJetLinearOrder univOdd 0
    have hpow : ∀ (j : EvenJet univOdd 0) (n : ℕ),
        gradeProjAlg univOdd 0 w (n • w j.1) (jet univOdd j.1.1 j.1.2 ^ n) = jet univOdd j.1.1 j.1.2 ^ n ∧
        gradeProjAlg univOdd 0 w (n • w j.1 + δ) (D (jet univOdd j.1.1 j.1.2 ^ n)) =
          D (jet univOdd j.1.1 j.1.2 ^ n) := by
      intro j n; induction n with
      | zero =>
        simp only [zero_smul, pow_zero, h1, map_zero]
        exact ⟨gradeProjAlg_one univOdd 0 w, trivial⟩
      | succ n ih =>
        rw [add_smul, one_smul, pow_succ]
        have hj : jet univOdd j.1.1 j.1.2 = univGen j.1.1 := by
          unfold univGen; congr 1; exact Subsingleton.elim _ _
        have hwj : w j.1 = w (j.1.1, Fin.elim0) :=
          congrArg w (Prod.ext rfl (Subsingleton.elim _ _))
        rw [hj, hwj] at ih ⊢
        exact ⟨gradeProjAlg_mul_homog univOdd 0 w ih.1 (gradeProjAlg_univGen w j.1.1),
          hD_mul ih.1 (gradeProjAlg_univGen w j.1.1) ih.2 (hgen j.1.1)⟩
    have heven : ∀ L : List (EvenJet univOdd 0),
        gradeProjAlg univOdd 0 w (L.map fun j => (e j) • w j.1).sum
          ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ (e j)).prod) =
          (L.map fun j => jet univOdd j.1.1 j.1.2 ^ (e j)).prod ∧
        gradeProjAlg univOdd 0 w ((L.map fun j => (e j) • w j.1).sum + δ)
          (D ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ (e j)).prod)) =
          D ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ (e j)).prod) := by
      intro L; induction L with
      | nil =>
        simp only [List.map_nil, List.sum_nil, List.prod_nil, h1, map_zero]
        exact ⟨gradeProjAlg_one univOdd 0 w, trivial⟩
      | cons b l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
        exact ⟨gradeProjAlg_mul_homog univOdd 0 w (hpow b (e b)).1 ih.1,
          hD_mul (hpow b (e b)).1 ih.1 (hpow b (e b)).2 ih.2⟩
    have hodd : ∀ L : List (OddJet univOdd 0),
        gradeProjAlg univOdd 0 w (L.map fun j => w j.1).sum
          ((L.map fun j => jet univOdd j.1.1 j.1.2).prod) =
          (L.map fun j => jet univOdd j.1.1 j.1.2).prod ∧
        gradeProjAlg univOdd 0 w ((L.map fun j => w j.1).sum + δ)
          (D ((L.map fun j => jet univOdd j.1.1 j.1.2).prod)) =
          D ((L.map fun j => jet univOdd j.1.1 j.1.2).prod) := by
      intro L; induction L with
      | nil =>
        simp only [List.map_nil, List.sum_nil, List.prod_nil, h1, map_zero]
        exact ⟨gradeProjAlg_one univOdd 0 w, trivial⟩
      | cons b l ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
        have hb : jet univOdd b.1.1 b.1.2 = univGen b.1.1 := by
          unfold univGen; congr 1; exact Subsingleton.elim _ _
        have hwb : w b.1 = w (b.1.1, Fin.elim0) :=
          congrArg w (Prod.ext rfl (Subsingleton.elim _ _))
        rw [hb, hwb]
        exact ⟨gradeProjAlg_mul_homog univOdd 0 w (gradeProjAlg_univGen w b.1.1) ih.1,
          hD_mul (gradeProjAlg_univGen w b.1.1) ih.1 (hgen b.1.1) ih.2⟩
    have hlist_sum : ∀ {α : Type} (L : List α) (_ : L.Nodup) (f : α → M),
        (L.map f).sum = ∑ a ∈ L.toFinset, f a := by
      intro α L; induction L with
      | nil => intros; simp
      | cons a l ih =>
        intro hnd f
        rcases List.nodup_cons.mp hnd with ⟨ha, hl⟩
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa [List.mem_toFinset] using ha), ih hl]
    have hsum_e : ((e.support.sort (· ≤ ·)).map fun j => (e j) • w j.1).sum =
        e.sum fun j k => k • w j.1 := by
      rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq, Finsupp.sum]
    have hsum_s : ((s.sort (· ≤ ·)).map fun j => w j.1).sum = ∑ j ∈ s, w j.1 := by
      rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq]
    unfold monoToAlg evenAlgProd monoWeight
    rw [← hsum_e, ← hsum_s]
    exact hD_mul (heven _).1 (hodd _).1 (heven _).2 (hodd _).2
  have hx_sum : x = ∑ m ∈ (algToSuperSym univOdd 0 x).toFinsupp.support,
      ((algToSuperSym univOdd 0 x).toFinsupp m) • monoToAlg univOdd 0 m := by
    have hinv := (superSymToAlg_algToSuperSym univOdd 0 x).symm
    simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
  have hsupp := gradeProjAlg_mono_homog w hx
  conv_lhs => rw [hx_sum]
  conv_rhs => rw [hx_sum]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun m hm => by rw [← hsupp m hm, hmono m]

/-- A derivation which preserves the weights of the generators commutes with the projections to a given weight. -/
theorem gradeProjAlg_superDeriv_comm {M : Type} [AddCommMonoid M]
    (w : Jet UnivGen 0 → M) (isOdd : Bool) (D : UnivAlg →ₗ[ℂ] UnivAlg)
    (h1 : D 1 = 0)
    (hmul : ∀ u v, D (u * v) = D u * v + (if isOdd then reflectFields univOdd 0 u else u) * D v)
    (hgen : ∀ g : UnivGen, gradeProjAlg univOdd 0 w (w (g, Fin.elim0)) (D (univGen g)) = D (univGen g))
    (d : M) (x : UnivAlg) :
    gradeProjAlg univOdd 0 w d (D x) = D (gradeProjAlg univOdd 0 w d x) := by
  have hpres : ∀ (d' : M) (y : UnivAlg),
      gradeProjAlg univOdd 0 w d' y = y → gradeProjAlg univOdd 0 w d' (D y) = D y := fun d' y hy => by
    simpa only [add_zero] using gradeProjAlg_superDeriv_homog w isOdd 0 D h1 hmul
      (fun g => by simpa only [add_zero] using hgen g) hy
  conv_lhs => rw [← gradeProjAlg_sum_eq univOdd 0 w x]
  rw [map_sum, map_sum]
  by_cases hmem : d ∈ (algToSuperSym univOdd 0 x).toFinsupp.support.image (monoWeight univOdd 0 w)
  · rw [Finset.sum_eq_single d]
    · exact hpres d _ (gradeProjAlg_idempotent univOdd 0 w d x)
    · intro d' _ hd'
      rw [← hpres d' _ (gradeProjAlg_idempotent univOdd 0 w d' x),
        gradeProjAlg_of_ne univOdd 0 w (Ne.symm hd')]
    · intro h; exact (h hmem).elim
  · have hzero : gradeProjAlg univOdd 0 w d x = 0 := by
      apply algToSuperSym_injective univOdd 0
      unfold gradeProjAlg
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, algToSuperSym_superSymToAlg, map_zero]
      ext m
      simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
        SuperSym.toFinsupp_zero, Finsupp.zero_apply]
      split_ifs with hm
      · by_contra hnz
        exact hmem (Finset.mem_image.mpr ⟨m, Finsupp.mem_support_iff.mpr hnz, hm⟩)
      · rfl
    rw [hzero, map_zero]
    refine Finset.sum_eq_zero fun d' hd' => ?_
    have hne : d ≠ d' := fun heq => hmem (heq ▸ hd')
    rw [← hpres d' _ (gradeProjAlg_idempotent univOdd 0 w d' x), gradeProjAlg_of_ne univOdd 0 w hne]

/-! ### The gradings -/

/-- The weight `1` of each closed field and each trace. -/
def univLetterWeight : Jet UnivGen 0 → ℕ := fun _ => 1

/-- The projection to the products of `R` closed fields and traces. -/
abbrev univLetterProj (R : ℕ) : UnivAlg →ₗ[ℂ] UnivAlg :=
  gradeProjAlg univOdd 0 univLetterWeight R

/-- The weight `1` of each closed field. -/
def univClosedDegWeight : Jet UnivGen 0 → ℕ
  | (UnivGen.closed _ _ _, _) => 1
  | (UnivGen.trace _, _) => 0

/-- The projection to the terms with a given number of closed fields. -/
abbrev univClosedDegProj (nC : ℕ) : UnivAlg →ₗ[ℂ] UnivAlg :=
  gradeProjAlg univOdd 0 univClosedDegWeight nC

/-- **The ghost number** of the generators: `2 - |I| - 2k` for `μ_{I,k}`, and the number of letters for a trace. -/
def univGhWeight : Jet UnivGen 0 → ℤ
  | (UnivGen.closed I k _, _) => 2 - (I.card : ℤ) - 2 * (k : ℤ)
  | (UnivGen.trace n, _) => (n.word.length : ℤ)

/-- The projection to the terms with a given ghost number. -/
abbrev univGhProj (g : ℤ) : UnivAlg →ₗ[ℂ] UnivAlg :=
  gradeProjAlg univOdd 0 univGhWeight g

theorem univLetterProj_univTrace (w : List (Fin 3 → ℕ)) :
    univLetterProj 1 (univTrace w) = univTrace w := by
  unfold univTrace
  cases wordToNecklace w with
  | none => simp
  | some cn => rw [map_smul]; congr 1; exact gradeProjAlg_univGen univLetterWeight (.trace cn.2)

theorem univClosedDegProj_univTrace (w : List (Fin 3 → ℕ)) :
    univClosedDegProj 0 (univTrace w) = univTrace w := by
  unfold univTrace
  cases wordToNecklace w with
  | none => simp
  | some cn => rw [map_smul]; congr 1; exact gradeProjAlg_univGen univClosedDegWeight (.trace cn.2)

theorem univGhProj_univTrace (w : List (Fin 3 → ℕ)) :
    univGhProj (w.length : ℤ) (univTrace w) = univTrace w := by
  unfold univTrace
  cases hw : wordToNecklace w with
  | none => simp
  | some cn =>
    rw [map_smul]; congr 1
    rcases (wordToNecklace_eq_some_iff w cn.1 cn.2).mp hw with ⟨k, hrot, _⟩
    have hlen : cn.2.word.length = w.length := by rw [← hrot, List.length_rotate]
    simpa [univGhWeight, hlen] using gradeProjAlg_univGen univGhWeight (.trace cn.2)

theorem univClosedDegProj_singleClosed (x : SingleClosedSubmodule) :
    univClosedDegProj 1 x.val = x.val := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add, ha, hb])
    (fun c _ _ ha => by rw [map_smul, ha]) x.prop
  rintro _ ⟨⟨I, k, p⟩, rfl⟩
  exact gradeProjAlg_univGen univClosedDegWeight (.closed I k p)

theorem univClosedDegProj_singleTrace (y : SingleTraceSubmodule) :
    univClosedDegProj 0 y.val = y.val := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add, ha, hb])
    (fun c _ _ ha => by rw [map_smul, ha]) y.prop
  rintro _ ⟨n, rfl⟩
  exact gradeProjAlg_univGen univClosedDegWeight (.trace n)

theorem univLetterProj_derivUniv (R : ℕ) (a : Fin 3) (x : UnivAlg) :
    univLetterProj R (derivUniv a x) = derivUniv a (univLetterProj R x) :=
  gradeProjAlg_superDeriv_comm univLetterWeight false (derivUniv a)
    (by simpa [map_one] using derivUniv_scalar a 1)
    (fun u v => by simpa using derivUniv_mul a u v)
    (fun g => by
      cases g with
      | closed I k p => rw [derivUniv_closed]; exact gradeProjAlg_univGen univLetterWeight _
      | trace n =>
        rw [derivUniv_trace, map_sum]
        exact Finset.sum_congr rfl fun t _ => univLetterProj_univTrace _)
    R x

theorem univClosedDegProj_derivUniv (nC : ℕ) (a : Fin 3) (x : UnivAlg) :
    univClosedDegProj nC (derivUniv a x) = derivUniv a (univClosedDegProj nC x) :=
  gradeProjAlg_superDeriv_comm univClosedDegWeight false (derivUniv a)
    (by simpa [map_one] using derivUniv_scalar a 1)
    (fun u v => by simpa using derivUniv_mul a u v)
    (fun g => by
      cases g with
      | closed I k p => rw [derivUniv_closed]; exact gradeProjAlg_univGen univClosedDegWeight _
      | trace n =>
        rw [derivUniv_trace, map_sum]
        exact Finset.sum_congr rfl fun t _ => univClosedDegProj_univTrace _)
    nC x

theorem univGhProj_derivUniv (g : ℤ) (a : Fin 3) (x : UnivAlg) :
    univGhProj g (derivUniv a x) = derivUniv a (univGhProj g x) :=
  gradeProjAlg_superDeriv_comm univGhWeight false (derivUniv a)
    (by simpa [map_one] using derivUniv_scalar a 1)
    (fun u v => by simpa using derivUniv_mul a u v)
    (fun g' => by
      cases g' with
      | closed I k p => rw [derivUniv_closed]; exact gradeProjAlg_univGen univGhWeight _
      | trace n =>
        rw [derivUniv_trace, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hlen : (n.word.set t.val (n.word[t] + Pi.single a 1)).length = n.word.length :=
          List.length_set
        have h := univGhProj_univTrace (n.word.set t.val (n.word[t] + Pi.single a 1))
        rwa [hlen] at h)
    g x

theorem univClosedDegProj_univSl3Alg (nC : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) (x : UnivAlg) :
    univClosedDegProj nC (univSl3Alg M x) = univSl3Alg M (univClosedDegProj nC x) :=
  gradeProjAlg_algHom_of_pres univClosedDegWeight (univSl3Alg M) (fun g => by
    cases g with
    | closed I k p =>
      exact univClosedDegProj_singleClosed ⟨_, univSl3Alg_mapsTo_singleClosed M (univGen_closed_mem_singleClosed I k p)⟩
    | trace n =>
      exact univClosedDegProj_singleTrace ⟨_, univSl3Alg_mapsTo_singleTrace M (univGen_trace_mem_singleTrace n)⟩)
    nC x

/-- Every element of `SingleClosedSubmodule` has open degree `0`, and every element of
`SingleTraceSubmodule` of ghost degree `n + 1` has open degree `n + 1`. -/
theorem univOpenDegProj_singleClosed (x : SingleClosedSubmodule) :
    univOpenDegProj 0 x.val = x.val := by
  rcases x with ⟨u, hu⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add, ha, hb])
    (fun c _ _ ha => by rw [map_smul, ha]) hu
  rintro _ ⟨⟨I, k, p⟩, rfl⟩
  dsimp only
  unfold univOpenDegProj gradeProjAlg
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, algToSuperSym_univGen]
  have hwt : monoWeight univOdd 0 univOpenDegWeight (univGenMono (.closed I k p)) = 0 := by
    unfold univGenMono monoWeight univOpenDegWeight
    split_ifs <;> simp
  have hfilt : gradeProjSuperSym univOdd 0 univOpenDegWeight 0
      (SuperSym.single univOdd 0 (univGenMono (.closed I k p)) 1) =
      SuperSym.single univOdd 0 (univGenMono (.closed I k p)) 1 := by
    apply SuperSym.ext; ext m
    simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, SuperSym.toFinsupp_single,
      Finsupp.filter_apply, Finsupp.single_apply]
    by_cases hm : univGenMono (.closed I k p) = m
    · subst hm; simp [hwt]
    · simp [hm]
  rw [hfilt, ← algToSuperSym_univGen, superSymToAlg_algToSuperSym]

theorem univOpenDegProj_univSl3Alg (p : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) (x : UnivAlg) :
    univOpenDegProj p (univSl3Alg M x) = univSl3Alg M (univOpenDegProj p x) :=
  gradeProjAlg_algHom_of_pres univOpenDegWeight (univSl3Alg M) (fun g => by
    cases g with
    | closed I k q =>
      have hmem := univSl3Alg_mapsTo_singleClosed M (univGen_closed_mem_singleClosed I k q)
      exact univOpenDegProj_singleClosed ⟨_, hmem⟩
    | trace n =>
      rw [univSl3Alg_trace]
      unfold univGlTrace
      cases hw : n.word with
      | nil => exact (n.nonempty hw).elim
      | cons q rest =>
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul]; congr 1
        have hlen : ((List.finRange (q :: rest).length).map r).length = n.word.length := by
          simp [hw]
        have hopen : univOpenDegWeight (UnivGen.trace n, Fin.elim0) = n.word.length := rfl
        rw [hopen]
        unfold univTrace
        cases h2 : wordToNecklace ((List.finRange (q :: rest).length).map r) with
        | none => simp
        | some cn =>
          rw [map_smul]; congr 1
          rcases (wordToNecklace_eq_some_iff _ cn.1 cn.2).mp h2 with ⟨k', hrot, _⟩
          have hlen' : cn.2.word.length = n.word.length := by rw [← hrot, List.length_rotate, hlen]
          simpa [univOpenDegProj, univOpenDegWeight, hlen'] using
            gradeProjAlg_univGen univOpenDegWeight (.trace cn.2))
    p x

/-! ### The scaling and the leading differential -/

/-- The exponents of the scaling by which the leading differential has the weight zero. They differ from those of `univScaleAlg` by `-3` for each
closed field. -/
def scaledUnivExp : UnivGen → ℤ
  | .closed I _ p => 2 * (I.card : ℤ) - 6 - 2 * (jetOrder p : ℤ)
  | .trace n => -2 * ((n.word.map jetOrder).sum : ℤ)

/-- The scaling automorphism for these exponents. -/
def scaledUnivAlg (s : ℂˣ) : UnivAlg →ₐ[ℂ] UnivAlg :=
  Operator.lift univOdd
    (fun g _ => ((s ^ scaledUnivExp g : ℂˣ) : ℂ) • univGen g)
    (by
      intro g₁ g₂ _ _
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
        univGen, univGen, commute univOdd, smul_smul, smul_smul]
      congr 1; ring)

theorem scaledUnivAlg_gen (s : ℂˣ) (g : UnivGen) :
    scaledUnivAlg s (univGen g) = ((s ^ scaledUnivExp g : ℂˣ) : ℂ) • univGen g := by
  unfold scaledUnivAlg univGen; exact Operator.lift_jet _ _ _ g Fin.elim0

theorem scaledUnivAlg_gradeProjAlg {M : Type} [AddCommMonoid M]
    (w : Jet UnivGen 0 → M) (s : ℂˣ) (d : M) (x : UnivAlg) :
    gradeProjAlg univOdd 0 w d (scaledUnivAlg s x) = scaledUnivAlg s (gradeProjAlg univOdd 0 w d x) :=
  gradeProjAlg_algHom_of_pres w (scaledUnivAlg s) (fun g => by
    rw [scaledUnivAlg_gen, map_smul, gradeProjAlg_univGen]) d x

theorem scaledUnivAlg_eq_smul_univScaleAlg (s : ℂˣ) (nC : ℕ) {x : UnivAlg}
    (hx : univClosedDegProj nC x = x) :
    scaledUnivAlg s x = ((s ^ (-3 * (nC : ℤ)) : ℂˣ) : ℂ) • univScaleAlg s x := by
  have hgen : ∀ g : UnivGen,
      scaledUnivAlg s (univGen g) =
        ((s ^ (-3 * (univClosedDegWeight (g, Fin.elim0) : ℤ)) : ℂˣ) : ℂ) • univScaleAlg s (univGen g) := by
    intro g; rw [scaledUnivAlg_gen, univScaleAlg_gen, smul_smul]
    congr 1; rw [← Units.val_mul, ← zpow_add]; congr 2
    cases g with
    | closed I k p => simp [scaledUnivExp, univScaleExp, univClosedDegWeight]; ring
    | trace n => simp [scaledUnivExp, univScaleExp, univClosedDegWeight]
  have hmono : ∀ m : SuperMono univOdd 0,
      scaledUnivAlg s (monoToAlg univOdd 0 m) =
        ((s ^ (-3 * ((monoWeight univOdd 0 univClosedDegWeight m : ℕ) : ℤ)) : ℂˣ) : ℂ) •
          univScaleAlg s (monoToAlg univOdd 0 m) := by
    intro ⟨e, S⟩
    let _ := evenJetLinearOrder univOdd 0
    let _ := oddJetLinearOrder univOdd 0
    have hpow : ∀ (j : EvenJet univOdd 0) (n : ℕ),
        scaledUnivAlg s (jet univOdd j.1.1 j.1.2 ^ n) =
          ((s ^ (-3 * ((n • univClosedDegWeight j.1 : ℕ) : ℤ)) : ℂˣ) : ℂ) •
            univScaleAlg s (jet univOdd j.1.1 j.1.2 ^ n) := by
      intro j n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, map_mul, map_mul, ih]
        have hj : jet univOdd j.1.1 j.1.2 = univGen j.1.1 := by
          unfold univGen; congr 1; exact Subsingleton.elim _ _
        have hwj : univClosedDegWeight j.1 = univClosedDegWeight (j.1.1, Fin.elim0) :=
          congrArg univClosedDegWeight (Prod.ext rfl (Subsingleton.elim _ _))
        rw [hj, hgen j.1.1, smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1; rw [← Units.val_mul, ← zpow_add]; congr 2
        rw [hwj, smul_eq_mul, smul_eq_mul]; push_cast; ring
    have heven : ∀ L : List (EvenJet univOdd 0),
        scaledUnivAlg s ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ (e j)).prod) =
          ((s ^ (-3 * ((L.map fun j => (e j) • univClosedDegWeight j.1).sum : ℤ)) : ℂˣ) : ℂ) •
            univScaleAlg s ((L.map fun j => jet univOdd j.1.1 j.1.2 ^ (e j)).prod) := by
      intro L; induction L with
      | nil => simp
      | cons b l ih =>
        rw [List.map_cons, List.prod_cons, map_mul, map_mul, hpow b (e b), ih,
          smul_mul_assoc, mul_smul_comm, smul_smul, List.map_cons, List.sum_cons]
        congr 1; rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
    have hodd : ∀ L : List (OddJet univOdd 0),
        scaledUnivAlg s ((L.map fun j => jet univOdd j.1.1 j.1.2).prod) =
          ((s ^ (-3 * ((L.map fun j => univClosedDegWeight j.1).sum : ℤ)) : ℂˣ) : ℂ) •
            univScaleAlg s ((L.map fun j => jet univOdd j.1.1 j.1.2).prod) := by
      intro L; induction L with
      | nil => simp
      | cons b l ih =>
        rw [List.map_cons, List.prod_cons, map_mul, map_mul]
        have hb : jet univOdd b.1.1 b.1.2 = univGen b.1.1 := by
          unfold univGen; congr 1; exact Subsingleton.elim _ _
        have hwb : univClosedDegWeight b.1 = univClosedDegWeight (b.1.1, Fin.elim0) :=
          congrArg univClosedDegWeight (Prod.ext rfl (Subsingleton.elim _ _))
        rw [hb, hgen b.1.1, ih, smul_mul_assoc, mul_smul_comm, smul_smul, List.map_cons, List.sum_cons]
        congr 1; rw [← Units.val_mul, ← zpow_add]; congr 2; rw [hwb]; push_cast; ring
    have hlist_sum : ∀ {α : Type} (L : List α) (_ : L.Nodup) (f : α → ℕ),
        (L.map f).sum = ∑ a ∈ L.toFinset, f a := by
      intro α L; induction L with
      | nil => intros; simp
      | cons a l ih =>
        intro hnd f
        rcases List.nodup_cons.mp hnd with ⟨ha, hl⟩
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa [List.mem_toFinset] using ha), ih hl]
    have hsum_e : ((e.support.sort (· ≤ ·)).map fun j => (e j) • univClosedDegWeight j.1).sum =
        e.sum fun j k => k • univClosedDegWeight j.1 := by
      rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq, Finsupp.sum]
    have hsum_s : ((S.sort (· ≤ ·)).map fun j => univClosedDegWeight j.1).sum =
        ∑ j ∈ S, univClosedDegWeight j.1 := by
      rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq]
    unfold monoToAlg evenAlgProd monoWeight
    rw [map_mul, map_mul, heven, hodd, smul_mul_assoc, mul_smul_comm, smul_smul, hsum_e, hsum_s]
    congr 1; rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
  have hx_sum : x = ∑ m ∈ (algToSuperSym univOdd 0 x).toFinsupp.support,
      ((algToSuperSym univOdd 0 x).toFinsupp m) • monoToAlg univOdd 0 m := by
    have hinv := (superSymToAlg_algToSuperSym univOdd 0 x).symm
    simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
  have hsupp := gradeProjAlg_mono_homog univClosedDegWeight hx
  conv_lhs => rw [hx_sum]
  conv_rhs => rw [hx_sum]
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => by rw [hmono m, hsupp m hm, smul_comm]

theorem scaledUnivAlg_derivUniv (s : ℂˣ) (a : Fin 3) (x : UnivAlg) :
    scaledUnivAlg s (derivUniv a x) =
      ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • derivUniv a (scaledUnivAlg s x) := by
  conv_lhs => rw [← gradeProjAlg_sum_eq univOdd 0 univClosedDegWeight x]
  conv_rhs => rw [← gradeProjAlg_sum_eq univOdd 0 univClosedDegWeight x]
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun nC _ => ?_
  have hnC : univClosedDegProj nC (univClosedDegProj nC x) = univClosedDegProj nC x :=
    gradeProjAlg_idempotent univOdd 0 univClosedDegWeight nC x
  have hdnC : univClosedDegProj nC (derivUniv a (univClosedDegProj nC x)) =
      derivUniv a (univClosedDegProj nC x) := by
    rw [univClosedDegProj_derivUniv, hnC]
  change scaledUnivAlg s (derivUniv a (univClosedDegProj nC x)) =
    ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • derivUniv a (scaledUnivAlg s (univClosedDegProj nC x))
  rw [scaledUnivAlg_eq_smul_univScaleAlg s nC hdnC, scaledUnivAlg_eq_smul_univScaleAlg s nC hnC,
    univScaleAlg_derivUniv, map_smul, smul_comm]

theorem constant_scaledUnivAlg (s : ℂˣ) (x : UnivAlg) :
    constant univOdd 0 (scaledUnivAlg s x) = constant univOdd 0 x := by
  induction x using Operator.induction univOdd with
  | c z => simp [AlgHom.commutes]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    change constant univOdd 0 (scaledUnivAlg s (univGen g)) = constant univOdd 0 (univGen g)
    rw [scaledUnivAlg_gen, map_smul, univGen, constant_jet, smul_zero]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem scaledUnivAlg_reflect (s : ℂˣ) (x : UnivAlg) :
    scaledUnivAlg s (reflectFields univOdd 0 x) = reflectFields univOdd 0 (scaledUnivAlg s x) := by
  induction x using Operator.induction univOdd with
  | c z => simp [AlgHom.commutes]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    change scaledUnivAlg s (reflectFields univOdd 0 (univGen g)) =
      reflectFields univOdd 0 (scaledUnivAlg s (univGen g))
    rw [scaledUnivAlg_gen, univGen, reflect_jet, map_smul, map_smul, ← univGen, scaledUnivAlg_gen,
      univGen, reflect_jet, smul_comm]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem scaledUnivAlg_univTDivAlg (s : ℂˣ) (x : UnivAlg) :
    scaledUnivAlg s (univTDivAlg x) = univTDivAlg (scaledUnivAlg s x) := by
  have hcl : ∀ nC (u : UnivAlg), univClosedDegProj nC (univTDivAlg u) = univTDivAlg (univClosedDegProj nC u) :=
    gradeProjAlg_superDeriv_comm univClosedDegWeight true univTDivAlg
      (by simpa [map_one] using univTDivAlg_scalar 1)
      (fun u v => by simpa using univTDivAlg_mul u v)
      (fun g => by
        cases g with
        | trace n => rw [univTDivAlg_trace, map_zero]
        | closed I k p =>
          cases k with
          | zero => rw [univTDivAlg_closed_zero, map_zero]
          | succ k =>
            rw [univTDivAlg_closed_succ, map_sum]
            exact Finset.sum_congr rfl fun a _ => by
              rw [map_smul]; congr 1; exact gradeProjAlg_univGen univClosedDegWeight _)
  conv_lhs => rw [← gradeProjAlg_sum_eq univOdd 0 univClosedDegWeight x]
  conv_rhs => rw [← gradeProjAlg_sum_eq univOdd 0 univClosedDegWeight x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun nC _ => ?_
  have hnC : univClosedDegProj nC (univClosedDegProj nC x) = univClosedDegProj nC x :=
    gradeProjAlg_idempotent univOdd 0 univClosedDegWeight nC x
  have hdnC : univClosedDegProj nC (univTDivAlg (univClosedDegProj nC x)) =
      univTDivAlg (univClosedDegProj nC x) := by rw [hcl, hnC]
  change scaledUnivAlg s (univTDivAlg (univClosedDegProj nC x)) =
    univTDivAlg (scaledUnivAlg s (univClosedDegProj nC x))
  rw [scaledUnivAlg_eq_smul_univScaleAlg s nC hdnC, scaledUnivAlg_eq_smul_univScaleAlg s nC hnC,
    map_smul]
  congr 1
  apply sub_eq_zero.mp; apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [map_sub, evalUnivAlg_univScaleAlg, evalUnivAlg_univTDivAlg, evalUnivAlg_univTDivAlg,
    evalUnivAlg_univScaleAlg, physScaleAlg_tDivAlg, sub_self]

theorem scaledUnivAlg_univHcsDerivAlg (s : ℂˣ) (x : UnivAlg) :
    scaledUnivAlg s (univHcsDerivAlg x) = univHcsDerivAlg (scaledUnivAlg s x) := by
  have hcl : ∀ nC (u : UnivAlg), univClosedDegProj nC (univHcsDerivAlg u) = univHcsDerivAlg (univClosedDegProj nC u) :=
    gradeProjAlg_superDeriv_comm univClosedDegWeight true univHcsDerivAlg
      (by simpa [map_one] using univHcsDerivAlg_scalar 1)
      (fun u v => by simpa using univHcsDerivAlg_mul u v)
      (fun g => by
        cases g with
        | closed I k p => rw [univHcsDerivAlg_closed, map_zero]
        | trace n =>
          exact univClosedDegProj_singleTrace ⟨_, univHcsDerivAlg_mapsTo_singleTrace (univGen_trace_mem_singleTrace n)⟩)
  conv_lhs => rw [← gradeProjAlg_sum_eq univOdd 0 univClosedDegWeight x]
  conv_rhs => rw [← gradeProjAlg_sum_eq univOdd 0 univClosedDegWeight x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun nC _ => ?_
  have hnC : univClosedDegProj nC (univClosedDegProj nC x) = univClosedDegProj nC x :=
    gradeProjAlg_idempotent univOdd 0 univClosedDegWeight nC x
  have hdnC : univClosedDegProj nC (univHcsDerivAlg (univClosedDegProj nC x)) =
      univHcsDerivAlg (univClosedDegProj nC x) := by rw [hcl, hnC]
  change scaledUnivAlg s (univHcsDerivAlg (univClosedDegProj nC x)) =
    univHcsDerivAlg (scaledUnivAlg s (univClosedDegProj nC x))
  rw [scaledUnivAlg_eq_smul_univScaleAlg s nC hdnC, scaledUnivAlg_eq_smul_univScaleAlg s nC hnC,
    map_smul, univScaleAlg_univHcsDerivAlg]

theorem scaledUnivAlg_univDisk1ClosedDerivAlg (s : ℂˣ) (x : UnivAlg) :
    scaledUnivAlg s (univDisk1ClosedDerivAlg x) = univDisk1ClosedDerivAlg (scaledUnivAlg s x) := by
  induction x using Operator.induction univOdd with
  | c z =>
    rw [univDisk1ClosedDerivAlg_scalar, map_zero, AlgHom.commutes, univDisk1ClosedDerivAlg_scalar]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    change scaledUnivAlg s (univDisk1ClosedDerivAlg (univGen g)) =
      univDisk1ClosedDerivAlg (scaledUnivAlg s (univGen g))
    cases g with
    | trace n =>
      rw [univDisk1ClosedDerivAlg_trace, map_zero, scaledUnivAlg_gen, map_smul,
        univDisk1ClosedDerivAlg_trace, smul_zero]
    | closed I k p =>
      have h1 : univClosedDegProj 1 (univGen (.closed I k p)) = univGen (.closed I k p) :=
        gradeProjAlg_univGen univClosedDegWeight (.closed I k p)
      have h0 : univClosedDegProj 0 (univDisk1ClosedDerivAlg (univGen (.closed I k p))) =
          univDisk1ClosedDerivAlg (univGen (.closed I k p)) :=
        univClosedDegProj_singleTrace ⟨_, univDisk1ClosedDerivAlg_mapsTo_singleTrace (univGen_closed_mem_singleClosed I k p)⟩
      rw [scaledUnivAlg_eq_smul_univScaleAlg s 0 h0, scaledUnivAlg_eq_smul_univScaleAlg s 1 h1,
        map_smul, univScaleAlg_univDisk1ClosedDerivAlg]
      simp [smul_smul]
  | mul u v hu hv =>
    rw [univDisk1ClosedDerivAlg_mul, map_add, map_mul, map_mul, hu, hv, scaledUnivAlg_reflect,
      map_mul, univDisk1ClosedDerivAlg_mul]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem reflectFields_univ_involution (x : UnivAlg) :
    reflectFields univOdd 0 (reflectFields univOdd 0 x) = x :=
  reflect_twice univOdd x

theorem univTDivAlg_sq_zero (x : UnivAlg) : univTDivAlg (univTDivAlg x) = 0 := by
  apply evalUnivAlg_eq_zero_of_forall; intro K
  rw [evalUnivAlg_univTDivAlg, evalUnivAlg_univTDivAlg, tDivAlg_sq_zero]

theorem univTDivAlg_reflect (x : UnivAlg) :
    reflectFields univOdd 0 (univTDivAlg x) = -univTDivAlg (reflectFields univOdd 0 x) := by
  induction x using Operator.induction univOdd with
  | c z => simp [AlgHom.commutes, univTDivAlg_scalar]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    change reflectFields univOdd 0 (univTDivAlg (univGen g)) =
      -univTDivAlg (reflectFields univOdd 0 (univGen g))
    cases g with
    | trace n =>
      rw [univTDivAlg_trace, map_zero, univGen, reflect_jet, map_smul, ← univGen,
        univTDivAlg_trace, smul_zero, neg_zero]
    | closed I k p =>
      cases k with
      | zero =>
        rw [univTDivAlg_closed_zero, map_zero, univGen, reflect_jet, map_smul, ← univGen,
          univTDivAlg_closed_zero, smul_zero, neg_zero]
      | succ k =>
        rw [univTDivAlg_closed_succ, univGen, reflect_jet, map_smul, ← univGen,
          univTDivAlg_closed_succ, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, univGen, reflect_jet, smul_smul, smul_smul, ← neg_smul]
        by_cases ha : a ∈ I
        · have h0 : insertSign a I = 0 := ite_eq_left ha
          rw [h0, mul_zero, zero_mul, neg_zero, zero_smul]
        · congr 1
          have hcard : (insert a I).card = I.card + 1 := Finset.card_insert_of_notMem ha
          simp only [fieldSign, univOdd, hcard]
          by_cases he : I.card % 2 = 0
          · have h1 : (I.card + 1) % 2 = 1 := by omega
            simp [he, h1]
          · have h0 : I.card % 2 = 1 := by omega
            have h1 : (I.card + 1) % 2 = 0 := by omega
            simp [h0, h1]
  | mul u v hu hv =>
    rw [univTDivAlg_mul, map_add, map_mul, map_mul, hu, hv, map_mul, univTDivAlg_mul,
      reflectFields_univ_involution]
    noncomm_ring
  | add u v hu hv => simp only [map_add, hu, hv, neg_add]

/-- **The leading differential** `D_{t∂} + δ + lam δ₁`: the differential of BCOV theory, the Chern–Simons differential and `lam` times the
differential of the disk. -/
def dCL_Alg (lam : ℂ) : UnivAlg →ₗ[ℂ] UnivAlg :=
  univTDivAlg + univHcsDerivAlg + lam • univDisk1ClosedDerivAlg

theorem dCL_Alg_scalar (lam : ℂ) (z : ℂ) : dCL_Alg lam (algebraMap ℂ UnivAlg z) = 0 := by
  simp [dCL_Alg, univTDivAlg_scalar, univHcsDerivAlg_scalar, univDisk1ClosedDerivAlg_scalar]

theorem dCL_Alg_mul (lam : ℂ) (x y : UnivAlg) :
    dCL_Alg lam (x * y) = dCL_Alg lam x * y + reflectFields univOdd 0 x * dCL_Alg lam y := by
  simp only [dCL_Alg, LinearMap.add_apply, LinearMap.smul_apply, univTDivAlg_mul,
    univHcsDerivAlg_mul, univDisk1ClosedDerivAlg_mul, add_mul, mul_add, smul_add,
    smul_mul_assoc, mul_smul_comm]
  abel

theorem dCL_Alg_sq_zero (lam : ℂ) (x : UnivAlg) : dCL_Alg lam (dCL_Alg lam x) = 0 := by
  simp only [dCL_Alg, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    univTDivAlg_sq_zero, univHcsDerivAlg_sq_zero, univDisk1ClosedDerivAlg_sq_zero, smul_zero,
    zero_add, add_zero]
  have h1 := univHcsDerivAlg_univTDivAlg x
  have h2 := univTDivAlg_comp_univDisk1ClosedDerivAlg x
  have h3 := univHcsDerivAlg_comp_univDisk1ClosedDerivAlg x
  have hrearr :
      univHcsDerivAlg (univTDivAlg x) + lam • univDisk1ClosedDerivAlg (univTDivAlg x) +
        (univTDivAlg (univHcsDerivAlg x) + lam • univDisk1ClosedDerivAlg (univHcsDerivAlg x)) +
        lam • (univTDivAlg (univDisk1ClosedDerivAlg x) + univHcsDerivAlg (univDisk1ClosedDerivAlg x)) =
      (univHcsDerivAlg (univTDivAlg x) + univTDivAlg (univHcsDerivAlg x)) +
        lam • (univTDivAlg (univDisk1ClosedDerivAlg x) + univDisk1ClosedDerivAlg (univTDivAlg x)) +
        lam • (univHcsDerivAlg (univDisk1ClosedDerivAlg x) + univDisk1ClosedDerivAlg (univHcsDerivAlg x)) := by
    simp only [smul_add]; abel
  rw [hrearr, h1, h2, h3, smul_zero, add_zero, add_zero]

theorem dCL_Alg_derivUniv (lam : ℂ) (a : Fin 3) (x : UnivAlg) :
    dCL_Alg lam (derivUniv a x) = derivUniv a (dCL_Alg lam x) := by
  simp only [dCL_Alg, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    univTDivAlg_derivUniv, univHcsDerivAlg_derivUniv, univDisk1ClosedDerivAlg_derivUniv]

theorem dCL_Alg_reflect (lam : ℂ) (x : UnivAlg) :
    reflectFields univOdd 0 (dCL_Alg lam x) = -dCL_Alg lam (reflectFields univOdd 0 x) := by
  simp only [dCL_Alg, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    univTDivAlg_reflect, univHcsDerivAlg_reflect, univDisk1ClosedDerivAlg_reflect,
    smul_neg, neg_add]

theorem dCL_Alg_sl3 (lam : ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1) (x : UnivAlg) :
    univSl3Alg M (dCL_Alg lam x) = dCL_Alg lam (univSl3Alg M x) := by
  simp only [dCL_Alg, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    univSl3Alg_univTDivAlg M hdet, univSl3Alg_univHcsDerivAlg M,
    univSl3Alg_univDisk1ClosedDerivAlg M hdet]

theorem dCL_Alg_scaled (lam : ℂ) (s : ℂˣ) (x : UnivAlg) :
    scaledUnivAlg s (dCL_Alg lam x) = dCL_Alg lam (scaledUnivAlg s x) := by
  simp only [dCL_Alg, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    scaledUnivAlg_univTDivAlg, scaledUnivAlg_univHcsDerivAlg,
    scaledUnivAlg_univDisk1ClosedDerivAlg]

/-- The projections, the scaling and the leading differential for elements without constant term and for local functionals. -/
def univLetterProjOp (R : ℕ) : UnivOp →ₗ[ℂ] UnivOp :=
  gradeProjOp univOdd 0 univLetterWeight R

def univLetterProjIn (R : ℕ) : UnivIn →ₗ[ℂ] UnivIn :=
  totalsUniv.mapQ totalsUniv (univLetterProjOp R) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : univLetterProjOp R (derivUnivOp a x) = derivUnivOp a (univLetterProjOp R x) := by
      apply Subtype.ext; exact univLetterProj_derivUniv R a x.val
    rw [h]; exact Submodule.mem_iSup_of_mem a ⟨univLetterProjOp R x, rfl⟩)

theorem univLetterProjIn_algToUnivIn (R : ℕ) (x : UnivAlg) (hx : constant univOdd 0 x = 0) :
    univLetterProjIn R (algToUnivIn x) = algToUnivIn (univLetterProj R x) := by
  change (totalsUniv).mkQ (univLetterProjOp R (remove univOdd 0 x)) =
    (totalsUniv).mkQ (remove univOdd 0 (univLetterProj R x))
  congr 1; apply Subtype.ext
  change univLetterProj R (remove univOdd 0 x).val = (remove univOdd 0 (univLetterProj R x)).val
  rw [remove_val, remove_val, hx, map_zero, sub_zero,
    constant_gradeProjAlg univOdd 0 univLetterWeight R x hx, map_zero, sub_zero]

def univClosedDegProjOp (nC : ℕ) : UnivOp →ₗ[ℂ] UnivOp :=
  gradeProjOp univOdd 0 univClosedDegWeight nC

def univClosedDegProjIn (nC : ℕ) : UnivIn →ₗ[ℂ] UnivIn :=
  totalsUniv.mapQ totalsUniv (univClosedDegProjOp nC) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : univClosedDegProjOp nC (derivUnivOp a x) = derivUnivOp a (univClosedDegProjOp nC x) := by
      apply Subtype.ext; exact univClosedDegProj_derivUniv nC a x.val
    rw [h]; exact Submodule.mem_iSup_of_mem a ⟨univClosedDegProjOp nC x, rfl⟩)

def univGhProjOp (g : ℤ) : UnivOp →ₗ[ℂ] UnivOp :=
  gradeProjOp univOdd 0 univGhWeight g

def univGhProjIn (g : ℤ) : UnivIn →ₗ[ℂ] UnivIn :=
  totalsUniv.mapQ totalsUniv (univGhProjOp g) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : univGhProjOp g (derivUnivOp a x) = derivUnivOp a (univGhProjOp g x) := by
      apply Subtype.ext; exact univGhProj_derivUniv g a x.val
    rw [h]; exact Submodule.mem_iSup_of_mem a ⟨univGhProjOp g x, rfl⟩)

theorem univGhProjIn_algToUnivIn (g : ℤ) (x : UnivAlg) (hx : constant univOdd 0 x = 0) :
    univGhProjIn g (algToUnivIn x) = algToUnivIn (univGhProj g x) := by
  change totalsUniv.mkQ (univGhProjOp g (remove univOdd 0 x)) =
    totalsUniv.mkQ (remove univOdd 0 (univGhProj g x))
  congr 1; apply Subtype.ext
  change univGhProj g (remove univOdd 0 x).val = (remove univOdd 0 (univGhProj g x)).val
  rw [remove_val, remove_val, hx, map_zero, sub_zero,
    constant_gradeProjAlg univOdd 0 univGhWeight g x hx, map_zero, sub_zero]

def scaledUnivOp (s : ℂˣ) : UnivOp →ₗ[ℂ] UnivOp :=
  LinearMap.codRestrict (positive univOdd 0)
    ((scaledUnivAlg s).toLinearMap.comp (positive univOdd 0).subtype)
    (fun x => by
      change constant univOdd 0 (scaledUnivAlg s x.val) = 0
      rw [constant_scaledUnivAlg]; exact x.prop)

def scaledUnivIn (s : ℂˣ) : UnivIn →ₗ[ℂ] UnivIn :=
  totalsUniv.mapQ totalsUniv (scaledUnivOp s) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : scaledUnivOp s (derivUnivOp a x) =
        ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • derivUnivOp a (scaledUnivOp s x) := by
      apply Subtype.ext; exact scaledUnivAlg_derivUniv s a x.val
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem a ⟨scaledUnivOp s x, rfl⟩))

theorem univSl3In_algToUnivIn (M : Matrix (Fin 3) (Fin 3) ℂ) (x : UnivAlg)
    (hx : constant univOdd 0 x = 0) :
    univSl3In M (algToUnivIn x) = algToUnivIn (univSl3Alg M x) := by
  change totalsUniv.mkQ (univSl3Op M (remove univOdd 0 x)) =
    totalsUniv.mkQ (remove univOdd 0 (univSl3Alg M x))
  congr 1; apply Subtype.ext
  change univSl3Alg M (remove univOdd 0 x).val = (remove univOdd 0 (univSl3Alg M x)).val
  rw [remove_val, remove_val, hx, map_zero, sub_zero, constant_univSl3Alg, hx, map_zero, sub_zero]

theorem scaledUnivIn_algToUnivIn (s : ℂˣ) (x : UnivAlg) (hx : constant univOdd 0 x = 0) :
    scaledUnivIn s (algToUnivIn x) = algToUnivIn (scaledUnivAlg s x) := by
  change totalsUniv.mkQ (scaledUnivOp s (remove univOdd 0 x)) =
    totalsUniv.mkQ (remove univOdd 0 (scaledUnivAlg s x))
  congr 1; apply Subtype.ext
  change scaledUnivAlg s (remove univOdd 0 x).val = (remove univOdd 0 (scaledUnivAlg s x)).val
  rw [remove_val, remove_val, hx, map_zero, sub_zero, constant_scaledUnivAlg, hx, map_zero, sub_zero]

theorem scaledUnivIn_eq_smul_univScaleIn (s : ℂˣ) (nC : ℕ) {u : UnivIn}
    (hu : univClosedDegProjIn nC u = u) :
    scaledUnivIn s u = ((s ^ (-3 * (nC : ℤ)) : ℂˣ) : ℂ) • univScaleIn s u := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective u
  rw [← hu]
  change totalsUniv.mkQ (scaledUnivOp s (univClosedDegProjOp nC y)) =
    ((s ^ (-3 * (nC : ℤ)) : ℂˣ) : ℂ) • totalsUniv.mkQ (univScaleOp s (univClosedDegProjOp nC y))
  rw [← map_smul]; congr 1; apply Subtype.ext
  exact scaledUnivAlg_eq_smul_univScaleAlg s nC (gradeProjAlg_idempotent _ _ _ nC y.val)

def dCL_In (lam : ℂ) : UnivIn →ₗ[ℂ] UnivIn :=
  univTDivIn + univHcsDerivIn + lam • univDisk1ClosedDerivIn

theorem dCL_In_algToUnivIn (lam : ℂ) (x : UnivAlg) :
    dCL_In lam (algToUnivIn x) = algToUnivIn (dCL_Alg lam x) := by
  have h1 : ∀ (D : UnivAlg →ₗ[ℂ] UnivAlg) (DOp : UnivOp →ₗ[ℂ] UnivOp) (DIn : UnivIn →ₗ[ℂ] UnivIn),
      (∀ u : UnivOp, (DOp u).val = D u.val) →
      (∀ u : UnivOp, DIn (totalsUniv.mkQ u) = totalsUniv.mkQ (DOp u)) →
      D (algebraMap ℂ UnivAlg (constant univOdd 0 x)) = 0 →
      constant univOdd 0 (D x) = 0 →
      DIn (algToUnivIn x) = algToUnivIn (D x) := by
    intro D DOp DIn hval hq hsc hc
    change DIn (totalsUniv.mkQ (remove univOdd 0 x)) = totalsUniv.mkQ (remove univOdd 0 (D x))
    rw [hq]; congr 1; apply Subtype.ext
    rw [hval, remove_val, remove_val, map_sub, hsc, sub_zero, hc, map_zero, sub_zero]
  simp only [dCL_In, dCL_Alg, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [h1 univTDivAlg univTDivOp univTDivIn (fun _ => rfl) (fun _ => rfl)
        (univTDivAlg_scalar _) (constant_univTDivAlg _),
      h1 univHcsDerivAlg univHcsDerivOp univHcsDerivIn (fun _ => rfl) (fun _ => rfl)
        (univHcsDerivAlg_scalar _) (univHcsDerivAlg_constant _),
      h1 univDisk1ClosedDerivAlg univDisk1ClosedDerivOp univDisk1ClosedDerivIn
        (fun _ => rfl) (fun _ => rfl)
        (univDisk1ClosedDerivAlg_scalar _) (constant_univDisk1ClosedDerivAlg _)]

end BCOV
end

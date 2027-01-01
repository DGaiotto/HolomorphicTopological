module

public import HTProof.Fields.MonomialBasis

/-!
# Gradings by weights of the letters

Layer F. Let `w` be a function which gives a weight to each letter. Then `gradeProjAlg odd H w d` is the projection to the terms of the weight `d`.
The sum of these projections is the identity (`gradeProjAlg_sum_eq`), and the weights of the factors of a product add up
(`gradeProjAlg_mul_homog`). If the weights do not depend on the derivatives, then the projections commute with the derivatives
(`gradeProjAlg_deriv_of_labelOnly`), and they are also defined on local functionals (`gradeProjIn`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator

open scoped Classical

section SuperSymAlgebra

variable {ι : Type} (odd : ι → Bool) (H : ℕ)

/-! ### Gradings -/

section AdditiveGrading

variable {M : Type} [AddCommMonoid M]

/-- The weight of a monomial. -/
def monoWeight (w : Jet ι H → M) (m : SuperMono odd H) : M :=
  m.1.sum (fun j k => k • w j.1) + ∑ j ∈ m.2, w j.1

theorem monoWeight_zero (w : Jet ι H → M) : monoWeight odd H w (0, ∅) = 0 := by
  simp [monoWeight]

theorem monoWeight_add {w : Jet ι H → M} {m₁ m₂ : SuperMono odd H} (hd : Disjoint m₁.2 m₂.2) :
    monoWeight odd H w (m₁.1 + m₂.1, m₁.2 ∪ m₂.2) =
      monoWeight odd H w m₁ + monoWeight odd H w m₂ := by
  unfold monoWeight
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul]),
    Finset.sum_union hd]
  abel

/-- The projection to the monomials of the weight `d`. -/
def gradeProjSuperSym (w : Jet ι H → M) (d : M) : SuperSym odd H →ₗ[ℂ] SuperSym odd H where
  toFun x := ⟨x.toFinsupp.filter fun m => monoWeight odd H w m = d⟩
  map_add' x y := by
    ext m
    simp only [SuperSym.toFinsupp_add, Finsupp.filter_apply, Finsupp.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext m
    simp only [SuperSym.toFinsupp_smul, Finsupp.filter_apply, Finsupp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> simp

/-- **The projection to the terms of the weight** `d`. -/
def gradeProjAlg (w : Jet ι H → M) (d : M) : Alg odd H →ₗ[ℂ] Alg odd H :=
  (superSymToAlg odd H).comp ((gradeProjSuperSym odd H w d).comp (algToSuperSym odd H).toLinearMap)

theorem gradeProjAlg_monoToAlg (w : Jet ι H → M) (d : M) (m : SuperMono odd H) :
    gradeProjAlg odd H w d (monoToAlg odd H m) =
      if monoWeight odd H w m = d then monoToAlg odd H m else 0 := by
  unfold gradeProjAlg
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, algToSuperSym_monoToAlg]
  have hfilt : gradeProjSuperSym odd H w d (SuperSym.single odd H m 1) =
      if monoWeight odd H w m = d then SuperSym.single odd H m 1 else 0 := by
    by_cases h : monoWeight odd H w m = d
    · simp only [h, ↓reduceIte]
      ext m'
      simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, SuperSym.toFinsupp_single,
        Finsupp.filter_apply, Finsupp.single_apply]
      by_cases hm : m = m'
      · subst hm; simp [h]
      · simp [hm]
    · simp only [h, ↓reduceIte]
      ext m'
      simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, SuperSym.toFinsupp_single,
        Finsupp.filter_apply, Finsupp.single_apply, SuperSym.toFinsupp_zero, Finsupp.zero_apply]
      by_cases hm : m = m'
      · subst hm; simp [h]
      · simp [hm]
  rw [hfilt]
  split_ifs with h
  · exact (superSymToAlg_single odd H m 1).trans (one_smul _ _)
  · exact map_zero _

theorem gradeProjAlg_idempotent (w : Jet ι H → M) (d : M) (x : Alg odd H) :
    gradeProjAlg odd H w d (gradeProjAlg odd H w d x) = gradeProjAlg odd H w d x := by
  unfold gradeProjAlg
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, algToSuperSym_superSymToAlg]
  congr 1
  ext m
  simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]
  split_ifs <;> rfl

theorem gradeProjAlg_of_ne (w : Jet ι H → M) {d₁ d₂ : M} (hne : d₁ ≠ d₂) (x : Alg odd H) :
    gradeProjAlg odd H w d₁ (gradeProjAlg odd H w d₂ x) = 0 := by
  unfold gradeProjAlg
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, algToSuperSym_superSymToAlg]
  have h0 : gradeProjSuperSym odd H w d₁ (gradeProjSuperSym odd H w d₂ (algToSuperSym odd H x)) = 0 := by
    ext m
    simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
      SuperSym.toFinsupp_zero, Finsupp.zero_apply]
    split_ifs with h1 h2
    · exact (hne (h1.symm.trans h2)).elim
    · rfl
    · rfl
  rw [h0, map_zero]

/-- The sum of the projections is the identity. -/
theorem gradeProjAlg_sum_eq (w : Jet ι H → M) (x : Alg odd H) :
    ∑ d ∈ (algToSuperSym odd H x).toFinsupp.support.image (monoWeight odd H w),
      gradeProjAlg odd H w d x = x := by
  let y := algToSuperSym odd H x
  have hsum_toF : ∀ (s : Finset M) (f : M → SuperSym odd H),
      (∑ d ∈ s, f d).toFinsupp = ∑ d ∈ s, (f d).toFinsupp := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SuperSym.toFinsupp_add, ih]
  have hy : ∑ d ∈ y.toFinsupp.support.image (monoWeight odd H w), gradeProjSuperSym odd H w d y = y := by
    ext m
    rw [hsum_toF, Finsupp.finsetSum_apply]
    by_cases hm : m ∈ y.toFinsupp.support
    · have hmem : monoWeight odd H w m ∈ y.toFinsupp.support.image (monoWeight odd H w) :=
        Finset.mem_image_of_mem _ hm
      rw [Finset.sum_eq_single (monoWeight odd H w m)]
      · simp [gradeProjSuperSym]
      · intro d _ hd
        simp [gradeProjSuperSym, Ne.symm hd]
      · intro h; exact (h hmem).elim
    · have h0 : y.toFinsupp m = 0 := Finsupp.notMem_support_iff.mp hm
      rw [h0]
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [gradeProjSuperSym, Finsupp.filter_apply, h0]
  have hmap := congrArg (superSymToAlg odd H) hy
  rw [map_sum, superSymToAlg_algToSuperSym] at hmap
  exact hmap

/-- The constant term of the projection. -/
theorem constant_gradeProjAlg (w : Jet ι H → M) (d : M) (x : Alg odd H)
    (hx : constant odd H x = 0) :
    constant odd H (gradeProjAlg odd H w d x) = 0 := by
  have hconst_mono : ∀ m : SuperMono odd H,
      constant odd H (monoToAlg odd H m) = if m = (0, ∅) then 1 else 0 := by
    intro ⟨e, s⟩
    let _ := evenJetLinearOrder odd H
    let _ := oddJetLinearOrder odd H
    unfold monoToAlg evenAlgProd
    rw [map_mul]
    by_cases he : e = 0
    · subst he
      simp only [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, map_one,
        one_mul]
      by_cases hs : s = ∅
      · subst hs; simp
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have hmem : a ∈ (s.sort (· ≤ ·)) := (Finset.mem_sort _).mpr ha
        have hprod0 : constant odd H (((s.sort (· ≤ ·)).map fun j => jet odd j.1.1 j.1.2).prod) = 0 := by
          rw [map_list_prod]
          refine List.prod_eq_zero ?_
          rw [List.mem_map]
          exact ⟨jet odd a.1.1 a.1.2, List.mem_map.mpr ⟨a, hmem, rfl⟩, constant_jet odd a.1.1 a.1.2⟩
        have hne : ((0 : EvenJet odd H →₀ ℕ), s) ≠ (0, ∅) := fun h => hs (congrArg Prod.snd h)
        simp only [hprod0, hne, ↓reduceIte]
    · obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr he
      have hk : e a ≠ 0 := Finsupp.mem_support_iff.mp ha
      have hmem : a ∈ e.support.sort (· ≤ ·) := (Finset.mem_sort _).mpr ha
      have hprod0 : constant odd H
          (((e.support.sort (· ≤ ·)).map fun j => jet odd j.1.1 j.1.2 ^ (e j)).prod) = 0 := by
        rw [map_list_prod]
        refine List.prod_eq_zero ?_
        rw [List.mem_map]
        refine ⟨jet odd a.1.1 a.1.2 ^ (e a), List.mem_map.mpr ⟨a, hmem, rfl⟩, ?_⟩
        rw [map_pow, constant_jet, zero_pow hk]
      have hne : (e, s) ≠ (0, ∅) := fun h => he (congrArg Prod.fst h)
      simp only [hprod0, zero_mul, hne, ↓reduceIte]
  have hconst_eval : ∀ z : SuperSym odd H,
      constant odd H (superSymToAlg odd H z) = z.toFinsupp (0, ∅) := by
    intro z
    induction z using SuperSym.induction_linear odd H with
    | h0 => simp
    | hadd a b ha hb => rw [map_add, map_add, ha, hb, SuperSym.toFinsupp_add, Finsupp.add_apply]
    | hsingle m c =>
      rw [superSymToAlg_single, map_smul, hconst_mono, smul_eq_mul, SuperSym.toFinsupp_single,
        Finsupp.single_apply]
      by_cases hm : m = (0, ∅)
      · subst hm; simp
      · simp [hm]
  have hx0 : (algToSuperSym odd H x).toFinsupp (0, ∅) = 0 := by
    rw [← hconst_eval, superSymToAlg_algToSuperSym, hx]
  unfold gradeProjAlg
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [hconst_eval]
  simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply, hx0,
    ite_self]

/-- The projection for elements without constant term. -/
def gradeProjOp (w : Jet ι H → M) (d : M) : Op odd H →ₗ[ℂ] Op odd H :=
  LinearMap.codRestrict (positive odd H)
    ((gradeProjAlg odd H w d).comp (positive odd H).subtype)
    (fun x => constant_gradeProjAlg odd H w d x.val x.prop)

/-- The product of elements of the weights `d₁` and `d₂` has the weight `d₁ + d₂`. -/
theorem gradeProjAlg_mul_homog (w : Jet ι H → M) {u v : Alg odd H} {d₁ d₂ : M}
    (hu : gradeProjAlg odd H w d₁ u = u) (hv : gradeProjAlg odd H w d₂ v = v) :
    gradeProjAlg odd H w (d₁ + d₂) (u * v) = u * v := by
  have hu' : ∀ m ∈ (algToSuperSym odd H u).toFinsupp.support, monoWeight odd H w m = d₁ := by
    intro m hm
    have hcoef := congrArg (fun z => (algToSuperSym odd H z).toFinsupp m) hu
    simp only [gradeProjAlg, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      algToSuperSym_superSymToAlg, gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.filter_apply] at hcoef
    by_contra hne
    simp only [hne, ↓reduceIte] at hcoef
    exact Finsupp.mem_support_iff.mp hm hcoef.symm
  have hv' : ∀ m ∈ (algToSuperSym odd H v).toFinsupp.support, monoWeight odd H w m = d₂ := by
    intro m hm
    have hcoef := congrArg (fun z => (algToSuperSym odd H z).toFinsupp m) hv
    simp only [gradeProjAlg, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      algToSuperSym_superSymToAlg, gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.filter_apply] at hcoef
    by_contra hne
    simp only [hne, ↓reduceIte] at hcoef
    exact Finsupp.mem_support_iff.mp hm hcoef.symm
  have hsum_toF : ∀ {α : Type} (s : Finset α) (f : α → SuperSym odd H),
      (∑ x ∈ s, f x).toFinsupp = ∑ x ∈ s, (f x).toFinsupp := by
    intro α s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SuperSym.toFinsupp_add, ih]
  apply algToSuperSym_injective odd H
  unfold gradeProjAlg
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, algToSuperSym_superSymToAlg, map_mul]
  ext m
  simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]
  split_ifs with hm
  · rfl
  · symm
    change (SuperSym.mul odd H (algToSuperSym odd H u) (algToSuperSym odd H v)).toFinsupp m = 0
    unfold SuperSym.mul
    rw [Finsupp.sum, hsum_toF, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun m₁ hm₁ => ?_
    rw [Finsupp.sum, hsum_toF, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
    simp only [SuperSym.toFinsupp_smul, Finsupp.smul_apply, smul_eq_mul, SuperSym.monoMul]
    split_ifs with hd
    · simp only [SuperSym.toFinsupp_single, Finsupp.single_apply]
      split_ifs with heq
      · exfalso; apply hm; rw [← heq, monoWeight_add odd H hd, hu' m₁ hm₁, hv' m₂ hm₂]
      · simp
    · simp

theorem gradeProjAlg_jet (w : Jet ι H → M) (i : ι) (p : Fin H → ℕ) :
    gradeProjAlg odd H w (w (i, p)) (jet odd i p) = jet odd i p := by
  apply algToSuperSym_injective odd H
  unfold gradeProjAlg
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, algToSuperSym_superSymToAlg,
    algToSuperSym_jet]
  unfold SuperSym.genJet
  split_ifs with hi
  · ext m
    simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
      SuperSym.toFinsupp_single, Finsupp.single_apply]
    by_cases h2 : ((0 : EvenJet odd H →₀ ℕ), ({⟨(i, p), hi⟩} : Finset (OddJet odd H))) = m
    · subst h2; simp [monoWeight]
    · simp [h2]
  · ext m
    simp only [gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply,
      SuperSym.toFinsupp_single, Finsupp.single_apply]
    by_cases h2 : (Finsupp.single (⟨(i, p), Bool.eq_false_iff.mpr hi⟩ : EvenJet odd H) 1,
        (∅ : Finset (OddJet odd H))) = m
    · subst h2; simp [monoWeight]
    · simp [h2]

theorem gradeProjAlg_one (w : Jet ι H → M) :
    gradeProjAlg odd H w 0 (1 : Alg odd H) = 1 := by
  have h1 := gradeProjAlg_monoToAlg odd H w 0 (0, ∅)
  simp only [monoWeight_zero, ↓reduceIte] at h1
  simpa [monoToAlg, evenAlgProd] using h1

private theorem list_map_sum_toFinset {α : Type} (L : List α) (hnd : L.Nodup) (f : α → M) :
    (L.map f).sum = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hl⟩
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using ha), ih hl]

/-- If the weights do not depend on the derivatives, then the projections commute with the derivatives. -/
theorem gradeProjAlg_deriv_of_labelOnly (w₀ : ι → M) (d : M) (a : Fin H) (x : Alg odd H) :
    gradeProjAlg odd H (fun j => w₀ j.1) d ((derivatives odd H).D a x) =
      (derivatives odd H).D a (gradeProjAlg odd H (fun j => w₀ j.1) d x) := by
  let w : Jet ι H → M := fun j => w₀ j.1
  have hpres : ∀ (d' : M) (y : Alg odd H),
      gradeProjAlg odd H w d' y = y →
      gradeProjAlg odd H w d' ((derivatives odd H).D a y) = (derivatives odd H).D a y := by
    intro d' y hy
    have hD_mono : ∀ m : SuperMono odd H,
        gradeProjAlg odd H w (monoWeight odd H w m) ((derivatives odd H).D a (monoToAlg odd H m)) =
          (derivatives odd H).D a (monoToAlg odd H m) := by
      intro ⟨e, s⟩
      let _ := evenJetLinearOrder odd H
      let _ := oddJetLinearOrder odd H
      have hpow : ∀ (j : EvenJet odd H) (n : ℕ),
          gradeProjAlg odd H w (n • w j.1) (jet odd j.1.1 j.1.2 ^ n) = jet odd j.1.1 j.1.2 ^ n ∧
          gradeProjAlg odd H w (n • w j.1) ((derivatives odd H).D a (jet odd j.1.1 j.1.2 ^ n)) =
            (derivatives odd H).D a (jet odd j.1.1 j.1.2 ^ n) := by
        intro j n
        induction n with
        | zero =>
          simp only [zero_smul, pow_zero]
          exact ⟨gradeProjAlg_one odd H w, by
            rw [show (1 : Alg odd H) = algebraMap ℂ _ 1 from (map_one _).symm,
              derivative_scalar, map_zero]⟩
        | succ n ihn =>
          rw [add_smul, one_smul, pow_succ]
          refine ⟨gradeProjAlg_mul_homog odd H w ihn.1 (gradeProjAlg_jet odd H w j.1.1 j.1.2), ?_⟩
          have hjet_d : gradeProjAlg odd H w (w j.1)
              (jet odd j.1.1 (j.1.2 + Pi.single a 1)) = jet odd j.1.1 (j.1.2 + Pi.single a 1) :=
            gradeProjAlg_jet odd H w j.1.1 (j.1.2 + Pi.single a 1)
          rw [Derivatives.leibniz, map_add, step,
            gradeProjAlg_mul_homog odd H w ihn.2 (gradeProjAlg_jet odd H w j.1.1 j.1.2),
            gradeProjAlg_mul_homog odd H w ihn.1 hjet_d]
      have hD_even_list : ∀ L : List (EvenJet odd H),
          gradeProjAlg odd H w (L.map fun j => (e j) • w j.1).sum
            ((L.map fun j => jet odd j.1.1 j.1.2 ^ (e j)).prod) =
            (L.map fun j => jet odd j.1.1 j.1.2 ^ (e j)).prod ∧
          gradeProjAlg odd H w (L.map fun j => (e j) • w j.1).sum
            ((derivatives odd H).D a ((L.map fun j => jet odd j.1.1 j.1.2 ^ (e j)).prod)) =
            (derivatives odd H).D a ((L.map fun j => jet odd j.1.1 j.1.2 ^ (e j)).prod) := by
        intro L
        induction L with
        | nil =>
          simp only [List.map_nil, List.sum_nil, List.prod_nil]
          exact ⟨gradeProjAlg_one odd H w, by
            rw [show (1 : Alg odd H) = algebraMap ℂ _ 1 from (map_one _).symm,
              derivative_scalar, map_zero]⟩
        | cons b l ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
          refine ⟨gradeProjAlg_mul_homog odd H w (hpow b (e b)).1 ih.1, ?_⟩
          rw [Derivatives.leibniz, map_add,
            gradeProjAlg_mul_homog odd H w (hpow b (e b)).2 ih.1,
            gradeProjAlg_mul_homog odd H w (hpow b (e b)).1 ih.2]
      have hD_odd_list : ∀ L : List (OddJet odd H),
          gradeProjAlg odd H w (L.map fun j => w j.1).sum
            ((L.map fun j => jet odd j.1.1 j.1.2).prod) =
            (L.map fun j => jet odd j.1.1 j.1.2).prod ∧
          gradeProjAlg odd H w (L.map fun j => w j.1).sum
            ((derivatives odd H).D a ((L.map fun j => jet odd j.1.1 j.1.2).prod)) =
            (derivatives odd H).D a ((L.map fun j => jet odd j.1.1 j.1.2).prod) := by
        intro L
        induction L with
        | nil =>
          simp only [List.map_nil, List.sum_nil, List.prod_nil]
          exact ⟨gradeProjAlg_one odd H w, by
            rw [show (1 : Alg odd H) = algebraMap ℂ _ 1 from (map_one _).symm,
              derivative_scalar, map_zero]⟩
        | cons b l ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
          refine ⟨gradeProjAlg_mul_homog odd H w (gradeProjAlg_jet odd H w b.1.1 b.1.2) ih.1, ?_⟩
          have hjet_d : gradeProjAlg odd H w (w b.1)
              (jet odd b.1.1 (b.1.2 + Pi.single a 1)) = jet odd b.1.1 (b.1.2 + Pi.single a 1) :=
            gradeProjAlg_jet odd H w b.1.1 (b.1.2 + Pi.single a 1)
          rw [Derivatives.leibniz, map_add, step,
            gradeProjAlg_mul_homog odd H w hjet_d ih.1,
            gradeProjAlg_mul_homog odd H w (gradeProjAlg_jet odd H w b.1.1 b.1.2) ih.2]
      have hsum_e : ((e.support.sort (· ≤ ·)).map fun j => (e j) • w j.1).sum =
          e.sum fun j k => k • w j.1 := by
        rw [list_map_sum_toFinset _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq, Finsupp.sum]
      have hsum_s : ((s.sort (· ≤ ·)).map fun j => w j.1).sum = ∑ j ∈ s, w j.1 := by
        rw [list_map_sum_toFinset _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq]
      unfold monoToAlg evenAlgProd monoWeight
      rw [Derivatives.leibniz, map_add, ← hsum_e, ← hsum_s,
        gradeProjAlg_mul_homog odd H w (hD_even_list (e.support.sort (· ≤ ·))).2
          (hD_odd_list (s.sort (· ≤ ·))).1,
        gradeProjAlg_mul_homog odd H w (hD_even_list (e.support.sort (· ≤ ·))).1
          (hD_odd_list (s.sort (· ≤ ·))).2]
    have hy_sum : y = ∑ m ∈ (algToSuperSym odd H y).toFinsupp.support,
        ((algToSuperSym odd H y).toFinsupp m) • monoToAlg odd H m := by
      have hinv := (superSymToAlg_algToSuperSym odd H y).symm
      simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
    have hsupp : ∀ m ∈ (algToSuperSym odd H y).toFinsupp.support, monoWeight odd H w m = d' := by
      intro m hm
      have hcoef := congrArg (fun z => (algToSuperSym odd H z).toFinsupp m) hy
      simp only [gradeProjAlg, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        algToSuperSym_superSymToAlg, gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.filter_apply] at hcoef
      by_contra hne
      simp only [hne, ↓reduceIte] at hcoef
      exact Finsupp.mem_support_iff.mp hm hcoef.symm
    conv_lhs => rw [hy_sum]
    conv_rhs => rw [hy_sum]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← hsupp m hm, hD_mono m]
  conv_lhs => rw [← gradeProjAlg_sum_eq odd H w x]
  rw [map_sum, map_sum]
  by_cases hmem : d ∈ (algToSuperSym odd H x).toFinsupp.support.image (monoWeight odd H w)
  · rw [Finset.sum_eq_single d]
    · exact hpres d _ (gradeProjAlg_idempotent odd H w d x)
    · intro d' _ hd'
      rw [← hpres d' _ (gradeProjAlg_idempotent odd H w d' x),
        gradeProjAlg_of_ne odd H w (Ne.symm hd')]
    · intro h; exact (h hmem).elim
  · have hzero : gradeProjAlg odd H w d x = 0 := by
      apply algToSuperSym_injective odd H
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
    rw [← hpres d' _ (gradeProjAlg_idempotent odd H w d' x), gradeProjAlg_of_ne odd H w hne]

/-- The projection for local functionals, if the weights do not depend on the derivatives. -/
def gradeProjIn (w₀ : ι → M) (d : M) : In odd H →ₗ[ℂ] In odd H :=
  (totalsOp odd H).mapQ (totalsOp odd H) (gradeProjOp odd H (fun j => w₀ j.1) d) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : gradeProjOp odd H (fun j => w₀ j.1) d (partialOp odd a x) =
        partialOp odd a (gradeProjOp odd H (fun j => w₀ j.1) d x) := by
      apply Subtype.ext
      exact gradeProjAlg_deriv_of_labelOnly odd H w₀ d a x.val
    rw [h]
    exact Submodule.mem_iSup_of_mem a ⟨gradeProjOp odd H (fun j => w₀ j.1) d x, rfl⟩)

theorem gradeProjIn_mkQ_remove (w₀ : ι → M) (d : M) (x : Alg odd H) :
    gradeProjIn odd H w₀ d ((totalsOp odd H).mkQ (remove odd H x)) =
      (totalsOp odd H).mkQ (remove odd H (gradeProjAlg odd H (fun j => w₀ j.1) d x)) := by
  change (totalsOp odd H).mkQ (gradeProjOp odd H (fun j => w₀ j.1) d (remove odd H x)) = _
  congr 1
  apply Subtype.ext
  change gradeProjAlg odd H (fun j => w₀ j.1) d (remove odd H x).val =
    (remove odd H (gradeProjAlg odd H (fun j => w₀ j.1) d x)).val
  rw [remove_val, remove_val, map_sub]
  have h1 : gradeProjAlg odd H (fun j => w₀ j.1) d (algebraMap ℂ _ (constant odd H x)) =
      if (0 : M) = d then algebraMap ℂ _ (constant odd H x) else 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    have h0 := gradeProjAlg_monoToAlg odd H (fun j => w₀ j.1) d (0, ∅)
    simp only [monoWeight_zero] at h0
    have hm1 : monoToAlg odd H (0, ∅) = 1 := by simp [monoToAlg, evenAlgProd]
    rw [hm1] at h0
    rw [h0]
    split_ifs <;> simp
  have h2 : constant odd H (gradeProjAlg odd H (fun j => w₀ j.1) d x) =
      if (0 : M) = d then constant odd H x else 0 := by
    have hsplit : x = (remove odd H x).val + algebraMap ℂ _ (constant odd H x) := by
      rw [remove_val]; abel
    conv_lhs => rw [hsplit, map_add, map_add,
      constant_gradeProjAlg odd H (fun j => w₀ j.1) d (remove odd H x).val (remove odd H x).prop,
      zero_add, h1]
    split_ifs <;> simp
  rw [h1, h2]
  split_ifs <;> simp

theorem gradeProjIn_idempotent (w₀ : ι → M) (d : M) (x : In odd H) :
    gradeProjIn odd H w₀ d (gradeProjIn odd H w₀ d x) = gradeProjIn odd H w₀ d x := by
  obtain ⟨y, rfl⟩ := (totalsOp odd H).mkQ_surjective x
  have hcy : constant odd H y.val = 0 := y.prop
  have hy : (totalsOp odd H).mkQ y = (totalsOp odd H).mkQ (remove odd H y.val) := by
    congr 1; apply Subtype.ext; rw [remove_val, hcy, map_zero, sub_zero]
  rw [hy, gradeProjIn_mkQ_remove, gradeProjIn_mkQ_remove, gradeProjAlg_idempotent]

theorem gradeProjIn_of_ne (w₀ : ι → M) {d₁ d₂ : M} (hne : d₁ ≠ d₂) (x : In odd H) :
    gradeProjIn odd H w₀ d₁ (gradeProjIn odd H w₀ d₂ x) = 0 := by
  obtain ⟨y, rfl⟩ := (totalsOp odd H).mkQ_surjective x
  have hcy : constant odd H y.val = 0 := y.prop
  have hy : (totalsOp odd H).mkQ y = (totalsOp odd H).mkQ (remove odd H y.val) := by
    congr 1; apply Subtype.ext; rw [remove_val, hcy, map_zero, sub_zero]
  rw [hy, gradeProjIn_mkQ_remove, gradeProjIn_mkQ_remove, gradeProjAlg_of_ne odd H _ hne,
    map_zero, map_zero]

/-- The sum of the projections is the identity on local functionals. -/
theorem gradeProjIn_sum_eq (w₀ : ι → M) (x : In odd H) :
    ∃ s : Finset M, ∑ d ∈ s, gradeProjIn odd H w₀ d x = x := by
  obtain ⟨y, rfl⟩ := (totalsOp odd H).mkQ_surjective x
  have hcy : constant odd H y.val = 0 := y.prop
  have hy : (totalsOp odd H).mkQ y = (totalsOp odd H).mkQ (remove odd H y.val) := by
    congr 1; apply Subtype.ext; rw [remove_val, hcy, map_zero, sub_zero]
  refine ⟨(algToSuperSym odd H y.val).toFinsupp.support.image (monoWeight odd H (fun j => w₀ j.1)),
    ?_⟩
  rw [hy]
  simp_rw [gradeProjIn_mkQ_remove]
  rw [← map_sum, ← map_sum, gradeProjAlg_sum_eq]

end AdditiveGrading

end SuperSymAlgebra

end HTProof.Pairing
end

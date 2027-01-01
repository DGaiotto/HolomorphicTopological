module

public import BCOV.MultiTrace
public import BCOV.UniversalGradings

/-!
# Gradings of multi-trace monomials

A multi-trace monomial is an eigenvector of the projections to a given number of open letters, of
closed letters, and of closed letters and traces together, and to a given ghost number. Each
projection fixes the monomials with this number and kills the others (`monoIn_openDeg`,
`monoIn_closedDeg`, `monoIn_letters`, `monoIn_gh`). The monomials without empty traces span the
universal local functionals (`monoIn_span`). It follows that

* two linear maps on local functionals agree if they agree on monomials (`univIn_ext`);
* a functional fixed by the four projections is a combination of monomials with these numbers
  (`mem_typeSpan_of_proj`);
* the projections commute with each other.

In the names of `univLetterProjIn` and of the lemmas about it, a letter is a closed letter or a
trace. The letters of `Mono.letters` are the open and the closed ones.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Monomials in the universal algebra are homogeneous -/

private theorem univMono_homog {M α : Type} [AddCommMonoid M] (w : Jet UnivGen 0 → M)
    (q : α → DIdx) (φ : Fac α → M)
    (h : ∀ f, gradeProjAlg univOdd 0 w (φ f) (univFac q f) = univFac q f) (L : Mono α) :
    gradeProjAlg univOdd 0 w (List.map φ L).sum (univMono q L) = univMono q L := by
  induction L with
  | nil => exact gradeProjAlg_one univOdd 0 w
  | cons f L ih =>
    rw [univMono_cons, List.map_cons, List.sum_cons]
    exact gradeProjAlg_mul_homog univOdd 0 w (h f) ih

private theorem univOpenDegProj_trace (w : List DIdx) :
    univOpenDegProj w.length (univTrace w) = univTrace w := by
  unfold univTrace
  cases h : wordToNecklace w with
  | none => exact map_zero _
  | some cn =>
    obtain ⟨k, hrot, -⟩ := (wordToNecklace_eq_some_iff w cn.1 cn.2).mp h
    have hlen : cn.2.word.length = w.length := by rw [← hrot, List.length_rotate]
    rw [map_smul]
    congr 1
    simpa [univOpenDegProj, univOpenDegWeight, hlen] using
      gradeProjAlg_univGen univOpenDegWeight (.trace cn.2)

private theorem univOpenDegProj_univFac {α : Type} (q : α → DIdx) (f : Fac α) :
    univOpenDegProj f.nO (univFac q f) = univFac q f := by
  cases f with
  | closed I k x => exact gradeProjAlg_univGen univOpenDegWeight (.closed I k (q x))
  | trace w =>
    have h := univOpenDegProj_trace (w.map q)
    rw [List.length_map] at h
    exact h

theorem univOpenDegProj_univMono {α : Type} (q : α → DIdx) (L : Mono α) :
    univOpenDegProj L.nO (univMono q L) = univMono q L :=
  univMono_homog univOpenDegWeight q Fac.nO (univOpenDegProj_univFac q) L

theorem univClosedDegProj_univMono {α : Type} (q : α → DIdx) (L : Mono α) :
    univClosedDegProj L.nC (univMono q L) = univMono q L :=
  univMono_homog univClosedDegWeight q Fac.nC (fun f => by
    cases f with
    | closed I k x => exact gradeProjAlg_univGen univClosedDegWeight (.closed I k (q x))
    | trace w => exact univClosedDegProj_univTrace (w.map q)) L

/-- Every factor of a monomial is one closed letter or one trace. -/
theorem Mono.nC_add_nH {α : Type} (L : Mono α) : L.nC + L.nH = L.length := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    have h1 : f.nC + f.nH = 1 := by cases f <;> rfl
    simp only [Mono.nC, Mono.nH, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem univLetterProj_univMono {α : Type} (q : α → DIdx) (L : Mono α) :
    univLetterProj (L.nC + L.nH) (univMono q L) = univMono q L := by
  have h := univMono_homog univLetterWeight q (fun _ => 1) (fun f => by
    cases f with
    | closed I k x => exact gradeProjAlg_univGen univLetterWeight (.closed I k (q x))
    | trace w => exact univLetterProj_univTrace (w.map q)) L
  rwa [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, ← Mono.nC_add_nH] at h

theorem univGhProj_univMono {α : Type} (q : α → DIdx) (L : Mono α) :
    univGhProj L.gh (univMono q L) = univMono q L :=
  univMono_homog univGhWeight q Fac.gh (fun f => by
    cases f with
    | closed I k x => exact gradeProjAlg_univGen univGhWeight (.closed I k (q x))
    | trace w =>
      have h := univGhProj_univTrace (w.map q)
      rw [List.length_map] at h
      exact h) L

theorem constant_univTrace (w : List DIdx) : constant univOdd 0 (univTrace w) = 0 := by
  rw [← constant_evalUnivAlg 0, evalUnivAlg_univTrace, evalTraceAlgFun_constant]

private theorem constant_univFac {α : Type} (q : α → DIdx) (f : Fac α) :
    constant univOdd 0 (univFac q f) = 0 := by
  cases f with
  | closed I k x => exact constant_jet univOdd _ _
  | trace w => exact constant_univTrace (w.map q)

private theorem constant_univMono {α : Type} (q : α → DIdx) {L : Mono α} (h : L ≠ []) :
    constant univOdd 0 (univMono q L) = 0 := by
  cases L with
  | nil => exact absurd rfl h
  | cons f L => rw [univMono_cons, map_mul, constant_univFac, zero_mul]

/-- The local functional of the empty monomial is zero: constants are dropped. -/
theorem monoIn_nil : monoIn [] = 0 := by
  have h : remove univOdd 0 (univMono id ([] : Mono DIdx)) = 0 := by
    apply Subtype.ext
    rw [remove_val]
    simp [univMono]
  change totalsUniv.mkQ (remove univOdd 0 (univMono id ([] : Mono DIdx))) = 0
  rw [h, map_zero]

/-! ### Monomials as local functionals are homogeneous -/

theorem univClosedDegProjIn_algToUnivIn (c : ℕ) (x : UnivAlg)
    (hx : constant univOdd 0 x = 0) :
    univClosedDegProjIn c (algToUnivIn x) = algToUnivIn (univClosedDegProj c x) := by
  change totalsUniv.mkQ (univClosedDegProjOp c (remove univOdd 0 x)) =
    totalsUniv.mkQ (remove univOdd 0 (univClosedDegProj c x))
  congr 1; apply Subtype.ext
  change univClosedDegProj c (remove univOdd 0 x).val =
    (remove univOdd 0 (univClosedDegProj c x)).val
  rw [remove_val, remove_val, hx, map_zero, sub_zero,
    constant_gradeProjAlg univOdd 0 univClosedDegWeight c x hx, map_zero, sub_zero]

private theorem monoIn_proj {M : Type} [AddCommMonoid M] [DecidableEq M] (w : Jet UnivGen 0 → M)
    {P : M → UnivIn →ₗ[ℂ] UnivIn}
    (hP : ∀ (d : M) (x : UnivAlg), constant univOdd 0 x = 0 →
      P d (algToUnivIn x) = algToUnivIn (gradeProjAlg univOdd 0 w d x)) {L : Mono DIdx} {d : M}
    (hd : gradeProjAlg univOdd 0 w d (univMono id L) = univMono id L) (d' : M) :
    P d' (monoIn L) = if d = d' then monoIn L else 0 := by
  by_cases hL : L = []
  · subst hL
    rw [monoIn_nil, map_zero, ite_self]
  · rw [monoIn, hP d' _ (constant_univMono id hL)]
    split_ifs with h
    · rw [← h, hd]
    · rw [← hd, gradeProjAlg_of_ne univOdd 0 w (Ne.symm h), map_zero]

/-- The projection to `p` open letters fixes the monomials with `p` open letters and kills the
others. -/
theorem monoIn_openDeg (L : Mono DIdx) (p : ℕ) :
    univOpenDegProjIn p (monoIn L) = if L.nO = p then monoIn L else 0 :=
  monoIn_proj univOpenDegWeight (fun d x _ => univOpenDegProjIn_algToUnivIn d x)
    (univOpenDegProj_univMono id L) p

/-- The projection to `c` closed letters fixes the monomials with `c` closed letters and kills the
others. -/
theorem monoIn_closedDeg (L : Mono DIdx) (c : ℕ) :
    univClosedDegProjIn c (monoIn L) = if L.nC = c then monoIn L else 0 :=
  monoIn_proj univClosedDegWeight univClosedDegProjIn_algToUnivIn
    (univClosedDegProj_univMono id L) c

/-- The projection to `R` letters fixes the monomials with `R` closed letters and traces and kills
the others. -/
theorem monoIn_letters (L : Mono DIdx) (R : ℕ) :
    univLetterProjIn R (monoIn L) = if L.nC + L.nH = R then monoIn L else 0 :=
  monoIn_proj univLetterWeight univLetterProjIn_algToUnivIn (univLetterProj_univMono id L) R

/-- The projection to ghost number `g` fixes the monomials of ghost number `g` and kills the
others. -/
theorem monoIn_gh (L : Mono DIdx) (g : ℤ) :
    univGhProjIn g (monoIn L) = if L.gh = g then monoIn L else 0 :=
  monoIn_proj univGhWeight univGhProjIn_algToUnivIn (univGhProj_univMono id L) g

/-! ### Monomials span the local functionals -/

private theorem good_singleton {α : Type} {f : Fac α} (h : f.Good) : Mono.Good [f] := by
  intro f' hf'
  rw [List.mem_singleton] at hf'
  exact hf' ▸ h

private theorem univMono_span (x : UnivAlg) :
    x ∈ Submodule.span ℂ {y | ∃ L : Mono DIdx, L.Good ∧ y = univMono id L} := by
  induction x using Operator.induction univOdd with
  | c z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨[], fun f hf => absurd hf List.not_mem_nil, by simp [univMono]⟩)
  | j g p =>
    obtain rfl : p = Fin.elim0 := Subsingleton.elim p Fin.elim0
    refine Submodule.subset_span ?_
    cases g with
    | closed I k r =>
      exact ⟨[.closed I k r], good_singleton trivial, by simp [univMono, univFac, univGen]⟩
    | trace n =>
      exact ⟨[.trace n.word], good_singleton n.nonempty,
        by simp [univMono, univFac, univTrace_necklace, univGen]⟩
  | mul x y hx hy =>
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨L, hL, rfl⟩, _, ⟨L', hL', rfl⟩, rfl⟩
    exact ⟨L ++ L', fun f hf => (List.mem_append.mp hf).elim (hL f) (hL' f),
      (univMono_append id L L').symm⟩
  | add x y hx hy => exact Submodule.add_mem _ hx hy

theorem mkQ_eq_algToUnivIn (y : UnivOp) : totalsUniv.mkQ y = algToUnivIn y.val := by
  have hy : constant univOdd 0 y.val = 0 := y.prop
  change totalsUniv.mkQ y = totalsUniv.mkQ (remove univOdd 0 y.val)
  congr 1; apply Subtype.ext
  rw [remove_val, hy, map_zero, sub_zero]

/-- The monomials without empty traces span the universal local functionals. -/
theorem monoIn_span : Submodule.span ℂ {x | ∃ L : Mono DIdx, L.Good ∧ x = monoIn L} = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  rw [mkQ_eq_algToUnivIn]
  have h := Submodule.mem_map_of_mem (f := algToUnivIn) (univMono_span y.val)
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨L, hL, rfl⟩, rfl⟩
  exact ⟨L, hL, rfl⟩

/-- Two linear maps on local functionals agree when they agree on monomials. -/
theorem univIn_ext {V : Type*} [AddCommMonoid V] [Module ℂ V] {f f' : UnivIn →ₗ[ℂ] V}
    (h : ∀ L : Mono DIdx, L.Good → f (monoIn L) = f' (monoIn L)) : f = f' := by
  refine LinearMap.ext_on monoIn_span ?_
  rintro _ ⟨L, hL, rfl⟩
  exact h L hL

/-- A linear map sends all local functionals into `S` when it sends the monomials into `S`. -/
theorem univIn_map_mem {V : Type*} [AddCommMonoid V] [Module ℂ V] {f : UnivIn →ₗ[ℂ] V}
    {S : Submodule ℂ V} (h : ∀ L : Mono DIdx, L.Good → f (monoIn L) ∈ S) (x : UnivIn) :
    f x ∈ S := by
  have hle : Submodule.span ℂ {x | ∃ L : Mono DIdx, L.Good ∧ x = monoIn L} ≤ S.comap f := by
    rw [Submodule.span_le]
    rintro _ ⟨L, hL, rfl⟩
    exact h L hL
  rw [monoIn_span] at hle
  exact hle Submodule.mem_top

/-- A local functional with `o` open letters, `c` closed letters, `R` closed letters and traces, and
ghost number `g` is a combination of monomials with these numbers. -/
theorem mem_typeSpan_of_proj {o c R : ℕ} {g : ℤ} {x : UnivIn} (ho : univOpenDegProjIn o x = x)
    (hc : univClosedDegProjIn c x = x) (hR : univLetterProjIn R x = x)
    (hg : univGhProjIn g x = x) : x ∈ typeSpan o c (R - c) g := by
  have key := univIn_map_mem (S := typeSpan o c (R - c) g)
    (f := (univOpenDegProjIn o).comp ((univClosedDegProjIn c).comp
      ((univLetterProjIn R).comp (univGhProjIn g)))) (fun L hL => ?_) x
  · simpa only [LinearMap.comp_apply, hg, hR, hc, ho] using key
  · simp only [LinearMap.comp_apply, monoIn_gh]
    split_ifs with h4
    · simp only [monoIn_letters]
      split_ifs with h3
      · simp only [monoIn_closedDeg]
        split_ifs with h2
        · simp only [monoIn_openDeg]
          split_ifs with h1
          · exact Submodule.subset_span ⟨L, hL, h1, h2, by omega, h4, rfl⟩
          · exact Submodule.zero_mem _
        · rw [map_zero]; exact Submodule.zero_mem _
      · rw [map_zero, map_zero]; exact Submodule.zero_mem _
    · rw [map_zero, map_zero, map_zero]; exact Submodule.zero_mem _

/-! ### Relations between the projections -/

private theorem proj_proj {f : ℕ → UnivIn →ₗ[ℂ] UnivIn} {n : Mono DIdx → ℕ}
    (h : ∀ L p, f p (monoIn L) = if n L = p then monoIn L else 0) (p p' : ℕ) (x : UnivIn) :
    f p (f p' x) = if p' = p then f p x else 0 := by
  have h0 : (f p).comp (f p') = if p' = p then f p else 0 := by
    refine univIn_ext fun L _ => ?_
    rw [LinearMap.comp_apply, h]
    by_cases hp : p' = p
    · subst hp
      rw [ite_eq_left rfl, h]
      split_ifs with h1
      · rw [h, ite_eq_left h1]
      · exact map_zero _
    · rw [ite_eq_right hp, LinearMap.zero_apply]
      split_ifs with h1
      · rw [h, ite_eq_right (by omega)]
      · exact map_zero _
  have h1 := LinearMap.congr_fun h0 x
  rw [LinearMap.comp_apply] at h1
  rw [h1]
  split_ifs <;> rfl

private theorem proj_comm {f f' : UnivIn →ₗ[ℂ] UnivIn} {P P' : Mono DIdx → Prop}
    [DecidablePred P] [DecidablePred P'] (h : ∀ L, f (monoIn L) = if P L then monoIn L else 0)
    (h' : ∀ L, f' (monoIn L) = if P' L then monoIn L else 0) (x : UnivIn) :
    f (f' x) = f' (f x) := by
  have h0 : f.comp f' = f'.comp f := by
    refine univIn_ext fun L _ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h, h']
    split_ifs with h1 h2 h2
    · rw [h, h', ite_eq_left h1, ite_eq_left h2]
    · rw [map_zero, h, ite_eq_right h2]
    · rw [map_zero, h', ite_eq_right h1]
    · rw [map_zero, map_zero]
  exact LinearMap.congr_fun h0 x

theorem closedDeg_closedDeg (c c' : ℕ) (x : UnivIn) :
    univClosedDegProjIn c (univClosedDegProjIn c' x) =
      if c' = c then univClosedDegProjIn c x else 0 :=
  proj_proj monoIn_closedDeg c c' x

theorem openDeg_openDeg (p p' : ℕ) (x : UnivIn) :
    univOpenDegProjIn p (univOpenDegProjIn p' x) =
      if p' = p then univOpenDegProjIn p x else 0 :=
  proj_proj monoIn_openDeg p p' x

theorem letters_letters (R R' : ℕ) (x : UnivIn) :
    univLetterProjIn R (univLetterProjIn R' x) =
      if R' = R then univLetterProjIn R x else 0 :=
  proj_proj monoIn_letters R R' x

theorem openDeg_closedDeg (p c : ℕ) (x : UnivIn) :
    univOpenDegProjIn p (univClosedDegProjIn c x) =
      univClosedDegProjIn c (univOpenDegProjIn p x) :=
  proj_comm (monoIn_openDeg · p) (monoIn_closedDeg · c) x

theorem openDeg_letters (p R : ℕ) (x : UnivIn) :
    univOpenDegProjIn p (univLetterProjIn R x) = univLetterProjIn R (univOpenDegProjIn p x) :=
  proj_comm (monoIn_openDeg · p) (monoIn_letters · R) x

theorem closedDeg_letters (c R : ℕ) (x : UnivIn) :
    univClosedDegProjIn c (univLetterProjIn R x) =
      univLetterProjIn R (univClosedDegProjIn c x) :=
  proj_comm (monoIn_closedDeg · c) (monoIn_letters · R) x

theorem gh_closedDeg (g : ℤ) (c : ℕ) (x : UnivIn) :
    univGhProjIn g (univClosedDegProjIn c x) = univClosedDegProjIn c (univGhProjIn g x) :=
  proj_comm (monoIn_gh · g) (monoIn_closedDeg · c) x

theorem gh_letters (g : ℤ) (R : ℕ) (x : UnivIn) :
    univGhProjIn g (univLetterProjIn R x) = univLetterProjIn R (univGhProjIn g x) :=
  proj_comm (monoIn_gh · g) (monoIn_letters · R) x

/-- There are at most as many closed letters as letters. -/
theorem closedDeg_letters_eq_zero {c R : ℕ} (h : R < c) (x : UnivIn) :
    univClosedDegProjIn c (univLetterProjIn R x) = 0 := by
  have h0 : (univClosedDegProjIn c).comp (univLetterProjIn R) = 0 := by
    refine univIn_ext fun L _ => ?_
    rw [LinearMap.comp_apply, monoIn_letters, LinearMap.zero_apply]
    split_ifs with h1
    · rw [monoIn_closedDeg, ite_eq_right (by omega)]
    · exact map_zero _
  exact LinearMap.congr_fun h0 x

/-- A local functional without components of any closed degree is zero. -/
theorem eq_zero_of_closedDeg {x : UnivIn} (h : ∀ c, univClosedDegProjIn c x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, ∑ c ∈ S, univClosedDegProj c y.val = y.val :=
    ⟨_, gradeProjAlg_sum_eq univOdd 0 univClosedDegWeight y.val⟩
  have hy : y = ∑ c ∈ S, univClosedDegProjOp c y := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hS.symm
  rw [hy, map_sum]
  exact Finset.sum_eq_zero fun c _ => h c

end BCOV
end

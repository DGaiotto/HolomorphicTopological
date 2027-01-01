module

public import BCOV.MonoGrading
public import BCOV.SeriesBasics

/-!
# Three odd derivations on multi-trace monomials

The leading part of the linearized master operator is built from three odd derivations of the
universal algebra. Each of them sends a multi-trace monomial to a combination of monomials whose
numbers of letters and traces are shifted in a fixed way, with a ghost number that is higher by one
(`Shifted`):

* `D_{t∂}` preserves the numbers of letters and traces (`univTDivIn_monoIn`);
* the Chern-Simons differential adds one open letter (`univHcsDerivIn_monoIn`);
* the closed contraction with the disks replaces a closed letter by a trace of one, two or three
  open letters (`univDisk1ClosedDerivIn_monoIn`).

By the Leibniz rule it is enough to check this on a single factor of a monomial.
Two consequences are drawn. The first is how the derivations commute with the projections to a given
number of open or closed letters (`closedDeg_univTDivIn` and the lemmas after it). The second is how
they act on the typed spaces `TL` (`univTDivIn_mem_TL`, `univHcsDerivIn_mem_TL`,
`totProjIn_univDisk1ClosedDerivIn_mem_TL`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Monomials with shifted numbers -/

/-- `L'` has `r ∈ S` more open letters than `L`, `c` fewer closed letters, `h` more traces, and a
ghost number that is higher by one. -/
structure Shifted (S : Set ℕ) (c h : ℕ) (L L' : Mono DIdx) : Prop where
  good : L'.Good
  nO : ∃ r ∈ S, L'.nO = L.nO + r
  nC : L'.nC + c = L.nC
  nH : L'.nH = L.nH + h
  gh : L'.gh = L.gh + 1

private theorem Shifted.cons {S : Set ℕ} {c h : ℕ} {L L' : Mono DIdx} (hs : Shifted S c h L L')
    {f : Fac DIdx} (hf : f.Good) : Shifted S c h (f :: L) (f :: L') := by
  obtain ⟨h1, ⟨r, hr, h2⟩, h3, h4, h5⟩ := hs
  refine ⟨List.forall_mem_cons.mpr ⟨hf, h1⟩, ⟨r, hr, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [Mono.nO, Mono.nC, Mono.nH, Mono.gh, List.map_cons, List.sum_cons]
      at h2 h3 h4 h5 ⊢ <;>
    omega

private theorem Shifted.append {S : Set ℕ} {c h : ℕ} {L L' : Mono DIdx} (hs : Shifted S c h L L')
    {L₁ : Mono DIdx} (h₁ : L₁.Good) : Shifted S c h (L ++ L₁) (L' ++ L₁) := by
  obtain ⟨h1, ⟨r, hr, h2⟩, h3, h4, h5⟩ := hs
  refine ⟨fun f hf => (List.mem_append.mp hf).elim (h1 f) (h₁ f), ⟨r, hr, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [Mono.nO, Mono.nC, Mono.nH, Mono.gh, List.map_append, List.sum_append]
      at h2 h3 h4 h5 ⊢ <;>
    omega

/-- The span of the monomials that are shifted from `L`, in the universal algebra. -/
private def shiftSpan (S : Set ℕ) (c h : ℕ) (L : Mono DIdx) : Submodule ℂ UnivAlg :=
  Submodule.span ℂ {x | ∃ L' : Mono DIdx, Shifted S c h L L' ∧ x = univMono id L'}

/-- An odd derivation of the universal algebra shifts the numbers of a monomial in the same way as
it shifts those of a single factor. -/
private theorem deriv_univMono {D : UnivAlg →ₗ[ℂ] UnivAlg} {S : Set ℕ} {c h : ℕ}
    (h1 : D (algebraMap ℂ UnivAlg 1) = 0)
    (hmul : ∀ x y, D (x * y) = D x * y + reflectFields univOdd 0 x * D y)
    (hgen : ∀ f : Fac DIdx, D (univFac id f) ∈ shiftSpan S c h [f])
    (L : Mono DIdx) (hL : L.Good) : D (univMono id L) ∈ shiftSpan S c h L := by
  induction L with
  | nil =>
    have h2 : univMono id ([] : Mono DIdx) = algebraMap ℂ UnivAlg 1 := by simp [univMono]
    rw [h2, h1]
    exact Submodule.zero_mem _
  | cons f L ih =>
    obtain ⟨hf, hL'⟩ := List.forall_mem_cons.mp hL
    rw [univMono_cons, hmul]
    refine Submodule.add_mem _ ?_ ?_
    · have h2 : shiftSpan S c h [f] ≤ (shiftSpan S c h (f :: L)).comap
          (LinearMap.mulRight ℂ (univMono id L)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨L', h3, rfl⟩
        exact Submodule.subset_span ⟨L' ++ L, h3.append hL', (univMono_append _ _ _).symm⟩
      exact h2 (hgen f)
    · have h2 : shiftSpan S c h L ≤ (shiftSpan S c h (f :: L)).comap
          (LinearMap.mulLeft ℂ (univFac id f)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨L', h3, rfl⟩
        exact Submodule.subset_span ⟨f :: L', h3.cons hf, (univMono_cons _ _ _).symm⟩
      rw [univFac_reflect, smul_mul_assoc]
      exact Submodule.smul_mem _ _ (h2 (ih hL'))

/-! ### The three derivations on a factor -/

theorem univTDivAlg_univTrace (w : List DIdx) : univTDivAlg (univTrace w) = 0 := by
  unfold univTrace
  cases wordToNecklace w with
  | none => exact map_zero _
  | some cn => rw [map_smul, univTDivAlg_trace, smul_zero]

/-- `D_{t∂}` replaces a closed letter by closed letters. -/
private theorem tDiv_univFac (f : Fac DIdx) :
    univTDivAlg (univFac id f) ∈ shiftSpan {0} 0 0 [f] := by
  cases f with
  | trace w =>
    rw [univFac, univTDivAlg_univTrace]
    exact Submodule.zero_mem _
  | closed I k x =>
    cases k with
    | zero =>
      rw [univFac, univTDivAlg_closed_zero]
      exact Submodule.zero_mem _
    | succ k =>
      rw [univFac, univTDivAlg_closed_succ]
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : a ∈ I
      · simp [insertSign, ha]
      · refine Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨[.closed (insert a I) k (x + Pi.single a 1)], ⟨?_, ⟨0, rfl, rfl⟩, rfl, rfl, ?_⟩, ?_⟩)
        · exact List.forall_mem_singleton.mpr trivial
        · simp only [Mono.gh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fac.gh,
            Finset.card_insert_of_notMem ha]
          push_cast
          ring
        · simp [univMono, univFac]

/-- A trace is shifted from a factor `f` if its number of letters fits. -/
private theorem univTrace_mem_shiftSpan {S : Set ℕ} {c h : ℕ} {f : Fac DIdx} (w : List DIdx)
    (h1 : w ≠ [] → ∃ r ∈ S, w.length = f.nO + r) (h2 : c = f.nC) (h3 : 1 = f.nH + h)
    (h4 : (w.length : ℤ) = f.gh + 1) : univTrace w ∈ shiftSpan S c h [f] := by
  by_cases hw : w = []
  · rw [hw, univTrace_nil]
    exact Submodule.zero_mem _
  · obtain ⟨r, hr, h1⟩ := h1 hw
    refine Submodule.subset_span ⟨[.trace w], ⟨?_, ⟨r, hr, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · exact List.forall_mem_singleton.mpr hw
    · simpa [Mono.nO, Fac.nO] using h1
    · simpa [Mono.nC, Fac.nC] using h2
    · simpa [Mono.nH, Fac.nH] using h3
    · simpa [Mono.gh, Fac.gh] using h4
    · simp [univMono, univFac]

/-- The Chern-Simons differential adds one letter to a trace. -/
private theorem hcs_univFac (f : Fac DIdx) :
    univHcsDerivAlg (univFac id f) ∈ shiftSpan {1} 0 0 [f] := by
  cases f with
  | closed I k x =>
    rw [univFac, univHcsDerivAlg_closed]
    exact Submodule.zero_mem _
  | trace w =>
    rw [univFac, univHcsDerivAlg_univTrace, List.map_id, univHcsTrace]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_))
    refine univTrace_mem_shiftSpan _ (fun _ => ⟨1, rfl, wordSplit_length w j r⟩) rfl rfl ?_
    rw [wordSplit_length]
    simp [Fac.gh]

/-- The span of the traces of `l` letters. -/
private def traceSpan (l : ℕ) : Submodule ℂ UnivAlg :=
  Submodule.span ℂ {x | ∃ w : List DIdx, w.length = l ∧ x = univTrace w}

private theorem univTrace_mem_traceSpan (w : List DIdx) : univTrace w ∈ traceSpan w.length :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

private theorem derivUniv_mem_traceSpan {l : ℕ} (a : Fin 3) {x : UnivAlg} (hx : x ∈ traceSpan l) :
    derivUniv a x ∈ traceSpan l := by
  have h : traceSpan l ≤ (traceSpan l).comap (derivUniv a) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, derivUniv_univTrace]
    refine Submodule.sum_mem _ fun t _ => Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [List.length_set, hw]
  exact h hx

private theorem derivUnivIter_mem_traceSpan {l : ℕ} (p : DIdx) {x : UnivAlg}
    (hx : x ∈ traceSpan l) : derivUnivIter p x ∈ traceSpan l := by
  have hpow : ∀ (a : Fin 3) (n : ℕ) {u : UnivAlg}, u ∈ traceSpan l →
      linPow (derivUniv a) n u ∈ traceSpan l := by
    intro a n
    induction n with
    | zero => exact fun hu => hu
    | succ n ih => exact fun hu => derivUniv_mem_traceSpan a (ih hu)
  exact hpow 0 (p 0) (hpow 1 (p 1) (hpow 2 (p 2) hx))

/-- The disk derivation sends `μ_{J,0}` to traces of `3 - |J|` letters. -/
private theorem diskGen_mem_traceSpan (J : Finset (Fin 3)) :
    univDisk1ClosedGenZero J ∈ traceSpan (3 - J.card) := by
  unfold univDisk1ClosedGenZero
  split_ifs with h h h
  · rw [h]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (derivUniv_mem_traceSpan a (univTrace_mem_traceSpan [0])))
  · rw [h]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _
        (derivUniv_mem_traceSpan a (univTrace_mem_traceSpan [0, Pi.single b 1])))
  · rw [h]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _
        (derivUniv_mem_traceSpan a (univTrace_mem_traceSpan [0, Pi.single b 1, Pi.single c 1])))
  · exact Submodule.zero_mem _

/-- The disk derivation replaces a closed letter by traces of one, two or three letters. -/
private theorem disk_univFac (f : Fac DIdx) :
    univDisk1ClosedDerivAlg (univFac id f) ∈ shiftSpan (Set.Icc 1 3) 1 1 [f] := by
  cases f with
  | trace w =>
    rw [univFac, univDisk1ClosedDerivAlg_eq_zero_on_singleTrace (univTrace_mem_singleTrace _)]
    exact Submodule.zero_mem _
  | closed I k x =>
    cases k with
    | succ k =>
      rw [univFac, univDisk1ClosedDerivAlg_closed_succ]
      exact Submodule.zero_mem _
    | zero =>
      rw [univFac, univDisk1ClosedDerivAlg_closed_zero]
      have hI : I.card ≤ 3 := by simpa using Finset.card_le_univ I
      have h : traceSpan (3 - I.card) ≤ shiftSpan (Set.Icc 1 3) 1 1 [.closed I 0 x] := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨w, hw, rfl⟩
        refine univTrace_mem_shiftSpan w (fun h0 => ⟨w.length,
          ⟨List.length_pos_of_ne_nil h0, by omega⟩, (zero_add _).symm⟩) rfl rfl ?_
        simp only [Fac.gh]
        push_cast
        omega
      exact h (derivUnivIter_mem_traceSpan _ (diskGen_mem_traceSpan I))

/-! ### The three derivations on local functionals -/

theorem univTDivIn_algToUnivIn (x : UnivAlg) :
    univTDivIn (algToUnivIn x) = algToUnivIn (univTDivAlg x) := by
  change totalsUniv.mkQ (univTDivOp (remove univOdd 0 x)) =
    totalsUniv.mkQ (remove univOdd 0 (univTDivAlg x))
  congr 1
  apply Subtype.ext
  change univTDivAlg (remove univOdd 0 x).val = (remove univOdd 0 (univTDivAlg x)).val
  rw [remove_val, remove_val, map_sub, univTDivAlg_scalar, sub_zero, constant_univTDivAlg, map_zero,
    sub_zero]

theorem univDisk1ClosedDerivIn_algToUnivIn (x : UnivAlg) :
    univDisk1ClosedDerivIn (algToUnivIn x) = algToUnivIn (univDisk1ClosedDerivAlg x) := by
  change totalsUniv.mkQ (univDisk1ClosedDerivOp (remove univOdd 0 x)) =
    totalsUniv.mkQ (remove univOdd 0 (univDisk1ClosedDerivAlg x))
  congr 1
  apply Subtype.ext
  change univDisk1ClosedDerivAlg (remove univOdd 0 x).val = _
  rw [remove_val, remove_val, map_sub, univDisk1ClosedDerivAlg_scalar,
    constant_univDisk1ClosedDerivAlg, map_zero, sub_zero]

/-- The span of the local functionals of the monomials that are shifted from `L`. -/
def shiftIn (S : Set ℕ) (c h : ℕ) (L : Mono DIdx) : Submodule ℂ UnivIn :=
  Submodule.span ℂ {x | ∃ L' : Mono DIdx, Shifted S c h L L' ∧ x = monoIn L'}

private theorem deriv_monoIn {D : UnivAlg →ₗ[ℂ] UnivAlg} {D' : UnivIn →ₗ[ℂ] UnivIn} {S : Set ℕ}
    {c h : ℕ} (hD : ∀ x, D' (algToUnivIn x) = algToUnivIn (D x))
    (h1 : D (algebraMap ℂ UnivAlg 1) = 0)
    (hmul : ∀ x y, D (x * y) = D x * y + reflectFields univOdd 0 x * D y)
    (hgen : ∀ f : Fac DIdx, D (univFac id f) ∈ shiftSpan S c h [f])
    {L : Mono DIdx} (hL : L.Good) : D' (monoIn L) ∈ shiftIn S c h L := by
  have h2 : shiftSpan S c h L ≤ (shiftIn S c h L).comap algToUnivIn := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L', h3, rfl⟩
    exact Submodule.subset_span ⟨L', h3, rfl⟩
  rw [monoIn, hD]
  exact h2 (deriv_univMono h1 hmul hgen L hL)

theorem univTDivIn_monoIn {L : Mono DIdx} (hL : L.Good) :
    univTDivIn (monoIn L) ∈ shiftIn {0} 0 0 L :=
  deriv_monoIn univTDivIn_algToUnivIn (univTDivAlg_scalar 1) univTDivAlg_mul tDiv_univFac hL

theorem univHcsDerivIn_monoIn {L : Mono DIdx} (hL : L.Good) :
    univHcsDerivIn (monoIn L) ∈ shiftIn {1} 0 0 L :=
  deriv_monoIn univHcsDerivIn_algToUnivIn (univHcsDerivAlg_scalar 1) univHcsDerivAlg_mul
    hcs_univFac hL

theorem univDisk1ClosedDerivIn_monoIn {L : Mono DIdx} (hL : L.Good) :
    univDisk1ClosedDerivIn (monoIn L) ∈ shiftIn (Set.Icc 1 3) 1 1 L :=
  deriv_monoIn univDisk1ClosedDerivIn_algToUnivIn (univDisk1ClosedDerivAlg_scalar 1)
    univDisk1ClosedDerivAlg_mul disk_univFac hL

/-- A linear map sends the functionals shifted from `L` into `V` if it sends the monomials shifted
from `L` into `V`. -/
theorem shiftIn_map_mem {S : Set ℕ} {c h : ℕ} {L : Mono DIdx} {W : Type*} [AddCommMonoid W]
    [Module ℂ W] {f : UnivIn →ₗ[ℂ] W} {V : Submodule ℂ W}
    (hf : ∀ L', Shifted S c h L L' → f (monoIn L') ∈ V) {x : UnivIn} (hx : x ∈ shiftIn S c h L) :
    f x ∈ V := by
  have hle : shiftIn S c h L ≤ V.comap f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L', h', rfl⟩
    exact hf L' h'
  exact hle hx

/-- Two linear maps agree on the functionals shifted from `L` if they agree on the monomials shifted
from `L`. -/
theorem shiftIn_ext {S : Set ℕ} {c h : ℕ} {L : Mono DIdx} {W : Type*} [AddCommMonoid W]
    [Module ℂ W] {f f' : UnivIn →ₗ[ℂ] W}
    (hf : ∀ L', Shifted S c h L L' → f (monoIn L') = f' (monoIn L')) {x : UnivIn}
    (hx : x ∈ shiftIn S c h L) : f x = f' x := by
  refine LinearMap.eqOn_span (s := {x | ∃ L' : Mono DIdx, Shifted S c h L L' ∧ x = monoIn L'}) ?_ hx
  rintro _ ⟨L', h', rfl⟩
  exact hf L' h'

/-! ### The derivations and the numbers of letters -/

section Projection

variable {n : Mono DIdx → ℕ} {P : ℕ → UnivIn →ₗ[ℂ] UnivIn}
  (hP : ∀ L p, P p (monoIn L) = if n L = p then monoIn L else 0) {D : UnivIn →ₗ[ℂ] UnivIn}
  {S : Set ℕ} {c h : ℕ} (hD : ∀ {L : Mono DIdx}, L.Good → D (monoIn L) ∈ shiftIn S c h L)

include hP hD

/-- Let `P p` be the projection to the monomials `L` with `n L = p`. If `D` sends the monomials with
`n L = p` to those with `n L = q`, and the others to others, then `P q ∘ D = D ∘ P p`. -/
private theorem proj_deriv {p q : ℕ}
    (hpq : ∀ L L' : Mono DIdx, Shifted S c h L L' → (n L' = q ↔ n L = p)) (x : UnivIn) :
    P q (D x) = D (P p x) := by
  refine LinearMap.congr_fun (univIn_ext (f := (P q).comp D) (f' := D.comp (P p)) fun L hL => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hP]
  split_ifs with hp
  · exact shiftIn_ext (f' := LinearMap.id)
      (fun L' h' => by rw [hP, ite_eq_left ((hpq L L' h').mpr hp)]; rfl) (hD hL)
  · rw [map_zero]
    exact shiftIn_ext (f' := 0)
      (fun L' h' => by rw [hP, ite_eq_right fun e => hp ((hpq L L' h').mp e)]; rfl) (hD hL)

private theorem proj_deriv_eq_zero {p q : ℕ}
    (hpq : ∀ L L' : Mono DIdx, Shifted S c h L L' → n L = p → n L' ≠ q) (x : UnivIn) :
    P q (D (P p x)) = 0 := by
  refine LinearMap.congr_fun (univIn_ext (f := (P q).comp (D.comp (P p))) (f' := 0)
    fun L hL => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hP]
  split_ifs with hp
  · exact shiftIn_ext (f' := 0)
      (fun L' h' => by rw [hP, ite_eq_right (hpq L L' h' hp)]; rfl) (hD hL)
  · rw [map_zero, map_zero]
    rfl

end Projection

theorem closedDeg_univTDivIn (c : ℕ) (x : UnivIn) :
    univClosedDegProjIn c (univTDivIn x) = univTDivIn (univClosedDegProjIn c x) :=
  proj_deriv monoIn_closedDeg univTDivIn_monoIn (fun _ _ h => by have := h.nC; omega) x

theorem openDeg_univTDivIn (p : ℕ) (x : UnivIn) :
    univOpenDegProjIn p (univTDivIn x) = univTDivIn (univOpenDegProjIn p x) :=
  proj_deriv monoIn_openDeg univTDivIn_monoIn
    (fun _ _ h => by obtain ⟨r, rfl, h⟩ := h.nO; omega) x

theorem closedDeg_univHcsDerivIn (c : ℕ) (x : UnivIn) :
    univClosedDegProjIn c (univHcsDerivIn x) = univHcsDerivIn (univClosedDegProjIn c x) :=
  proj_deriv monoIn_closedDeg univHcsDerivIn_monoIn (fun _ _ h => by have := h.nC; omega) x

/-- The Chern-Simons differential adds one open letter. -/
theorem openDeg_univHcsDerivIn {p : ℕ} {x : UnivIn} (hx : univOpenDegProjIn p x = x) :
    univOpenDegProjIn (p + 1) (univHcsDerivIn x) = univHcsDerivIn x := by
  rw [proj_deriv monoIn_openDeg univHcsDerivIn_monoIn (p := p)
    (fun _ _ h => by obtain ⟨r, rfl, h⟩ := h.nO; omega) x, hx]

/-- The contraction of closed letters with the disks removes one closed letter. -/
theorem closedDeg_univDisk1ClosedDerivIn (c : ℕ) (x : UnivIn) :
    univClosedDegProjIn c (univDisk1ClosedDerivIn x) =
      univDisk1ClosedDerivIn (univClosedDegProjIn (c + 1) x) :=
  proj_deriv monoIn_closedDeg univDisk1ClosedDerivIn_monoIn
    (fun _ _ h => by have := h.nC; omega) x

/-- The contraction of closed letters with the disks adds at least one open letter. -/
theorem openDeg_univDisk1ClosedDerivIn {p q : ℕ} (hq : q ≤ p) {x : UnivIn}
    (hx : univOpenDegProjIn p x = x) : univOpenDegProjIn q (univDisk1ClosedDerivIn x) = 0 := by
  rw [← hx]
  exact proj_deriv_eq_zero monoIn_openDeg univDisk1ClosedDerivIn_monoIn
    (fun _ _ h _ => by obtain ⟨r, ⟨hr, -⟩, h⟩ := h.nO; omega) x

/-- A closed contraction with a disk adds at most three open letters. -/
theorem univOpenDegProjIn_univDisk1ClosedDerivIn {L : Mono DIdx} (hL : L.Good) {r : ℕ}
    (hr : 3 ≤ r) : univOpenDegProjIn (L.nO + r + 1) (univDisk1ClosedDerivIn (monoIn L)) = 0 :=
  shiftIn_ext (f' := 0) (fun L' h => by
    obtain ⟨r', ⟨-, hr'⟩, h⟩ := h.nO
    rw [monoIn_openDeg, ite_eq_right (by omega)]
    rfl) (univDisk1ClosedDerivIn_monoIn hL)

/-- `totProjIn N` keeps the monomials with `N` letters, open and closed. -/
theorem totProjIn_monoIn (N : ℕ) (L : Mono DIdx) :
    totProjIn N (monoIn L) = if L.nO + L.nC = N then monoIn L else 0 := by
  unfold totProjIn
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, monoIn_closedDeg]
  by_cases hN : L.nC ≤ N
  · rw [Finset.sum_eq_single L.nC]
    · rw [ite_eq_left rfl, monoIn_openDeg]
      have h : L.nO = N - L.nC ↔ L.nO + L.nC = N := by omega
      simp only [h]
    · intro c _ hc
      rw [ite_eq_right (Ne.symm hc), map_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun c hc => ?_
    have := Finset.mem_range.mp hc
    rw [ite_eq_right (by omega), map_zero]

/-- The part of a closed contraction with a disk that has a given number of letters. -/
theorem totProjIn_univDisk1ClosedDerivIn {a b : ℕ} {L : Mono DIdx} (hL : L.Good)
    (ht : L.nO + L.nC + b = a + 2) (r : ℕ) :
    totProjIn (a + (r + 1) + 2 - (b + 1)) (univDisk1ClosedDerivIn (monoIn L)) =
      univOpenDegProjIn (L.nO + r + 1) (univDisk1ClosedDerivIn (monoIn L)) :=
  shiftIn_ext (fun L' h => by
    have h1 : L'.nO + L'.nC = a + (r + 1) + 2 - (b + 1) ↔ L'.nO = L.nO + r + 1 := by
      have := h.nC
      omega
    rw [totProjIn_monoIn, monoIn_openDeg]
    simp only [h1]) (univDisk1ClosedDerivIn_monoIn hL)

/-! ### The derivations and the typed spaces -/

/-- `D_{t∂}` raises the ghost number by one and preserves the numbers of letters and traces. -/
theorem univTDivIn_mem_TL {g : ℤ} {M a b : ℕ} {x : UnivIn} (hx : x ∈ TL g M a b) :
    univTDivIn x ∈ TL (g + 1) M a b := by
  refine TL_map_mem (fun L hL e1 ⟨γ, e2⟩ e3 e4 => shiftIn_map_mem (f := LinearMap.id)
    (fun L' h => ?_) (univTDivIn_monoIn hL)) hx
  obtain ⟨h1, ⟨r, rfl, h2⟩, h3, h4, h5⟩ := h
  exact Submodule.subset_span ⟨L', h1, by omega, ⟨γ, by omega⟩, by omega, by omega, rfl⟩

/-- The Chern-Simons differential raises the ghost number and the number of open letters by one. It
comes with a factor `ε`. -/
theorem univHcsDerivIn_mem_TL {g : ℤ} {M a b : ℕ} {x : UnivIn} (hx : x ∈ TL g M a b) :
    univHcsDerivIn x ∈ TL (g + 1) M (a + 1) b := by
  refine TL_map_mem (fun L hL e1 ⟨γ, e2⟩ e3 e4 => shiftIn_map_mem (f := LinearMap.id)
    (fun L' h => ?_) (univHcsDerivIn_monoIn hL)) hx
  obtain ⟨h1, ⟨r, rfl, h2⟩, h3, h4, h5⟩ := h
  exact Submodule.subset_span ⟨L', h1, by omega, ⟨γ, by omega⟩, by omega, by omega, rfl⟩

/-- The disk derivation raises the ghost number by one and trades a closed letter for a trace. It
comes with a factor `u` and a positive power of `ε`, which the number of letters determines. -/
theorem totProjIn_univDisk1ClosedDerivIn_mem_TL {g : ℤ} {M a a' b : ℕ} (ha : a' < a) {x : UnivIn}
    (hx : x ∈ TL g M a' b) :
    totProjIn (a + 2 - (b + 1)) (univDisk1ClosedDerivIn x) ∈ TL (g + 1) M a (b + 1) := by
  refine TL_map_mem (f := (totProjIn (a + 2 - (b + 1))).comp univDisk1ClosedDerivIn)
    (fun L hL e1 ⟨γ, e2⟩ e3 e4 => shiftIn_map_mem (f := totProjIn (a + 2 - (b + 1)))
      (fun L' h => ?_) (univDisk1ClosedDerivIn_monoIn hL)) hx
  obtain ⟨h1, -, h3, h4, h5⟩ := h
  rw [totProjIn_monoIn]
  split_ifs with h6
  · exact Submodule.subset_span ⟨L', h1, by omega, ⟨γ, by omega⟩, by omega, by omega, rfl⟩
  · exact Submodule.zero_mem _

end BCOV
end

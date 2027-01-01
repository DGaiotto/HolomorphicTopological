module

public import BCOV.Recursion.Casimir
public import BCOV.MonoGrading

/-!
# The Casimir element and the gradings

The contraction with a vector field maps a monomial to a combination of monomials with the same number of closed letters and traces
together, with a ghost number which is lower by one, and with at most three open letters less (`contraction_univMono`). The Lie derivative
does not change these numbers. So the contraction `S` with the Casimir element

* commutes with the projections to a number of closed letters and traces together (`casimirIn_letters`),
* lowers the ghost number by one (`casimirIn_gh`),
* removes at most three open letters (`casimirIn_openDeg`).
-/

@[expose] public section
noncomputable section

namespace BCOV.Recursion

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg
open HTProof.Graded (Cochain ChainLetter mom form formDegree IsHomogeneous PolyField formContraction wordClass fieldLie)
open scoped Classical

/-! ### Forms of a given degree -/

/-- The symbols of the forms of the degree `d`: those with `3 - d` components. -/
def formSpan (d : ℕ) : Submodule ℂ ClosedSpan := Submodule.span ℂ {x | ∃ (I : Finset (Fin 3)) (p : Fin 3 → ℕ), I.card + d = 3 ∧ x = sym I p}

theorem sym_mem_formSpan {d : ℕ} {I : Finset (Fin 3)} (h : I.card + d = 3) (p : Fin 3 → ℕ) : sym I p ∈ formSpan d :=
  Submodule.subset_span ⟨I, p, h, rfl⟩

/-- A linear map which maps the symbols of the degree `d` to a subspace. -/
theorem formSpan_map {M : Type*} [AddCommGroup M] [Module ℂ M] {T : ClosedSpan →ₗ[ℂ] M} {N : Submodule ℂ M} {d : ℕ}
    (h : ∀ (I : Finset (Fin 3)) (p : Fin 3 → ℕ), I.card + d = 3 → T (sym I p) ∈ N) {x : ClosedSpan} (hx : x ∈ formSpan d) : T x ∈ N := by
  have h1 : formSpan d ≤ N.comap T := Submodule.span_le.mpr fun x => by
    rintro ⟨I, p, hI, rfl⟩
    exact h I p hI
  exact h1 hx

theorem mulMom_mem (a : Fin 3) {d : ℕ} {x : ClosedSpan} (hx : x ∈ formSpan d) : mulMom a x ∈ formSpan d :=
  formSpan_map (fun I p hI => by rw [mulMom_sym]; exact sym_mem_formSpan hI _) hx

theorem mulForm_mem (a : Fin 3) {d : ℕ} {x : ClosedSpan} (hx : x ∈ formSpan d) : mulForm a x ∈ formSpan (d + 1) :=
  formSpan_map (fun I p hI => by
    rw [mulForm_sym]
    split_ifs with h
    · exact Submodule.smul_mem _ _ (sym_mem_formSpan (by have := Finset.card_erase_add_one h; omega) _)
    · exact Submodule.zero_mem _) hx

theorem delForm_mem (a : Fin 3) {d : ℕ} {x : ClosedSpan} (hx : x ∈ formSpan (d + 1)) : delForm a x ∈ formSpan d :=
  formSpan_map (fun I p hI => by
    rw [delForm_sym]
    by_cases h : a ∈ I
    · simp [insertSign, h]
    · exact Submodule.smul_mem _ _ (sym_mem_formSpan (by rw [Finset.card_insert_of_notMem h]; omega) _)) hx

/-- Functions have no derivatives in the odd letters. -/
theorem delForm_eq_zero (a : Fin 3) {x : ClosedSpan} (hx : x ∈ formSpan 0) : delForm a x = 0 :=
  (Submodule.mem_bot ℂ).mp (formSpan_map (fun I p hI => by
    have h : a ∈ I := by
      have h1 : I = Finset.univ := Finset.eq_univ_of_card I (by rw [Fintype.card_fin]; omega)
      rw [h1]
      exact Finset.mem_univ a
    rw [delForm_sym, Submodule.mem_bot]
    simp [insertSign, h]) hx)

theorem delPoly_mem (f : MvPolynomial (Fin 3) ℂ) {d : ℕ} {x : ClosedSpan} (hx : x ∈ formSpan d) : delPoly f x ∈ formSpan d := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C z =>
    rw [MvPolynomial.C_eq_smul_one, map_smul, map_one]
    exact Submodule.smul_mem _ z hx
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ (hf hx) (hg hx)
  | mul_X f a hf =>
    rw [map_mul, mul_apply_eq_comp]
    refine hf ?_
    have h : delPoly (MvPolynomial.X a) = delMom a := HTProof.Graded.commutingPolynomial_X delMom_comm a
    rw [h]
    exact formSpan_map (fun I p hI => by rw [delMom_sym]; exact Submodule.smul_mem _ _ (sym_mem_formSpan hI _)) hx

theorem closedContraction_mem (v : PolyField 3) {d : ℕ} {x : ClosedSpan} (hx : x ∈ formSpan d) :
    closedContraction v x ∈ formSpan (d + 1) := by
  rw [closedContraction_apply]
  exact Submodule.sum_mem _ fun a _ => mulForm_mem a (delPoly_mem _ hx)

/-- **Homogeneous forms** have symbols of the same degree. -/
theorem ofForm_mem {d : ℕ} {Z : Cochain 3} (hZ : IsHomogeneous formDegree (d : ℤ) Z) : ofForm Z ∈ formSpan d := by
  have h1 (w : List (ChainLetter 3)) : ∃ e : ℕ, (w.map formDegree).sum = (e : ℤ) ∧ ofForm (w.map (HTProof.Graded.var _)).prod ∈ formSpan e := by
    induction w with
    | nil => exact ⟨0, rfl, by rw [List.map_nil, List.prod_nil, ofForm_one]; exact sym_mem_formSpan rfl _⟩
    | cons x w ih =>
      obtain ⟨e, he, ih⟩ := ih
      rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, he]
      match x with
      | .mom 0 a => exact ⟨e, zero_add _, by rw [← mom, ofForm_mom]; exact mulMom_mem a ih⟩
      | .mom (j + 1) a => exact ⟨e, zero_add _, by rw [← mom, ofForm_mom_succ]; exact Submodule.zero_mem _⟩
      | .form a => exact ⟨e + 1, by change (1 : ℤ) + e = _; push_cast; ring, by rw [← form, ofForm_form]; exact mulForm_mem a ih⟩
  have h2 : (formSpan d).mkQ ∘ₗ ofForm ∘ₗ HTProof.Graded.degreePart formDegree (d : ℤ) = 0 := HTProof.Graded.monomial_ext fun w => by
    obtain ⟨e, he, h⟩ := h1 w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, HTProof.Graded.degreePart, HTProof.Graded.scaleTerms_prod, he, LinearMap.zero_apply]
    split_ifs with h3
    · rw [one_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← Nat.cast_injective h3]
      exact h
    · rw [zero_smul, map_zero, map_zero]
  have h3 := LinearMap.congr_fun h2 Z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hZ.degreePart, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h3
  exact h3

/-- The Lie derivative of the forms keeps the degree. -/
theorem ofForm_fieldLie_mem (v : PolyField 3) (l : ℕ) {d : ℕ} {Z : Cochain 3} (hZ : ofForm Z ∈ formSpan d) :
    ofForm (fieldLie v (.form l) Z) ∈ formSpan d := by
  rw [HTProof.Graded.fieldLie_form, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [map_add, map_sum, ofForm_mom, ofForm_derivAt]
  refine Submodule.add_mem _ (mulMom_mem a (delPoly_mem _ hZ)) (Submodule.sum_mem _ fun b _ => ?_)
  rw [ofForm_form, ofForm_derivAt, ofForm_delForm]
  cases d with
  | zero => rw [delForm_eq_zero b hZ, map_zero, map_zero]; exact Submodule.zero_mem _
  | succ d => exact mulForm_mem a (delPoly_mem _ (delForm_mem b hZ))

/-! ### Monomials with moved numbers -/

/-- `L'` has as many closed letters and traces together as `L`, a ghost number which is higher by `e`, and at most `R` open letters less. -/
structure Moved (e : ℤ) (R : ℕ) (L L' : Mono DIdx) : Prop where
  good : L'.Good
  letters : L'.nC + L'.nH = L.nC + L.nH
  gh : L'.gh = L.gh + e
  le : L'.nO ≤ L.nO
  ge : L.nO ≤ L'.nO + R

theorem Moved.cons {e : ℤ} {R : ℕ} {L L' : Mono DIdx} (hs : Moved e R L L') {f : Fac DIdx} (hf : f.Good) :
    Moved e R (f :: L) (f :: L') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨List.forall_mem_cons.mpr ⟨hf, h1⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Mono.nO, Mono.nC, Mono.nH, Mono.gh, List.map_cons, List.sum_cons] at h2 h3 h4 h5 ⊢ <;> omega

theorem Moved.append {e : ℤ} {R : ℕ} {L L' : Mono DIdx} (hs : Moved e R L L') {L₁ : Mono DIdx} (h₁ : L₁.Good) :
    Moved e R (L ++ L₁) (L' ++ L₁) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨fun f hf => (List.mem_append.mp hf).elim (h1 f) (h₁ f), ?_, ?_, ?_, ?_⟩ <;>
    simp only [Mono.nO, Mono.nC, Mono.nH, Mono.gh, List.map_append, List.sum_append] at h2 h3 h4 h5 ⊢ <;> omega

theorem Moved.trans {e e' : ℤ} {R R' : ℕ} {L L' L'' : Mono DIdx} (h : Moved e R L L') (h' : Moved e' R' L' L'') :
    Moved (e + e') (R + R') L L'' :=
  ⟨h'.good, h'.letters.trans h.letters, by rw [h'.gh, h.gh, add_assoc], h'.le.trans h.le, by have := h.ge; have := h'.ge; omega⟩

/-- The span of the monomials which are moved from `L`, in the universal algebra. -/
def moveSpan (e : ℤ) (R : ℕ) (L : Mono DIdx) : Submodule ℂ UnivAlg :=
  Submodule.span ℂ {x | ∃ L' : Mono DIdx, Moved e R L L' ∧ x = univMono id L'}

/-- **A derivation moves the numbers of a monomial** in the same way as those of a single factor. -/
theorem derivation_univMono {D : UnivAlg →ₗ[ℂ] UnivAlg} {s : UnivAlg → UnivAlg} {e : ℤ} {R : ℕ} (h1 : D 1 = 0)
    (hs : ∀ f : Fac DIdx, ∃ z : ℂ, s (univFac id f) = z • univFac id f) (hmul : ∀ x y, D (x * y) = D x * y + s x * D y)
    (hgen : ∀ f : Fac DIdx, f.Good → D (univFac id f) ∈ moveSpan e R [f]) {L : Mono DIdx} (hL : L.Good) :
    D (univMono id L) ∈ moveSpan e R L := by
  induction L with
  | nil =>
    rw [show univMono id ([] : Mono DIdx) = 1 by simp [univMono], h1]
    exact Submodule.zero_mem _
  | cons f L ih =>
    obtain ⟨hf, hL'⟩ := List.forall_mem_cons.mp hL
    rw [univMono_cons, hmul]
    refine Submodule.add_mem _ ?_ ?_
    · have h2 : moveSpan e R [f] ≤ (moveSpan e R (f :: L)).comap (LinearMap.mulRight ℂ (univMono id L)) := Submodule.span_le.mpr fun x => by
        rintro ⟨L', h3, rfl⟩
        exact Submodule.subset_span ⟨L' ++ L, h3.append hL', (univMono_append _ _ _).symm⟩
      exact h2 (hgen f hf)
    · have h2 : moveSpan e R L ≤ (moveSpan e R (f :: L)).comap (LinearMap.mulLeft ℂ (univFac id f)) := Submodule.span_le.mpr fun x => by
        rintro ⟨L', h3, rfl⟩
        exact Submodule.subset_span ⟨f :: L', h3.cons hf, (univMono_cons _ _ _).symm⟩
      obtain ⟨z, hz⟩ := hs f
      rw [hz, smul_mul_assoc]
      exact Submodule.smul_mem _ _ (h2 (ih hL'))

/-! ### The generators -/

/-- The elements of forms of the degree `d` with `k` descendants: closed letters with the ghost number `d - 1 - 2 k`. -/
theorem toGen_mem_moveSpan {e : ℤ} {R : ℕ} {f : Fac DIdx} (k : ℕ) {d : ℕ} (h1 : (d : ℤ) - 1 - 2 * k = f.gh + e) (h2 : d ≤ 3 → f.nO ≤ R)
    {x : ClosedSpan} (hx : x ∈ formSpan d) : toGen k x ∈ moveSpan e R [f] :=
  formSpan_map (fun I p hI => by
    rw [toGen_sym]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨[.closed I k p], ⟨List.forall_mem_singleton.mpr trivial, ?_, ?_, ?_, ?_⟩, ?_⟩)
    · have h3 : f.nC + f.nH = 1 := by cases f <;> rfl
      simpa [Mono.nC, Mono.nH, Fac.nC, Fac.nH] using h3.symm
    · have h3 : (Fac.closed I k p : Fac DIdx).gh = f.gh + e := by
        rw [← h1, Fac.gh]
        have h4 : (I.card : ℤ) + d = 3 := by exact_mod_cast hI
        linarith
      simpa [Mono.gh] using h3
    · exact Nat.zero_le _
    · simpa [Mono.nO, Fac.nO] using h2 (by omega)
    · simp [univMono, univFac]) hx

/-- The elements of polynomials in `n + 1` momenta: traces with `n + 1` letters. -/
theorem ofWord_mem_moveSpan {e : ℤ} {R : ℕ} {f : Fac DIdx} (n : ℕ) (h1 : ((n + 1 : ℕ) : ℤ) = f.gh + e) (h2 : n + 1 ≤ f.nO)
    (h3 : f.nO ≤ n + 1 + R) (Z : Cochain 3) : ofWord n Z ∈ moveSpan e R [f] := by
  have h : (moveSpan e R [f]).mkQ ∘ₗ traceMv n = 0 := (MvPolynomial.basisMonomials (ℕ × Fin 3) ℂ).ext fun m => by
    have hl : (readWord n m).length = n + 1 := by rw [readWord, List.length_ofFn]
    rw [LinearMap.comp_apply, LinearMap.zero_apply, traceMv, Module.Basis.constr_basis, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine Submodule.subset_span ⟨[.trace (readWord n m)], ⟨List.forall_mem_singleton.mpr fun h => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [h] at hl; exact Nat.succ_ne_zero n hl.symm
    · have h4 : f.nC + f.nH = 1 := by cases f <;> rfl
      simpa [Mono.nC, Mono.nH, Fac.nC, Fac.nH] using h4.symm
    · simpa [Mono.gh, Fac.gh, hl] using h1
    · simpa [Mono.nO, Fac.nO, hl] using h2
    · simpa [Mono.nO, Fac.nO, hl] using h3
    · simp [univMono, univFac]
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h (toMv Z))

/-- A factor as a multiple of a generator. -/
theorem univFac_eq {f : Fac DIdx} (hf : f.Good) : univFac id f = 0 ∨ ∃ (g : UnivGen) (z : ℂ), univFac id f = z • univGen g ∧
    (match g with | .closed I k _ => f.gh = 2 - I.card - 2 * k ∧ f.nO = 0 | .trace m => f.gh = m.word.length ∧ f.nO = m.word.length) := by
  cases f with
  | closed I k p => exact .inr ⟨.closed I k p, 1, (one_smul _ _).symm, rfl, rfl⟩
  | trace w =>
    have hw : w.length = w.length - 1 + 1 := (Nat.sub_add_cancel (List.length_pos_of_ne_nil hf)).symm
    rcases cyclicMono_necklace hw with ⟨-, h⟩ | ⟨m, c, hm, -, h⟩
    · exact .inl (by rw [univFac, List.map_id, h])
    · refine .inr ⟨.trace m, c, by rw [univFac, List.map_id, h], ?_, ?_⟩
      · rw [Fac.gh, hm, hw]; rfl
      · rw [Fac.nO, hm, hw]; rfl

/-- **The contraction of a generator.** -/
theorem contraction_univFac (lam : ℂ) (v : PolyField 3) (f : Fac DIdx) (hf : f.Good) :
    contraction lam v (univFac id f) ∈ moveSpan (-1) 3 [f] := by
  rcases univFac_eq hf with h | ⟨g, z, h, hg⟩
  · rw [h, map_zero]; exact Submodule.zero_mem _
  rw [h, map_smul, contraction_gen]
  refine Submodule.smul_mem _ _ ?_
  cases g with
  | closed I k p =>
    obtain ⟨hg1, hg2⟩ := hg
    have hI := Finset.card_le_univ I
    rw [Fintype.card_fin] at hI
    refine toGen_mem_moveSpan (k + 1) (d := 3 - I.card + 1) ?_ (fun _ => by omega)
      (closedContraction_mem v (Submodule.smul_mem _ _ (sym_mem_formSpan (by omega) p)))
    rw [hg1]
    push_cast [Nat.cast_sub hI]
    ring
  | trace m =>
    obtain ⟨hg1, hg2⟩ := hg
    have hm : m.word.length = m.word.length - 1 + 1 := (Nat.sub_add_cancel m.length_pos).symm
    change _ • contractUniv lam v (.word (m.word.length - 1)) _ ∈ _
    refine Submodule.smul_mem _ _ ?_
    have hZ := cyclicMono_mem hm
    generalize cyclicMono (m.word.length - 1) m.word = Z at hZ
    generalize m.word.length - 1 = n at hm hZ
    have h1 : toUniv lam (.form 0) (formContraction v (wordClass n Z)) ∈ moveSpan (-1) 3 [f] := by
      have h2 : IsHomogeneous formDegree ((n + 1 : ℕ) : ℤ) (formContraction v (wordClass n Z)) :=
        ((HTProof.Graded.formContraction_formDegree v).homogeneous (HTProof.Graded.wordClass_homogeneous hZ.1)).cast (by push_cast; ring)
      refine toGen_mem_moveSpan 0 (d := n + 1) ?_ (fun h => by omega) (ofForm_mem h2)
      rw [hg1, hm]
      push_cast
      ring
    cases n with
    | zero => exact h1
    | succ n =>
      refine Submodule.add_mem _ h1 (Submodule.smul_mem _ _ (ofWord_mem_moveSpan n ?_ (by omega) (by omega) _))
      rw [hg1, hm]
      push_cast
      ring

/-- **The Lie derivative of a generator.** -/
theorem lie_univFac {lam : ℂ} (hlam : lam ≠ 0) (v : PolyField 3) (f : Fac DIdx) (hf : f.Good) :
    lie lam v (univFac id f) ∈ moveSpan 0 0 [f] := by
  rcases univFac_eq hf with h | ⟨g, z, h, hg⟩
  · rw [h, map_zero]; exact Submodule.zero_mem _
  rw [h, map_smul]
  refine Submodule.smul_mem _ _ ?_
  cases g with
  | closed I k p =>
    obtain ⟨hg1, hg2⟩ := hg
    have hI := Finset.card_le_univ I
    rw [Fintype.card_fin] at hI
    obtain ⟨Z, hZ, h1⟩ := exists_ofForm I p
    have h2 : univGen (.closed I k p) = toUniv lam (.form k) ((genFactor I k)⁻¹ • Z) := by rw [toUniv_form, map_smul, h1, univGen_closed_eq]
    rw [h2, lie_toUniv hlam v (.form k) (Submodule.smul_mem _ _ hZ), toUniv_form]
    refine toGen_mem_moveSpan k (d := 3 - I.card) ?_ (fun _ => by omega) (ofForm_fieldLie_mem v k ?_)
    · rw [hg1]
      push_cast [Nat.cast_sub hI]
      ring
    · rw [map_smul, h1]
      exact Submodule.smul_mem _ _ (sym_mem_formSpan (by omega) p)
  | trace m =>
    obtain ⟨hg1, hg2⟩ := hg
    have hm : m.word.length = m.word.length - 1 + 1 := (Nat.sub_add_cancel m.length_pos).symm
    have h2 : univGen (.trace m) = toUniv lam (.word (m.word.length - 1)) ((wordFactor lam (m.word.length - 1))⁻¹ • cyclicMono (m.word.length - 1) m.word) := by
      rw [map_smul, toUniv_word, inv_smul_smul₀ (wordFactor_ne_zero hlam _), ofWord_cyclicMono hm, univTrace_necklace]
    rw [h2, lie_toUniv hlam v (.word _) (Submodule.smul_mem _ _ (cyclicMono_mem hm)), toUniv_word]
    exact Submodule.smul_mem _ _ (ofWord_mem_moveSpan (m.word.length - 1) (by rw [hg1, add_zero]; exact_mod_cast hm.symm) (by omega) (by omega) _)

/-! ### The Casimir element -/

theorem contraction_univMono (lam : ℂ) (v : PolyField 3) {L : Mono DIdx} (hL : L.Good) :
    contraction lam v (univMono id L) ∈ moveSpan (-1) 3 L :=
  derivation_univMono (s := reflectFields univOdd 0) (by simpa using contraction_scalar lam v 1) (fun f => ⟨_, univFac_reflect id f⟩)
    (contraction_mul lam v) (contraction_univFac lam v) hL

theorem lie_univMono {lam : ℂ} (hlam : lam ≠ 0) (v : PolyField 3) {L : Mono DIdx} (hL : L.Good) :
    lie lam v (univMono id L) ∈ moveSpan 0 0 L :=
  derivation_univMono (s := id) (by simpa using lie_scalar lam v 1) (fun f => ⟨1, (one_smul _ _).symm⟩) (lie_mul lam v) (lie_univFac hlam v) hL

theorem contraction_lie_univMono {lam : ℂ} (hlam : lam ≠ 0) (v w : PolyField 3) {L : Mono DIdx} (hL : L.Good) :
    contraction lam v (lie lam w (univMono id L)) ∈ moveSpan (-1) 3 L := by
  have h : moveSpan 0 0 L ≤ (moveSpan (-1) 3 L).comap (contraction lam v) := Submodule.span_le.mpr fun x => by
    rintro ⟨L', h1, rfl⟩
    have h2 : moveSpan (-1) 3 L' ≤ moveSpan (-1) 3 L := Submodule.span_le.mpr fun x => by
      rintro ⟨L'', h3, rfl⟩
      refine Submodule.subset_span ⟨L'', ?_, rfl⟩
      have h4 := h1.trans h3
      rwa [zero_add, zero_add] at h4
    exact h2 (contraction_univMono lam v h1.good)
  exact h (lie_univMono hlam w hL)

/-- **The contraction with the Casimir element of a monomial.** -/
theorem casimir_univMono {lam : ℂ} (hlam : lam ≠ 0) {L : Mono DIdx} (hL : L.Good) : casimir lam (univMono id L) ∈ moveSpan (-1) 3 L := by
  rw [casimir_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (contraction_lie_univMono hlam _ _ hL)
    (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => contraction_lie_univMono hlam _ _ hL))
    (Submodule.sum_mem _ fun a _ => Submodule.add_mem _ (contraction_lie_univMono hlam _ _ hL) (contraction_lie_univMono hlam _ _ hL))

/-- A linear map which vanishes on the monomials which are moved from `L` vanishes on the contraction with the Casimir element. -/
theorem casimirIn_ext {lam : ℂ} (hlam : lam ≠ 0) {V : Type*} [AddCommMonoid V] [Module ℂ V] {f f' : UnivIn →ₗ[ℂ] V} {L : Mono DIdx}
    (hL : L.Good) (h : ∀ L', Moved (-1) 3 L L' → f (monoIn L') = f' (monoIn L')) : f (casimirIn hlam (monoIn L)) = f' (casimirIn hlam (monoIn L)) := by
  rw [monoIn, casimirIn_apply]
  refine LinearMap.eqOn_span (f := f ∘ₗ algToUnivIn) (g := f' ∘ₗ algToUnivIn) (fun x => ?_) (casimir_univMono hlam hL)
  rintro ⟨L', h1, rfl⟩
  exact h L' h1

/-- **The number of closed letters and traces together** does not change. -/
theorem casimirIn_letters {lam : ℂ} (hlam : lam ≠ 0) (R : ℕ) (u : UnivIn) :
    univLetterProjIn R (casimirIn hlam u) = casimirIn hlam (univLetterProjIn R u) := by
  refine LinearMap.congr_fun (f := univLetterProjIn R ∘ₗ casimirIn hlam) (g := casimirIn hlam ∘ₗ univLetterProjIn R) (univIn_ext fun L hL => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, monoIn_letters]
  split_ifs with h
  · exact casimirIn_ext hlam (f' := LinearMap.id) hL fun L' h1 => by rw [monoIn_letters, h1.letters, ite_eq_left h]; rfl
  · rw [map_zero]
    exact casimirIn_ext hlam (f' := 0) hL fun L' h1 => by rw [monoIn_letters, h1.letters, ite_eq_right h]; rfl

/-- **The ghost number** is lower by one. -/
theorem casimirIn_gh {lam : ℂ} (hlam : lam ≠ 0) (g : ℤ) (u : UnivIn) :
    univGhProjIn g (casimirIn hlam u) = casimirIn hlam (univGhProjIn (g + 1) u) := by
  refine LinearMap.congr_fun (f := univGhProjIn g ∘ₗ casimirIn hlam) (g := casimirIn hlam ∘ₗ univGhProjIn (g + 1)) (univIn_ext fun L hL => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, monoIn_gh]
  split_ifs with h
  · exact casimirIn_ext hlam (f' := LinearMap.id) hL fun L' h1 => by rw [monoIn_gh, h1.gh, ite_eq_left (by omega)]; rfl
  · rw [map_zero]
    exact casimirIn_ext hlam (f' := 0) hL fun L' h1 => by rw [monoIn_gh, h1.gh, ite_eq_right (by omega)]; rfl

/-- **The number of open letters**: at most three of them are removed. -/
theorem casimirIn_openDeg {lam : ℂ} (hlam : lam ≠ 0) (q : ℕ) (u : UnivIn) : univOpenDegProjIn q (casimirIn hlam u) =
    univOpenDegProjIn q (casimirIn hlam (∑ p ∈ Finset.range (q + 4), univOpenDegProjIn p u)) := by
  refine LinearMap.congr_fun (f := univOpenDegProjIn q ∘ₗ casimirIn hlam)
    (g := univOpenDegProjIn q ∘ₗ casimirIn hlam ∘ₗ ∑ p ∈ Finset.range (q + 4), univOpenDegProjIn p) (univIn_ext fun L hL => ?_) u |>.trans ?_
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply]
    simp only [monoIn_openDeg]
    by_cases h : L.nO < q + 4
    · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr h)]
    · rw [Finset.sum_ite_eq, ite_eq_right (fun h1 => h (Finset.mem_range.mp h1)), map_zero, map_zero]
      exact casimirIn_ext hlam (f' := 0) hL fun L' h1 => by
        have h2 := h1.ge
        rw [monoIn_openDeg, ite_eq_right (by omega)]; rfl
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply]

end BCOV.Recursion
end

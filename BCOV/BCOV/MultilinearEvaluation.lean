module

public import BCOV.MultilinearJets

/-!
# Traces from multilinear functionals

An element of `AuxAlg p` which is linear in each of the auxiliary fields is a sum of products `(∏_r ∂^{q_r} aux_r) * u`, where `u` has only
closed fields. The map `auxEvalAlg p F C` sends this product to `F q * C u`. Let `F q` be the product of the traces along the cycles of a
permutation `σ`, in which the letter `r` is `∂^{q_r} A` (`univPermTrace`). This gives the map `psiAlg p σ` to the universal algebra.

`projUnivAlg K p` is the average over `σ` of the maps `psiAlg p σ` after the `p` derivatives in the test fields of `σ`. It is a left
inverse of the evaluation at the rank `K ≥ p`, see `BCOV.LargeRank`.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing hiding blockSign
open HTProof.Pairing.Operator TracedSuperAlg
open scoped Classical

/-- The number of letters `aux r`. -/
def auxSlotCount (p : ℕ) (r : Fin p) : AuxField p → ℕ
  | .closed _ _ => 0
  | .aux s => if s = r then 1 else 0

/-- The monomial `m` has exactly one letter of each auxiliary field. -/
def IsAuxMultilinear (p : ℕ) (m : SuperMono (auxOdd p) 3) : Prop :=
  ∀ r : Fin p, monoWeight (auxOdd p) 3 (fun j => auxSlotCount p r j.1) m = 1

theorem isAuxMultilinear_exists_unique {p : ℕ} {m : SuperMono (auxOdd p) 3}
    (hm : IsAuxMultilinear p m) (r : Fin p) :
    ∃! q : Fin 3 → ℕ, m.1 ⟨(.aux r, q), rfl⟩ = 1 ∧
      ∀ q' : Fin 3 → ℕ, q' ≠ q → m.1 ⟨(.aux r, q'), rfl⟩ = 0 := by
  have hsum : (∑ j ∈ m.1.support, m.1 j * auxSlotCount p r j.1.1) = 1 := by
    have h1 := hm r
    unfold monoWeight at h1
    have hodd0 : (∑ j ∈ m.2, auxSlotCount p r j.1.1) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases j with ⟨⟨lbl, q⟩, hodd⟩
      cases lbl with
      | closed _ _ => rfl
      | aux _ => simp [auxOdd] at hodd
    rw [hodd0, add_zero, Finsupp.sum] at h1
    simpa only [smul_eq_mul] using h1
  have hex : ∃ j ∈ m.1.support, auxSlotCount p r j.1.1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (∑ j ∈ m.1.support, m.1 j * auxSlotCount p r j.1.1) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hall j hj, mul_zero]
    omega
  rcases hex with ⟨j₀, hj₀, hcnt⟩
  rcases j₀ with ⟨⟨lbl, q₀⟩, hev⟩
  cases lbl with
  | closed _ _ => simp [auxSlotCount] at hcnt
  | aux s =>
    have hsr : s = r := by
      by_contra hne; simp [auxSlotCount, hne] at hcnt
    subst hsr
    have hge1 : 1 ≤ m.1 ⟨(.aux s, q₀), hev⟩ :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₀)
    have hle1 : m.1 ⟨(.aux s, q₀), hev⟩ ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun j => m.1 j * auxSlotCount p s j.1.1)
        (fun _ _ => Nat.zero_le _) hj₀
      rw [hsum] at hle
      simpa [auxSlotCount] using hle
    have hval1 : m.1 ⟨(.aux s, q₀), rfl⟩ = 1 := by omega
    have hother : ∀ q' : Fin 3 → ℕ, q' ≠ q₀ → m.1 ⟨(.aux s, q'), rfl⟩ = 0 := by
      intro q' hne
      by_contra hnz
      have hmem' : (⟨(.aux s, q'), rfl⟩ : EvenJet (auxOdd p) 3) ∈ m.1.support :=
        Finsupp.mem_support_iff.mpr hnz
      have hpair_ne : (⟨(.aux s, q'), rfl⟩ : EvenJet (auxOdd p) 3) ≠ ⟨(.aux s, q₀), rfl⟩ := by
        intro heq
        have := congrArg (fun x : EvenJet (auxOdd p) 3 => x.1.2) heq
        exact hne this
      have hsum2 := Finset.add_le_sum (f := fun j => m.1 j * auxSlotCount p s j.1.1)
        (fun _ _ => Nat.zero_le _) hmem' hj₀ hpair_ne
      rw [hsum] at hsum2
      simp only [auxSlotCount, ↓reduceIte, mul_one] at hsum2
      have hpos' : 1 ≤ m.1 ⟨(.aux s, q'), rfl⟩ := Nat.pos_of_ne_zero hnz
      omega
    refine ⟨q₀, ⟨hval1, hother⟩, ?_⟩
    rintro q₁ ⟨hq₁, _⟩
    by_contra hne
    have := hother q₁ hne
    omega

/-- The multi-indices of the auxiliary letters of such a monomial. -/
def auxTupleOfMono (p : ℕ) (m : SuperMono (auxOdd p) 3) (hm : IsAuxMultilinear p m) :
    Fin p → (Fin 3 → ℕ) :=
  fun r => (isAuxMultilinear_exists_unique hm r).choose

theorem auxTupleOfMono_spec (p : ℕ) (m : SuperMono (auxOdd p) 3) (hm : IsAuxMultilinear p m)
    (r : Fin p) :
    m.1 ⟨(.aux r, auxTupleOfMono p m hm r), rfl⟩ = 1 ∧
      ∀ q' : Fin 3 → ℕ, q' ≠ auxTupleOfMono p m hm r → m.1 ⟨(.aux r, q'), rfl⟩ = 0 :=
  (isAuxMultilinear_exists_unique hm r).choose_spec.1

/-- Such a monomial is the product of its auxiliary letters and of its closed letters. -/
theorem monoToAlg_eq_auxTupleProd_mul_closedToAux (p : ℕ) (m : SuperMono (auxOdd p) 3)
    (hm : IsAuxMultilinear p m) :
    monoToAlg (auxOdd p) 3 m =
      auxTupleProd p (auxTupleOfMono p m hm) *
        closedToAux p (evalAuxOne p (monoToAlg (auxOdd p) 3 m)) := by
  rcases m with ⟨e, s⟩
  let _ := evenJetLinearOrder (auxOdd p) 3
  let _ := oddJetLinearOrder (auxOdd p) 3
  let q := auxTupleOfMono p (e, s) hm
  let isAux : EvenJet (auxOdd p) 3 → Bool := fun j =>
    match j.1.1 with | .aux _ => true | .closed _ _ => false
  have hodd_fix : ∀ L : List (OddJet (auxOdd p) 3),
      closedToAux p (evalAuxOne p ((L.map fun j => jet (auxOdd p) j.1.1 j.1.2).prod)) =
        (L.map fun j => jet (auxOdd p) j.1.1 j.1.2).prod := by
    intro L
    induction L with
    | nil => simp
    | cons b l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, ih]
      congr 1
      rcases b with ⟨⟨lbl, r⟩, hodd⟩
      cases lbl with
      | closed I k => rw [evalAuxOne_closed, closedToAux_jet]
      | aux _ => simp [auxOdd] at hodd
  have haux_list_comm : ∀ (M : List (EvenJet (auxOdd p) 3)) (_ : ∀ j ∈ M, ∃ r, j.1.1 = .aux r)
      (y : AuxAlg p),
      (M.map fun j => jet (auxOdd p) j.1.1 j.1.2 ^ e j).prod * y =
        y * (M.map fun j => jet (auxOdd p) j.1.1 j.1.2 ^ e j).prod := by
    intro M hM y
    induction M with
    | nil => simp
    | cons b' l' ihl =>
      rw [List.map_cons, List.prod_cons, mul_assoc,
        ihl (fun j hj => hM j (List.mem_cons_of_mem _ hj)), ← mul_assoc]
      rcases hM b' List.mem_cons_self with ⟨r, hr⟩
      have hpow_comm : ∀ k : ℕ, jet (auxOdd p) b'.1.1 b'.1.2 ^ k * y =
          y * jet (auxOdd p) b'.1.1 b'.1.2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, mul_assoc, hr, auxJet_comm_all, ← hr, ← mul_assoc, ihk, mul_assoc]
      rw [hpow_comm, mul_assoc]
  have hev_split : ∀ L : List (EvenJet (auxOdd p) 3),
      (L.map fun j => jet (auxOdd p) j.1.1 j.1.2 ^ e j).prod =
        ((L.filter isAux).map fun j => jet (auxOdd p) j.1.1 j.1.2 ^ e j).prod *
        closedToAux p (evalAuxOne p ((L.map fun j => jet (auxOdd p) j.1.1 j.1.2 ^ e j).prod)) := by
    intro L
    induction L with
    | nil => simp
    | cons b l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul]
      conv_lhs => rw [ih]
      rcases b with ⟨⟨lbl, r⟩, hev⟩
      cases lbl with
      | aux idx =>
        have hflt : (⟨(AuxField.aux idx, r), hev⟩ :: l).filter isAux =
            ⟨(AuxField.aux idx, r), hev⟩ :: l.filter isAux :=
          List.filter_cons_of_pos (by rfl)
        rw [hflt, List.map_cons, List.prod_cons, map_pow, evalAuxOne_aux, one_pow, map_one,
          one_mul, mul_assoc]
      | closed I k =>
        have hflt : (⟨(AuxField.closed I k, r), hev⟩ :: l).filter isAux = l.filter isAux :=
          List.filter_cons_of_neg (by simp [isAux])
        rw [hflt, map_pow, evalAuxOne_closed, map_pow, closedToAux_jet]
        have hM : ∀ j ∈ l.filter isAux, ∃ idx, j.1.1 = .aux idx := by
          intro j hj
          have h1 := (List.mem_filter.mp hj).2
          rcases j with ⟨⟨lbl', _⟩, _⟩
          cases lbl' with
          | aux idx => exact ⟨idx, rfl⟩
          | closed _ _ => simp [isAux] at h1
        rw [← mul_assoc,
          ← haux_list_comm (l.filter isAux) hM (jet (auxOdd p) (.closed I k) r ^ e ⟨(.closed I k, r), hev⟩),
          mul_assoc]
  let auxList := (e.support.sort (· ≤ ·)).filter isAux
  let targetList : List (EvenJet (auxOdd p) 3) :=
    (List.finRange p).map fun r => ⟨(.aux r, q r), rfl⟩
  have hperm : auxList.Perm targetList := by
    have hnd1 : auxList.Nodup := (Finset.sort_nodup _ _).filter _
    have hnd2 : targetList.Nodup := by
      refine (List.nodup_finRange p).map ?_
      intro r₁ r₂ h
      have := congrArg (fun x : EvenJet (auxOdd p) 3 => x.1.1) h
      injection this
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun j => ?_
    simp only [auxList, targetList, List.mem_filter, Finset.mem_sort, Finsupp.mem_support_iff,
      List.mem_map, List.mem_finRange, true_and]
    rcases j with ⟨⟨lbl, q'⟩, hev⟩
    cases lbl with
    | closed I k =>
      simp only [isAux, Bool.false_eq_true, and_false, false_iff, not_exists]
      intro r hr
      have h1 : (AuxField.aux r : AuxField p) = AuxField.closed I k :=
        congrArg (fun x : EvenJet (auxOdd p) 3 => x.1.1) hr
      cases h1
    | aux r =>
      simp only [isAux, and_true]
      constructor
      · intro hnz
        refine ⟨r, ?_⟩
        by_contra hne
        have hqne : q' ≠ q r := by
          intro hqeq; apply hne
          apply Subtype.ext; exact Prod.ext rfl hqeq.symm
        exact hnz ((auxTupleOfMono_spec p (e, s) hm r).2 q' hqne)
      · rintro ⟨r', hr'⟩
        have hreq : r' = r := by
          have := congrArg (fun x : EvenJet (auxOdd p) 3 => x.1.1) hr'
          injection this
        subst hreq
        have hqeq : q r' = q' := congrArg (fun x : EvenJet (auxOdd p) 3 => x.1.2) hr'
        subst hqeq
        rw [(auxTupleOfMono_spec p (e, s) hm r').1]
        exact one_ne_zero
  have hprod_aux : (auxList.map fun j => jet (auxOdd p) j.1.1 j.1.2 ^ e j).prod =
      auxTupleProd p q := by
    have hcomm_perm : ∀ {L₁ L₂ : List (EvenJet (auxOdd p) 3)},
        L₁.Perm L₂ → (∀ j ∈ L₁, ∃ r, j.1.1 = .aux r) →
        (L₁.map fun j => jet (auxOdd p) j.1.1 j.1.2 ^ e j).prod =
          (L₂.map fun j => jet (auxOdd p) j.1.1 j.1.2 ^ e j).prod := by
      intro L₁ L₂ hp' haux
      induction hp' with
      | nil => rfl
      | cons x hp ih =>
        rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
          ih (fun j hj => haux j (List.mem_cons_of_mem _ hj))]
      | swap x y l =>
        rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons,
          ← mul_assoc, ← mul_assoc]
        congr 1
        rcases haux x (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨r, hr⟩
        have hpow_c : ∀ (k : ℕ) (z : AuxAlg p),
            jet (auxOdd p) x.1.1 x.1.2 ^ k * z = z * jet (auxOdd p) x.1.1 x.1.2 ^ k := by
          intro k z
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ, mul_assoc, hr, auxJet_comm_all, ← hr, ← mul_assoc, ihk, mul_assoc]
        exact (hpow_c (e x) _).symm
      | trans hp₁ hp₂ ih₁ ih₂ =>
        exact (ih₁ haux).trans (ih₂ fun j hj => haux j (hp₁.symm.subset hj))
    rw [hcomm_perm hperm (by
      intro j hj
      have h1 := (List.mem_filter.mp hj).2
      rcases j with ⟨⟨lbl, _⟩, _⟩
      cases lbl with
      | closed _ _ => simp [isAux] at h1
      | aux r => exact ⟨r, rfl⟩)]
    unfold auxTupleProd targetList
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    have h1 : e ⟨(.aux r, q r), rfl⟩ = 1 := (auxTupleOfMono_spec p (e, s) hm r).1
    change jet (auxOdd p) (.aux r) (q r) ^ e ⟨(.aux r, q r), rfl⟩ = jet (auxOdd p) (.aux r) (q r)
    rw [h1, pow_one]
  unfold monoToAlg evenAlgProd
  rw [map_mul, map_mul, hodd_fix]
  conv_lhs => rw [hev_split, hprod_aux, mul_assoc]

/-- **The evaluation of multilinear elements**: the product `(∏_r ∂^{q_r} aux_r) * u` with a polynomial `u` in the closed fields is
mapped to `F q * C u`, and the monomials which are not multilinear are mapped to zero. -/
def auxEvalAlg (p : ℕ) {R : Type} [Ring R] [Algebra ℂ R]
    (F : (Fin p → (Fin 3 → ℕ)) → R) (C : ClosedAlg →ₐ[ℂ] R) :
    AuxAlg p →ₗ[ℂ] R :=
  LinearMap.comp
    { toFun := fun s => s.toFinsupp.sum fun m c =>
        c • if hm : IsAuxMultilinear p m then
          F (auxTupleOfMono p m hm) * C (evalAuxOne p (monoToAlg (auxOdd p) 3 m))
        else 0
      map_add' := fun x y => by
        simp only [SuperSym.toFinsupp_add]
        exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
      map_smul' := fun r x => by
        simp only [SuperSym.toFinsupp_smul, RingHom.id_apply]
        rw [Finsupp.sum_smul_index' (h := fun m c =>
            c • if hm : IsAuxMultilinear p m then
              F (auxTupleOfMono p m hm) * C (evalAuxOne p (monoToAlg (auxOdd p) 3 m))
            else 0) (fun _ => zero_smul _ _), Finsupp.smul_sum]
        refine Finsupp.sum_congr fun _ _ => by rw [smul_eq_mul, mul_smul] }
    (algToSuperSym (auxOdd p) 3).toLinearMap

theorem auxEvalAlg_monoToAlg (p : ℕ) {R : Type} [Ring R] [Algebra ℂ R]
    (F : (Fin p → (Fin 3 → ℕ)) → R) (C : ClosedAlg →ₐ[ℂ] R)
    (m : SuperMono (auxOdd p) 3) :
    auxEvalAlg p F C (monoToAlg (auxOdd p) 3 m) =
      if hm : IsAuxMultilinear p m then
        F (auxTupleOfMono p m hm) * C (evalAuxOne p (monoToAlg (auxOdd p) 3 m))
      else 0 := by
  unfold auxEvalAlg
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, algToSuperSym_monoToAlg,
    LinearMap.coe_mk, AddHom.coe_mk]
  change (Finsupp.single m (1 : ℂ)).sum (fun m' c =>
      c • if hm : IsAuxMultilinear p m' then
        F (auxTupleOfMono p m' hm) * C (evalAuxOne p (monoToAlg (auxOdd p) 3 m'))
      else 0) = _
  rw [Finsupp.sum_single_index (h := fun m' c =>
      c • if hm : IsAuxMultilinear p m' then
        F (auxTupleOfMono p m' hm) * C (evalAuxOne p (monoToAlg (auxOdd p) 3 m'))
      else 0) (zero_smul _ _), one_smul]

/-- The value of `auxEvalAlg p F C` on a product. -/
theorem auxEvalAlg_auxTupleProd_mul_closedToAux (p : ℕ) {R : Type} [Ring R] [Algebra ℂ R]
    (F : (Fin p → (Fin 3 → ℕ)) → R) (C : ClosedAlg →ₐ[ℂ] R)
    (q : Fin p → (Fin 3 → ℕ)) (u : ClosedAlg) :
    auxEvalAlg p F C (auxTupleProd p q * closedToAux p u) = F q * C u := by
  set x := auxTupleProd p q * closedToAux p u
  have hcl_zero : ∀ (w : Jet (AuxField p) 3 → ℕ),
      (∀ I k r, w (.closed I k, r) = 0) →
      gradeProjAlg (auxOdd p) 3 w 0 (closedToAux p u) = closedToAux p u := by
    intro w hw
    induction u using Operator.induction (bcovOdd (glSuper 0)) with
    | c z =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, gradeProjAlg_one]
    | j i r =>
      cases i with
      | openF a => exact (glSuper_zero_index_empty a).elim
      | closed I k =>
        rw [closedToAux_jet]
        have h := gradeProjAlg_jet (auxOdd p) 3 w (.closed I k) r
        rwa [hw I k r] at h
    | mul a b ha hb =>
      rw [map_mul]
      simpa using gradeProjAlg_mul_homog (auxOdd p) 3 w ha hb
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have haux_w : ∀ (w : Jet (AuxField p) 3 → ℕ),
      gradeProjAlg (auxOdd p) 3 w (∑ r : Fin p, w (.aux r, q r)) (auxTupleProd p q) =
        auxTupleProd p q := by
    intro w
    have hlist : ∀ (L : List (Fin p)) (_ : L.Nodup),
        gradeProjAlg (auxOdd p) 3 w (∑ r ∈ L.toFinset, w (.aux r, q r))
            ((L.map fun r => jet (auxOdd p) (.aux r) (q r)).prod) =
          (L.map fun r => jet (auxOdd p) (.aux r) (q r)).prod := by
      intro L hnd
      induction L with
      | nil => simp [gradeProjAlg_one]
      | cons r rest ih =>
        rcases List.nodup_cons.mp hnd with ⟨hr, hrest⟩
        rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hr),
          List.map_cons, List.prod_cons]
        exact gradeProjAlg_mul_homog (auxOdd p) 3 w
          (gradeProjAlg_jet (auxOdd p) 3 w (.aux r) (q r)) (ih hrest)
    unfold auxTupleProd
    have hto : (List.finRange p).toFinset = Finset.univ := by ext r; simp
    simpa only [hto] using hlist (List.finRange p) (List.nodup_finRange p)
  have hsupp : ∀ m ∈ (algToSuperSym (auxOdd p) 3 x).toFinsupp.support,
      ∃ hm : IsAuxMultilinear p m, auxTupleOfMono p m hm = q := by
    intro m hm_supp
    have hweight_eq : ∀ (w : Jet (AuxField p) 3 → ℕ) (d : ℕ),
        gradeProjAlg (auxOdd p) 3 w d x = x → monoWeight (auxOdd p) 3 w m = d := by
      intro w d hgx
      have hc := congrArg (fun z => (algToSuperSym (auxOdd p) 3 z).toFinsupp m) hgx
      simp only [gradeProjAlg, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        algToSuperSym_superSymToAlg, gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.filter_apply] at hc
      by_contra hne
      simp only [hne, ↓reduceIte] at hc
      exact Finsupp.mem_support_iff.mp hm_supp hc.symm
    have hml : IsAuxMultilinear p m := by
      intro r
      have hx1 : gradeProjAlg (auxOdd p) 3 (fun j => auxSlotCount p r j.1) 1 x = x := by
        have h1 := haux_w (fun j => auxSlotCount p r j.1)
        have hsum1 : (∑ s : Fin p, auxSlotCount p r (.aux s)) = 1 := by
          simp [auxSlotCount]
        rw [hsum1] at h1
        have h2 := hcl_zero (fun j => auxSlotCount p r j.1) (fun _ _ _ => rfl)
        simpa only [add_zero] using gradeProjAlg_mul_homog (auxOdd p) 3 _ h1 h2
      exact hweight_eq _ 1 hx1
    refine ⟨hml, ?_⟩
    funext r
    let w_rq : Jet (AuxField p) 3 → ℕ := fun j => if j = (.aux r, q r) then 1 else 0
    have hx_rq : gradeProjAlg (auxOdd p) 3 w_rq 1 x = x := by
      have h1 := haux_w w_rq
      have hsum1 : (∑ s : Fin p, w_rq (.aux s, q s)) = 1 := by
        rw [Finset.sum_eq_single r]
        · simp [w_rq]
        · intro s _ hsr
          have hne : ((.aux s, q s) : Jet (AuxField p) 3) ≠ (.aux r, q r) := fun h =>
            hsr (AuxField.aux.inj (congrArg Prod.fst h))
          simp [w_rq, hne]
        · intro h; exact (h (Finset.mem_univ r)).elim
      rw [hsum1] at h1
      have h2 := hcl_zero w_rq (fun I k r' => by simp [w_rq])
      simpa only [add_zero] using gradeProjAlg_mul_homog (auxOdd p) 3 w_rq h1 h2
    have hmw1 := hweight_eq w_rq 1 hx_rq
    have hm1 : m.1 ⟨(.aux r, q r), rfl⟩ = 1 := by
      unfold monoWeight at hmw1
      have hodd0 : (∑ j ∈ m.2, w_rq j.1) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rcases j with ⟨⟨lbl, _⟩, hodd⟩
        cases lbl with
        | closed _ _ => simp [w_rq]
        | aux _ => simp [auxOdd] at hodd
      rw [hodd0, add_zero] at hmw1
      by_cases hmem : (⟨(.aux r, q r), rfl⟩ : EvenJet (auxOdd p) 3) ∈ m.1.support
      · rw [Finsupp.sum, Finset.sum_eq_single (⟨(.aux r, q r), rfl⟩ : EvenJet (auxOdd p) 3)] at hmw1
        · simpa [w_rq] using hmw1
        · intro j _ hjne
          have hne : j.1 ≠ (.aux r, q r) := fun h => hjne (Subtype.ext h)
          simp [w_rq, hne]
        · intro h; exact (h hmem).elim
      · have h0 : m.1.sum (fun j k => k • w_rq j.1) = 0 := by
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : j.1 ≠ (.aux r, q r) := fun h => hmem (by convert hj; exact Subtype.ext h.symm)
          simp [w_rq, hne]
        omega
    by_contra hne
    have h0 := (auxTupleOfMono_spec p m hml r).2 (q r) (Ne.symm hne)
    omega
  have hx_sum : x = ∑ m ∈ (algToSuperSym (auxOdd p) 3 x).toFinsupp.support,
      ((algToSuperSym (auxOdd p) 3 x).toFinsupp m) • monoToAlg (auxOdd p) 3 m := by
    have hinv := (superSymToAlg_algToSuperSym (auxOdd p) 3 x).symm
    simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
  have hev_x : evalAuxOne p x = u := by
    simp only [x, map_mul, evalAuxOne_auxTupleProd, evalAuxOne_closedToAux, one_mul]
  calc auxEvalAlg p F C x
      = ∑ m ∈ (algToSuperSym (auxOdd p) 3 x).toFinsupp.support,
          ((algToSuperSym (auxOdd p) 3 x).toFinsupp m) •
            auxEvalAlg p F C (monoToAlg (auxOdd p) 3 m) := by
        conv_lhs => rw [hx_sum]
        simp only [map_sum, map_smul]
    _ = ∑ m ∈ (algToSuperSym (auxOdd p) 3 x).toFinsupp.support,
          ((algToSuperSym (auxOdd p) 3 x).toFinsupp m) •
            (F q * C (evalAuxOne p (monoToAlg (auxOdd p) 3 m))) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rcases hsupp m hm with ⟨hml, hqeq⟩
        rw [auxEvalAlg_monoToAlg]
        simp only [hml, ↓reduceDIte, hqeq]
    _ = F q * C (evalAuxOne p (∑ m ∈ (algToSuperSym (auxOdd p) 3 x).toFinsupp.support,
          ((algToSuperSym (auxOdd p) 3 x).toFinsupp m) • monoToAlg (auxOdd p) 3 m)) := by
        simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    _ = F q * C u := by rw [← hx_sum, hev_x]

/-- Let `D` be an even derivation of `R` which is compatible with `C`, and which acts on `F q` by adding `e_c` to the multi-indices one
after the other. Then `auxEvalAlg p F C` maps `∂_c` to `D`. -/
theorem auxEvalAlg_deriv (p : ℕ) {R : Type} [Ring R] [Algebra ℂ R]
    (F : (Fin p → (Fin 3 → ℕ)) → R) (C : ClosedAlg →ₐ[ℂ] R)
    (c : Fin 3) (D_R : R →ₗ[ℂ] R)
    (hD_mul : ∀ a b : R, D_R (a * b) = D_R a * b + a * D_R b)
    (hD_C : ∀ u : ClosedAlg, D_R (C u) = C ((derivatives (bcovOdd (glSuper 0)) 3).D c u))
    (hD_F : ∀ q : Fin p → (Fin 3 → ℕ),
      D_R (F q) = ∑ r : Fin p, F (Function.update q r (q r + Pi.single c 1)))
    (x : AuxAlg p) :
    auxEvalAlg p F C ((derivatives (auxOdd p) 3).D c x) = D_R (auxEvalAlg p F C x) := by
  have hx_sum : x = ∑ m ∈ (algToSuperSym (auxOdd p) 3 x).toFinsupp.support,
      ((algToSuperSym (auxOdd p) 3 x).toFinsupp m) • monoToAlg (auxOdd p) 3 m := by
    have hinv := (superSymToAlg_algToSuperSym (auxOdd p) 3 x).symm
    simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
  conv_lhs => rw [hx_sum]
  conv_rhs => rw [hx_sum]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  by_cases hm : IsAuxMultilinear p m
  · have hfac := monoToAlg_eq_auxTupleProd_mul_closedToAux p m hm
    set q := auxTupleOfMono p m hm
    set u := evalAuxOne p (monoToAlg (auxOdd p) 3 m)
    rw [hfac, Derivatives.leibniz, auxTupleProd_deriv, closedToAux_deriv, Finset.sum_mul,
      map_add, map_sum, auxEvalAlg_auxTupleProd_mul_closedToAux,
      auxEvalAlg_auxTupleProd_mul_closedToAux, hD_mul, hD_F, hD_C, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => auxEvalAlg_auxTupleProd_mul_closedToAux p F C _ u
  · rw [auxEvalAlg_monoToAlg]
    simp only [hm, ↓reduceDIte, map_zero]
    unfold IsAuxMultilinear at hm
    push Not at hm
    rcases hm with ⟨r, hr_ne⟩
    set d := monoWeight (auxOdd p) 3 (fun j => auxSlotCount p r j.1) m
    have hm_homog : gradeProjAlg (auxOdd p) 3 (fun j => auxSlotCount p r j.1) d
        (monoToAlg (auxOdd p) 3 m) = monoToAlg (auxOdd p) 3 m := by
      rw [gradeProjAlg_monoToAlg]; simp [d]
    have hDm_homog : gradeProjAlg (auxOdd p) 3 (fun j => auxSlotCount p r j.1) d
        ((derivatives (auxOdd p) 3).D c (monoToAlg (auxOdd p) 3 m)) =
        (derivatives (auxOdd p) 3).D c (monoToAlg (auxOdd p) 3 m) := by
      rw [gradeProjAlg_deriv_of_labelOnly (auxOdd p) 3 (auxSlotCount p r) d c, hm_homog]
    set y := (derivatives (auxOdd p) 3).D c (monoToAlg (auxOdd p) 3 m)
    have hy_sum : y = ∑ m' ∈ (algToSuperSym (auxOdd p) 3 y).toFinsupp.support,
        ((algToSuperSym (auxOdd p) 3 y).toFinsupp m') • monoToAlg (auxOdd p) 3 m' := by
      have hinv := (superSymToAlg_algToSuperSym (auxOdd p) 3 y).symm
      simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
    conv_lhs => rw [hy_sum]
    rw [map_sum]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [map_smul, auxEvalAlg_monoToAlg]
    have hm'_w : monoWeight (auxOdd p) 3 (fun j => auxSlotCount p r j.1) m' = d := by
      have hc := congrArg (fun z => (algToSuperSym (auxOdd p) 3 z).toFinsupp m') hDm_homog
      simp only [gradeProjAlg, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        algToSuperSym_superSymToAlg, gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.filter_apply] at hc
      by_contra hne
      simp only [hne, ↓reduceIte] at hc
      exact Finsupp.mem_support_iff.mp hm' hc.symm
    have hnot : ¬IsAuxMultilinear p m' := fun hml => hr_ne (hm'_w ▸ hml r)
    simp [hnot]

/-- If `C` and `F` are compatible with the constant terms, then so is `auxEvalAlg p F C`. -/
theorem constant_auxEvalAlg {ι' : Type} {odd' : ι' → Bool} {H' : ℕ} (p : ℕ)
    (F : (Fin p → (Fin 3 → ℕ)) → Alg odd' H') (C : ClosedAlg →ₐ[ℂ] Alg odd' H')
    (hF0 : 0 < p → ∀ q, constant odd' H' (F q) = 0)
    (hF_zero : p = 0 → ∀ q, F q = 1)
    (hC : ∀ u : ClosedAlg, constant odd' H' (C u) = constant (bcovOdd (glSuper 0)) 3 u)
    (x : AuxAlg p) (hx : constant (auxOdd p) 3 x = 0) :
    constant odd' H' (auxEvalAlg p F C x) = 0 := by
  cases p with
  | zero =>
    have h1 : ∀ y : AuxAlg 0, y = closedToAux 0 (evalAuxOne 0 y) := by
      intro y
      induction y using Operator.induction (auxOdd 0) with
      | c z => simp [AlgHom.commutes]
      | j i q =>
        cases i with
        | closed I k => rw [evalAuxOne_closed, closedToAux_jet]
        | aux r => exact r.elim0
      | mul u v hu hv => rw [map_mul, map_mul, ← hu, ← hv]
      | add u v hu hv => rw [map_add, map_add, ← hu, ← hv]
    have h2 : auxEvalAlg 0 F C x = C (evalAuxOne 0 x) := by
      conv_lhs => rw [h1 x]
      have hmul : closedToAux 0 (evalAuxOne 0 x) = auxTupleProd 0 Fin.elim0 * closedToAux 0 (evalAuxOne 0 x) := by
        change _ = 1 * _; rw [one_mul]
      rw [hmul, auxEvalAlg_auxTupleProd_mul_closedToAux, hF_zero rfl, one_mul]
    rw [h2, hC]
    have hc0 : constant (bcovOdd (glSuper 0)) 3 (evalAuxOne 0 x) = constant (auxOdd 0) 3 x := by
      conv_rhs => rw [h1 x]
      exact (constant_closedToAux 0 _).symm
    rw [hc0, hx]
  | succ p =>
    have hx_sum : x = ∑ m ∈ (algToSuperSym (auxOdd (p + 1)) 3 x).toFinsupp.support,
        ((algToSuperSym (auxOdd (p + 1)) 3 x).toFinsupp m) • monoToAlg (auxOdd (p + 1)) 3 m := by
      have hinv := (superSymToAlg_algToSuperSym (auxOdd (p + 1)) 3 x).symm
      simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
    conv_lhs => rw [hx_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul, map_smul, auxEvalAlg_monoToAlg]
    split_ifs with hm
    · rw [map_mul, hF0 (Nat.succ_pos p), zero_mul, smul_zero]
    · simp

/-- The derivative of a product of traces acts on its letters one after the other. -/
theorem derivUniv_univPermTrace (p : ℕ) (σ : Equiv.Perm (Fin p)) (c : Fin 3)
    (q : Fin p → (Fin 3 → ℕ)) :
    derivUniv c (univPermTrace p σ q) =
      ∑ r : Fin p, univPermTrace p σ (Function.update q r (q r + Pi.single c 1)) := by
  have hspec := cyclesOf_spec σ
  have hlist : ∀ (L : List (List (Fin p))),
      L.flatten.Nodup →
      derivUniv c ((L.map fun cyc => univTrace (cyc.map q)).prod) =
        ∑ r ∈ L.flatten.toFinset,
          (L.map fun cyc => univTrace (cyc.map (Function.update q r (q r + Pi.single c 1)))).prod := by
    intro L hnd
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.flatten_nil, List.toFinset_nil, Finset.sum_empty]
      rw [show (1 : UnivAlg) = algebraMap ℂ UnivAlg 1 from (map_one _).symm, derivUniv_scalar]
    | cons cyc rest ih =>
      rw [List.flatten_cons] at hnd
      have hnd_cyc : cyc.Nodup := (List.nodup_append.mp hnd).1
      have hnd_rest : rest.flatten.Nodup := (List.nodup_append.mp hnd).2.1
      have hdisj : ∀ x ∈ cyc, ∀ y ∈ rest.flatten, x ≠ y := (List.nodup_append.mp hnd).2.2
      rw [List.map_cons, List.prod_cons, derivUniv_mul, derivUniv_univTrace, ih hnd_rest]
      rw [List.flatten_cons, List.toFinset_append,
        Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
          hdisj x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl)]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_bij (fun (t : Fin (cyc.map q).length) _ =>
            cyc[t.val]'(by simpa using t.isLt)) ?_ ?_ ?_ ?_
        · intro t _
          rw [List.mem_toFinset]; exact List.getElem_mem _
        · intro t₁ _ t₂ _ heq
          have hlen1 : t₁.val < cyc.length := by simpa using t₁.isLt
          have hlen2 : t₂.val < cyc.length := by simpa using t₂.isLt
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_cyc).mp heq)
        · intro r hr
          rcases List.getElem_of_mem (List.mem_toFinset.mp hr) with ⟨i, hi, rfl⟩
          exact ⟨⟨i, by simpa using hi⟩, Finset.mem_univ _, rfl⟩
        · intro t _
          have ht : t.val < cyc.length := by simpa using t.isLt
          let r₀ := cyc[t.val]'ht
          rw [List.map_cons, List.prod_cons]
          congr 1
          · congr 1
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp only [List.length_set, List.length_map] at hi1 hi2
              rw [List.getElem_set, List.getElem_map]
              by_cases hit : t.val = i
              · subst hit
                rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
                simp
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hit), List.getElem_map]
                have hne : cyc[i] ≠ r₀ := fun heq =>
                  hit ((List.Nodup.getElem_inj_iff hnd_cyc).mp heq).symm
                rw [Function.update_of_ne hne]
          · congr 1
            refine List.map_congr_left fun cyc' hcyc' => ?_
            congr 1
            refine List.map_congr_left fun s hs => ?_
            have hs_flat : s ∈ rest.flatten := List.mem_flatten.mpr ⟨cyc', hcyc', hs⟩
            have hne : s ≠ r₀ := fun heq =>
              hdisj r₀ (List.getElem_mem ht) s hs_flat heq.symm
            rw [Function.update_of_ne hne]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_flat : r ∈ rest.flatten := List.mem_toFinset.mp hr
        rw [List.map_cons, List.prod_cons]
        congr 1; congr 1
        refine List.map_congr_left fun s hs => ?_
        have hne : s ≠ r := hdisj s hs r hr_flat
        rw [Function.update_of_ne hne]
  unfold univPermTrace
  rw [hlist (cyclesOf σ) hspec.2.1]
  have hto : (cyclesOf σ).flatten.toFinset = Finset.univ := by
    ext r; simp [List.mem_toFinset, hspec.2.2 r]
  rw [hto]

/-- The map to the universal algebra which gives the traces along the cycles of `σ`. -/
def psiAlg (p : ℕ) (σ : Equiv.Perm (Fin p)) : AuxAlg p →ₗ[ℂ] UnivAlg :=
  auxEvalAlg p (univPermTrace p σ) closedToUniv

theorem psiAlg_auxTupleProd_mul_closedToAux (p : ℕ) (σ : Equiv.Perm (Fin p))
    (q : Fin p → (Fin 3 → ℕ)) (u : ClosedAlg) :
    psiAlg p σ (auxTupleProd p q * closedToAux p u) = univPermTrace p σ q * closedToUniv u :=
  auxEvalAlg_auxTupleProd_mul_closedToAux p (univPermTrace p σ) closedToUniv q u

theorem psiAlg_deriv (p : ℕ) (σ : Equiv.Perm (Fin p)) (c : Fin 3) (x : AuxAlg p) :
    psiAlg p σ ((derivatives (auxOdd p) 3).D c x) = derivUniv c (psiAlg p σ x) :=
  auxEvalAlg_deriv p (univPermTrace p σ) closedToUniv c (derivUniv c)
    (derivUniv_mul c) (derivUniv_closedToUniv c) (derivUniv_univPermTrace p σ c) x

theorem constant_psiAlg (p : ℕ) (σ : Equiv.Perm (Fin p)) (x : AuxAlg p)
    (hx : constant (auxOdd p) 3 x = 0) :
    constant univOdd 0 (psiAlg p σ x) = 0 :=
  constant_auxEvalAlg p (univPermTrace p σ) closedToUniv
    (fun hp q => by
      have hspec := cyclesOf_spec σ
      have hne : cyclesOf σ ≠ [] := by
        intro hnil
        have hmem := hspec.2.2 ⟨0, hp⟩
        rw [hnil] at hmem; simp at hmem
      cases hc : cyclesOf σ with
      | nil => exact (hne hc).elim
      | cons cyc rest =>
        unfold univPermTrace
        rw [hc, List.map_cons, List.prod_cons, map_mul]
        have hc0 : constant univOdd 0 (univTrace (cyc.map q)) = 0 := by
          unfold univTrace; cases wordToNecklace _ <;> simp [univGen, constant_jet]
        rw [hc0, zero_mul])
    (fun hp q => by
      subst hp
      unfold univPermTrace
      have hnil : cyclesOf σ = [] := by
        cases hc : cyclesOf σ with
        | nil => rfl
        | cons cyc rest =>
          rcases (cyclesOf_spec σ).1 cyc (hc ▸ List.mem_cons_self) with ⟨x, _⟩
          exact x.elim0
      rw [hnil]; rfl)
    (fun u => by
      rw [← constant_evalUnivAlg 0, evalUnivAlg_closedToUniv]
      have hid : closedEmbed 0 u = u := by
        induction u using Operator.induction (bcovOdd (glSuper 0)) with
        | c z => simp [AlgHom.commutes]
        | j i q =>
          cases i with
          | openF a => exact (glSuper_zero_index_empty a).elim
          | closed I k => unfold closedEmbed; exact Operator.lift_jet _ _ _ (BCOVField.closed I k) q
        | mul a b ha hb => rw [map_mul, ha, hb]
        | add a b ha hb => rw [map_add, ha, hb]
      rw [hid])
    x hx

def psiOp (p : ℕ) (σ : Equiv.Perm (Fin p)) : AuxOp p →ₗ[ℂ] UnivOp :=
  LinearMap.codRestrict (positive univOdd 0)
    ((psiAlg p σ).comp (positive (auxOdd p) 3).subtype)
    (fun x => constant_psiAlg p σ x.val x.prop)

def psiIn (p : ℕ) (σ : Equiv.Perm (Fin p)) : AuxIn p →ₗ[ℂ] UnivIn :=
  (totalsOp (auxOdd p) 3).mapQ totalsUniv (psiOp p σ) (by
    refine iSup_le fun c => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : psiOp p σ (partialOp (auxOdd p) c x) = derivUnivOp c (psiOp p σ x) := by
      apply Subtype.ext; exact psiAlg_deriv p σ c x.val
    rw [h]
    exact Submodule.mem_iSup_of_mem c ⟨psiOp p σ x, rfl⟩)

theorem psiIn_algToIn (p : ℕ) (σ : Equiv.Perm (Fin p)) (x : AuxAlg p) :
    psiIn p σ (algToIn (auxOdd p) 3 x) = algToUnivIn (psiAlg p σ x) := by
  change totalsUniv.mkQ (psiOp p σ (remove (auxOdd p) 3 x)) =
    totalsUniv.mkQ (remove univOdd 0 (psiAlg p σ x))
  congr 1; apply Subtype.ext
  change psiAlg p σ (remove (auxOdd p) 3 x).val = (remove univOdd 0 (psiAlg p σ x)).val
  have hrm := constant_psiAlg p σ (remove (auxOdd p) 3 x).val (remove (auxOdd p) 3 x).prop
  rw [remove_val, map_sub] at hrm
  rw [remove_val, remove_val, map_sub]
  cases p with
  | zero =>
    have hsc : psiAlg 0 σ (algebraMap ℂ (AuxAlg 0) (constant (auxOdd 0) 3 x)) =
        algebraMap ℂ UnivAlg (constant (auxOdd 0) 3 x) := by
      have h1 : algebraMap ℂ (AuxAlg 0) (constant (auxOdd 0) 3 x) =
          auxTupleProd 0 Fin.elim0 * closedToAux 0 (algebraMap ℂ ClosedAlg (constant (auxOdd 0) 3 x)) := by
        change _ = 1 * _; rw [one_mul, AlgHom.commutes]
      rw [h1, psiAlg_auxTupleProd_mul_closedToAux]
      have hu : univPermTrace 0 σ Fin.elim0 = 1 := by
        unfold univPermTrace
        cases hc : cyclesOf σ with
        | nil => rfl
        | cons cyc _ =>
          rcases (cyclesOf_spec σ).1 cyc (hc ▸ List.mem_cons_self) with ⟨r, _⟩
          exact r.elim0
      rw [hu, one_mul, AlgHom.commutes]
    rw [hsc] at hrm ⊢
    rw [map_sub, AlgHom.commutes] at hrm
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hrm
    rw [sub_eq_zero.mp hrm]
  | succ p =>
    have hsc : psiAlg (p + 1) σ (algebraMap ℂ (AuxAlg (p + 1)) (constant (auxOdd (p + 1)) 3 x)) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
      have h1 : (1 : AuxAlg (p + 1)) = monoToAlg (auxOdd (p + 1)) 3 (0, ∅) := by
        simp [monoToAlg, evenAlgProd]
      rw [h1, psiAlg, auxEvalAlg_monoToAlg]
      have hnot : ¬IsAuxMultilinear (p + 1) (0, ∅) := by
        intro hml; have h0 := hml 0; simp [monoWeight] at h0
      simp [hnot]
    rw [hsc, sub_zero] at hrm ⊢
    rw [hrm, map_zero, sub_zero]

/-- **The left inverse of the evaluation** at the rank `K ≥ p`: the average over the permutations `σ` of the maps `psiAlg p σ`, after the
`p` derivatives in the test fields of `σ`. -/
def projUnivAlg (K p : ℕ) (hKp : p ≤ K) :
    Alg (bcovOdd (glSuper K)) 3 →ₗ[ℂ] UnivAlg :=
  ((p.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin p),
    ((permTensor K p σ (testTuple K p hKp σ))⁻¹) •
      (psiAlg p σ).comp ((LinearMap.proj (testTuple K p hKp σ)).comp (tensorMapAlg K p))

/-- The left inverse of the evaluation, for local functionals. -/
def projUnivIn (K p : ℕ) (hKp : p ≤ K) :
    In (bcovOdd (glSuper K)) 3 →ₗ[ℂ] UnivIn :=
  ((p.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin p),
    ((permTensor K p σ (testTuple K p hKp σ))⁻¹) •
      (psiIn p σ).comp ((LinearMap.proj (testTuple K p hKp σ)).comp (tensorMapIn K p))

theorem projUnivIn_algToIn (K p : ℕ) (hKp : p ≤ K) (x : Alg (bcovOdd (glSuper K)) 3) :
    projUnivIn K p hKp (algToIn (bcovOdd (glSuper K)) 3 x) =
      algToUnivIn (projUnivAlg K p hKp x) := by
  unfold projUnivIn projUnivAlg
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    tensorMapIn_algToIn, psiIn_algToIn, map_smul, map_sum]

end BCOV
end

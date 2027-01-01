module

public import HTProof.Fields.Embeddings.DerivedWords
public import HTProof.Fields.ParameterMaps

/-!
# Derivations which annihilate the propagator, and the brackets

Layer F. Let `E` be a linear map of fields as in `HTProof.Fields.Embeddings.Maps`, and let an odd derivation annihilate its polynomial propagator
at both ends. If the derivation acts on each letter of each word in a bracket, then the terms in which it acts on one of the two ends of an edge
cancel (`effOutputPoly_annihilate_src`, `effOutputPoly_annihilate_tgt`). The terms in which it acts on a free letter give its value on the
bracket, with the opposite sign (`effWordBracket_deriv_cancel`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Koszul LoopPolynomial OddExtension Graph MvPolynomial TensorProduct

open scoped Classical

section SignAndAlgebraLemmas

variable {n l H T : ℕ} {ι₁ ι₂ R : Type} [Ring R] [Algebra ℂ R]

/-- The sign of a matching if the parity of one free letter changes. -/
theorem signs_flip_free {w : Fin l → Fin (n + 1)} (hw : Monotone w) (p : Matching w)
    (s s' : Finset (Fin l)) (pos : Fin l) (hpos : pos ∈ unused p)
    (hne : ∀ q, q ≠ pos → (q ∈ s' ↔ q ∈ s))
    (hflip : pos ∈ s' ↔ pos ∉ s) :
    signs s' (grouped w) (grouped (rankOf p)) =
      (-1 : ℂ) ^ ((s \ unused p).filter (pos < ·)).card *
        signs s (grouped w) (grouped (rankOf p)) := by
  have hrank_last : ∀ q : Fin l, rankOf p q = Fin.last p.val.card ↔ q ∈ unused p := by
    intro q
    unfold rankOf
    cases hpl : places p q with
    | inl e =>
      simp only [Sum.elim_inl, (Fin.castSucc_lt_last e).ne, false_iff]
      intro hu
      have h1 : (ofLex (label p e)).1 = q := by
        have := congrArg (places p).symm hpl; simpa [places, position] using this.symm
      exact (Finset.mem_filter.mp hu).2 (label p e) (label_mem p e) (h1 ▸ by simp [ends])
    | inr x =>
      cases x with
      | inl e =>
        simp only [Sum.elim_inr, Sum.elim_inl, (Fin.castSucc_lt_last e).ne, false_iff]
        intro hu
        have h2 : (ofLex (label p e)).2 = q := by
          have := congrArg (places p).symm hpl; simpa [places, position] using this.symm
        exact (Finset.mem_filter.mp hu).2 (label p e) (label_mem p e) (h2 ▸ by simp [ends])
      | inr r =>
        simp only [Sum.elim_inr, true_iff]
        have hr : freeLabel p r = q := by
          have := congrArg (places p).symm hpl; simpa [places, position] using this.symm
        exact hr ▸ (unused p).orderEmbOfFin_mem rfl r
  have hgw : ∀ {i j : Fin l}, i < j → grouped w i j := fun hij => by
    unfold grouped
    rcases lt_or_eq_of_le (hw hij.le) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hij⟩
  have hinsert : ∀ (t : Finset (Fin l)), pos ∉ t →
      signs (insert pos t) (grouped w) (grouped (rankOf p)) =
        (-1 : ℂ) ^ ((t \ unused p).filter (pos < ·)).card *
          signs t (grouped w) (grouped (rankOf p)) := by
    intro t ht
    unfold signs
    rw [Finset.prod_insert ht]
    simp_rw [Finset.prod_insert ht]
    rw [Finset.prod_mul_distrib, ite_eq_right (lt_irrefl pos), one_mul]
    have hlt_one : ∏ i ∈ t, (if i < pos then Koszul.flip (grouped w i pos) (grouped (rankOf p) i pos) else 1) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      split_ifs with hip
      · have hg1 : grouped w i pos := hgw hip
        have hg2 : grouped (rankOf p) i pos := by
          unfold grouped
          rw [(hrank_last pos).mpr hpos]
          rcases lt_or_eq_of_le (Fin.le_last (rankOf p i)) with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, hip⟩
        simp [Koszul.flip, hg1, hg2]
      · rfl
    rw [hlt_one, one_mul]
    congr 1
    have hgt : ∀ i ∈ t,
        (if pos < i then Koszul.flip (grouped w pos i) (grouped (rankOf p) pos i) else 1) =
          if pos < i ∧ i ∉ unused p then (-1 : ℂ) else 1 := by
      intro i _
      by_cases hpi : pos < i
      · have hg1 : grouped w pos i := hgw hpi
        by_cases hu : i ∈ unused p
        · have hg2 : grouped (rankOf p) pos i := by
            unfold grouped
            rw [(hrank_last pos).mpr hpos, (hrank_last i).mpr hu]
            exact Or.inr ⟨rfl, hpi⟩
          simp [hpi, hu, Koszul.flip, hg1, hg2]
        · have hlt : rankOf p i < Fin.last p.val.card :=
            lt_of_le_of_ne (Fin.le_last _) (mt (hrank_last i).mp hu)
          have hng2 : ¬ grouped (rankOf p) pos i := by
            unfold grouped
            rw [(hrank_last pos).mpr hpos]
            rintro (hbad | ⟨heq, _⟩)
            · exact not_lt_of_ge (Fin.le_last _) hbad
            · exact hlt.ne heq.symm
          simp [hpi, hu, Koszul.flip, hg1, hng2]
      · simp [hpi]
    rw [Finset.prod_congr rfl hgt, ← Finset.prod_filter, Finset.prod_const]
    congr 2
    ext i
    simp [Finset.mem_filter, Finset.mem_sdiff, and_comm, and_left_comm]
  by_cases hp : pos ∈ s
  · have hp' : pos ∉ s' := fun h => (hflip.mp h) hp
    have hs : s = insert pos s' := by
      ext q; by_cases hq : q = pos
      · subst hq; simp [hp]
      · simp [hq, hne q hq]
    have hsdiff : s \ unused p = s' \ unused p := by
      ext q; by_cases hq : q = pos
      · subst hq; simp [hpos]
      · simp [Finset.mem_sdiff, hne q hq]
    have h := hinsert s' hp'
    rw [← hs, ← hsdiff] at h
    have hsq : (-1 : ℂ) ^ ((s \ unused p).filter (pos < ·)).card *
        (-1 : ℂ) ^ ((s \ unused p).filter (pos < ·)).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [h, ← mul_assoc, hsq, one_mul]
  · have hp' : pos ∈ s' := hflip.mpr hp
    have hs' : s' = insert pos s := by
      ext q; by_cases hq : q = pos
      · subst hq; simp [hp']
      · simp [hq, hne q hq]
    rw [hs']
    exact hinsert s hp

/-- The parities of two fields whose propagator is not zero. -/
theorem JetEmbedding.effPair_parity {odd₁ : ι₁ → Bool} (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H) (i j : ι₁) (hne : E.effPair G rfl i j ≠ 0) :
    (-1 : ℂ) ^ ((odd₁ i).toNat + (odd₁ j).toNat) = (-1 : ℂ) ^ (H + T - 1) := by
  unfold JetEmbedding.effPair at hne
  have hex : ∃ α ∈ (E.coeff i).support, ∃ β ∈ (E.coeff j).support, G.pair α β ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun β hβ => ?_
    rw [hall α hα β hβ, zero_smul]
  obtain ⟨α, hα, β, hβ, hp⟩ := hex
  have h1 := E.parity_eq i α (Finsupp.mem_support_iff.mp hα)
  have h2 := E.parity_eq j β (Finsupp.mem_support_iff.mp hβ)
  rw [← h1, ← h2]
  exact G.parity α β hp

/-- The total parity of the letters at the edges of a matching, if all propagators are not zero. -/
theorem paired_odd_card_pow {odd₁ : ι₁ → Bool} {w : Fin l → Fin (n + 1)}
    (a : Fin l → ι₁) (p : Matching w)
    (hedge : ∀ e : Fin p.val.card,
      (-1 : ℂ) ^ ((odd₁ (a (ofLex (label p e)).1)).toNat +
        (odd₁ (a (ofLex (label p e)).2)).toNat) = (-1 : ℂ) ^ (H + T - 1)) :
    (-1 : ℂ) ^ (oddPlaces odd₁ a \ unused p).card =
      (-1 : ℂ) ^ ((H + T - 1) * p.val.card) := by
  have heq : (oddPlaces odd₁ a \ unused p) =
      Finset.biUnion Finset.univ (fun e : Fin p.val.card =>
        oddPlaces odd₁ a ∩ ends (label p e)) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_inter, unused, Finset.mem_filter, not_forall, not_not]
    constructor
    · rintro ⟨hi, e, he, hie⟩
      obtain ⟨j, rfl⟩ := label_surj p e he
      exact ⟨j, hi, hie⟩
    · rintro ⟨j, hi, hij⟩
      exact ⟨hi, label p j, label_mem p j, hij⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p.val.card))
      (fun e => oddPlaces odd₁ a ∩ ends (label p e)) := by
    intro e₁ _ e₂ _ hne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (p.prop.unique _ (label_mem p e₁) _ (label_mem p e₂) ((label p).injective.ne hne))
  rw [heq, Finset.card_biUnion hdisj, ← Finset.prod_pow_eq_pow_sum]
  have hterm : ∀ e : Fin p.val.card,
      (-1 : ℂ) ^ (oddPlaces odd₁ a ∩ ends (label p e)).card = (-1 : ℂ) ^ (H + T - 1) := by
    intro e
    have hlt : (ofLex (label p e)).1 < (ofLex (label p e)).2 := p.prop.ordered _ (label_mem p e)
    have hc : (oddPlaces odd₁ a ∩ ends (label p e)).card =
        (odd₁ (a (ofLex (label p e)).1)).toNat + (odd₁ (a (ofLex (label p e)).2)).toNat := by
      rw [Finset.inter_comm, ends, Finset.inter_insert, Finset.singleton_inter]
      cases h1 : odd₁ (a (ofLex (label p e)).1) <;> cases h2 : odd₁ (a (ofLex (label p e)).2) <;>
        simp [oddPlaces, h1, h2, hlt.ne]
    rw [hc]
    exact hedge e
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- The coefficient of a product of words if one of them has the additional odd parameter and the opposite parity. -/
theorem collect_update_mark (P : Parameters R)
    (f f' t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R) (v₀ : Fin (n + 1))
    (hp : ∀ i, (-1 : ℂ) ^ (f i + t i) = (-1 : ℂ) ^ (H + T))
    (ht : ∀ i, P.parity (r i) = (-1 : ℂ) ^ t i • r i)
    (hfeq : ∀ i, i ≠ v₀ → f' i = f i)
    (hfflip : (-1 : ℂ) ^ f' v₀ = -(-1 : ℂ) ^ f v₀) :
    collect f' (Function.update t v₀ (t v₀ + 1))
      (Function.update (base P.parity ∘ r) v₀ (mark P.parity (r v₀))) Finset.univ =
      ((-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), f i) * (-1 : ℂ) ^ (n * (H + T))) •
        mark P.parity (collect f t r Finset.univ) := by
  let r' : Fin (n + 1) → Ext P.parity :=
    Function.update (base P.parity ∘ r) v₀ (mark P.parity (r v₀))
  have hlist_sum : ∀ (M : List (Fin (n + 1))) (g : Fin (n + 1) → ℕ), M.Nodup →
      (M.map g).sum = ∑ j ∈ M.toFinset, g j := by
    intro M g hnd
    induction M with
    | nil => simp
    | cons a M ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
  have hlist_prod : ∀ (M : List (Fin (n + 1))) (g : Fin (n + 1) → ℂ), M.Nodup →
      (M.map g).prod = ∏ j ∈ M.toFinset, g j := by
    intro M g hnd
    induction M with
    | nil => simp
    | cons a M ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, List.toFinset_cons,
        Finset.prod_insert (by simp [hnd.1]), ih hnd.2]
  have hparM : ∀ (M : List (Fin (n + 1))),
      P.parity (M.map r).prod = (-1 : ℂ) ^ (M.map t).sum • (M.map r).prod := by
    intro M
    induction M with
    | nil => simp
    | cons b M' ih' =>
      rw [List.map_cons, List.prod_cons, map_mul, ht b, ih', List.map_cons,
        List.sum_cons, pow_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hprod_sorted : ∀ (L : List (Fin (n + 1))), L.Pairwise (· < ·) →
      (v₀ ∉ L → (L.map r').prod = base P.parity (L.map r).prod) ∧
      (v₀ ∈ L → (L.map r').prod =
        (-1 : ℂ) ^ ((L.filter (fun j => decide (v₀ < j))).map t).sum •
          mark P.parity (L.map r).prod) := by
    intro L hpL
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.pairwise_cons] at hpL
      obtain ⟨hno, hyes⟩ := ih hpL.2
      constructor
      · intro hnot
        have ha : a ≠ v₀ := fun h => hnot (h ▸ List.mem_cons_self)
        have hL : v₀ ∉ L := fun h => hnot (List.mem_cons_of_mem a h)
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul, hno hL]
        simp [r', Function.update_of_ne ha]
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hL
        · have hnotL : v₀ ∉ L := fun h => (lt_irrefl v₀) (hpL.1 v₀ h)
          have hfilt : L.filter (fun j => decide (v₀ < j)) = L :=
            List.filter_eq_self.mpr fun j hj => decide_eq_true (hpL.1 j hj)
          rw [List.map_cons, List.prod_cons, hno hnotL, List.map_cons, List.prod_cons,
            List.filter_cons, decide_eq_false (lt_irrefl v₀), hfilt]
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [r']
          rw [Function.update_self, mark_mul_base, hparM L, mul_smul_comm, map_smul]
        · have halt : a < v₀ := hpL.1 v₀ hL
          have hne : a ≠ v₀ := halt.ne
          have hng : ¬ v₀ < a := not_lt_of_gt halt
          rw [List.map_cons, List.prod_cons, hyes hL, List.map_cons, List.prod_cons,
            List.filter_cons, decide_eq_false hng, mul_smul_comm]
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [r']
          rw [Function.update_of_ne hne, Function.comp_apply, base_mul_mark]
  have hp_univ : (indices (Finset.univ : Finset (Fin (n + 1)))).Pairwise (· < ·) := by
    rw [indices_univ, List.pairwise_ofFn]
    exact fun _ _ h => h
  have hmem_univ : v₀ ∈ indices (Finset.univ : Finset (Fin (n + 1))) :=
    (mem_indices _ _).mpr (Finset.mem_univ v₀)
  have hprod_eq := (hprod_sorted _ hp_univ).2 hmem_univ
  have hsum_gt : (((indices (Finset.univ : Finset (Fin (n + 1)))).filter
      (fun j => decide (v₀ < j))).map t).sum =
      ∑ j ∈ Finset.univ.filter (v₀ < ·), t j := by
    have hnd : ((indices (Finset.univ : Finset (Fin (n + 1)))).filter
        (fun j => decide (v₀ < j))).Nodup := (indices_nodup _).filter _
    rw [hlist_sum _ _ hnd]
    congr 1
    ext j
    simp [mem_indices]
  rw [hsum_gt] at hprod_eq
  -- compare the signs `koszulPairs` for `(f', t')` and `(f, t)`
  let t' : Fin (n + 1) → ℕ := Function.update t v₀ (t v₀ + 1)
  have hkp : ∀ (L : List (Fin (n + 1))), L.Pairwise (· < ·) →
      koszulPairs (fun i j => interchange (t' i) (f' j)) L =
        (∏ i ∈ L.toFinset.filter (· < v₀), if v₀ ∈ L then (-1 : ℂ) ^ t i else 1) *
        (∏ j ∈ L.toFinset.filter (v₀ < ·), if v₀ ∈ L then (-1 : ℂ) ^ f j else 1) *
        koszulPairs (fun i j => interchange (t i) (f j)) L := by
    intro L hpL
    induction L with
    | nil => simp [koszulPairs]
    | cons a L ih =>
      rw [List.pairwise_cons] at hpL
      rw [koszulPairs, koszulPairs, ih hpL.2]
      have hndL : L.Nodup := hpL.2.imp fun h => h.ne
      have haL : a ∉ L := fun h => (lt_irrefl a) (hpL.1 a h)
      by_cases hav : a = v₀
      · subst a
        have hvL : v₀ ∉ L := haL
        have hlt_empty : (List.toFinset (v₀ :: L)).filter (· < v₀) = ∅ := by
          ext j; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert,
            List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | hj)
          · exact lt_irrefl _
          · exact not_lt_of_gt (hpL.1 j hj)
        have hgt_eq : (List.toFinset (v₀ :: L)).filter (v₀ < ·) = L.toFinset := by
          ext j; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert,
            List.mem_toFinset]
          constructor
          · rintro ⟨rfl | hj, hlt⟩
            · exact (lt_irrefl _ hlt).elim
            · exact hj
          · intro hj; exact ⟨Or.inr hj, hpL.1 j hj⟩
        have hmap : (L.map fun j => interchange (t' v₀) (f' j)).prod =
            (∏ j ∈ L.toFinset, (-1 : ℂ) ^ f j) * (L.map fun j => interchange (t v₀) (f j)).prod := by
          rw [hlist_prod _ _ hndL, hlist_prod _ _ hndL, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ v₀ := (hpL.1 j (List.mem_toFinset.mp hj)).ne'
          simp only [t', Function.update_self, hfeq j hne, interchange, add_mul, one_mul, pow_add]
          ring
        rw [hlt_empty, hgt_eq, hmap]
        simp [hvL]
        ring
      · by_cases hvL : v₀ ∈ L
        · have hav_lt : a < v₀ := hpL.1 v₀ hvL
          have hmap : (L.map fun j => interchange (t' a) (f' j)).prod =
              (-1 : ℂ) ^ t a * (L.map fun j => interchange (t a) (f j)).prod := by
            rw [hlist_prod _ _ hndL, hlist_prod _ _ hndL]
            have hvm : v₀ ∈ L.toFinset := List.mem_toFinset.mpr hvL
            rw [← Finset.mul_prod_erase _ _ hvm, ← Finset.mul_prod_erase _ _ hvm, ← mul_assoc]
            congr 1
            · simp only [t', Function.update_of_ne hav, interchange]
              rw [mul_comm (t a) (f' v₀), pow_mul, hfflip, neg_pow, ← pow_mul, mul_comm (f v₀) (t a)]
            · refine Finset.prod_congr rfl fun j hj => ?_
              simp [t', Function.update_of_ne hav, hfeq j (Finset.ne_of_mem_erase hj)]
          have hlt_ins : (List.toFinset (a :: L)).filter (· < v₀) =
              insert a (L.toFinset.filter (· < v₀)) := by
            ext j
            simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
            exact ⟨fun ⟨h, hlt⟩ => h.elim Or.inl (fun hj => Or.inr ⟨hj, hlt⟩),
              fun h => h.elim (fun hj => by subst hj; exact ⟨Or.inl rfl, hav_lt⟩)
                (fun ⟨hj, hlt⟩ => ⟨Or.inr hj, hlt⟩)⟩
          have hgt_eq : (List.toFinset (a :: L)).filter (v₀ < ·) = L.toFinset.filter (v₀ < ·) := by
            ext j; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hj, hlt⟩
              · exact (not_lt_of_gt hav_lt hlt).elim
              · exact ⟨hj, hlt⟩
            · rintro ⟨hj, hlt⟩; exact ⟨Or.inr hj, hlt⟩
          have ha_not : a ∉ L.toFinset.filter (· < v₀) := by simp [haL]
          rw [hmap, hlt_ins, hgt_eq, Finset.prod_insert ha_not]
          simp [hvL]
          ring
        · have hv_not : v₀ ∉ a :: L := by simp [Ne.symm hav, hvL]
          have hmap : (L.map fun j => interchange (t' a) (f' j)).prod =
              (L.map fun j => interchange (t a) (f j)).prod := by
            congr 1
            refine List.map_congr_left fun j hj => ?_
            have hjne : j ≠ v₀ := fun h => hvL (h ▸ hj)
            simp [t', Function.update_of_ne hav, hfeq j hjne]
          rw [hmap]
          simp [hvL, hv_not]
  have hkp_univ := hkp _ hp_univ
  have htoFin : (indices (Finset.univ : Finset (Fin (n + 1)))).toFinset = Finset.univ := by
    ext i; simp [mem_indices]
  rw [htoFin] at hkp_univ
  simp only [hmem_univ, ↓reduceIte, Finset.prod_pow_eq_pow_sum] at hkp_univ
  unfold collect
  rw [hkp_univ, hprod_eq, smul_smul, map_smul, smul_smul]
  congr 1
  -- Simplify scalar `(-1)^(∑_{i < v₀} t i) * (-1)^(∑_{j > v₀} f j) * (-1)^(∑_{j > v₀} t j)`
  have hgt_combine :
      (-1 : ℂ) ^ (∑ j ∈ Finset.univ.filter (v₀ < ·), f j) *
        (-1 : ℂ) ^ (∑ j ∈ Finset.univ.filter (v₀ < ·), t j) =
      (-1 : ℂ) ^ ((Finset.univ.filter (v₀ < ·)).card * (H + T)) := by
    rw [← pow_add, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [hp, Finset.prod_const, ← pow_mul]
    rw [mul_comm]
  have hlt_replace :
      (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), t i) =
      (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), f i) *
        (-1 : ℂ) ^ ((Finset.univ.filter (· < v₀)).card * (H + T)) := by
    have hsq : (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), f i) *
        (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), f i) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsum : (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), f i) *
        (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), t i) =
        (-1 : ℂ) ^ ((Finset.univ.filter (· < v₀)).card * (H + T)) := by
      rw [← pow_add, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum]
      simp_rw [hp, Finset.prod_const, ← pow_mul]
      rw [mul_comm]
    linear_combination (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), f i) * hsum -
      (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), t i) * hsq
  have hcard_tot : (Finset.univ.filter (· < v₀)).card + (Finset.univ.filter (v₀ < ·)).card = n := by
    have hu : Finset.univ.filter (· < v₀) ∪ Finset.univ.filter (v₀ < ·) = Finset.univ.erase v₀ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]
      exact ⟨fun h => h.elim ne_of_lt ne_of_gt, fun h => lt_or_gt_of_ne h⟩
    have hd : Disjoint (Finset.univ.filter (· < v₀)) (Finset.univ.filter (v₀ < ·)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  calc
    (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), t i) *
        (-1 : ℂ) ^ (∑ j ∈ Finset.univ.filter (v₀ < ·), f j) *
        koszulPairs (fun i j => interchange (t i) (f j)) (indices Finset.univ) *
        (-1 : ℂ) ^ (∑ j ∈ Finset.univ.filter (v₀ < ·), t j)
      = (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), t i) *
        ((-1 : ℂ) ^ (∑ j ∈ Finset.univ.filter (v₀ < ·), f j) *
          (-1 : ℂ) ^ (∑ j ∈ Finset.univ.filter (v₀ < ·), t j)) *
        koszulPairs (fun i j => interchange (t i) (f j)) (indices Finset.univ) := by ring
    _ = ((-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), f i) *
          (-1 : ℂ) ^ ((Finset.univ.filter (· < v₀)).card * (H + T))) *
        (-1 : ℂ) ^ ((Finset.univ.filter (v₀ < ·)).card * (H + T)) *
        koszulPairs (fun i j => interchange (t i) (f j)) (indices Finset.univ) := by
          rw [hgt_combine, hlt_replace]
    _ = ((-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), f i) *
          (-1 : ℂ) ^ (n * (H + T))) *
        koszulPairs (fun i j => interchange (t i) (f j)) (indices Finset.univ) := by
          rw [mul_assoc ((-1 : ℂ) ^ _), ← pow_add, ← add_mul, hcard_tot]

end SignAndAlgebraLemmas

section AnnihilationAndCompat

variable {ι₁ ι₂ R : Type} [Ring R] [Algebra ℂ R] {odd₁ : ι₁ → Bool} {n l H T : ℕ}

/-- The words after the derivation acts on the letter `pos` of the word `v₀`. -/
abbrev updateDerivWord (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (x : Fin (n + 1) → JetWord ι₁ H) (v₀ : Fin (n + 1))
    (pos : Fin (x v₀).len) (k : (d ((x v₀).label pos)).support) :
    Fin (n + 1) → JetWord ι₁ H :=
  fun i =>
    { len := (x i).len
      pos := (x i).pos
      label := if h : i = v₀ then Function.update (x i).label (h ▸ pos) k.val else (x i).label
      jet := if h : i = v₀ then
          Function.update (x i).jet (h ▸ pos) (d ((x v₀).label pos) k.val * (x i).jet (h ▸ pos))
        else (x i).jet }

theorem updateDerivWord_eq_update (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (x : Fin (n + 1) → JetWord ι₁ H) (v₀ : Fin (n + 1))
    (pos : Fin (x v₀).len) (k : (d ((x v₀).label pos)).support) :
    updateDerivWord d x v₀ pos k = Function.update x v₀ (derivWord d (x v₀) pos k) := by
  funext i
  by_cases h : i = v₀
  · subst h
    simp [updateDerivWord, derivWord]
  · simp [updateDerivWord, h]

theorem updateDerivWord_labels (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (x : Fin (n + 1) → JetWord ι₁ H) (v₀ : Fin (n + 1))
    (pos : Fin (x v₀).len) (k : (d ((x v₀).label pos)).support) :
    labels (updateDerivWord d x v₀ pos k) =
      Function.update (labels x) (JetWord.place x v₀ pos) k.val := by
  funext (i : Fin (size x))
  obtain ⟨⟨u, r⟩, rfl⟩ : ∃ p : Σ u : Fin (n + 1), Fin (x u).len, i = JetWord.place x p.1 p.2 :=
    ⟨ofLex (JetWord.index x i), by simp [JetWord.place]⟩
  have hidx : JetWord.index x (JetWord.place x u r) = toLex ⟨u, r⟩ :=
    (JetWord.index x).apply_symm_apply _
  have hLHS : labels (updateDerivWord d x v₀ pos k) (JetWord.place x u r) =
      (updateDerivWord d x v₀ pos k u).label r := by
    unfold labels
    change (updateDerivWord d x v₀ pos k (ofLex (JetWord.index x (JetWord.place x u r))).1).label
      (ofLex (JetWord.index x (JetWord.place x u r))).2 = _
    generalize JetWord.index x (JetWord.place x u r) = q at hidx ⊢
    subst hidx
    rfl
  rw [hLHS]
  by_cases hu : u = v₀
  · subst u
    simp only [↓reduceDIte]
    by_cases hr : r = pos
    · subst r; simp
    · have hne : JetWord.place x v₀ r ≠ JetWord.place x v₀ pos :=
        (JetWord.place_strict x v₀).injective.ne hr
      rw [Function.update_of_ne hr, Function.update_of_ne hne, JetWord.labels_place]
  · have hne : JetWord.place x u r ≠ JetWord.place x v₀ pos := fun h =>
      hu (by have := congrArg (JetWord.owner x) h; simpa [JetWord.owner_place] using this)
    simp only [hu, ↓reduceDIte, Function.update_of_ne hne, JetWord.labels_place]

theorem updateDerivWord_tensorJets (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (x : Fin (n + 1) → JetWord ι₁ H) (v₀ : Fin (n + 1))
    (pos : Fin (x v₀).len) (k : (d ((x v₀).label pos)).support) :
    tensorJets (jets (updateDerivWord d x v₀ pos k)) =
      placeJet (JetWord.place x v₀ pos) (d ((x v₀).label pos) k.val) * tensorJets (jets x) := by
  have hjets : jets (updateDerivWord d x v₀ pos k) =
      Function.update (jets x) (JetWord.place x v₀ pos)
        (d ((x v₀).label pos) k.val * jets x (JetWord.place x v₀ pos)) := by
    funext (i : Fin (size x))
    obtain ⟨⟨u, r⟩, rfl⟩ : ∃ p : Σ u : Fin (n + 1), Fin (x u).len, i = JetWord.place x p.1 p.2 :=
      ⟨ofLex (JetWord.index x i), by simp [JetWord.place]⟩
    have hidx : JetWord.index x (JetWord.place x u r) = toLex ⟨u, r⟩ :=
      (JetWord.index x).apply_symm_apply _
    have hLHS : jets (updateDerivWord d x v₀ pos k) (JetWord.place x u r) =
        (updateDerivWord d x v₀ pos k u).jet r := by
      unfold jets
      change (updateDerivWord d x v₀ pos k (ofLex (JetWord.index x (JetWord.place x u r))).1).jet
        (ofLex (JetWord.index x (JetWord.place x u r))).2 = _
      generalize JetWord.index x (JetWord.place x u r) = q at hidx ⊢
      subst hidx
      rfl
    rw [hLHS]
    by_cases hu : u = v₀
    · subst u
      simp only [↓reduceDIte]
      by_cases hr : r = pos
      · subst r; simp [JetWord.jets_place]
      · have hne : JetWord.place x v₀ r ≠ JetWord.place x v₀ pos :=
          (JetWord.place_strict x v₀).injective.ne hr
        rw [Function.update_of_ne hr, Function.update_of_ne hne, JetWord.jets_place]
    · have hne : JetWord.place x u r ≠ JetWord.place x v₀ pos := fun h =>
        hu (by have := congrArg (JetWord.owner x) h; simpa [JetWord.owner_place] using this)
      simp only [hu, ↓reduceDIte, Function.update_of_ne hne, JetWord.jets_place]
  rw [hjets]
  change (∏ i : Fin (size x), MvPolynomial.rename (fun j => (i, j))
      (Function.update (jets x) (JetWord.place x v₀ pos)
        (d ((x v₀).label pos) k.val * jets x (JetWord.place x v₀ pos)) i)) =
    placeJet (JetWord.place x v₀ pos) (d ((x v₀).label pos) k.val) * tensorJets (jets x)
  unfold tensorJets placeJet
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (JetWord.place x v₀ pos)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (JetWord.place x v₀ pos)),
    ← mul_assoc, ← map_mul, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

/-- **The derivation at the source of an edge**: the sum over the fields is zero, because the propagator is closed. -/
theorem effOutputPoly_annihilate_src (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    (hannih : E.AnnihilatesEffPair G rfl d)
    {w : Fin l → Fin (n + 1)} (a : Fin l → ι₁) (p : Matching w) (U : Jets (Fin l) H)
    (e₀ : Fin p.val.card) :
    ∑ k : (d (a (ofLex (label p e₀)).1)).support,
      E.effOutputPoly G (Function.update a (ofLex (label p e₀)).1 k.val) p
        (placeJet (ofLex (label p e₀)).1 (d (a (ofLex (label p e₀)).1) k.val) * U) = 0 := by
  let u₀ := (ofLex (label p e₀)).1
  let v₀ := (ofLex (label p e₀)).2
  by_cases hcond : p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty
  · by_cases hne_supp : Nonempty (d (a u₀)).support
    · obtain ⟨k₀⟩ := hne_supp
      have hodd_const : ∀ k : (d (a u₀)).support,
          oddPlaces odd₁ (Function.update a u₀ k.val) =
            oddPlaces odd₁ (Function.update a u₀ k₀.val) := by
        intro k
        ext q
        by_cases hq : q = u₀
        · subst hq
          simp [oddPlaces, hflip _ _ (Finsupp.mem_support_iff.mp k.prop),
            hflip _ _ (Finsupp.mem_support_iff.mp k₀.prop)]
        · simp [oddPlaces, Function.update_of_ne hq]
      have hterm : ∀ k : (d (a u₀)).support,
          E.effOutputPoly G (Function.update a u₀ k.val) p
            (placeJet u₀ (d (a u₀) k.val) * U) =
          (diagonal (H + T) (n + 1) *
            signs (oddPlaces odd₁ (Function.update a u₀ k₀.val)) (grouped w) (grouped (rankOf p))) •
            linearI (graph p) T (freeOwner p)
              (srcLift e₀ (d (a u₀) k.val * E.effPair G rfl k.val (a v₀)) *
                ((∏ e ∈ Finset.univ.erase e₀,
                  srcLift e (E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2))) *
                  arrange p U)) := by
        intro k
        unfold JetEmbedding.effOutputPoly
        rw [ite_eq_left hcond, hodd_const k]
        congr 1
        change linearI (graph p) T (freeOwner p) _ = linearI (graph p) T (freeOwner p) _
        congr 1
        rw [map_mul (arrange p)]
        have harr_u : arrange p (placeJet u₀ (d (a u₀) k.val)) = srcLift e₀ (d (a u₀) k.val) := by
          unfold arrange placeJet srcLift
          rw [rename_rename]
          apply congrArg (fun φ : Fin H → Positions p × Fin H => MvPolynomial.rename φ (d (a u₀) k.val))
          funext b
          have hpl : places p u₀ = .inl e₀ := (places p).apply_symm_apply (.inl e₀)
          simp [hpl]
        rw [harr_u, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀)]
        have hu_self : Function.update a u₀ k.val u₀ = k.val := Function.update_self _ _ _
        have hv_ne : v₀ ≠ u₀ := (p.prop.ordered _ (label_mem p e₀)).ne'
        have hv_upd : Function.update a u₀ k.val v₀ = a v₀ := Function.update_of_ne hv_ne _ _
        change (srcLift e₀ (E.effPair G rfl (Function.update a u₀ k.val u₀)
            (Function.update a u₀ k.val v₀)) *
          ∏ e ∈ Finset.univ.erase e₀, srcLift e _) * (srcLift e₀ (d (a u₀) k.val) * arrange p U) = _
        rw [hu_self, hv_upd]
        have herase : ∀ e ∈ Finset.univ.erase e₀,
            srcLift (k := (unused p).card) e
              (E.effPair G rfl (Function.update a u₀ k.val (ofLex (label p e)).1)
                (Function.update a u₀ k.val (ofLex (label p e)).2)) =
            srcLift e (E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2)) := by
          intro e he
          have hdisj := p.prop.unique _ (label_mem p e₀) _ (label_mem p e)
            ((label p).injective.ne (Finset.ne_of_mem_erase he).symm)
          have hu_in : u₀ ∈ ends (label p e₀) := by simp [u₀, ends]
          have h1ne : (ofLex (label p e)).1 ≠ u₀ := fun h =>
            Finset.disjoint_left.mp hdisj hu_in (h ▸ by simp [ends])
          have h2ne : (ofLex (label p e)).2 ≠ u₀ := fun h =>
            Finset.disjoint_left.mp hdisj hu_in (h ▸ by simp [ends])
          rw [Function.update_of_ne h1ne, Function.update_of_ne h2ne]
        rw [Finset.prod_congr rfl herase, map_mul (srcLift e₀)]
        ring
      change ∑ k : (d (a u₀)).support,
        E.effOutputPoly G (Function.update a u₀ k.val) p (placeJet u₀ (d (a u₀) k.val) * U) = 0
      simp_rw [hterm]
      rw [← Finset.smul_sum, ← map_sum, ← Finset.sum_mul, ← map_sum]
      have hsum0 : ∑ k : (d (a u₀)).support, d (a u₀) k.val * E.effPair G rfl k.val (a v₀) = 0 := by
        have h := hannih.1 (a u₀) (a v₀)
        rw [Finsupp.sum, ← Finset.sum_coe_sort (d (a u₀)).support] at h
        exact h
      rw [hsum0, map_zero, zero_mul, map_zero, smul_zero]
    · rw [not_nonempty_iff] at hne_supp
      simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    unfold JetEmbedding.effOutputPoly
    rw [ite_eq_right hcond]

/-- The derivation at the target of an edge. -/
theorem effOutputPoly_annihilate_tgt (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    (hannih : E.AnnihilatesEffPair G rfl d)
    {w : Fin l → Fin (n + 1)} (a : Fin l → ι₁) (p : Matching w) (U : Jets (Fin l) H)
    (e₀ : Fin p.val.card) :
    ∑ k : (d (a (ofLex (label p e₀)).2)).support,
      E.effOutputPoly G (Function.update a (ofLex (label p e₀)).2 k.val) p
        (placeJet (ofLex (label p e₀)).2 (d (a (ofLex (label p e₀)).2) k.val) * U) = 0 := by
  let u₀ := (ofLex (label p e₀)).1
  let v₀ := (ofLex (label p e₀)).2
  by_cases hcond : p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty
  · by_cases hne_supp : Nonempty (d (a v₀)).support
    · obtain ⟨k₀⟩ := hne_supp
      have hodd_const : ∀ k : (d (a v₀)).support,
          oddPlaces odd₁ (Function.update a v₀ k.val) =
            oddPlaces odd₁ (Function.update a v₀ k₀.val) := by
        intro k
        ext q
        by_cases hq : q = v₀
        · subst hq
          simp [oddPlaces, hflip _ _ (Finsupp.mem_support_iff.mp k.prop),
            hflip _ _ (Finsupp.mem_support_iff.mp k₀.prop)]
        · simp [oddPlaces, Function.update_of_ne hq]
      have hterm : ∀ k : (d (a v₀)).support,
          E.effOutputPoly G (Function.update a v₀ k.val) p
            (placeJet v₀ (d (a v₀) k.val) * U) =
          (diagonal (H + T) (n + 1) *
            signs (oddPlaces odd₁ (Function.update a v₀ k₀.val)) (grouped w) (grouped (rankOf p))) •
            linearI (graph p) T (freeOwner p)
              (srcLift e₀ (E.effPair G rfl (a u₀) k.val * substNeg H (d (a v₀) k.val)) *
                ((∏ e ∈ Finset.univ.erase e₀,
                  srcLift e (E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2))) *
                  arrange p U)) := by
        intro k
        unfold JetEmbedding.effOutputPoly
        rw [ite_eq_left hcond, hodd_const k]
        congr 1
        rw [map_mul (arrange p)]
        have harr_v : arrange p (placeJet v₀ (d (a v₀) k.val)) = tgtLift e₀ (d (a v₀) k.val) := by
          unfold arrange placeJet tgtLift
          rw [rename_rename]
          apply congrArg (fun φ : Fin H → Positions p × Fin H => MvPolynomial.rename φ (d (a v₀) k.val))
          funext b
          have hpl : places p v₀ = .inr (.inl e₀) := (places p).apply_symm_apply (.inr (.inl e₀))
          simp [hpl]
        rw [harr_v, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀)]
        have hv_self : Function.update a v₀ k.val v₀ = k.val := Function.update_self _ _ _
        have hu_ne : u₀ ≠ v₀ := (p.prop.ordered _ (label_mem p e₀)).ne
        have hu_upd : Function.update a v₀ k.val u₀ = a u₀ := Function.update_of_ne hu_ne _ _
        have herase : ∀ e ∈ Finset.univ.erase e₀,
            srcLift (k := (unused p).card) e
              (E.effPair G rfl (Function.update a v₀ k.val (ofLex (label p e)).1)
                (Function.update a v₀ k.val (ofLex (label p e)).2)) =
            srcLift e (E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2)) := by
          intro e he
          have hdisj := p.prop.unique _ (label_mem p e₀) _ (label_mem p e)
            ((label p).injective.ne (Finset.ne_of_mem_erase he).symm)
          have hv_in : v₀ ∈ ends (label p e₀) := by simp [v₀, ends]
          have h1ne : (ofLex (label p e)).1 ≠ v₀ := fun h =>
            Finset.disjoint_left.mp hdisj hv_in (h ▸ by simp [ends])
          have h2ne : (ofLex (label p e)).2 ≠ v₀ := fun h =>
            Finset.disjoint_left.mp hdisj hv_in (h ▸ by simp [ends])
          rw [Function.update_of_ne h1ne, Function.update_of_ne h2ne]
        change applyI (graph p) T (freeOwner p)
            ((srcLift e₀ (E.effPair G rfl (Function.update a v₀ k.val u₀)
                (Function.update a v₀ k.val v₀)) *
              ∏ e ∈ Finset.univ.erase e₀, _) * (tgtLift e₀ (d (a v₀) k.val) * arrange p U)) = _
        rw [hu_upd, hv_self, Finset.prod_congr rfl herase]
        have hrearr :
            (srcLift e₀ (E.effPair G rfl (a u₀) k.val) *
              ∏ e ∈ Finset.univ.erase e₀, srcLift e (E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2))) *
            (tgtLift e₀ (d (a v₀) k.val) * arrange p U) =
            srcLift e₀ (E.effPair G rfl (a u₀) k.val) * tgtLift e₀ (d (a v₀) k.val) *
              ((∏ e ∈ Finset.univ.erase e₀, srcLift e (E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2))) *
                arrange p U) := by ring
        rw [hrearr, applyI_src_tgt_mul]
        rfl
      change ∑ k : (d (a v₀)).support,
        E.effOutputPoly G (Function.update a v₀ k.val) p (placeJet v₀ (d (a v₀) k.val) * U) = 0
      simp_rw [hterm]
      rw [← Finset.smul_sum, ← map_sum, ← Finset.sum_mul, ← map_sum]
      have hsum0 : ∑ k : (d (a v₀)).support,
          E.effPair G rfl (a u₀) k.val * substNeg H (d (a v₀) k.val) = 0 := by
        have h := hannih.2 (a u₀) (a v₀)
        rw [Finsupp.sum, ← Finset.sum_coe_sort (d (a v₀)).support] at h
        exact h
      rw [hsum0, map_zero, zero_mul, map_zero, smul_zero]
    · rw [not_nonempty_iff] at hne_supp
      simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    unfold JetEmbedding.effOutputPoly
    rw [ite_eq_right hcond]

/-- **The derivation at a free letter**: its polynomial can be taken out of the integral, and the sign of the matching changes as in
`signs_flip_free`. -/
theorem effOutputPoly_free_eq (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    {w : Fin l → Fin (n + 1)} (hw : Monotone w) (a : Fin l → ι₁) (p : Matching w)
    (U : Jets (Fin l) H) (r : Fin (unused p).card) (k : (d (a (freeLabel p r))).support) :
    E.effOutputPoly G (Function.update a (freeLabel p r) k.val) p
      (placeJet (freeLabel p r) (d (a (freeLabel p r)) k.val) * U) =
    (-1 : ℂ) ^ ((oddPlaces odd₁ a \ unused p).filter (freeLabel p r < ·)).card •
      (placeJet r (d (a (freeLabel p r)) k.val) * E.effOutputPoly G a p U) := by
  let pos := freeLabel p r
  have hpos : pos ∈ unused p := (unused p).orderEmbOfFin_mem rfl r
  by_cases hcond : p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty
  · unfold JetEmbedding.effOutputPoly
    rw [ite_eq_left hcond, ite_eq_left hcond]
    have hfl := oddPlaces_update_flip d hflip a pos k
    rw [signs_flip_free hw p (oddPlaces odd₁ a) (oddPlaces odd₁ (Function.update a pos k.val))
      pos hpos hfl.1 hfl.2]
    have hedge_unch : ∀ e : Fin p.val.card,
        srcLift (k := (unused p).card) e
          (E.effPair G rfl (Function.update a pos k.val (ofLex (label p e)).1)
            (Function.update a pos k.val (ofLex (label p e)).2)) =
        srcLift e (E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2)) := by
      intro e
      have hnot := (Finset.mem_filter.mp hpos).2 (label p e) (label_mem p e)
      have h1ne : (ofLex (label p e)).1 ≠ pos := fun h => hnot (h ▸ by simp [ends])
      have h2ne : (ofLex (label p e)).2 ≠ pos := fun h => hnot (h ▸ by simp [ends])
      rw [Function.update_of_ne h1ne, Function.update_of_ne h2ne]
    rw [Finset.prod_congr rfl fun e _ => hedge_unch e, map_mul (arrange p)]
    have harr_f : arrange p (placeJet pos (d (a pos) k.val)) = freeLift r (d (a pos) k.val) := by
      unfold arrange placeJet freeLift
      rw [rename_rename]
      apply congrArg (fun φ : Fin H → Positions p × Fin H => MvPolynomial.rename φ (d (a pos) k.val))
      funext b
      have hpl : places p pos = .inr (.inr r) := (places p).apply_symm_apply (.inr (.inr r))
      simp [hpl]
    rw [harr_f, show (∏ e, srcLift e _) * (freeLift r _ * arrange p U) =
        freeLift r (d (a pos) k.val) * ((∏ e, srcLift e _) * arrange p U) by ring,
      applyI_freeLift_mul, mul_smul_comm, smul_smul]
    congr 1
    ring
  · unfold JetEmbedding.effOutputPoly
    rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero, smul_zero]

private theorem sum_places_eq {M : Type*} [AddCommMonoid M] {w : Fin l → Fin (n + 1)}
    (p : Matching w) (f : Fin l → M) :
    ∑ q : Fin l, f q =
      (∑ e : Fin p.val.card, f (ofLex (label p e)).1) +
      ((∑ e : Fin p.val.card, f (ofLex (label p e)).2) +
       (∑ r : Fin (unused p).card, f (freeLabel p r))) := by
  rw [Fintype.sum_equiv (places p) f (fun pos => f (position p pos))
    (fun q => congrArg f ((places p).symm_apply_apply q).symm),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

/-- The sum over all letters is the sum over the free letters, because the terms at the edges cancel. -/
private theorem effWordBracket_matching_split_q (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H)
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    (hannih : E.AnnihilatesEffPair G rfl d)
    (x : Fin (n + 1) → JetWord ι₁ H) (p : Matching (JetWord.owner x)) :
    ∑ q : Fin (size x),
      ((-1 : ℂ) ^ ((oddPlaces odd₁ (labels x)).filter (· < q)).card *
        (-1 : ℂ) ^ (n * (H + T))) •
      ∑ k : (d (labels x q)).support,
        (trivialPairing odd₁ H T).realizeClass
          (Function.update (labels x) q k.val ∘ freeLabel p)
          (jetClass _ _ (E.effOutputPoly G (Function.update (labels x) q k.val) p
            (placeJet q (d (labels x q) k.val) * tensorJets (jets x)))) =
    ∑ r : Fin (unused p).card,
      ((-1 : ℂ) ^ ((oddPlaces odd₁ (labels x)).filter (· < freeLabel p r)).card *
        (-1 : ℂ) ^ (n * (H + T))) •
      ∑ k : (d (labels x (freeLabel p r))).support,
        (trivialPairing odd₁ H T).realizeClass
          (Function.update (labels x ∘ freeLabel p) r k.val)
          (jetClass _ _ (E.effOutputPoly G (Function.update (labels x) (freeLabel p r) k.val) p
            (placeJet (freeLabel p r) (d (labels x (freeLabel p r)) k.val) * tensorJets (jets x)))) := by
  rw [sum_places_eq p]
  have hsrc0 :
      ∑ e : Fin p.val.card,
        ((-1 : ℂ) ^ ((oddPlaces odd₁ (labels x)).filter (· < (ofLex (label p e)).1)).card *
          (-1 : ℂ) ^ (n * (H + T))) •
        ∑ k : (d (labels x (ofLex (label p e)).1)).support,
          (trivialPairing odd₁ H T).realizeClass
            (Function.update (labels x) (ofLex (label p e)).1 k.val ∘ freeLabel p)
            (jetClass _ _ (E.effOutputPoly G (Function.update (labels x) (ofLex (label p e)).1 k.val) p
              (placeJet (ofLex (label p e)).1 (d (labels x (ofLex (label p e)).1) k.val) *
                tensorJets (jets x)))) = 0 := by
    refine Finset.sum_eq_zero fun e _ => smul_eq_zero.mpr (Or.inr ?_)
    have hfree_eq : ∀ k : (d (labels x (ofLex (label p e)).1)).support,
        Function.update (labels x) (ofLex (label p e)).1 k.val ∘ freeLabel p =
          labels x ∘ freeLabel p := by
      intro k
      funext r
      have hne : freeLabel p r ≠ (ofLex (label p e)).1 := fun h =>
        (Finset.mem_filter.mp ((unused p).orderEmbOfFin_mem rfl r)).2
          (label p e) (label_mem p e) (h ▸ by simp [ends])
      simp [Function.update_of_ne hne]
    trans ∑ k : (d (labels x (ofLex (label p e)).1)).support,
        (trivialPairing odd₁ H T).realizeClass (labels x ∘ freeLabel p)
          (jetClass _ _ (E.effOutputPoly G (Function.update (labels x) (ofLex (label p e)).1 k.val) p
            (placeJet (ofLex (label p e)).1 (d (labels x (ofLex (label p e)).1) k.val) *
              tensorJets (jets x))))
    · exact Finset.sum_congr rfl fun k _ => by rw [hfree_eq k]
    rw [← map_sum, ← map_sum, effOutputPoly_annihilate_src G E d hflip hannih, map_zero, map_zero]
  have htgt0 :
      ∑ e : Fin p.val.card,
        ((-1 : ℂ) ^ ((oddPlaces odd₁ (labels x)).filter (· < (ofLex (label p e)).2)).card *
          (-1 : ℂ) ^ (n * (H + T))) •
        ∑ k : (d (labels x (ofLex (label p e)).2)).support,
          (trivialPairing odd₁ H T).realizeClass
            (Function.update (labels x) (ofLex (label p e)).2 k.val ∘ freeLabel p)
            (jetClass _ _ (E.effOutputPoly G (Function.update (labels x) (ofLex (label p e)).2 k.val) p
              (placeJet (ofLex (label p e)).2 (d (labels x (ofLex (label p e)).2) k.val) *
                tensorJets (jets x)))) = 0 := by
    refine Finset.sum_eq_zero fun e _ => smul_eq_zero.mpr (Or.inr ?_)
    have hfree_eq : ∀ k : (d (labels x (ofLex (label p e)).2)).support,
        Function.update (labels x) (ofLex (label p e)).2 k.val ∘ freeLabel p =
          labels x ∘ freeLabel p := by
      intro k
      funext r
      have hne : freeLabel p r ≠ (ofLex (label p e)).2 := fun h =>
        (Finset.mem_filter.mp ((unused p).orderEmbOfFin_mem rfl r)).2
          (label p e) (label_mem p e) (h ▸ by simp [ends])
      simp [Function.update_of_ne hne]
    trans ∑ k : (d (labels x (ofLex (label p e)).2)).support,
        (trivialPairing odd₁ H T).realizeClass (labels x ∘ freeLabel p)
          (jetClass _ _ (E.effOutputPoly G (Function.update (labels x) (ofLex (label p e)).2 k.val) p
            (placeJet (ofLex (label p e)).2 (d (labels x (ofLex (label p e)).2) k.val) *
              tensorJets (jets x))))
    · exact Finset.sum_congr rfl fun k _ => by rw [hfree_eq k]
    rw [← map_sum, ← map_sum, effOutputPoly_annihilate_tgt G E d hflip hannih, map_zero, map_zero]
  rw [hsrc0, htgt0, zero_add, zero_add]
  refine Finset.sum_congr rfl fun r _ => congrArg (_ • ·) (Finset.sum_congr rfl fun k _ => ?_)
  have hcomp : Function.update (labels x) (freeLabel p r) k.val ∘ freeLabel p =
      Function.update (labels x ∘ freeLabel p) r k.val := by
    funext r'
    by_cases hrr : r' = r
    · subst hrr; simp
    · simp [Function.update_of_ne hrr, Function.update_of_ne ((freeLabel p).injective.ne hrr)]
  rw [hcomp]

/-- The cancellation for one matching. -/
private theorem effWordBracket_matching_cancel (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H) (hd : 0 < H + T)
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    (hannih : E.AnnihilatesEffPair G rfl d)
    (x : Fin (n + 1) → JetWord ι₁ H) (p : Matching (JetWord.owner x)) :
    (OddJetDeriv.ofCoeff d hflip).toIn
        ((trivialPairing odd₁ H T).realizeClass (labels x ∘ freeLabel p)
          (jetClass _ _ (E.effOutputPoly G (labels x) p (tensorJets (jets x))))) +
      ∑ q : Fin (size x),
        ((-1 : ℂ) ^ ((oddPlaces odd₁ (labels x)).filter (· < q)).card *
          (-1 : ℂ) ^ (n * (H + T))) •
        ∑ k : (d (labels x q)).support,
          (trivialPairing odd₁ H T).realizeClass
            (Function.update (labels x) q k.val ∘ freeLabel p)
            (jetClass _ _ (E.effOutputPoly G (Function.update (labels x) q k.val) p
              (placeJet q (d (labels x q) k.val) * tensorJets (jets x)))) = 0 := by
  rw [effWordBracket_matching_split_q G E d hflip hannih x p]
  by_cases hcond : p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty
  · by_cases hedges : ∀ e : Fin p.val.card,
        E.effPair G rfl (labels x (ofLex (label p e)).1) (labels x (ofLex (label p e)).2) ≠ 0
    · rw [OddJetDeriv.ofCoeff_toIn_realizeClass (T := T) d hflip
        (Finset.card_pos.mpr hcond.2.2) (labels x ∘ freeLabel p), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hpull :
          ∑ k : (d (labels x (freeLabel p r))).support,
            (trivialPairing odd₁ H T).realizeClass
              (Function.update (labels x ∘ freeLabel p) r k.val)
              (jetClass _ _ (E.effOutputPoly G (Function.update (labels x) (freeLabel p r) k.val) p
                (placeJet (freeLabel p r) (d (labels x (freeLabel p r)) k.val) * tensorJets (jets x)))) =
          (-1 : ℂ) ^ ((oddPlaces odd₁ (labels x) \ unused p).filter (freeLabel p r < ·)).card •
            ∑ k : (d (labels x (freeLabel p r))).support,
              (trivialPairing odd₁ H T).realizeClass
                (Function.update (labels x ∘ freeLabel p) r k.val)
                (jetClass _ _ (placeJet r (d (labels x (freeLabel p r)) k.val) *
                  E.effOutputPoly G (labels x) p (tensorJets (jets x)))) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [effOutputPoly_free_eq G E d hflip (JetWord.monotone_owner x), map_smul, map_smul]
      rw [hpull, smul_smul]
      dsimp only [Function.comp_apply]
      rw [← add_smul]
      have hsign0 :
          wordPrefixSign odd₁ (labels x ∘ freeLabel p) r +
            ((-1 : ℂ) ^ ((oddPlaces odd₁ (labels x)).filter (· < freeLabel p r)).card *
              (-1 : ℂ) ^ (n * (H + T))) *
              (-1 : ℂ) ^ ((oddPlaces odd₁ (labels x) \ unused p).filter (freeLabel p r < ·)).card =
          0 := by
        let s := oddPlaces odd₁ (labels x)
        have hfree_pref : ((oddPlaces odd₁ (labels x ∘ freeLabel p)).filter (· < r)).card =
            ((s ∩ unused p).filter (· < freeLabel p r)).card := by
          refine Finset.card_bij (fun r' _ => freeLabel p r') ?_ ?_ ?_
          · intro r' hr'
            simp only [Finset.mem_filter, s, oddPlaces, Finset.mem_univ, true_and,
              Function.comp_apply, Finset.mem_inter] at hr' ⊢
            exact ⟨⟨hr'.1, (unused p).orderEmbOfFin_mem rfl r'⟩, (freeLabel p).strictMono hr'.2⟩
          · intro r₁ _ r₂ _ h; exact (freeLabel p).injective h
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_inter, s, oddPlaces, Finset.mem_univ,
              true_and] at hq
            obtain ⟨r', hr'⟩ := ((unused p).orderIsoOfFin rfl).surjective ⟨q, hq.1.2⟩
            have hval : freeLabel p r' = q := congrArg Subtype.val hr'
            refine ⟨r', ?_, hval⟩
            simp only [Finset.mem_filter, oddPlaces, Finset.mem_univ, true_and, Function.comp_apply]
            rw [hval]
            exact ⟨hq.1.1, (freeLabel p).strictMono.lt_iff_lt.mp (hval.symm ▸ hq.2)⟩
        have hsplit_lt : (s.filter (· < freeLabel p r)).card =
            ((s ∩ unused p).filter (· < freeLabel p r)).card +
            ((s \ unused p).filter (· < freeLabel p r)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext q; simp [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]; tauto
          · rw [Finset.disjoint_left]; intro q h1 h2
            simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff] at h1 h2
            exact h2.1.2 h1.1.2
        have hpaired_tot : ((s \ unused p).filter (· < freeLabel p r)).card +
            ((s \ unused p).filter (freeLabel p r < ·)).card = (s \ unused p).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext q
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
            · intro hq
              have hne : q ≠ freeLabel p r := fun h => hq.2 (h ▸ (unused p).orderEmbOfFin_mem rfl r)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Or.inl ⟨hq, hlt⟩
              · exact Or.inr ⟨hq, hgt⟩
          · rw [Finset.disjoint_left]; intro q h1 h2
            exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hpair_pow : (-1 : ℂ) ^ (s \ unused p).card =
            (-1 : ℂ) ^ ((H + T - 1) * p.val.card) :=
          paired_odd_card_pow (labels x) p (fun e => E.effPair_parity G _ _ (hedges e))
        have hlam : (H + T) * n = (H + T - 1) * p.val.card + 1 := by
          have hL := laman_degree (graph p) hd hcond.2.1
          rw [mul_add, mul_one] at hL
          omega
        have hneg1 : (-1 : ℂ) ^ (n * (H + T)) * (-1 : ℂ) ^ ((H + T - 1) * p.val.card) = -1 := by
          rw [mul_comm n (H + T), hlam, pow_add, pow_one, mul_comm _ (-1 : ℂ), mul_assoc,
            ← pow_add, ← two_mul, pow_mul]
          norm_num
        unfold wordPrefixSign
        rw [hfree_pref, hsplit_lt, pow_add]
        calc
          (-1 : ℂ) ^ ((s ∩ unused p).filter (· < freeLabel p r)).card +
              ((-1 : ℂ) ^ ((s ∩ unused p).filter (· < freeLabel p r)).card *
                (-1 : ℂ) ^ ((s \ unused p).filter (· < freeLabel p r)).card *
                (-1 : ℂ) ^ (n * (H + T))) *
              (-1 : ℂ) ^ ((s \ unused p).filter (freeLabel p r < ·)).card
            = (-1 : ℂ) ^ ((s ∩ unused p).filter (· < freeLabel p r)).card *
              (1 + (-1 : ℂ) ^ (n * (H + T)) *
                ((-1 : ℂ) ^ ((s \ unused p).filter (· < freeLabel p r)).card *
                  (-1 : ℂ) ^ ((s \ unused p).filter (freeLabel p r < ·)).card)) := by ring
          _ = (-1 : ℂ) ^ ((s ∩ unused p).filter (· < freeLabel p r)).card *
              (1 + (-1 : ℂ) ^ (n * (H + T)) * (-1 : ℂ) ^ (s \ unused p).card) := by
                rw [← pow_add, hpaired_tot]
          _ = (-1 : ℂ) ^ ((s ∩ unused p).filter (· < freeLabel p r)).card *
              (1 + (-1 : ℂ) ^ (n * (H + T)) * (-1 : ℂ) ^ ((H + T - 1) * p.val.card)) := by
                rw [hpair_pow]
          _ = 0 := by rw [hneg1]; ring
      rw [hsign0, zero_smul]
    · push Not at hedges
      obtain ⟨e₀, he₀⟩ := hedges
      have hpoly0 : E.effOutputPoly G (labels x) p (tensorJets (jets x)) = 0 := by
        unfold JetEmbedding.effOutputPoly
        rw [ite_eq_left hcond]
        have hprod0 : (∏ e : Fin p.val.card,
            srcLift (k := (unused p).card) e
              (E.effPair G rfl (labels x (ofLex (label p e)).1) (labels x (ofLex (label p e)).2))) = 0 := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀), he₀, map_zero, zero_mul]
        rw [hprod0, zero_mul]
        change _ • linearI (graph p) T (freeOwner p) 0 = 0
        rw [map_zero, smul_zero]
      rw [hpoly0, map_zero, map_zero, map_zero, zero_add]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Finset.sum_eq_zero (fun k _ => by
        rw [effOutputPoly_free_eq G E d hflip (JetWord.monotone_owner x), hpoly0, mul_zero,
          smul_zero, map_zero, map_zero]), smul_zero]
  · have hpoly0 : E.effOutputPoly G (labels x) p (tensorJets (jets x)) = 0 := by
      unfold JetEmbedding.effOutputPoly; rw [ite_eq_right hcond]
    rw [hpoly0, map_zero, map_zero, map_zero, zero_add]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Finset.sum_eq_zero (fun k _ => by
      unfold JetEmbedding.effOutputPoly; rw [ite_eq_right hcond, map_zero, map_zero]), smul_zero]

/-- The sign for moving the derivation to a letter: a sign inside of the word, and the parities of the words before it. -/
theorem wordPrefixSign_mul_owner_pow
    (x : Fin (n + 1) → JetWord ι₁ H) (v₀ : Fin (n + 1)) (pos : Fin (x v₀).len) :
    wordPrefixSign odd₁ (x v₀).label pos *
      (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), degree odd₁ (x i)) =
    (-1 : ℂ) ^ ((oddPlaces odd₁ (labels x)).filter (· < JetWord.place x v₀ pos)).card := by
  unfold wordPrefixSign
  rw [← pow_add]
  congr 1
  have hpart : (oddPlaces odd₁ (labels x)).filter (· < JetWord.place x v₀ pos) =
      ((oddPlaces odd₁ (labels x)).filter (fun r => JetWord.owner x r = v₀ ∧ r < JetWord.place x v₀ pos)) ∪
      ((oddPlaces odd₁ (labels x)).filter (fun r => JetWord.owner x r < v₀)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hr, hlt⟩
      have hle : JetWord.owner x r ≤ v₀ := by
        rw [← JetWord.owner_place x v₀ pos]
        exact JetWord.monotone_owner x hlt.le
      rcases lt_or_eq_of_le hle with hlt' | heq
      · exact Or.inr ⟨hr, hlt'⟩
      · exact Or.inl ⟨hr, heq, hlt⟩
    · rintro (⟨hr, _, hlt⟩ | ⟨hr, hlt'⟩)
      · exact ⟨hr, hlt⟩
      · refine ⟨hr, lt_of_not_ge fun hge => not_lt_of_ge ?_ hlt'⟩
        rw [← JetWord.owner_place x v₀ pos]
        exact JetWord.monotone_owner x hge
  have hdisj : Disjoint
      ((oddPlaces odd₁ (labels x)).filter (fun r => JetWord.owner x r = v₀ ∧ r < JetWord.place x v₀ pos))
      ((oddPlaces odd₁ (labels x)).filter (fun r => JetWord.owner x r < v₀)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (Finset.mem_filter.mp h2).2.ne (Finset.mem_filter.mp h1).2.1
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun j _ => JetWord.place x v₀ j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, oddPlaces, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨by rw [JetWord.labels_place]; exact hj.1, JetWord.owner_place x v₀ j,
        JetWord.place_strict x v₀ hj.2⟩
    · intro j₁ _ j₂ _ h; exact (JetWord.place_strict x v₀).injective h
    · intro r hr
      simp only [Finset.mem_filter, oddPlaces, Finset.mem_univ, true_and] at hr
      obtain ⟨j, rfl⟩ := JetWord.place_surj x hr.2.1
      refine ⟨j, ?_, rfl⟩
      simp only [Finset.mem_filter, oddPlaces, Finset.mem_univ, true_and]
      rw [JetWord.labels_place] at hr
      exact ⟨hr.1, (JetWord.place_strict x v₀).lt_iff_lt.mp hr.2.2⟩
  · have hfib := Finset.card_eq_sum_card_fiberwise
      (f := JetWord.owner x)
      (s := (oddPlaces odd₁ (labels x)).filter (fun r => JetWord.owner x r < v₀))
      (t := Finset.univ.filter (· < v₀))
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < v₀ := (Finset.mem_filter.mp hi).2
    have hcnt := congrFun (JetWord.count_owner x odd₁) i
    simp only [Function.comp_apply, count] at hcnt
    rw [← hcnt]
    congr 1
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, rfl⟩; exact ⟨⟨hr, hlt⟩, rfl⟩
    · rintro ⟨⟨hr, _⟩, rfl⟩; exact ⟨hr, rfl⟩

/-- **The derivation of the bracket of words** and the sum of the brackets in which it acts on one of the words cancel. -/
theorem effWordBracket_deriv_cancel (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    (hd : 0 < H + T)
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    (hannih : E.AnnihilatesEffPair G rfl d)
    (P : Parameters R)
    (x : Fin (n + 1) → JetWord ι₁ H) (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R)
    (hp : ∀ i, (-1 : ℂ) ^ (degree odd₁ (x i) + t i) = (-1 : ℂ) ^ (H + T))
    (ht : ∀ i, P.parity (r i) = (-1 : ℂ) ^ t i • r i) :
    (mark P.parity).lTensor _
        (((OddJetDeriv.ofCoeff d hflip).toIn.rTensor R) (E.effWordBracket G x t r P.hbar)) +
      ∑ v₀ : Fin (n + 1), ∑ s : (pos : Fin (x v₀).len) × (d ((x v₀).label pos)).support,
        wordPrefixSign odd₁ (x v₀).label s.1 •
          E.effWordBracket G
            (Function.update x v₀ (derivWord d (x v₀) s.1 s.2))
            (Function.update t v₀ (t v₀ + 1))
            (Function.update (base P.parity ∘ r) v₀ (mark P.parity (r v₀)))
            (base P.parity P.hbar) = 0 := by
  have hrew : ∀ (v₀ : Fin (n + 1)) (s : (pos : Fin (x v₀).len) × (d ((x v₀).label pos)).support),
      E.effWordBracket G
        (Function.update x v₀ (derivWord d (x v₀) s.1 s.2))
        (Function.update t v₀ (t v₀ + 1))
        (Function.update (base P.parity ∘ r) v₀ (mark P.parity (r v₀)))
        (base P.parity P.hbar) =
      ∑ p : Matching (JetWord.owner x),
        ((-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), degree odd₁ (x i)) *
          (-1 : ℂ) ^ (n * (H + T))) •
        ((trivialPairing odd₁ H T).realizeClass
          (Function.update (labels x) (JetWord.place x v₀ s.1) s.2.val ∘ freeLabel p)
          (jetClass _ _ (E.effOutputPoly G
            (Function.update (labels x) (JetWord.place x v₀ s.1) s.2.val) p
            (placeJet (JetWord.place x v₀ s.1) (d ((x v₀).label s.1) s.2.val) *
              tensorJets (jets x)))) ⊗ₜ[ℂ]
          mark P.parity (P.hbar ^ loops (n + 1) p.val.card *
            collect (degree odd₁ ∘ x) t r Finset.univ)) := by
    intro v₀ s
    rw [← updateDerivWord_eq_update]
    unfold JetEmbedding.effWordBracket
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [updateDerivWord_labels, updateDerivWord_tensorJets]
    have hdeg_eq : ∀ i, i ≠ v₀ →
        (degree odd₁ ∘ updateDerivWord d x v₀ s.1 s.2) i = (degree odd₁ ∘ x) i := by
      intro i hi
      simp [updateDerivWord_eq_update, Function.update_of_ne hi]
    have hdeg_flip : (-1 : ℂ) ^ (degree odd₁ ∘ updateDerivWord d x v₀ s.1 s.2) v₀ =
        -(-1 : ℂ) ^ (degree odd₁ ∘ x) v₀ := by
      simp only [Function.comp_apply, updateDerivWord_eq_update, Function.update_self]
      exact derivWord_degree_pow d hflip (x v₀) s.1 s.2
    rw [collect_update_mark P (degree odd₁ ∘ x) _ t r v₀ hp ht hdeg_eq hdeg_flip,
      ← map_pow (base P.parity), mul_smul_comm, base_mul_mark, TensorProduct.tmul_smul]
    rfl
  simp_rw [hrew, Finset.smul_sum]
  have h1 : (mark P.parity).lTensor _
        (((OddJetDeriv.ofCoeff d hflip).toIn.rTensor R) (E.effWordBracket G x t r P.hbar)) =
      ∑ p : Matching (JetWord.owner x),
        ((OddJetDeriv.ofCoeff d hflip).toIn
          ((trivialPairing odd₁ H T).realizeClass (labels x ∘ freeLabel p)
            (jetClass _ _ (E.effOutputPoly G (labels x) p (tensorJets (jets x)))))) ⊗ₜ[ℂ]
          mark P.parity (P.hbar ^ loops (n + 1) p.val.card *
            collect (degree odd₁ ∘ x) t r Finset.univ) := by
    unfold JetEmbedding.effWordBracket
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  have h2 : ∑ v₀ : Fin (n + 1), ∑ s : (pos : Fin (x v₀).len) × (d ((x v₀).label pos)).support,
        ∑ p : Matching (JetWord.owner x),
          wordPrefixSign odd₁ (x v₀).label s.1 •
          (((-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), degree odd₁ (x i)) *
            (-1 : ℂ) ^ (n * (H + T))) •
          ((trivialPairing odd₁ H T).realizeClass
            (Function.update (labels x) (JetWord.place x v₀ s.1) s.2.val ∘ freeLabel p)
            (jetClass _ _ (E.effOutputPoly G
              (Function.update (labels x) (JetWord.place x v₀ s.1) s.2.val) p
              (placeJet (JetWord.place x v₀ s.1) (d ((x v₀).label s.1) s.2.val) *
                tensorJets (jets x)))) ⊗ₜ[ℂ]
            mark P.parity (P.hbar ^ loops (n + 1) p.val.card *
              collect (degree odd₁ ∘ x) t r Finset.univ))) =
      ∑ p : Matching (JetWord.owner x),
        (∑ q : Fin (size x),
          ((-1 : ℂ) ^ ((oddPlaces odd₁ (labels x)).filter (· < q)).card *
            (-1 : ℂ) ^ (n * (H + T))) •
          ∑ k : (d (labels x q)).support,
            (trivialPairing odd₁ H T).realizeClass
              (Function.update (labels x) q k.val ∘ freeLabel p)
              (jetClass _ _ (E.effOutputPoly G (Function.update (labels x) q k.val) p
                (placeJet q (d (labels x q) k.val) * tensorJets (jets x))))) ⊗ₜ[ℂ]
          mark P.parity (P.hbar ^ loops (n + 1) p.val.card *
            collect (degree odd₁ ∘ x) t r Finset.univ) := by
    trans ∑ p : Matching (JetWord.owner x),
      ∑ v₀ : Fin (n + 1), ∑ s : (pos : Fin (x v₀).len) × (d ((x v₀).label pos)).support,
        wordPrefixSign odd₁ (x v₀).label s.1 •
        (((-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), degree odd₁ (x i)) *
          (-1 : ℂ) ^ (n * (H + T))) •
        ((trivialPairing odd₁ H T).realizeClass
          (Function.update (labels x) (JetWord.place x v₀ s.1) s.2.val ∘ freeLabel p)
          (jetClass _ _ (E.effOutputPoly G
            (Function.update (labels x) (JetWord.place x v₀ s.1) s.2.val) p
            (placeJet (JetWord.place x v₀ s.1) (d ((x v₀).label s.1) s.2.val) *
              tensorJets (jets x)))) ⊗ₜ[ℂ]
          mark P.parity (P.hbar ^ loops (n + 1) p.val.card *
            collect (degree odd₁ ∘ x) t r Finset.univ)))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₀ _ => Finset.sum_comm
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [smul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    refine congrArg (· ⊗ₜ[ℂ] _) ?_
    simp_rw [Fintype.sum_sigma, ← Finset.smul_sum]
    trans ∑ q : (v₀ : Fin (n + 1)) × Fin (x v₀).len,
        (wordPrefixSign odd₁ (x q.1).label q.2 *
            (((-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < q.1), degree odd₁ (x i))) *
              (-1 : ℂ) ^ (n * (H + T)))) •
          ∑ k : (d ((x q.1).label q.2)).support,
            (trivialPairing odd₁ H T).realizeClass
              (Function.update (labels x) (JetWord.place x q.1 q.2) k.val ∘ freeLabel p)
              (jetClass _ _ (E.effOutputPoly G
                (Function.update (labels x) (JetWord.place x q.1 q.2) k.val) p
                (placeJet (JetWord.place x q.1 q.2) (d ((x q.1).label q.2) k.val) *
                  tensorJets (jets x))))
    · symm; exact Fintype.sum_sigma _
    let eIdx : (Σ v₀ : Fin (n + 1), Fin (x v₀).len) ≃ Fin (size x) :=
      toLex.trans (JetWord.index x).symm.toEquiv
    refine Fintype.sum_equiv eIdx _ _ fun ⟨v₀, pos⟩ => ?_
    have hq_eq : eIdx ⟨v₀, pos⟩ = JetWord.place x v₀ pos := rfl
    rw [hq_eq, ← mul_assoc, wordPrefixSign_mul_owner_pow]
    refine congrArg (_ • ·) ?_
    have hlab : labels x (JetWord.place x v₀ pos) = (x v₀).label pos :=
      JetWord.labels_place x v₀ pos
    let eSupp : ((d ((x v₀).label pos)).support : Type) ≃
        ((d (labels x (JetWord.place x v₀ pos))).support : Type) :=
      Equiv.cast (congrArg (fun a => ((d a).support : Type)) hlab.symm)
    refine Fintype.sum_equiv eSupp _ _ fun k => ?_
    have hval : (eSupp k).val = k.val := by
      dsimp only [eSupp]
      generalize labels x (JetWord.place x v₀ pos) = a at hlab ⊢
      subst hlab; rfl
    have hcoeff : d (labels x (JetWord.place x v₀ pos)) (eSupp k).val =
        d ((x v₀).label pos) k.val := by
      rw [hval, hlab]
    rw [hcoeff, hval]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← TensorProduct.add_tmul, effWordBracket_matching_cancel G E hd d hflip hannih x p,
    TensorProduct.zero_tmul]

end AnnihilationAndCompat

end HTProof.Pairing
end

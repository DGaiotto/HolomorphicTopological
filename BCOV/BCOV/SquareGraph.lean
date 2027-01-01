module

public import BCOV.AnnulusCancellation
public import HTProof.Fields.ClosedLoop
public import HTProof.Universal.GraphFewLoops

/-!
# The loop with four Chern–Simons vertices

The bracket of four Chern–Simons vertices with one loop is a sum over the matchings of the twelve fields with four edges. Such a matching
gives a cycle of the four vertices. There are three types of cycles, and the matchings of each type are related by permutations of the three
fields at each vertex (`laman_matching_cycleType_partition`, `cycleType2_bijective_intraPerm`). So it is enough to evaluate one matching
(`canonMatching`). Its graph is a closed loop (`canonMatching_closedLoop`), and its integral is the weight of a closed loop
(`applyI_canonMatching_one`).

The sum is `-1/8` times the functional `openOneLoop4GonAnomaly K` (`hcs_oneLoop_4gon_eq`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul HTProof.Graph MvPolynomial TensorProduct

open scoped Classical

/-- The vertex of each of the twelve fields: `3v`, `3v + 1` and `3v + 2` belong to the vertex `v`. -/
def w4 : Fin 12 → Fin 4 := fun i => ⟨i.val / 3, by omega⟩

theorem w4_monotone : Monotone w4 := fun _ _ hij => Nat.div_le_div_right hij

/-- The position of a field at its vertex. -/
def slotOf (i : Fin 12) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩

/-- The field with a given vertex and a given position. -/
def pos4 (v : Fin 4) (r : Fin 3) : Fin 12 := ⟨3 * v.val + r.val, by omega⟩

@[simp] theorem w4_pos4 (v : Fin 4) (r : Fin 3) : w4 (pos4 v r) = v := by
  ext; dsimp [w4, pos4]; omega

@[simp] theorem slotOf_pos4 (v : Fin 4) (r : Fin 3) : slotOf (pos4 v r) = r := by
  ext; dsimp [slotOf, pos4]; omega

@[simp] theorem pos4_w4_slotOf (i : Fin 12) : pos4 (w4 i) (slotOf i) = i := by
  ext; dsimp [pos4, w4, slotOf]; omega

/-- A permutation of the vertices. -/
def blockPerm (ρ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 12) where
  toFun i := pos4 (ρ (w4 i)) (slotOf i)
  invFun i := pos4 (ρ.symm (w4 i)) (slotOf i)
  left_inv i := by simp
  right_inv i := by simp

theorem blockPerm_reindex (ρ : Equiv.Perm (Fin 4)) : Reindex (ρ ∘ w4) w4 (blockPerm ρ) :=
  ⟨fun i => by simp [blockPerm]⟩

theorem blockPerm_stable (ρ : Equiv.Perm (Fin 4)) (i j : Fin 12)
    (h : (ρ ∘ w4) i = (ρ ∘ w4) j) (hij : i < j) : blockPerm ρ i < blockPerm ρ j := by
  have hw : w4 i = w4 j := ρ.injective h
  have hs : (slotOf i).val < (slotOf j).val := by
    have hi : 3 * (w4 i).val + (slotOf i).val = i.val := by dsimp [w4, slotOf]; omega
    have hj : 3 * (w4 j).val + (slotOf j).val = j.val := by dsimp [w4, slotOf]; omega
    have hval : i.val < j.val := hij
    rw [hw] at hi; omega
  show (3 * (ρ (w4 i)).val + (slotOf i).val) < (3 * (ρ (w4 j)).val + (slotOf j).val)
  rw [hw]; omega

/-- A permutation of the three fields at each vertex. -/
def intraPerm (τ : Fin 4 → Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 12) where
  toFun i := pos4 (w4 i) (τ (w4 i) (slotOf i))
  invFun i := pos4 (w4 i) ((τ (w4 i)).symm (slotOf i))
  left_inv i := by simp
  right_inv i := by simp

theorem intraPerm_reindex (τ : Fin 4 → Equiv.Perm (Fin 3)) : Reindex w4 w4 (intraPerm τ) :=
  ⟨fun i => by simp [intraPerm]⟩

/-- The matching `{(1, 5), (2, 10), (4, 8), (7, 11)}`, which gives the cycle `0 — 1 — 2 — 3 — 0`. The fields `0, 3, 6, 9` are not contracted. -/
def canonMatching : Matching w4 :=
  ⟨{toLex (1, 5), toLex (2, 10), toLex (4, 8), toLex (7, 11)}, by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · intro e he f hf hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
      rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide⟩

theorem canonMatching_card : canonMatching.val.card = 4 := by decide

/-- The type of a cycle of the four vertices: the vertex `opp` is not a neighbour of `0`. -/
def isCycleType (p : Matching w4) (opp : Fin 4) : Prop :=
  p.val.card = 4 ∧ (graph p).Laman 3 0 ∧ ∀ e ∈ p.val, ¬({w4 (ofLex e).1, w4 (ofLex e).2} = ({0, opp} : Finset (Fin 4)))

/-- A matching with four edges which gives a Laman graph belongs to one of the three types of cycles. -/
theorem laman_matching_cycleType_partition (p : Matching w4) (hc : p.val.card = 4)
    (hL : (graph p).Laman 3 0) :
    (isCycleType p 2 ∧ ¬isCycleType p 3 ∧ ¬isCycleType p 1) ∨
    (¬isCycleType p 2 ∧ isCycleType p 3 ∧ ¬isCycleType p 1) ∨
    (¬isCycleType p 2 ∧ ¬isCycleType p 3 ∧ isCycleType p 1) := by
  let G : Graph 4 4 := ⟨(graph p).src ∘ Fin.cast hc.symm, (graph p).tgt ∘ Fin.cast hc.symm,
    fun e => (graph p).src_ne_tgt _⟩
  have hGL : G.Laman 3 0 := by
    have heq : ∀ S : Finset (Fin 4), (G.edgeList S).length = ((graph p).edgeList S).length := fun S => by
      rw [← Graph.edgeSet_card, ← Graph.edgeSet_card]
      exact Finset.card_bij (fun e _ => Fin.cast hc.symm e)
        (fun e he => by rw [Graph.mem_edgeSet] at he ⊢; exact he)
        (fun _ _ _ _ h => Fin.cast_injective _ h)
        (fun e he => ⟨Fin.cast hc e, by rw [Graph.mem_edgeSet] at he ⊢; exact he, by simp⟩)
    exact ⟨by simpa [Graph.tau, heq] using hL.1, fun S hS => by simpa [Graph.tau, heq] using hL.2 S hS⟩
  have hdeg0 : (G.incidentEdges 0).card = 2 := G.laman_oneLoop_deg_eq_two hGL 0
  obtain ⟨e1, e2, he12, hinc0⟩ := Finset.card_eq_two.mp hdeg0
  have he1 : e1 ∈ G.incidentEdges 0 := by rw [hinc0]; simp
  have he2 : e2 ∈ G.incidentEdges 0 := by rw [hinc0]; simp
  let v1 := G.otherEnd 0 e1
  let v2 := G.otherEnd 0 e2
  have hv1_ne0 : v1 ≠ 0 := G.otherEnd_ne he1
  have hv2_ne0 : v2 ≠ 0 := G.otherEnd_ne he2
  have hv1_ne2 : v1 ≠ v2 := by
    intro heq
    have hp : ({G.src e1, G.tgt e1} : Finset (Fin 4)) = {G.src e2, G.tgt e2} := by
      rw [G.endpoints_eq_pair he1, G.endpoints_eq_pair he2]
      exact congrArg (fun x => ({0, x} : Finset (Fin 4))) heq
    exact he12 (G.laman_oneLoop_no_parallel hGL hp)
  have hadj_iff : ∀ u : Fin 4, u ≠ 0 →
      ((∃ e ∈ p.val, ({w4 (ofLex e).1, w4 (ofLex e).2} : Finset (Fin 4)) = {0, u}) ↔
        u = v1 ∨ u = v2) := by
    intro u hu0
    constructor
    · rintro ⟨e, he, hpair⟩
      obtain ⟨j, rfl⟩ := label_surj p e he
      let j' : Fin 4 := Fin.cast hc j
      have hj' : j' ∈ G.incidentEdges 0 := by
        simp only [Graph.incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, G,
          Function.comp_apply, j', Fin.cast_cast, Fin.cast_refl]
        have h0in : (0 : Fin 4) ∈ ({w4 (ofLex (label p j)).1, w4 (ofLex (label p j)).2} : Finset (Fin 4)) := by
          rw [hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0in
        exact h0in.imp Eq.symm Eq.symm
      rw [hinc0, Finset.mem_insert, Finset.mem_singleton] at hj'
      have hGpair : ({G.src j', G.tgt j'} : Finset (Fin 4)) = {0, u} := by
        simpa [G, j', graph] using hpair
      rcases hj' with h | h
      · rw [h, G.endpoints_eq_pair he1] at hGpair
        have huin : u ∈ ({0, G.otherEnd 0 e1} : Finset (Fin 4)) := by rw [hGpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at huin
        exact Or.inl (huin.resolve_left hu0)
      · rw [h, G.endpoints_eq_pair he2] at hGpair
        have huin : u ∈ ({0, G.otherEnd 0 e2} : Finset (Fin 4)) := by rw [hGpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at huin
        exact Or.inr (huin.resolve_left hu0)
    · rintro (rfl | rfl)
      · refine ⟨label p (Fin.cast hc.symm e1), label_mem p _, ?_⟩
        change ({w4 (ofLex (label p (Fin.cast hc.symm e1))).1,
            w4 (ofLex (label p (Fin.cast hc.symm e1))).2} : Finset (Fin 4)) = {0, G.otherEnd 0 e1}
        simpa [G, graph] using G.endpoints_eq_pair he1
      · refine ⟨label p (Fin.cast hc.symm e2), label_mem p _, ?_⟩
        change ({w4 (ofLex (label p (Fin.cast hc.symm e2))).1,
            w4 (ofLex (label p (Fin.cast hc.symm e2))).2} : Finset (Fin 4)) = {0, G.otherEnd 0 e2}
        simpa [G, graph] using G.endpoints_eq_pair he2
  have hct : ∀ u : Fin 4, u ≠ 0 → (isCycleType p u ↔ u ≠ v1 ∧ u ≠ v2) := fun u hu0 => by
    unfold isCycleType
    rw [and_iff_right hc, and_iff_right hL]
    have hnot := not_iff_not.mpr (hadj_iff u hu0)
    push Not at hnot
    exact hnot
  rw [hct 2 (by decide), hct 3 (by decide), hct 1 (by decide)]
  generalize hv1 : v1 = u1
  generalize hv2 : v2 = u2
  rw [hv1] at hv1_ne0 hv1_ne2
  rw [hv2] at hv2_ne0 hv1_ne2
  fin_cases u1 <;> fin_cases u2 <;> simp_all

/-- The edges of this matching in increasing order. -/
private theorem canonMatching_label (k : Fin 4) :
    label canonMatching (Fin.cast canonMatching_card.symm k) =
      ![toLex (1, 5), toLex (2, 10), toLex (4, 8), toLex (7, 11)] k := by
  have hord : StrictMono (fun k : Fin 4 =>
      (![toLex ((1 : Fin 12), (5 : Fin 12)), toLex (2, 10), toLex (4, 8), toLex (7, 11)] k)) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all <;> decide
  have hmem : ∀ k : Fin 4,
      (![toLex ((1 : Fin 12), (5 : Fin 12)), toLex (2, 10), toLex (4, 8), toLex (7, 11)] k) ∈
        canonMatching.val := by
    intro k; fin_cases k <;> decide
  have h1 := Finset.orderEmbOfFin_unique (s := canonMatching.val) canonMatching_card
    (f := fun j => canonMatching.val.orderEmbOfFin rfl (Fin.cast canonMatching_card.symm j))
    (fun j => Finset.orderEmbOfFin_mem _ _ _)
    (fun a b hab => (canonMatching.val.orderEmbOfFin rfl).strictMono hab)
  exact (congrFun h1 k).trans
    (congrFun (Finset.orderEmbOfFin_unique canonMatching_card hmem hord) k).symm

/-- The position of the edge between the vertices `v` and `v + 1` in this order. -/
def canonOrder : Fin 4 ≃ Fin canonMatching.val.card :=
  (Equiv.mk ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)).trans
    (finCongr canonMatching_card.symm)

/-- The ends of the edge between the vertices `v` and `v + 1`. The last edge goes from `0` to `3`. -/
theorem canonOrder_ends (v : Fin 4) :
    (graph canonMatching).src (canonOrder v) = ![0, 1, 2, 0] v ∧
      (graph canonMatching).tgt (canonOrder v) = ![1, 2, 3, 3] v := by
  change w4 (ofLex (label canonMatching (Fin.cast canonMatching_card.symm _))).1 = _ ∧
    w4 (ofLex (label canonMatching (Fin.cast canonMatching_card.symm _))).2 = _
  rw [canonMatching_label]
  fin_cases v <;> decide

/-- **The graph of this matching is a closed loop** through the four vertices. -/
theorem canonMatching_closedLoop : (graph canonMatching).ClosedLoop (finRotate 4) canonOrder where
  cyclic u v := isCycle_finRotate.sameCycle (finRotate_ne u) (finRotate_ne v)
  ends v := by
    rw [(canonOrder_ends v).1, (canonOrder_ends v).2]
    fin_cases v <;> decide

/-- The polynomial `∑ ε_{ijk} X_{(0, i)} X_{(1, j)} X_{(2, k)}`. -/
def detJet4 : Jets (Fin 4) 3 :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    leviCivita i j k •
      (MvPolynomial.X ((0 : Fin 4), i) * MvPolynomial.X ((1 : Fin 4), j) * MvPolynomial.X ((2 : Fin 4), k))

theorem eval_detJet4 (z : Fin 4 × Fin 3 → ℂ) :
    MvPolynomial.eval z detJet4 =
      Matrix.det (Matrix.of fun (v : Fin 3) (c : Fin 3) => z (v.castSucc, c)) := by
  unfold detJet4
  simp only [Fin.sum_univ_three, Matrix.det_fin_three, Matrix.of_apply, leviCivita]
  simp [Fin.castSucc]
  ring

theorem canonMatching_unused_eq : unused canonMatching = {0, 3, 6, 9} := by
  ext i
  fin_cases i <;> simp [unused, canonMatching, ends]

theorem canonMatching_unused_card : (unused canonMatching).card = 4 := by
  rw [canonMatching_unused_eq]; decide

theorem canonMatching_freeLabel (r : Fin 4) :
    freeLabel canonMatching (Fin.cast canonMatching_unused_card.symm r) = pos4 r 0 := by
  have hcast_eq : ∀ {s t : Finset (Fin 12)} (hst : s = t) (ht : t.card = 4) (k : Fin 4),
      s.orderEmbOfFin rfl (Fin.cast (hst ▸ ht).symm k) = t.orderEmbOfFin ht k := by
    intro s t hst; subst hst
    intro ht k
    have h1 := Finset.orderEmbOfFin_unique (s := s) ht
      (f := fun j => s.orderEmbOfFin rfl (Fin.cast ht.symm j))
      (fun j => Finset.orderEmbOfFin_mem _ _ _)
      (fun a b hab => (s.orderEmbOfFin rfl).strictMono (show Fin.cast ht.symm a < Fin.cast ht.symm b from hab))
    exact congrFun h1 k
  have h4 : ({0, 3, 6, 9} : Finset (Fin 12)).card = 4 := by decide
  change (unused canonMatching).orderEmbOfFin rfl (Fin.cast canonMatching_unused_card.symm r) = pos4 r 0
  rw [hcast_eq canonMatching_unused_eq h4 r]
  have huniq := Finset.orderEmbOfFin_unique (s := ({0, 3, 6, 9} : Finset (Fin 12))) h4
    (f := fun k : Fin 4 => pos4 k 0)
    (fun k => by fin_cases k <;> decide)
    (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all <;> decide)
  exact (congrFun huniq r).symm

/-- The determinant of the momenta, if one letter is free at each vertex. -/
private theorem rename_vertexDet {k : ℕ} (hk : k = 4) (r : Fin k → Fin (3 + 1))
    (hr : ∀ v, r (Fin.cast hk.symm v) = v) :
    MvPolynomial.rename (Prod.map (Fin.cast hk) id) (vertexDet r) = detJet4 := by
  subst hk
  obtain rfl : r = id := funext hr
  refine MvPolynomial.funext fun z => ?_
  rw [MvPolynomial.eval_rename, eval_detJet4, vertexDet_id, momentumDet, RingHom.map_det]
  congr 1
  ext v c
  simp

/-- **The integral for this matching**: minus the weight of the square graph times `detJet4`. One edge has the opposite direction. -/
theorem applyI_canonMatching_one :
    MvPolynomial.rename (Prod.map (Fin.cast canonMatching_unused_card) id)
      (applyI (graph canonMatching) 0 (freeOwner canonMatching) 1) =
    (-squareGraphWeight) • detJet4 := by
  have hs : (∏ v, if (graph canonMatching).src (canonOrder v) = v then 1 else (-1 : ℂ)) = -1 := by
    simp only [fun v => (canonOrder_ends v).1]
    rw [Fin.prod_univ_four, ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_left (by decide), ite_eq_right (by decide)]
    norm_num
  have hr (v : Fin 4) :
      freeOwner canonMatching (Fin.cast canonMatching_unused_card.symm v) = v := by
    change w4 (freeLabel canonMatching (Fin.cast canonMatching_unused_card.symm v)) = v
    rw [canonMatching_freeLabel, w4_pos4]
  rw [applyI_closedLoop_odd canonMatching_closedLoop (by decide), hs, neg_one_mul, map_smul,
    rename_vertexDet canonMatching_unused_card _ hr]
  rfl

/-- The sign for this matching is `+1` if each vertex is odd and each edge connects fields of the same parity. -/
theorem signs_canonMatching_eq_one (odd12 : Fin 12 → Bool)
    (he0 : odd12 1 = odd12 5) (he1 : odd12 2 = odd12 10)
    (he2 : odd12 4 = odd12 8) (he3 : odd12 7 = odd12 11)
    (hv0 : ((odd12 0).toNat + (odd12 1).toNat + (odd12 2).toNat) % 2 = 1)
    (hv1 : ((odd12 3).toNat + (odd12 4).toNat + (odd12 5).toNat) % 2 = 1)
    (hv2 : ((odd12 6).toNat + (odd12 7).toNat + (odd12 8).toNat) % 2 = 1)
    (hv3 : ((odd12 9).toNat + (odd12 10).toNat + (odd12 11).toNat) % 2 = 1) :
    signs (Finset.univ.filter fun i : Fin 12 => odd12 i = true)
      (grouped w4) (grouped (rankOf canonMatching)) = 1 := by
  -- Express `rankOf canonMatching` explicitly via the 4 edges `{0:(1,5), 1:(2,10), 2:(4,8), 3:(7,11)}`.
  have hrank : ∀ i : Fin 12, (rankOf canonMatching i).val =
      ![4, 0, 1, 4, 2, 0, 4, 3, 2, 4, 1, 3] i := by
    have hrf : ∀ (k : Fin 4) (i : Fin 12),
        i ∈ ends (![toLex ((1 : Fin 12), (5 : Fin 12)), toLex (2, 10), toLex (4, 8), toLex (7, 11)] k) →
        (rankOf canonMatching i).val = k.val := by
      intro k i hi
      rw [← canonMatching_label k] at hi
      have h := (rank_fibre canonMatching (Fin.cast canonMatching_card.symm k) i).mpr hi
      rw [h]; rfl
    have hfree : ∀ i : Fin 12, i ∈ unused canonMatching → (rankOf canonMatching i).val = 4 := by
      intro i hi
      have h := (Within.rank_last canonMatching i).mpr hi
      rw [h]; exact canonMatching_card
    intro i
    fin_cases i
    · exact hfree 0 (by rw [canonMatching_unused_eq]; decide)
    · exact hrf 0 1 (by decide)
    · exact hrf 1 2 (by decide)
    · exact hfree 3 (by rw [canonMatching_unused_eq]; decide)
    · exact hrf 2 4 (by decide)
    · exact hrf 0 5 (by decide)
    · exact hfree 6 (by rw [canonMatching_unused_eq]; decide)
    · exact hrf 3 7 (by decide)
    · exact hrf 2 8 (by decide)
    · exact hfree 9 (by rw [canonMatching_unused_eq]; decide)
    · exact hrf 1 10 (by decide)
    · exact hrf 3 11 (by decide)
  -- Rewrite `signs` as `(-1)^N` where `N` is the number of inversions of `![4,0,1,4,2,0,4,3,2,4,1,3]`
  -- restricted to odd slots, which depends only on the 4 edge booleans `b0, b1, b2, b3`.
  let s := Finset.univ.filter fun i : Fin 12 => odd12 i = true
  let rval : Fin 12 → ℕ := ![4, 0, 1, 4, 2, 0, 4, 3, 2, 4, 1, 3]
  have hsigns_pow : signs s (grouped w4) (grouped (rankOf canonMatching)) =
      (-1 : ℂ) ^ ((Finset.univ.filter fun p : Fin 12 × Fin 12 =>
        p.1 < p.2 ∧ odd12 p.1 = true ∧ odd12 p.2 = true ∧ rval p.2 < rval p.1).card) := by
    unfold signs
    rw [Finset.prod_filter]
    have hinner : ∀ i : Fin 12,
        (if odd12 i = true then
          ∏ j ∈ s, if i < j then Koszul.flip (grouped w4 i j) (grouped (rankOf canonMatching) i j) else 1
         else 1) =
        ∏ j : Fin 12,
          if i < j ∧ odd12 i = true ∧ odd12 j = true ∧ rval j < rval i then (-1 : ℂ) else 1 := by
      intro i
      by_cases hi : odd12 i = true
      · rw [ite_eq_left hi, Finset.prod_filter]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : odd12 j = true
        · rw [ite_eq_left hj]
          by_cases hij : i < j
          · have hgw : grouped w4 i j := by
              rcases lt_or_eq_of_le (w4_monotone (le_of_lt hij)) with hlt | heq
              · exact Or.inl hlt
              · exact Or.inr ⟨heq, hij⟩
            have hgr : grouped (rankOf canonMatching) i j ↔ ¬(rval j < rval i) := by
              unfold grouped
              have hri : (rankOf canonMatching i).val = rval i := hrank i
              have hrj : (rankOf canonMatching j).val = rval j := hrank j
              simp only [Fin.lt_def, Fin.ext_iff, hri, hrj, hij, and_true]
              omega
            simp only [hij, hi, hj, true_and, ite_true, Koszul.flip, hgw, true_iff, hgr]
            by_cases hlt : rval j < rval i <;> simp [hlt]
          · simp [hij]
        · simp [hj]
      · rw [ite_eq_right hi]
        symm
        exact Finset.prod_eq_one fun j _ => by simp [hi]
    simp_rw [hinner, ← Fintype.prod_prod_type', ← Finset.prod_filter, Finset.prod_const]
  rw [hsigns_pow]
  -- Reduce `odd12` to the explicit formula from `(b0, b1, b2, b3) = (odd12 1, odd12 4, odd12 7, odd12 2)`.
  let b0 := odd12 1
  let b1 := odd12 4
  let b2 := odd12 7
  let b3 := odd12 2
  have hodd_eq : odd12 = ![!(b0 != b3), b0, b3, !(b1 != b0), b1, b0,
      !(b2 != b1), b2, b1, !(b3 != b2), b3, b2] := by
    funext i
    have h3 : ∀ a b c : Bool, (a.toNat + b.toNat + c.toNat) % 2 = 1 → a = !(b != c) := by
      intro a b c h; cases a <;> cases b <;> cases c <;> simp_all
    fin_cases i
    · exact h3 _ _ _ hv0
    · rfl
    · rfl
    · exact h3 _ _ _ (by rw [← he0] at hv1; exact hv1)
    · rfl
    · exact he0.symm
    · exact h3 _ _ _ (by rw [← he2] at hv2; exact hv2)
    · rfl
    · exact he2.symm
    · exact h3 _ _ _ (by rw [← he1, ← he3] at hv3; exact hv3)
    · exact he1.symm
    · exact he3.symm
  rw [hodd_eq]
  have heven : ∀ (x0 x1 x2 x3 : Bool),
      (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
        p.1 < p.2 ∧
        (![!(x0 != x3), x0, x3, !(x1 != x0), x1, x0,
           !(x2 != x1), x2, x1, !(x3 != x2), x3, x2] p.1) = true ∧
        (![!(x0 != x3), x0, x3, !(x1 != x0), x1, x0,
           !(x2 != x1), x2, x1, !(x3 != x2), x3, x2] p.2) = true ∧
        rval p.2 < rval p.1).card % 2 = 0 := by
    decide
  let N := (Finset.univ.filter fun p : Fin 12 × Fin 12 =>
    p.1 < p.2 ∧
    (![!(b0 != b3), b0, b3, !(b1 != b0), b1, b0,
       !(b2 != b1), b2, b1, !(b3 != b2), b3, b2] p.1) = true ∧
    (![!(b0 != b3), b0, b3, !(b1 != b0), b1, b0,
       !(b2 != b1), b2, b1, !(b3 != b2), b3, b2] p.2) = true ∧
    rval p.2 < rval p.1).card
  have hmod : N % 2 = 0 := heven b0 b1 b2 b3
  change (-1 : ℂ) ^ N = 1
  rw [← Nat.div_add_mod N 2, hmod, add_zero, pow_mul]
  norm_num

private theorem existsUnique_perm_fin3 (s1 s2 : Fin 3) (hne : s1 ≠ s2) :
    ∃! σ : Equiv.Perm (Fin 3), σ 1 = s1 ∧ σ 2 = s2 := by
  let s0 : Fin 3 := if s1 ≠ 0 ∧ s2 ≠ 0 then 0 else if s1 ≠ 1 ∧ s2 ≠ 1 then 1 else 2
  have hs0 : s0 ≠ s1 ∧ s0 ≠ s2 := by
    fin_cases s1 <;> fin_cases s2 <;> simp_all [s0]
  have huniq0 : ∀ a : Fin 3, a ≠ s1 → a ≠ s2 → a = s0 := by
    intro a ha1 ha2
    fin_cases s1 <;> fin_cases s2 <;> fin_cases a <;> simp_all [s0]
  let f : Fin 3 → Fin 3 := ![s0, s1, s2]
  have hfinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, Ne.symm]
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨σ, ⟨rfl, rfl⟩, fun σ' ⟨h1', h2'⟩ => ?_⟩
  refine Equiv.ext fun x => ?_
  fin_cases x
  · exact huniq0 (σ' 0) (by rw [← h1']; exact σ'.injective.ne (by decide))
      (by rw [← h2']; exact σ'.injective.ne (by decide))
  · exact h1'
  · exact h2'

/-- The matchings of this type of cycle correspond to the permutations of the three fields at each vertex. -/
theorem cycleType2_bijective_intraPerm :
    ∀ p : Matching w4, isCycleType p 2 ↔
      ∃! τ : Fin 4 → Equiv.Perm (Fin 3), (intraPerm_reindex τ).move canonMatching = p := by
  intro p
  constructor
  · rintro ⟨hcard, hL, hno02⟩
    let G : Graph 4 4 := ⟨(graph p).src ∘ Fin.cast hcard.symm, (graph p).tgt ∘ Fin.cast hcard.symm,
      fun e => (graph p).src_ne_tgt _⟩
    have hGL : G.Laman 3 0 := by
      have heq : ∀ S : Finset (Fin 4), (G.edgeList S).length = ((graph p).edgeList S).length := fun S => by
        rw [← Graph.edgeSet_card, ← Graph.edgeSet_card]
        exact Finset.card_bij (fun e _ => Fin.cast hcard.symm e)
          (fun e he => by rw [Graph.mem_edgeSet] at he ⊢; exact he)
          (fun _ _ _ _ h => Fin.cast_injective _ h)
          (fun e he => ⟨Fin.cast hcard e, by rw [Graph.mem_edgeSet] at he ⊢; exact he, by simp⟩)
      exact ⟨by simpa [Graph.tau, heq] using hL.1, fun S hS => by simpa [Graph.tau, heq] using hL.2 S hS⟩
    -- Every edge of `p` connects `{0,1}`, `{1,2}`, `{2,3}`, or `{0,3}` (and each occurs once).
    have hedge_exist : ∀ (u v : Fin 4),
        ({u, v} : Finset (Fin 4)) ∈ ({({0, 1} : Finset (Fin 4)), {1, 2}, {2, 3}, {0, 3}} : Finset (Finset (Fin 4))) →
        ∃! e ∈ p.val, ({w4 (ofLex e).1, w4 (ofLex e).2} : Finset (Fin 4)) = {u, v} := by
      -- First check `G` has edges `{0,1}, {0,3}` incident to `0`, and `{1,2}, {2,3}` incident to `2`.
      have hdeg0 := G.laman_oneLoop_deg_eq_two hGL 0
      have hdeg2 := G.laman_oneLoop_deg_eq_two hGL 2
      have hnot02 : ∀ e : Fin 4, ({G.src e, G.tgt e} : Finset (Fin 4)) ≠ {0, 2} := fun e he =>
        hno02 (label p (Fin.cast hcard.symm e)) (label_mem p _) (by simpa [G, graph] using he)
      have hnb0 : ∀ e ∈ G.incidentEdges 0, G.otherEnd 0 e = 1 ∨ G.otherEnd 0 e = 3 := by
        intro e he
        have hne0 := G.otherEnd_ne he
        have hne2 : G.otherEnd 0 e ≠ 2 := fun h2 =>
          hnot02 e (by rw [G.endpoints_eq_pair he, h2])
        generalize hx : G.otherEnd 0 e = x at hne0 hne2 ⊢
        fin_cases x <;> simp_all
      have hnb2 : ∀ e ∈ G.incidentEdges 2, G.otherEnd 2 e = 1 ∨ G.otherEnd 2 e = 3 := by
        intro e he
        have hne2 := G.otherEnd_ne he
        have hne0 : G.otherEnd 2 e ≠ 0 := fun h0 =>
          hnot02 e (by rw [G.endpoints_eq_pair he, h0, Finset.pair_comm])
        generalize hx : G.otherEnd 2 e = x at hne2 hne0 ⊢
        fin_cases x <;> simp_all
      have hex_pair : ∀ (a b : Fin 4), (a = 0 ∨ a = 2) → (b = 1 ∨ b = 3) →
          ∃ e : Fin 4, ({G.src e, G.tgt e} : Finset (Fin 4)) = {a, b} := by
        intro a b ha hb
        rcases ha with rfl | rfl
        · obtain ⟨e1, e2, hne, hinc⟩ := Finset.card_eq_two.mp hdeg0
          have he1 : e1 ∈ G.incidentEdges 0 := by rw [hinc]; simp
          have he2 : e2 ∈ G.incidentEdges 0 := by rw [hinc]; simp
          have hne_nb : G.otherEnd 0 e1 ≠ G.otherEnd 0 e2 := fun heq =>
            hne (G.laman_oneLoop_no_parallel hGL
              (by rw [G.endpoints_eq_pair he1, G.endpoints_eq_pair he2, heq]))
          rcases hnb0 e1 he1 with h1 | h1 <;> rcases hnb0 e2 he2 with h2 | h2
          · exact (hne_nb (h1.trans h2.symm)).elim
          · rcases hb with rfl | rfl
            · exact ⟨e1, by rw [G.endpoints_eq_pair he1, h1]⟩
            · exact ⟨e2, by rw [G.endpoints_eq_pair he2, h2]⟩
          · rcases hb with rfl | rfl
            · exact ⟨e2, by rw [G.endpoints_eq_pair he2, h2]⟩
            · exact ⟨e1, by rw [G.endpoints_eq_pair he1, h1]⟩
          · exact (hne_nb (h1.trans h2.symm)).elim
        · obtain ⟨e1, e2, hne, hinc⟩ := Finset.card_eq_two.mp hdeg2
          have he1 : e1 ∈ G.incidentEdges 2 := by rw [hinc]; simp
          have he2 : e2 ∈ G.incidentEdges 2 := by rw [hinc]; simp
          have hne_nb : G.otherEnd 2 e1 ≠ G.otherEnd 2 e2 := fun heq =>
            hne (G.laman_oneLoop_no_parallel hGL
              (by rw [G.endpoints_eq_pair he1, G.endpoints_eq_pair he2, heq]))
          rcases hnb2 e1 he1 with h1 | h1 <;> rcases hnb2 e2 he2 with h2 | h2
          · exact (hne_nb (h1.trans h2.symm)).elim
          · rcases hb with rfl | rfl
            · exact ⟨e1, by rw [G.endpoints_eq_pair he1, h1]⟩
            · exact ⟨e2, by rw [G.endpoints_eq_pair he2, h2]⟩
          · rcases hb with rfl | rfl
            · exact ⟨e2, by rw [G.endpoints_eq_pair he2, h2]⟩
            · exact ⟨e1, by rw [G.endpoints_eq_pair he1, h1]⟩
          · exact (hne_nb (h1.trans h2.symm)).elim
      intro u v huv
      have hexG : ∃ e : Fin 4, ({G.src e, G.tgt e} : Finset (Fin 4)) = {u, v} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at huv
        rcases huv with h | h | h | h
        · rw [h]; exact hex_pair 0 1 (Or.inl rfl) (Or.inl rfl)
        · rw [h, Finset.pair_comm]; exact hex_pair 2 1 (Or.inr rfl) (Or.inl rfl)
        · rw [h]; exact hex_pair 2 3 (Or.inr rfl) (Or.inr rfl)
        · rw [h]; exact hex_pair 0 3 (Or.inl rfl) (Or.inr rfl)
      obtain ⟨eG, heG⟩ := hexG
      refine ⟨label p (Fin.cast hcard.symm eG), ⟨label_mem p _, by simpa [G, graph] using heG⟩, ?_⟩
      rintro e' ⟨he'm, he'p⟩
      obtain ⟨j', rfl⟩ := label_surj p e' he'm
      have hjG : ({G.src (Fin.cast hcard j'), G.tgt (Fin.cast hcard j')} : Finset (Fin 4)) =
          {G.src eG, G.tgt eG} := by
        rw [heG]; simpa [G, graph] using he'p
      have heq := G.laman_oneLoop_no_parallel hGL hjG
      have hj : j' = Fin.cast hcard.symm eG := by rw [← heq]; simp
      rw [hj]
    obtain ⟨e01, ⟨he01m, he01p⟩, he01u⟩ := hedge_exist 0 1 (by simp)
    obtain ⟨e12, ⟨he12m, he12p⟩, he12u⟩ := hedge_exist 1 2 (by simp)
    obtain ⟨e23, ⟨he23m, he23p⟩, he23u⟩ := hedge_exist 2 3 (by simp)
    obtain ⟨e03, ⟨he03m, he03p⟩, he03u⟩ := hedge_exist 0 3 (by simp)
    -- Every edge `(a, b)` in `p` has `a < b`, hence `w4 a < w4 b`.
    have hlt_w : ∀ e ∈ p.val, w4 (ofLex e).1 < w4 (ofLex e).2 := fun e he =>
      lt_of_le_of_ne (w4_monotone (le_of_lt (p.prop.ordered e he))) (p.prop.separate e he)
    have hpair_ord : ∀ (e : Edge 12) (u v : Fin 4), e ∈ p.val → u < v →
        ({w4 (ofLex e).1, w4 (ofLex e).2} : Finset (Fin 4)) = {u, v} →
        w4 (ofLex e).1 = u ∧ w4 (ofLex e).2 = v := by
      intro e u v he huv hp
      have h1 : w4 (ofLex e).1 ∈ ({u, v} : Finset (Fin 4)) := by rw [← hp]; simp
      have h2 : w4 (ofLex e).2 ∈ ({u, v} : Finset (Fin 4)) := by rw [← hp]; simp
      have hlt := hlt_w e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1, h2] at hlt; exact (lt_irrefl _ hlt).elim
      · exact ⟨h1, h2⟩
      · rw [h1, h2] at hlt; exact (lt_asymm huv hlt).elim
      · rw [h1, h2] at hlt; exact (lt_irrefl _ hlt).elim
    have ⟨h01_1, h01_2⟩ := hpair_ord e01 0 1 he01m (by decide) he01p
    have ⟨h12_1, h12_2⟩ := hpair_ord e12 1 2 he12m (by decide) he12p
    have ⟨h23_1, h23_2⟩ := hpair_ord e23 2 3 he23m (by decide) he23p
    have ⟨h03_1, h03_2⟩ := hpair_ord e03 0 3 he03m (by decide) he03p
    have hdistinct4 : e01 ≠ e12 ∧ e01 ≠ e23 ∧ e01 ≠ e03 ∧ e12 ≠ e23 ∧ e12 ≠ e03 ∧ e23 ≠ e03 :=
      ⟨fun h => absurd ((h ▸ h01_1).symm.trans h12_1) (by decide),
       fun h => absurd ((h ▸ h01_1).symm.trans h23_1) (by decide),
       fun h => absurd ((h ▸ h01_2).symm.trans h03_2) (by decide),
       fun h => absurd ((h ▸ h12_1).symm.trans h23_1) (by decide),
       fun h => absurd ((h ▸ h12_1).symm.trans h03_1) (by decide),
       fun h => absurd ((h ▸ h23_1).symm.trans h03_1) (by decide)⟩
    have hp_eq : p.val = {e01, e03, e12, e23} := by
      have hsub : ({e01, e03, e12, e23} : Finset (Edge 12)) ⊆ p.val := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({e01, e03, e12, e23} : Finset (Edge 12)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
        · exact hdistinct4.2.2.2.1
        · simp [hdistinct4.2.2.2.2.1.symm, hdistinct4.2.2.2.2.2.symm]
        · simp [hdistinct4.1, hdistinct4.2.1, hdistinct4.2.2.1]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    -- At each vertex `v`, the two incident edge endpoints have distinct `slotOf` values,
    -- determining a unique permutation `τ v : Equiv.Perm (Fin 3)` sending `1 ↦ out`, `2 ↦ in`, `0 ↦ free`.
    have hdisj_slot : ∀ {e f : Edge 12} {x y : Fin 12},
        e ∈ p.val → f ∈ p.val → e ≠ f → x ∈ ends e → y ∈ ends f → w4 x = w4 y →
        slotOf x ≠ slotOf y := by
      intro e f x y he hf hne hx hy hw hs
      have hxy : x = y := by rw [← pos4_w4_slotOf x, ← pos4_w4_slotOf y, hw, hs]
      subst hxy
      exact Finset.disjoint_left.mp (p.prop.unique e he f hf hne) hx hy
    have hs0_ne : slotOf (ofLex e01).1 ≠ slotOf (ofLex e03).1 :=
      hdisj_slot he01m he03m hdistinct4.2.2.1 (by simp [ends]) (by simp [ends]) (h01_1.trans h03_1.symm)
    have hs1_ne : slotOf (ofLex e12).1 ≠ slotOf (ofLex e01).2 :=
      hdisj_slot he12m he01m hdistinct4.1.symm (by simp [ends]) (by simp [ends]) (h12_1.trans h01_2.symm)
    have hs2_ne : slotOf (ofLex e23).1 ≠ slotOf (ofLex e12).2 :=
      hdisj_slot he23m he12m hdistinct4.2.2.2.1.symm (by simp [ends]) (by simp [ends]) (h23_1.trans h12_2.symm)
    have hs3_ne : slotOf (ofLex e03).2 ≠ slotOf (ofLex e23).2 :=
      hdisj_slot he03m he23m hdistinct4.2.2.2.2.2.symm (by simp [ends]) (by simp [ends]) (h03_2.trans h23_2.symm)
    obtain ⟨τ0, ⟨hτ01, hτ02⟩, hτ0u⟩ := existsUnique_perm_fin3 _ _ hs0_ne
    obtain ⟨τ1, ⟨hτ11, hτ12⟩, hτ1u⟩ := existsUnique_perm_fin3 _ _ hs1_ne
    obtain ⟨τ2, ⟨hτ21, hτ22⟩, hτ2u⟩ := existsUnique_perm_fin3 _ _ hs2_ne
    obtain ⟨τ3, ⟨hτ31, hτ32⟩, hτ3u⟩ := existsUnique_perm_fin3 _ _ hs3_ne
    let τ : Fin 4 → Equiv.Perm (Fin 3) := ![τ0, τ1, τ2, τ3]
    have hmove_edge : ∀ (v1 v2 : Fin 4) (r1 r2 : Fin 3), v1 < v2 →
        transportEdge (intraPerm τ) (toLex (pos4 v1 r1, pos4 v2 r2)) =
          toLex (pos4 v1 (τ v1 r1), pos4 v2 (τ v2 r2)) := by
      intro v1 v2 r1 r2 hv
      have hlt1 : (ofLex (toLex (pos4 v1 r1, pos4 v2 r2))).1 < (ofLex (toLex (pos4 v1 r1, pos4 v2 r2))).2 := by
        show 3 * v1.val + r1.val < 3 * v2.val + r2.val
        have : v1.val < v2.val := hv; omega
      have hlt2 : pos4 v1 (τ v1 r1) < pos4 v2 (τ v2 r2) := by
        show 3 * v1.val + (τ v1 r1).val < 3 * v2.val + (τ v2 r2).val
        have : v1.val < v2.val := hv; omega
      rw [carry_ordered hlt1]
      have ha : intraPerm τ (pos4 v1 r1) = pos4 v1 (τ v1 r1) := by simp [intraPerm]
      have hb : intraPerm τ (pos4 v2 r2) = pos4 v2 (τ v2 r2) := by simp [intraPerm]
      simp only [ofLex_toLex, ha, hb, hlt2.not_gt, ↓reduceIte]
    have hm1 : transportEdge (intraPerm τ) (toLex (1, 5)) = e01 := by
      change transportEdge (intraPerm τ) (toLex (pos4 0 1, pos4 1 2)) = e01
      rw [hmove_edge 0 1 1 2 (by decide)]
      change toLex (pos4 0 (τ0 1), pos4 1 (τ1 2)) = e01
      rw [hτ01, hτ12, ← h01_1, ← h01_2, pos4_w4_slotOf, pos4_w4_slotOf]; rfl
    have hm2 : transportEdge (intraPerm τ) (toLex (2, 10)) = e03 := by
      change transportEdge (intraPerm τ) (toLex (pos4 0 2, pos4 3 1)) = e03
      rw [hmove_edge 0 3 2 1 (by decide)]
      change toLex (pos4 0 (τ0 2), pos4 3 (τ3 1)) = e03
      rw [hτ02, hτ31, ← h03_1, ← h03_2, pos4_w4_slotOf, pos4_w4_slotOf]; rfl
    have hm3 : transportEdge (intraPerm τ) (toLex (4, 8)) = e12 := by
      change transportEdge (intraPerm τ) (toLex (pos4 1 1, pos4 2 2)) = e12
      rw [hmove_edge 1 2 1 2 (by decide)]
      change toLex (pos4 1 (τ1 1), pos4 2 (τ2 2)) = e12
      rw [hτ11, hτ22, ← h12_1, ← h12_2, pos4_w4_slotOf, pos4_w4_slotOf]; rfl
    have hm4 : transportEdge (intraPerm τ) (toLex (7, 11)) = e23 := by
      change transportEdge (intraPerm τ) (toLex (pos4 2 1, pos4 3 2)) = e23
      rw [hmove_edge 2 3 1 2 (by decide)]
      change toLex (pos4 2 (τ2 1), pos4 3 (τ3 2)) = e23
      rw [hτ21, hτ32, ← h23_1, ← h23_2, pos4_w4_slotOf, pos4_w4_slotOf]; rfl
    refine ⟨τ, ?_, ?_⟩
    · apply Subtype.ext
      rw [hp_eq]
      change canonMatching.val.map (transportEdge (intraPerm τ)).toEmbedding = _
      simp only [canonMatching, Finset.map_insert, Finset.map_singleton,
        Equiv.toEmbedding_apply, hm1, hm2, hm3, hm4]
    · intro τ' hτ'
      have hmem' : ∀ e ∈ canonMatching.val, transportEdge (intraPerm τ') e ∈ p.val := fun e he => by
        rw [← hτ']; exact (intraPerm_reindex τ').mem_move canonMatching e |>.mpr he
      have hmove_edge' : ∀ (v1 v2 : Fin 4) (r1 r2 : Fin 3), v1 < v2 →
          transportEdge (intraPerm τ') (toLex (pos4 v1 r1, pos4 v2 r2)) =
            toLex (pos4 v1 (τ' v1 r1), pos4 v2 (τ' v2 r2)) := by
        intro v1 v2 r1 r2 hv
        have hlt1 : (ofLex (toLex (pos4 v1 r1, pos4 v2 r2))).1 < (ofLex (toLex (pos4 v1 r1, pos4 v2 r2))).2 := by
          show 3 * v1.val + r1.val < 3 * v2.val + r2.val
          have : v1.val < v2.val := hv; omega
        have hlt2 : pos4 v1 (τ' v1 r1) < pos4 v2 (τ' v2 r2) := by
          show 3 * v1.val + (τ' v1 r1).val < 3 * v2.val + (τ' v2 r2).val
          have : v1.val < v2.val := hv; omega
        rw [carry_ordered hlt1]
        have ha : intraPerm τ' (pos4 v1 r1) = pos4 v1 (τ' v1 r1) := by simp [intraPerm]
        have hb : intraPerm τ' (pos4 v2 r2) = pos4 v2 (τ' v2 r2) := by simp [intraPerm]
        simp only [ofLex_toLex, ha, hb, hlt2.not_gt, ↓reduceIte]
      have he01' : toLex (pos4 0 (τ' 0 1), pos4 1 (τ' 1 2)) = e01 :=
        he01u _ ⟨by
            have h1 : transportEdge (intraPerm τ') (toLex (pos4 0 1, pos4 1 2)) ∈ p.val :=
              hmem' (toLex (1, 5)) (by decide)
            rwa [hmove_edge' 0 1 1 2 (by decide)] at h1,
          by simp⟩
      have he03' : toLex (pos4 0 (τ' 0 2), pos4 3 (τ' 3 1)) = e03 :=
        he03u _ ⟨by
            have h1 : transportEdge (intraPerm τ') (toLex (pos4 0 2, pos4 3 1)) ∈ p.val :=
              hmem' (toLex (2, 10)) (by decide)
            rwa [hmove_edge' 0 3 2 1 (by decide)] at h1,
          by simp⟩
      have he12' : toLex (pos4 1 (τ' 1 1), pos4 2 (τ' 2 2)) = e12 :=
        he12u _ ⟨by
            have h1 : transportEdge (intraPerm τ') (toLex (pos4 1 1, pos4 2 2)) ∈ p.val :=
              hmem' (toLex (4, 8)) (by decide)
            rwa [hmove_edge' 1 2 1 2 (by decide)] at h1,
          by simp⟩
      have he23' : toLex (pos4 2 (τ' 2 1), pos4 3 (τ' 3 2)) = e23 :=
        he23u _ ⟨by
            have h1 : transportEdge (intraPerm τ') (toLex (pos4 2 1, pos4 3 2)) ∈ p.val :=
              hmem' (toLex (7, 11)) (by decide)
            rwa [hmove_edge' 2 3 1 2 (by decide)] at h1,
          by simp⟩
      funext v
      fin_cases v
      · exact hτ0u (τ' 0) ⟨by simpa using congrArg (fun e => slotOf (ofLex e).1) he01',
          by simpa using congrArg (fun e => slotOf (ofLex e).1) he03'⟩
      · exact hτ1u (τ' 1) ⟨by simpa using congrArg (fun e => slotOf (ofLex e).1) he12',
          by simpa using congrArg (fun e => slotOf (ofLex e).2) he01'⟩
      · exact hτ2u (τ' 2) ⟨by simpa using congrArg (fun e => slotOf (ofLex e).1) he23',
          by simpa using congrArg (fun e => slotOf (ofLex e).2) he12'⟩
      · exact hτ3u (τ' 3) ⟨by simpa using congrArg (fun e => slotOf (ofLex e).2) he03',
          by simpa using congrArg (fun e => slotOf (ofLex e).2) he23'⟩
  · rintro ⟨τ, rfl, _⟩
    have hcard : ((intraPerm_reindex τ).move canonMatching).val.card = 4 := by
      simp [Reindex.move, canonMatching_card]
    have hL : (graph ((intraPerm_reindex τ).move canonMatching)).Laman 3 0 := by
      -- Moving within vertices leaves the vertex graph identical up to edge permutation.
      have hedge : ∀ S : Finset (Fin 4),
          ((graph ((intraPerm_reindex τ).move canonMatching)).edgeList S).length =
            ((graph canonMatching).edgeList S).length := fun S => by
        rw [← Graph.edgeSet_card, ← Graph.edgeSet_card]
        refine Finset.card_bij
          (fun e _ => ((intraPerm_reindex τ).edges canonMatching).symm e)
          ?_ (fun _ _ _ _ h => ((intraPerm_reindex τ).edges canonMatching).symm.injective h) ?_
        · intro e he
          simp only [Graph.mem_edgeSet] at he ⊢
          change w4 (ofLex (label ((intraPerm_reindex τ).move canonMatching) e)).1 ∈ S ∧
            w4 (ofLex (label ((intraPerm_reindex τ).move canonMatching) e)).2 ∈ S at he
          change w4 (ofLex (label canonMatching _)).1 ∈ S ∧
            w4 (ofLex (label canonMatching _)).2 ∈ S
          have hlab := (intraPerm_reindex τ).edges_apply canonMatching
            (((intraPerm_reindex τ).edges canonMatching).symm e)
          rw [Equiv.apply_symm_apply] at hlab
          rw [hlab] at he
          have ho := canonMatching.prop.ordered _
            (label_mem canonMatching (((intraPerm_reindex τ).edges canonMatching).symm e))
          rw [carry_ordered ho] at he
          have hw := (intraPerm_reindex τ).owner
          split_ifs at he
          · simp only [ofLex_toLex, hw] at he; exact ⟨he.2, he.1⟩
          · simp only [ofLex_toLex, hw] at he; exact he
        · intro e he
          refine ⟨(intraPerm_reindex τ).edges canonMatching e, ?_, by simp⟩
          simp only [Graph.mem_edgeSet] at he ⊢
          change w4 (ofLex (label canonMatching e)).1 ∈ S ∧
            w4 (ofLex (label canonMatching e)).2 ∈ S at he
          change w4 (ofLex (label ((intraPerm_reindex τ).move canonMatching)
              ((intraPerm_reindex τ).edges canonMatching e))).1 ∈ S ∧
            w4 (ofLex (label ((intraPerm_reindex τ).move canonMatching)
              ((intraPerm_reindex τ).edges canonMatching e))).2 ∈ S
          rw [(intraPerm_reindex τ).edges_apply]
          have ho := canonMatching.prop.ordered _ (label_mem canonMatching e)
          rw [carry_ordered ho]
          have hw := (intraPerm_reindex τ).owner
          split_ifs
          · simp only [ofLex_toLex, hw]; exact ⟨he.2, he.1⟩
          · simp only [ofLex_toLex, hw]; exact he
      have hLc := canonMatching_closedLoop.laman
      exact ⟨by simpa [Graph.tau, hedge] using hLc.1,
        fun S hS => by simpa [Graph.tau, hedge] using hLc.2 S hS⟩
    refine ⟨hcard, hL, ?_⟩
    intro e he h02
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    rw [Equiv.toEmbedding_apply, carry_ordered (canonMatching.prop.ordered e' he')] at h02
    have hw := (intraPerm_reindex τ).owner
    have h02' : ({w4 (ofLex e').1, w4 (ofLex e').2} : Finset (Fin 4)) = {0, 2} := by
      split_ifs at h02
      · simpa [hw, Finset.pair_comm] using h02
      · simpa [hw] using h02
    simp only [canonMatching, Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl | rfl | rfl <;> revert h02' <;> decide

/-- The sign of a permutation of the three fields at one vertex. -/
def localSign3 (A : TracedSuperAlg) (f : Fin 3 → A.Index) (σ : Equiv.Perm (Fin 3)) : ℂ :=
  letterSign (Finset.univ.filter fun r : Fin 3 => bcovOdd A (.openF (f r)) = true) σ

/-- The sign of permutations at all vertices is the product of these signs. -/
theorem withinSign_intraPerm (A : TracedSuperAlg) (a : Fin 12 → A.Index)
    (τ : Fin 4 → Equiv.Perm (Fin 3)) :
    withinSign (oddPlaces (doubledOdd A) (fun i => .openF (a i))) w4 (intraPerm τ) =
      ∏ v : Fin 4, localSign3 A (fun r => a (pos4 v r)) (τ v) := by
  unfold withinSign localSign3
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [letterSign_eq, letterSign_eq]
  let sv : Finset (Fin 12) := (oddPlaces (doubledOdd A) (fun i => .openF (a i))).filter (fun i => w4 i = v)
  let sr : Finset (Fin 3) := Finset.univ.filter (fun r : Fin 3 => bcovOdd A (.openF (a (pos4 v r))) = true)
  have hbij : ∀ (g : Fin 12 → ℂ) (h : Fin 3 → ℂ), (∀ r : Fin 3, g (pos4 v r) = h r) →
      ∏ i ∈ sv, g i = ∏ r ∈ sr, h r := fun g h hgh =>
    (Finset.prod_bij (fun r _ => pos4 v r)
      (fun r hr => by
        simp only [sr, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [sv, oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr, w4_pos4 v r⟩)
      (fun r1 _ r2 _ heq => by simpa using congrArg slotOf heq)
      (fun i hi => by
        simp only [sv, oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨slotOf i, ?_, by rw [← hi.2, pos4_w4_slotOf]⟩
        simp only [sr, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hi.2, pos4_w4_slotOf]; exact hi.1)
      (fun r _ => (hgh r).symm)).symm
  refine hbij _ _ fun r => hbij _ _ fun r' => ?_
  have hlt1 : pos4 v r < pos4 v r' ↔ r < r' := by
    show 3 * v.val + r.val < 3 * v.val + r'.val ↔ r.val < r'.val; omega
  have hlt2 : intraPerm τ (pos4 v r') < intraPerm τ (pos4 v r) ↔ τ v r' < τ v r := by
    simp only [intraPerm, Equiv.coe_fn_mk, w4_pos4, slotOf_pos4]
    show 3 * v.val + (τ v r').val < 3 * v.val + (τ v r).val ↔ (τ v r').val < (τ v r).val; omega
  simp [hlt1, hlt2]

/-- The sum over the permutations of the three fields at a vertex: three terms are equal, and the others are equal up to a sign. -/
theorem sum_perm_superCubic (A : TracedSuperAlg) (a b c : A.Index) :
    ∑ σ : Equiv.Perm (Fin 3),
      localSign3 A ![a, b, c] σ *
        superCubic A (![a, b, c] (σ.symm 0)) (![a, b, c] (σ.symm 1)) (![a, b, c] (σ.symm 2)) =
    (3 : ℂ) * (superCubic A a b c +
      (if bcovOdd A (.openF b) = true ∧ bcovOdd A (.openF c) = true then -1 else 1) *
        superCubic A a c b) := by
  by_cases hpar : (A.isOdd a).toNat + (A.isOdd b).toNat + (A.isOdd c).toNat = 1 ∨
      (A.isOdd a).toNat + (A.isOdd b).toNat + (A.isOdd c).toNat = 3
  · -- If the sum of the parities is odd, then the values at all permutations are zero.
    have hodd_sum : ∀ x y z : A.Index,
        (A.isOdd x).toNat + (A.isOdd y).toNat + (A.isOdd z).toNat = 1 ∨
        (A.isOdd x).toNat + (A.isOdd y).toNat + (A.isOdd z).toNat = 3 →
        superCubic A x y z = 0 := by
      intro x y z hxyz
      by_cases h0 : A.cubic x y z = 0
      · simp [superCubic, h0]
      · exfalso
        have hev := cubic_parity_even A h0
        cases hx : A.isOdd x <;> cases hy : A.isOdd y <;> cases hz : A.isOdd z <;>
          simp [hx, hy, hz] at hev hxyz
    have h01 : superCubic A a b c = 0 := hodd_sum a b c hpar
    have h02 : superCubic A a c b = 0 := hodd_sum a c b (by omega)
    rw [h01, h02, mul_zero, add_zero, mul_zero]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hperm_sum :
        (A.isOdd (![a, b, c] (σ.symm 0))).toNat +
        (A.isOdd (![a, b, c] (σ.symm 1))).toNat +
        (A.isOdd (![a, b, c] (σ.symm 2))).toNat =
        (A.isOdd a).toNat + (A.isOdd b).toNat + (A.isOdd c).toNat := by
      have htot := σ.symm.sum_comp (fun r : Fin 3 => (A.isOdd (![a, b, c] r)).toNat)
      simpa [Fin.sum_univ_three] using htot
    rw [hodd_sum _ _ _ (by omega), mul_zero]
  · -- If it is even, then `superCubic` is cyclic, and the six permutations are treated one by one.
    have hev : ((A.isOdd a).toNat + (A.isOdd b).toNat + (A.isOdd c).toNat) % 2 = 0 := by
      cases ha : A.isOdd a <;> cases hb : A.isOdd b <;> cases hc : A.isOdd c <;>
        simp [ha, hb, hc] at hpar ⊢
    have hcyc : ∀ x y z : A.Index,
        ((A.isOdd x).toNat + (A.isOdd y).toNat + (A.isOdd z).toNat) % 2 = 0 →
        superCubic A x y z = superCubic A z x y := by
      intro x y z hxyz
      unfold superCubic
      rw [A.cubic_cycle x y z]
      cases hx : A.isOdd x <;> cases hy : A.isOdd y <;> cases hz : A.isOdd z <;>
        simp_all [superSign2, gradeSign]
    have hcab : superCubic A c a b = superCubic A a b c := (hcyc a b c hev).symm
    have hbca : superCubic A b c a = superCubic A a b c := by
      rw [← hcab]; exact (hcyc c a b (by omega)).symm
    have hbac : superCubic A b a c = superCubic A a c b := (hcyc a c b (by omega)).symm
    have hcba : superCubic A c b a = superCubic A a c b := by
      rw [← hbac]; exact (hcyc b a c (by omega)).symm
    -- Enumerate all 6 elements of `Equiv.Perm (Fin 3)` explicitly.
    let e0 : Equiv.Perm (Fin 3) := 1
    let e1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let e2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    let e3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let e4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let e5 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {e0, e1, e2, e3, e4, e5} := by
      decide
    rw [huniv]
    have hnd : e0 ∉ ({e1, e2, e3, e4, e5} : Finset (Equiv.Perm (Fin 3))) ∧
        e1 ∉ ({e2, e3, e4, e5} : Finset (Equiv.Perm (Fin 3))) ∧
        e2 ∉ ({e3, e4, e5} : Finset (Equiv.Perm (Fin 3))) ∧
        e3 ∉ ({e4, e5} : Finset (Equiv.Perm (Fin 3))) ∧
        e4 ≠ e5 := by decide
    rw [Finset.sum_insert hnd.1, Finset.sum_insert hnd.2.1, Finset.sum_insert hnd.2.2.1,
      Finset.sum_insert hnd.2.2.2.1, Finset.sum_pair hnd.2.2.2.2]
    have he0 : e0.symm 0 = 0 ∧ e0.symm 1 = 1 ∧ e0.symm 2 = 2 := by decide
    have he1 : e1.symm 0 = 2 ∧ e1.symm 1 = 0 ∧ e1.symm 2 = 1 := by decide
    have he2 : e2.symm 0 = 1 ∧ e2.symm 1 = 2 ∧ e2.symm 2 = 0 := by decide
    have he3 : e3.symm 0 = 0 ∧ e3.symm 1 = 2 ∧ e3.symm 2 = 1 := by decide
    have he4 : e4.symm 0 = 1 ∧ e4.symm 1 = 0 ∧ e4.symm 2 = 2 := by decide
    have he5 : e5.symm 0 = 2 ∧ e5.symm 1 = 1 ∧ e5.symm 2 = 0 := by decide
    simp only [he0.1, he0.2.1, he0.2.2, he1.1, he1.2.1, he1.2.2, he2.1, he2.2.1, he2.2.2,
      he3.1, he3.2.1, he3.2.2, he4.1, he4.2.1, he4.2.2, he5.1, he5.2.1, he5.2.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hcab, hbca, hbac, hcba]
    -- Compute `localSign3` on all 6 permutations by case split on `(isOdd a, isOdd b, isOdd c)`.
    have hls : ∀ (σ : Equiv.Perm (Fin 3)),
        localSign3 A ![a, b, c] σ =
          (if !A.isOdd a = true ∧ !A.isOdd b = true ∧ σ 1 < σ 0 then (-1 : ℂ) else 1) *
          (if !A.isOdd a = true ∧ !A.isOdd c = true ∧ σ 2 < σ 0 then (-1 : ℂ) else 1) *
          (if !A.isOdd b = true ∧ !A.isOdd c = true ∧ σ 2 < σ 1 then (-1 : ℂ) else 1) := by
      intro σ
      unfold localSign3
      rw [letterSign_eq, Finset.prod_filter]
      simp_rw [Finset.prod_filter]
      rw [Fin.prod_univ_three]
      simp only [Fin.prod_univ_three, bcovOdd, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h01 : (0 : Fin 3) < 1 := by decide
      have h02 : (0 : Fin 3) < 2 := by decide
      have h12 : (1 : Fin 3) < 2 := by decide
      have hn : ¬((0 : Fin 3) < 0) ∧ ¬((1 : Fin 3) < 0) ∧ ¬((1 : Fin 3) < 1) ∧
          ¬((2 : Fin 3) < 0) ∧ ¬((2 : Fin 3) < 1) ∧ ¬((2 : Fin 3) < 2) := by decide
      simp only [h01, h02, h12, hn]
      cases A.isOdd a <;> cases A.isOdd b <;> cases A.isOdd c <;>
        (by_cases h1 : σ 1 < σ 0 <;> by_cases h2 : σ 2 < σ 0 <;> by_cases h3 : σ 2 < σ 1 <;>
          simp [h1, h2, h3])
    rw [hls e0, hls e1, hls e2, hls e3, hls e4, hls e5]
    have hc0 : ¬(e0 1 < e0 0) ∧ ¬(e0 2 < e0 0) ∧ ¬(e0 2 < e0 1) := by decide
    have hc1 : ¬(e1 1 < e1 0) ∧ (e1 2 < e1 0) ∧ (e1 2 < e1 1) := by decide
    have hc2 : (e2 1 < e2 0) ∧ (e2 2 < e2 0) ∧ ¬(e2 2 < e2 1) := by decide
    have hc3 : ¬(e3 1 < e3 0) ∧ ¬(e3 2 < e3 0) ∧ (e3 2 < e3 1) := by decide
    have hc4 : (e4 1 < e4 0) ∧ ¬(e4 2 < e4 0) ∧ ¬(e4 2 < e4 1) := by decide
    have hc5 : (e5 1 < e5 0) ∧ (e5 2 < e5 0) ∧ (e5 2 < e5 1) := by decide
    cases ha : A.isOdd a <;> cases hb : A.isOdd b <;> cases hc : A.isOdd c <;>
      simp [ha, hb, hc, bcovOdd, hc0, hc1, hc2, hc3, hc4, hc5] at hev ⊢ <;> ring

private abbrev GLIdx (K : ℕ) := (Fin K ⊕ Fin K) × (Fin K ⊕ Fin K)

/-- The contraction of four vertices along the cycle is the trace of four operators on the adjoint representation of `gl(K|K)`. -/
theorem gl_fourVertex_contract_eq_adjQuadTrace (K : ℕ)
    (X₀ X₁ X₂ X₃ : MatAlg (TracedSuperAlg.glSuper K))
    (h0 : MatHomog (TracedSuperAlg.glSuper K) true X₀)
    (h1 : MatHomog (TracedSuperAlg.glSuper K) true X₁)
    (h2 : MatHomog (TracedSuperAlg.glSuper K) true X₂)
    (h3 : MatHomog (TracedSuperAlg.glSuper K) true X₃) :
    let A := TracedSuperAlg.glSuper K
    let vCoeff (a b c : A.Index) : ℂ :=
      superCubic A a b c +
        (if bcovOdd A (.openF b) = true ∧ bcovOdd A (.openF c) = true then -1 else 1) *
          superCubic A a c b
    ∑ q : Fin 4 → A.Index × A.Index × A.Index,
      (vCoeff (q 0).1 (q 0).2.1 (q 0).2.2 * vCoeff (q 1).1 (q 1).2.1 (q 1).2.2 *
       vCoeff (q 2).1 (q 2).2.1 (q 2).2.2 * vCoeff (q 3).1 (q 3).2.1 (q 3).2.2 *
        A.invMetric (q 0).2.1 (q 1).2.2 * A.invMetric (q 0).2.2 (q 3).2.1 *
        A.invMetric (q 1).2.1 (q 2).2.2 * A.invMetric (q 2).2.1 (q 3).2.2) •
        (X₀ (q 0).1 * X₁ (q 1).1 * X₂ (q 2).1 * X₃ (q 3).1) =
      adjQuadTrace K X₃ X₂ X₁ X₀ := by
  intro A vCoeff
  -- Use uniform `GLIdx K = (Fin K ⊕ Fin K) × (Fin K ⊕ Fin K)` wrappers to avoid transparency mismatches.
  let vC (a b c : GLIdx K) : ℂ := vCoeff a b c
  let Xv (X : MatAlg A) (a : GLIdx K) : Alg (bcovOdd A) 3 := X a
  let gOdd (a : GLIdx K) : Bool := TracedSuperAlg.glIsOdd K a
  let gInv (a b : GLIdx K) : ℂ := TracedSuperAlg.glInvMetric K a b
  let gCub (a b c : GLIdx K) : ℂ :=
    TracedSuperAlg.glStr K (TracedSuperAlg.glBasis K a * TracedSuperAlg.glBasis K b * TracedSuperAlg.glBasis K c)
  let gSCub (a b c : GLIdx K) : ℂ := superCubic A a b c
  have hvC_def : ∀ a b c : GLIdx K,
      vC a b c = gSCub a b c +
        (if !gOdd b = true ∧ !gOdd c = true then (-1 : ℂ) else 1) * gSCub a c b :=
    fun _ _ _ => rfl
  let s2 (p q : Bool) : ℂ := if q = true then -gradeSign p else 1
  have hgSCub_def : ∀ a b c : GLIdx K,
      gSCub a b c = s2 (gOdd a) (gOdd b) * s2 (gOdd a) (gOdd c) * s2 (gOdd b) (gOdd c) * gCub a b c :=
    fun _ _ _ => rfl
  have hXv_homog : ∀ {p : Bool} {X : MatAlg A}, MatHomog A p X →
      ∀ a : GLIdx K, reflectFields (bcovOdd A) 3 (Xv X a) =
        (if p = true then -gradeSign (gOdd a) else gradeSign (gOdd a)) • Xv X a :=
    fun hX a => hX a
  have hglBasis_mul : ∀ (a b c d : Fin K ⊕ Fin K),
      TracedSuperAlg.glBasis K (a, b) * TracedSuperAlg.glBasis K (c, d) =
        if b = c then TracedSuperAlg.glBasis K (a, d) else 0 := by
    intro a b c d; ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · by_cases hbc : b = c <;> by_cases hai : a = i <;> by_cases hdj : d = j <;>
        simp [TracedSuperAlg.glBasis_apply, hbc, hai, hdj, eq_comm]
    · intro r _ hr; simp [TracedSuperAlg.glBasis_apply, Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Define the single-vertex operator `M X c_next c_cur := ∑ a, b, (vC a b c_cur * gInv b c_next) • Xv X a`.
  let M (X : MatAlg A) (c_next c_cur : GLIdx K) : Alg (bcovOdd A) 3 :=
    ∑ a : GLIdx K, ∑ b : GLIdx K, (vC a b c_cur * gInv b c_next) • Xv X a
  -- Step 1: Closed-form formula for `M X (m', n') (u, v)`.
  have hM_eq : ∀ (X : MatAlg A) (m' n' u v : Fin K ⊕ Fin K),
      M X (m', n') (u, v) =
        (if m' = u then superSign (gOdd (u, v)) (gOdd (m', n')) • Xv X (v, n') else 0) +
        (if v = n' then (-gradeSign (gOdd (u, v))) • Xv X (m', u) else 0) := by
    intro X m' n' u v
    dsimp only [M]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single ((n', m') : GLIdx K)]
    · have hinv : gInv (n', m') (m', n') = TracedSuperAlg.blockSign K m' := by
        simp [gInv, TracedSuperAlg.glInvMetric]
      simp_rw [hinv, hvC_def, add_mul, add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single ((v, n') : GLIdx K)]
        · by_cases hmu : m' = u
          · subst hmu
            rw [ite_eq_left rfl]
            congr 1
            have hcub : gCub (v, n') (n', m') (m', v) = TracedSuperAlg.blockSign K v := by
              dsimp only [gCub]
              rw [hglBasis_mul, ite_eq_left rfl, TracedSuperAlg.glStr_stdBasis_mul]
              simp
            rw [hgSCub_def, hcub]
            cases m' <;> cases n' <;> cases v <;>
              simp [gOdd, TracedSuperAlg.glIsOdd, TracedSuperAlg.blockSign, s2, superSign, gradeSign]
          · rw [ite_eq_right hmu]
            have hcub0 : gCub (v, n') (n', m') (u, v) = 0 := by
              dsimp only [gCub]
              rw [hglBasis_mul, ite_eq_left rfl, TracedSuperAlg.glStr_stdBasis_mul]
              simp [hmu]
            simp [hgSCub_def, hcub0]
        · intro a _ hav
          have hcub0 : gCub a (n', m') (u, v) = 0 := by
            dsimp only [gCub]
            rw [mul_assoc, hglBasis_mul]
            split_ifs with hmu
            · rw [TracedSuperAlg.glStr_stdBasis_mul]
              have hne : ¬(a.2 = n' ∧ a.1 = v) := fun ⟨h2, h1⟩ => hav (Prod.ext h1 h2)
              simp [hne]
            · simp
          simp [hgSCub_def, hcub0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single ((m', u) : GLIdx K)]
        · by_cases hvn : v = n'
          · subst hvn
            rw [ite_eq_left rfl]
            congr 1
            have hcub : gCub (m', u) (u, v) (v, m') = TracedSuperAlg.blockSign K m' := by
              dsimp only [gCub]
              rw [hglBasis_mul, ite_eq_left rfl, TracedSuperAlg.glStr_stdBasis_mul]
              simp
            rw [hgSCub_def, hcub]
            cases m' <;> cases u <;> cases v <;>
              simp [gOdd, TracedSuperAlg.glIsOdd, TracedSuperAlg.blockSign, s2, gradeSign]
          · rw [ite_eq_right hvn]
            have hcub0 : gCub (m', u) (u, v) (n', m') = 0 := by
              dsimp only [gCub]
              rw [hglBasis_mul, ite_eq_left rfl, TracedSuperAlg.glStr_stdBasis_mul]
              simp [hvn]
            simp [hgSCub_def, hcub0]
        · intro a _ hamu
          have hcub0 : gCub a (u, v) (n', m') = 0 := by
            dsimp only [gCub]
            rw [mul_assoc, hglBasis_mul]
            split_ifs with hvn
            · rw [TracedSuperAlg.glStr_stdBasis_mul]
              have hne : ¬(a.2 = u ∧ a.1 = m') := fun ⟨h2, h1⟩ => hamu (Prod.ext h1 h2)
              simp [hne]
            · simp
          simp [hgSCub_def, hcub0]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb
      refine Finset.sum_eq_zero fun a _ => ?_
      have h0 : gInv b (m', n') = 0 := by
        dsimp only [gInv, TracedSuperAlg.glInvMetric]
        have hne : ¬(b.2 = m' ∧ b.1 = n') := fun ⟨h2, h1⟩ => hb (Prod.ext h1 h2)
        simp [hne]
      simp [h0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Step 2: Closed-form formula for `matSuperAd K pZ X Z`.
  let K_op (X : MatAlg A) (c_next c_cur : GLIdx K) : Alg (bcovOdd A) 3 :=
    (if c_cur.2 = c_next.2 then superSign (gOdd c_cur) (gOdd c_next) • Xv X (c_next.1, c_cur.1) else 0) +
    (if c_next.1 = c_cur.1 then (-gradeSign (gOdd c_cur)) • Xv X (c_cur.2, c_next.2) else 0)
  have hAd_eq : ∀ (pZ : Bool) (X Z : MatAlg A), MatHomog A true X → MatHomog A pZ Z →
      ∀ c_next : GLIdx K,
        Xv (matSuperAd K pZ X Z) c_next = ∑ c_cur : GLIdx K, K_op X c_next c_cur * Xv Z c_cur := by
    intro pZ X Z hX hZ ⟨m', n'⟩
    change matSuperAd K pZ X Z (m', n') = _
    unfold matSuperAd
    rw [glMatMul_apply, glMatMul_apply, Finset.smul_sum]
    have hL : ∑ r : Fin K ⊕ Fin K,
          (if gOdd (r, n') = true then reflectFields (bcovOdd A) 3 (Xv X (m', r)) else Xv X (m', r)) *
            Xv Z (r, n') =
        ∑ c_cur : GLIdx K,
          (if c_cur.2 = n' then superSign (gOdd c_cur) (gOdd (m', n')) • Xv X (m', c_cur.1) else 0) *
            Xv Z c_cur := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single n']
      · rw [ite_eq_left rfl, smul_mul_assoc]
        split_ifs with hu
        · rw [hXv_homog hX (m', u)]
          simp only [↓reduceIte]
          cases m' <;> cases n' <;> cases u <;>
            simp [gOdd, TracedSuperAlg.glIsOdd, superSign, gradeSign] at hu ⊢
        · have huf : gOdd (u, n') = false := Bool.eq_false_iff.mpr hu
          simp [superSign, huf]
      · intro v _ hvn; simp [hvn]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : -(∑ r : Fin K ⊕ Fin K, gradeSign pZ •
          ((if gOdd (r, n') = true then reflectFields (bcovOdd A) 3 (Xv Z (m', r)) else Xv Z (m', r)) *
            Xv X (r, n'))) =
        ∑ c_cur : GLIdx K,
          (if m' = c_cur.1 then (-gradeSign (gOdd c_cur)) • Xv X (c_cur.2, n') else 0) *
            Xv Z c_cur := by
      rw [← Finset.sum_neg_distrib, Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single m']
      · refine Finset.sum_congr rfl fun v _ => ?_
        symm
        rw [ite_eq_left rfl]
        have hZref : reflectFields (bcovOdd A) 3 (Xv Z (m', v)) =
            (gradeSign pZ * gradeSign (gOdd (m', v))) • Xv Z (m', v) := by
          have hz := hXv_homog hZ (m', v)
          cases pZ <;> cases h : gOdd (m', v) <;> simp [gradeSign, h] at hz ⊢ <;> exact hz
        have hXref : reflectFields (bcovOdd A) 3 (Xv X (v, n')) =
            (-gradeSign (gOdd (v, n'))) • Xv X (v, n') := by
          simpa using hXv_homog hX (v, n')
        have hcomm : Xv Z (m', v) * Xv X (v, n') =
            (if gradeSign pZ * gradeSign (gOdd (m', v)) = -1 ∧
                -gradeSign (gOdd (v, n')) = -1 then (-1 : ℂ) else 1) •
              (Xv X (v, n') * Xv Z (m', v)) := by
          by_cases h1 : gradeSign pZ * gradeSign (gOdd (m', v)) = -1
          · have hZo : reflectFields (bcovOdd A) 3 (Xv Z (m', v)) = -Xv Z (m', v) := by
              rw [hZref, h1, neg_one_smul]
            have hc := alg_odd_comm hZo (Xv X (v, n'))
            rw [hXref, mul_smul_comm] at hc
            by_cases h2 : -gradeSign (gOdd (v, n')) = -1
            · rw [h2, neg_one_smul] at hc
              simp only [h1, h2, and_self, ↓reduceIte, neg_one_smul]
              exact neg_eq_iff_eq_neg.mp hc
            · have h2p : -gradeSign (gOdd (v, n')) = 1 := by
                cases h : gOdd (v, n') <;> simp [gradeSign, h] at h2 ⊢
              rw [h2p, one_smul] at hc
              simp [h1, h2, hc]
          · have h1p : gradeSign pZ * gradeSign (gOdd (m', v)) = 1 := by
              cases pZ <;> cases h : gOdd (m', v) <;> simp [gradeSign, h] at h1 ⊢
            have hZe : reflectFields (bcovOdd A) 3 (Xv Z (m', v)) = Xv Z (m', v) := by
              rw [hZref, h1p, one_smul]
            simp only [h1, false_and, ↓reduceIte, one_smul]
            exact alg_even_comm hZe (Xv X (v, n'))
        have hactZ : (if gOdd (v, n') = true then reflectFields (bcovOdd A) 3 (Xv Z (m', v)) else Xv Z (m', v)) =
            (if gOdd (v, n') = true then gradeSign pZ * gradeSign (gOdd (m', v)) else 1) •
              Xv Z (m', v) := by
          split_ifs with hv
          · exact hZref
          · simp
        rw [hactZ, smul_mul_assoc, hcomm, smul_smul, smul_smul, ← neg_smul, smul_mul_assoc]
        congr 1
        cases pZ <;> cases m' <;> cases n' <;> cases v <;>
          norm_num [gOdd, TracedSuperAlg.glIsOdd, gradeSign]
      · intro u _ hum
        exact Finset.sum_eq_zero fun v _ => by simp [Ne.symm hum]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hL' : ∑ r : Fin K ⊕ Fin K, matAct A (r, n') (X (m', r)) * Z (r, n') =
        ∑ c_cur : GLIdx K,
          (if c_cur.2 = n' then superSign (gOdd c_cur) (gOdd (m', n')) • Xv X (m', c_cur.1) else 0) *
            Xv Z c_cur := hL
    have hR' : -(∑ r : Fin K ⊕ Fin K, gradeSign pZ • (matAct A (r, n') (Z (m', r)) * X (r, n'))) =
        ∑ c_cur : GLIdx K,
          (if m' = c_cur.1 then (-gradeSign (gOdd c_cur)) • Xv X (c_cur.2, n') else 0) *
            Xv Z c_cur := hR
    rw [sub_eq_add_neg, hL', hR', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c_cur _ => by rw [add_mul]
  -- Step 3: Compare `M X c_next c_cur` with `K_op X c_next c_cur`, and establish `K_op`'s reflection parity.
  let sFac (p q : Bool) : ℂ := if p = true ∧ q = false then 1 else -1
  have hM_vs_K : ∀ (X : MatAlg A) (c_next c_cur : GLIdx K),
      M X c_next c_cur = sFac (gOdd c_cur) (gOdd c_next) • K_op X c_next c_cur := by
    intro X ⟨m', n'⟩ ⟨u, v⟩
    rw [hM_eq X m' n' u v]
    dsimp only [K_op, sFac]
    rw [smul_add, add_comm]
    congr 1
    · by_cases h1 : v = n'
      · simp only [h1, ↓reduceIte, smul_smul]
        congr 1
        cases gOdd (u, n') <;> cases gOdd (m', n') <;> simp [superSign, gradeSign]
      · simp [h1]
    · by_cases h1 : m' = u
      · simp only [h1, ↓reduceIte, smul_smul]
        congr 1
        cases gOdd (u, v) <;> cases gOdd (u, n') <;> simp [superSign, gradeSign]
      · simp [h1]
  have hK_refl : ∀ (X : MatAlg A), MatHomog A true X → ∀ (c_next c_cur : GLIdx K),
      reflectFields (bcovOdd A) 3 (K_op X c_next c_cur) =
        (-gradeSign (gOdd c_cur) * gradeSign (gOdd c_next)) • K_op X c_next c_cur := by
    intro X hX ⟨m', n'⟩ ⟨u, v⟩
    dsimp only [K_op]
    rw [map_add, smul_add]
    congr 1
    · split_ifs with hvn
      · subst hvn
        rw [map_smul, hXv_homog hX (m', u), smul_smul, smul_smul]
        simp only [↓reduceIte]
        congr 1
        cases m' <;> cases v <;> cases u <;>
          simp [gOdd, TracedSuperAlg.glIsOdd, superSign, gradeSign]
      · simp
    · split_ifs with hmu
      · subst hmu
        rw [map_smul, hXv_homog hX (v, n'), smul_smul, smul_smul]
        simp only [↓reduceIte]
        congr 1
        cases m' <;> cases n' <;> cases v <;>
          simp [gOdd, TracedSuperAlg.glIsOdd, gradeSign]
      · simp
  -- Step 4: Express the LHS as `∑ c0, c1, c2, c3, gradeSign (gOdd c0) • (M X₀ c1 c0 * ... * M X₃ c0 c3)`.
  have hLHS :
      ∑ q : Fin 4 → A.Index × A.Index × A.Index,
        (vCoeff (q 0).1 (q 0).2.1 (q 0).2.2 * vCoeff (q 1).1 (q 1).2.1 (q 1).2.2 *
         vCoeff (q 2).1 (q 2).2.1 (q 2).2.2 * vCoeff (q 3).1 (q 3).2.1 (q 3).2.2 *
          A.invMetric (q 0).2.1 (q 1).2.2 * A.invMetric (q 0).2.2 (q 3).2.1 *
          A.invMetric (q 1).2.1 (q 2).2.2 * A.invMetric (q 2).2.1 (q 3).2.2) •
          (X₀ (q 0).1 * X₁ (q 1).1 * X₂ (q 2).1 * X₃ (q 3).1) =
      ∑ c0 : GLIdx K, ∑ c1 : GLIdx K, ∑ c2 : GLIdx K, ∑ c3 : GLIdx K,
        gradeSign (gOdd c0) • (M X₀ c1 c0 * M X₁ c2 c1 * M X₂ c3 c2 * M X₃ c0 c3) := by
    change ∑ q : Fin 4 → GLIdx K × GLIdx K × GLIdx K,
        (vC (q 0).1 (q 0).2.1 (q 0).2.2 * vC (q 1).1 (q 1).2.1 (q 1).2.2 *
         vC (q 2).1 (q 2).2.1 (q 2).2.2 * vC (q 3).1 (q 3).2.1 (q 3).2.2 *
          gInv (q 0).2.1 (q 1).2.2 * gInv (q 0).2.2 (q 3).2.1 *
          gInv (q 1).2.1 (q 2).2.2 * gInv (q 2).2.1 (q 3).2.2) •
          (Xv X₀ (q 0).1 * Xv X₁ (q 1).1 * Xv X₂ (q 2).1 * Xv X₃ (q 3).1) = _
    let splitQ : (Fin 4 → GLIdx K × GLIdx K × GLIdx K) ≃
        ((GLIdx K × GLIdx K × GLIdx K × GLIdx K) ×
         ((GLIdx K × GLIdx K) × (GLIdx K × GLIdx K) × (GLIdx K × GLIdx K) × (GLIdx K × GLIdx K))) :=
      { toFun := fun q =>
          (((q 0).2.2, (q 1).2.2, (q 2).2.2, (q 3).2.2),
           (((q 0).1, (q 0).2.1), ((q 1).1, (q 1).2.1), ((q 2).1, (q 2).2.1), ((q 3).1, (q 3).2.1)))
        invFun := fun ⟨⟨c0, c1, c2, c3⟩, ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩⟩ =>
          ![(a0, b0, c0), (a1, b1, c1), (a2, b2, c2), (a3, b3, c3)]
        left_inv := fun q => by
          funext v; fin_cases v <;> rfl
        right_inv := fun ⟨⟨c0, c1, c2, c3⟩, ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩⟩ => rfl }
    refine (Fintype.sum_equiv splitQ _ (fun s =>
      (vC s.2.1.1 s.2.1.2 s.1.1 * vC s.2.2.1.1 s.2.2.1.2 s.1.2.1 *
       vC s.2.2.2.1.1 s.2.2.2.1.2 s.1.2.2.1 * vC s.2.2.2.2.1 s.2.2.2.2.2 s.1.2.2.2 *
        gInv s.2.1.2 s.1.2.1 * gInv s.1.1 s.2.2.2.2.2 *
        gInv s.2.2.1.2 s.1.2.2.1 * gInv s.2.2.2.1.2 s.1.2.2.2) •
        (Xv X₀ s.2.1.1 * Xv X₁ s.2.2.1.1 * Xv X₂ s.2.2.2.1.1 * Xv X₃ s.2.2.2.2.1))
      (fun _ => rfl)).trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c2 _ => ?_
    refine Finset.sum_congr rfl fun c3 _ => ?_
    rw [mul_assoc (M X₀ c1 c0), mul_assoc (M X₀ c1 c0), mul_assoc (M X₁ c2 c1)]
    dsimp only [M]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← mul_assoc]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun b0 _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun b3 _ => ?_
    congr 1
    have hswap : gInv c0 b3 = gradeSign (gOdd b3) * gInv b3 c0 :=
      (TracedSuperAlg.glSuper K).invMetric_swap b3 c0
    rw [hswap]
    by_cases hcb : gOdd b3 = gOdd c0
    · rw [hcb]; ring
    · have hz : gInv b3 c0 = 0 := (TracedSuperAlg.glSuper K).invMetric_eq_zero_of_ne_parity hcb
      rw [hz]; ring
  -- Step 5: Expand `adjQuadTrace K X₃ X₂ X₁ X₀` into `K_op` products.
  have hUnitHomog : ∀ c0 : GLIdx K, MatHomog A (gOdd c0) (glUnitMat K c0.1 c0.2) := by
    intro ⟨m, n⟩ ⟨i, j⟩
    unfold glUnitMat
    dsimp only
    split_ifs with h1 h2 h2
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rw [map_one]
      change (1 : Alg (bcovOdd A) 3) = (-gradeSign (gOdd (i, j))) • 1
      simp [h2, gradeSign]
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rw [map_one]
      change (1 : Alg (bcovOdd A) 3) = (gradeSign (gOdd (i, j))) • 1
      simp [h2, gradeSign]
    · simp
    · simp
  have hAdHomog : ∀ (p : Bool) (X Y : MatAlg A), MatHomog A true X → MatHomog A p Y →
      MatHomog A (!p) (matSuperAd K p X Y) := by
    intro p X Y hX hY a
    unfold matSuperAd
    have h1 := matMul_homog A hX hY a
    have h2 := matMul_homog A hY hX a
    simp only [Bool.true_xor] at h1
    simp only [Bool.xor_true] at h2
    rw [map_sub, map_smul, h1, h2, smul_sub, smul_comm (gradeSign p)]
  have hRHS : adjQuadTrace K X₃ X₂ X₁ X₀ =
      ∑ c0 : GLIdx K, ∑ c1 : GLIdx K, ∑ c2 : GLIdx K, ∑ c3 : GLIdx K,
        gradeSign (gOdd c0) • (K_op X₃ c0 c3 * K_op X₂ c3 c2 * K_op X₁ c2 c1 * K_op X₀ c1 c0) := by
    unfold adjQuadTrace
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun c0 _ => ?_
    have hbs : TracedSuperAlg.blockSign K c0.1 * TracedSuperAlg.blockSign K c0.2 =
        gradeSign (gOdd c0) := (glGradeSign_isOdd K c0.1 c0.2).symm
    rw [hbs]
    have hU := hUnitHomog c0
    have hZ0 := hAdHomog (gOdd c0) X₀ (glUnitMat K c0.1 c0.2) h0 hU
    have hZ1 := hAdHomog (!gOdd c0) X₁ _ h1 hZ0
    have hZ2 := hAdHomog (gOdd c0) X₂ _ h2 (by simpa using hZ1)
    change gradeSign (gOdd c0) •
        Xv (matSuperAd K (!gOdd c0) X₃
          (matSuperAd K (gOdd c0) X₂
            (matSuperAd K (!gOdd c0) X₁
              (matSuperAd K (gOdd c0) X₀ (glUnitMat K c0.1 c0.2))))) c0 = _
    rw [hAd_eq (!gOdd c0) X₃ _ h3 (by simpa using hZ2) c0]
    simp_rw [hAd_eq (gOdd c0) X₂ _ h2 (by simpa using hZ1)]
    simp_rw [hAd_eq (!gOdd c0) X₁ _ h1 hZ0]
    simp_rw [hAd_eq (gOdd c0) X₀ _ h0 hU]
    simp_rw [Finset.mul_sum, Finset.smul_sum]
    have hunit : ∀ c1 : GLIdx K, Xv (glUnitMat K c0.1 c0.2) c1 = if c1 = c0 then 1 else 0 := by
      intro ⟨a, b⟩; rcases c0 with ⟨m, n⟩
      unfold Xv glUnitMat; dsimp only
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 h1).elim
      · exact (h1 h2).elim
      · rfl
    simp only [hunit, mul_ite, mul_one, mul_zero, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← mul_assoc]
    -- Reorder `(c3, c2, c1)` → `(c1, c2, c3)`.
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext c2
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  -- Step 6: Compare term-by-term for each `(c0, c1, c2, c3)`.
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
    Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun c3 _ => ?_
  congr 1
  rw [hM_vs_K X₀ c1 c0, hM_vs_K X₁ c2 c1, hM_vs_K X₂ c3 c2, hM_vs_K X₃ c0 c3]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  -- Helper: swapping two homogeneous `Alg` elements `x, y` with reflection eigenvalues `e₁, e₂ ∈ {-1, 1}`.
  have hswap_alg : ∀ (x y : Alg (bcovOdd A) 3) (b₁ b₂ : Bool),
      reflectFields (bcovOdd A) 3 x = gradeSign b₁ • x →
      reflectFields (bcovOdd A) 3 y = gradeSign b₂ • y →
      x * y = superSign b₁ b₂ • (y * x) := by
    intro x y b₁ b₂ hx hy
    cases b₁ <;> cases b₂
    · simp only [gradeSign, Bool.false_eq_true, ↓reduceIte, one_smul] at hx hy
      simp only [superSign, Bool.false_eq_true, and_self, ↓reduceIte, one_smul]
      exact alg_even_comm hx y
    · simp only [gradeSign, Bool.false_eq_true, ↓reduceIte, one_smul] at hx
      simp only [superSign, Bool.false_eq_true, false_and, ↓reduceIte, one_smul]
      exact alg_even_comm hx y
    · simp only [gradeSign, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul] at hx hy
      simp only [superSign, Bool.false_eq_true, and_false, ↓reduceIte, one_smul]
      have h := alg_odd_comm hx y
      rw [hy] at h; exact h
    · simp only [gradeSign, ↓reduceIte, neg_one_smul] at hx hy
      simp only [superSign, and_self, ↓reduceIte, neg_one_smul]
      have h := alg_odd_comm hx y
      rw [hy, mul_neg] at h; exact neg_eq_iff_eq_neg.mp h
  let p0 := gOdd c0; let p1 := gOdd c1; let p2 := gOdd c2; let p3 := gOdd c3
  let q0 := !(p0 != p1); let q1 := !(p1 != p2); let q2 := !(p2 != p3); let q3 := !(p3 != p0)
  have hgs_eq : ∀ u v : Bool, -gradeSign u * gradeSign v = gradeSign (!(u != v)) := fun u v => by
    cases u <;> cases v <;> simp [gradeSign]
  have hr0 : reflectFields (bcovOdd A) 3 (K_op X₀ c1 c0) = gradeSign q0 • K_op X₀ c1 c0 := by
    rw [hK_refl X₀ h0 c1 c0, hgs_eq]
  have hr1 : reflectFields (bcovOdd A) 3 (K_op X₁ c2 c1) = gradeSign q1 • K_op X₁ c2 c1 := by
    rw [hK_refl X₁ h1 c2 c1, hgs_eq]
  have hr2 : reflectFields (bcovOdd A) 3 (K_op X₂ c3 c2) = gradeSign q2 • K_op X₂ c3 c2 := by
    rw [hK_refl X₂ h2 c3 c2, hgs_eq]
  have hr3 : reflectFields (bcovOdd A) 3 (K_op X₃ c0 c3) = gradeSign q3 • K_op X₃ c0 c3 := by
    rw [hK_refl X₃ h3 c0 c3, hgs_eq]
  let y0 := K_op X₀ c1 c0; let y1 := K_op X₁ c2 c1
  let y2 := K_op X₂ c3 c2; let y3 := K_op X₃ c0 c3
  have hrev : y0 * y1 * y2 * y3 =
      (superSign q0 q1 * superSign q0 q2 * superSign q0 q3 *
       superSign q1 q2 * superSign q1 q3 * superSign q2 q3) • (y3 * y2 * y1 * y0) := by
    have s01 := hswap_alg y0 y1 q0 q1 hr0 hr1
    have s02 := hswap_alg y0 y2 q0 q2 hr0 hr2
    have s03 := hswap_alg y0 y3 q0 q3 hr0 hr3
    have s12 := hswap_alg y1 y2 q1 q2 hr1 hr2
    have s13 := hswap_alg y1 y3 q1 q3 hr1 hr3
    have s23 := hswap_alg y2 y3 q2 q3 hr2 hr3
    calc
      y0 * y1 * y2 * y3
        = (superSign q0 q1 • (y1 * y0)) * y2 * y3 := by rw [s01]
      _ = superSign q0 q1 • (y1 * (y0 * y2) * y3) := by simp only [smul_mul_assoc, mul_assoc]
      _ = superSign q0 q1 • (y1 * (superSign q0 q2 • (y2 * y0)) * y3) := by rw [s02]
      _ = (superSign q0 q1 * superSign q0 q2) • (y1 * y2 * (y0 * y3)) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      _ = (superSign q0 q1 * superSign q0 q2) • (y1 * y2 * (superSign q0 q3 • (y3 * y0))) := by
            rw [s03]
      _ = (superSign q0 q1 * superSign q0 q2 * superSign q0 q3) • ((y1 * y2) * y3 * y0) := by
            simp only [mul_smul_comm, smul_smul, mul_assoc]
      _ = (superSign q0 q1 * superSign q0 q2 * superSign q0 q3) • ((superSign q1 q2 • (y2 * y1)) * y3 * y0) := by
            rw [s12]
      _ = (superSign q0 q1 * superSign q0 q2 * superSign q0 q3 * superSign q1 q2) • (y2 * (y1 * y3) * y0) := by
            simp only [smul_mul_assoc, smul_smul, mul_assoc]
      _ = (superSign q0 q1 * superSign q0 q2 * superSign q0 q3 * superSign q1 q2) •
            (y2 * (superSign q1 q3 • (y3 * y1)) * y0) := by rw [s13]
      _ = (superSign q0 q1 * superSign q0 q2 * superSign q0 q3 * superSign q1 q2 * superSign q1 q3) •
            ((y2 * y3) * y1 * y0) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      _ = (superSign q0 q1 * superSign q0 q2 * superSign q0 q3 * superSign q1 q2 * superSign q1 q3) •
            ((superSign q2 q3 • (y3 * y2)) * y1 * y0) := by rw [s23]
      _ = (superSign q0 q1 * superSign q0 q2 * superSign q0 q3 * superSign q1 q2 * superSign q1 q3 *
            superSign q2 q3) • (y3 * y2 * y1 * y0) := by
            simp only [smul_mul_assoc, smul_smul, mul_assoc]
  change (sFac p3 p0 * (sFac p2 p3 * (sFac p1 p2 * sFac p0 p1))) • (y0 * y1 * y2 * y3) =
    y3 * y2 * y1 * y0
  rw [hrev, smul_smul]
  have h1 : (sFac p3 p0 * (sFac p2 p3 * (sFac p1 p2 * sFac p0 p1))) *
      (superSign q0 q1 * superSign q0 q2 * superSign q0 q3 *
       superSign q1 q2 * superSign q1 q3 * superSign q2 q3) = 1 := by
    dsimp only [sFac, q0, q1, q2, q3]
    cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> norm_num [superSign]
  rw [h1, one_smul]

private def hcsQLab (A : TracedSuperAlg) (q : Fin 4 → A.Index × A.Index × A.Index) :
    Fin 12 → A.Index :=
  fun i =>
    match slotOf i with
    | 0 => (q (w4 i)).1
    | 1 => (q (w4 i)).2.1
    | 2 => (q (w4 i)).2.2

private def hcsPhysTerm (A : TracedSuperAlg) (a : Fin 12 → A.Index) (p : Matching w4) :
    In (bcovOdd A) 3 :=
  (trivialPairing (bcovOdd A) 3 0).realizeClass (fun r => .openF (a (freeLabel p r)))
    (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A) (fun i => .openF (a i)) p 1))

private def projDoubledAlg (A : TracedSuperAlg) :
    Alg (doubledPairing A).odd 3 →ₗ[ℂ] In (bcovOdd A) 3 :=
  (bcovProjIn A).comp (algToIn (doubledPairing A).odd 3)

private def projDoubledAlgHom (A : TracedSuperAlg) :
    Alg (doubledPairing A).odd 3 →ₐ[ℂ] Alg (bcovOdd A) 3 :=
  bcovProjAlg A

private def hcsWickTermIn (A : TracedSuperAlg) (a : Fin 12 → A.Index) (p : Matching w4) :
    In (bcovOdd A) 3 :=
  projDoubledAlg A
    (wickTerm p (oddPlaces (doubledOdd A) (fun i => .openF (a i)))
      ((doubledPairing A).fields.coeff (fun i => .openF (a i)))
      ((doubledPairing A).fields.letters (fun i => .openF (a i))) 1 0 1)

private def hcsCycSum (A : TracedSuperAlg) (opp : Fin 4) : In (bcovOdd A) 3 :=
  ∑ q : Fin 4 → A.Index × A.Index × A.Index,
    (∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).1 (q v).2.1 (q v).2.2) •
      ∑ p : Matching w4 with isCycleType p opp, hcsWickTermIn A (hcsQLab A q) p

private def hcsVCoeff (A : TracedSuperAlg) (a b c : A.Index) : ℂ :=
  superCubic A a b c +
    (if bcovOdd A (.openF b) = true ∧ bcovOdd A (.openF c) = true then -1 else 1) *
      superCubic A a c b

private theorem hcsPhysTerm_eq_wickTermIn (A : TracedSuperAlg) (a : Fin 12 → A.Index)
    (p : Matching w4) (hpcard : p.val.card = 4) :
    hcsPhysTerm A a p = hcsWickTermIn A a p := by
  let da : Fin 12 → DoubledField A := fun i => .openF (a i)
  have hsupp : ∀ i : Fin 12,
      ((bcovEmb A).coeff (.openF (a i))).support = {.openF (a i)} := fun i => by
    change (Finsupp.single (DoubledField.openF (a i) : DoubledField A)
      (1 : MvPolynomial (Fin 3) ℂ)).support = _
    exact Finsupp.support_single _ one_ne_zero
  have hsum := (bcovEmb A).sum_embedChoice_output (doubledPairing A)
    (w := w4) (fun i => .openF (a i)) p 1
  let α0 : (i : Fin 12) → ((bcovEmb A).coeff (.openF (a i))).support :=
    fun i => ⟨.openF (a i), by rw [hsupp i]; simp⟩
  have huniq : ∀ α : (i : Fin 12) → ((bcovEmb A).coeff (.openF (a i))).support, α = α0 := fun α => by
    funext i
    apply Subtype.ext
    have hm : (α i).val ∈ ({.openF (a i)} : Finset (DoubledField A)) := hsupp i ▸ (α i).prop
    exact Finset.mem_singleton.mp hm
  rw [Finset.sum_eq_single α0 (fun α _ hne => (hne (huniq α)).elim)
    (fun h => (h (Finset.mem_univ _)).elim)] at hsum
  have hcoeff1 : (fun i : Fin 12 => (bcovEmb A).coeff (.openF (a i)) (α0 i).val) = fun _ => 1 := by
    funext i
    change (Finsupp.single (DoubledField.openF (a i) : DoubledField A)
      (1 : MvPolynomial (Fin 3) ℂ)) (.openF (a i)) = 1
    simp
  have htens1 : tensorJets (fun i : Fin 12 => (bcovEmb A).coeff (.openF (a i)) (α0 i).val) * 1 = 1 := by
    rw [hcoeff1, mul_one]; unfold tensorJets; simp
  rw [htens1] at hsum
  have hin : (bcovEmb A).inMap (hcsPhysTerm A a p) =
      (doubledPairing A).realizeClass (da ∘ freeLabel p) ((doubledPairing A).output da 1 p 1) :=
    hsum.symm
  have hproj := congrArg (bcovProjIn A) hin
  change bcovProjIn A ((bcovEmbedding A).inMap (hcsPhysTerm A a p)) = _ at hproj
  rw [bcovProjIn_comp_inMap A] at hproj
  rw [hproj]
  show bcovProjIn A _ = bcovProjIn A (algToIn (doubledPairing A).odd 3 _)
  refine congrArg (bcovProjIn A) ?_
  unfold PairingData.output
  have hne_p : p.val.Nonempty := Finset.card_pos.mp (by omega)
  have hne_u : (unused p).Nonempty := by
    have hcard_u : (unused p).card = 4 := by
      have hpos := Fintype.card_congr (places p)
      simp only [Fintype.card_fin, Fintype.card_sum, hpcard] at hpos
      omega
    exact Finset.card_pos.mp (by omega)
  by_cases hL : (graph p).Laman 3 0
  · rw [ite_eq_left ⟨hne_p, hL, hne_u⟩, one_pow, one_smul]
    change algToIn (doubledOdd A) 3 _ = algToIn (doubledOdd A) 3 _
    congr 1
    rw [wickTerm_apply, one_pow, one_mul, map_smul]
    rfl
  · have hnot : ¬(p.val.Nonempty ∧ (graph p).Laman 3 0 ∧ (unused p).Nonempty) := fun h => hL h.2.1
    rw [ite_eq_right hnot, map_zero]
    symm
    rw [wickTerm_apply]
    have happ0 : applyI (graph p) 0 (freeOwner p) (arrange p (1 : Jets (Fin 12) 3)) = 0 := by
      have hgc : ∀ (m : ℕ) (hm : m = 4) (G : Graph 4 m), ¬G.Laman 3 0 →
          ∀ (r : Fin (unused p).card → Fin 4) (P : Jets (Letter m (Fin (unused p).card)) 3),
            applyI G 0 r P = 0 := by
        intro m hm; subst hm
        intro G hGl r P
        simp [applyI, hGl]
      exact hgc p.val.card hpcard (graph p) hL (freeOwner p) (arrange p (1 : Jets (Fin 12) 3))
    rw [happ0, map_zero, smul_zero, mul_zero]
    exact map_zero (algToIn (doubledPairing A).odd 3)

private theorem hcs_reidx_sum_eq (A : TracedSuperAlg) (q : Fin 4 → A.Index × A.Index × A.Index) :
    ∑ p : Matching (JetWord.owner (fun v : Fin 4 => hcsWord A (q v))) with loops 4 p.val.card = 1,
      (trivialPairing (bcovOdd A) 3 0).realizeClass
        (labels (fun v : Fin 4 => hcsWord A (q v)) ∘ freeLabel p)
        (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A)
          (labels (fun v : Fin 4 => hcsWord A (q v))) p
          (tensorJets (jets (fun v : Fin 4 => hcsWord A (q v)))))) =
    ∑ p : Matching w4 with p.val.card = 4, hcsPhysTerm A (hcsQLab A q) p := by
  let xWord : Fin 4 → JetWord (BCOVField A) 3 := fun v => hcsWord A (q v)
  have hsz : JetWord.size xWord = 12 := by
    unfold JetWord.size JetWord.Places
    have hcard : Fintype.card (Σₗ i : Fin 4, Fin (xWord i).len) =
        Fintype.card (Σ i : Fin 4, Fin 3) :=
      Fintype.card_congr toLex.symm
    rw [hcard, Fintype.card_sigma]
    simp
  have hjets1 : tensorJets (jets xWord) = 1 := by
    unfold tensorJets
    have h1 : ∀ i, jets xWord i = 1 := fun _ => rfl
    simp [h1]
  change ∑ p : Matching (JetWord.owner xWord) with loops 4 p.val.card = 1,
      (trivialPairing (bcovOdd A) 3 0).realizeClass (labels xWord ∘ freeLabel p)
        (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A) (labels xWord) p
          (tensorJets (jets xWord)))) = _
  rw [hjets1]
  have howner_eq : ∀ (k : ℕ) (hk : k = 12) (w : Fin k → Fin 4)
      (lbl : Fin k → BCOVField A),
      (∀ i : Fin 12, w (Fin.cast hk.symm i) = w4 i) →
      (∀ i : Fin 12, lbl (Fin.cast hk.symm i) = .openF (hcsQLab A q i)) →
      ∑ p : Matching w with loops 4 p.val.card = 1,
        (trivialPairing (bcovOdd A) 3 0).realizeClass (lbl ∘ freeLabel p)
          (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A) lbl p 1)) =
      ∑ p : Matching w4 with p.val.card = 4, hcsPhysTerm A (hcsQLab A q) p := by
    intro k hk; subst hk
    intro w lbl hw hlbl
    have hwe : w = w4 := funext fun i => by simpa using hw i
    have hle : lbl = fun i => .openF (hcsQLab A q i) := funext fun i => by simpa using hlbl i
    subst hwe; subst hle
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc : p.val.card = 4
    · have hlp : loops 4 p.val.card = 1 := by simp [loops, hc]
      rw [ite_eq_left hc, ite_eq_left hlp]; rfl
    · rw [ite_eq_right hc]
      split_ifs with hlp
      · have hnotL : ¬(graph p).Laman 3 0 := by
          intro hL
          have htau := hL.1
          unfold Graph.tau at htau
          rw [← Graph.edgeSet_card] at htau
          have hint : (graph p).edgeSet Finset.univ = Finset.univ :=
            Finset.eq_univ_of_forall fun e =>
              ((graph p).mem_edgeSet _ e).mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
          rw [hint, Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin] at htau
          omega
        have h0 : (bcovEmb A).effOutputPoly (doubledPairing A) (fun i => .openF (hcsQLab A q i)) p 1 = 0 := by
          unfold JetEmbedding.effOutputPoly
          rw [ite_eq_right (fun h => hnotL h.2.1)]
        rw [h0, map_zero, map_zero]
      · rfl
  have hlt_iff : ∀ a b : Fin 12,
      (toLex (⟨w4 a, slotOf a⟩ : Σ v : Fin 4, Fin (xWord v).len) <
       toLex (⟨w4 b, slotOf b⟩ : Σ v : Fin 4, Fin (xWord v).len)) ↔ a < b := by
    intro a b
    constructor
    · intro h
      have ha : 3 * (w4 a).val + (slotOf a).val = a.val := by dsimp [w4, slotOf]; omega
      have hb : 3 * (w4 b).val + (slotOf b).val = b.val := by dsimp [w4, slotOf]; omega
      change Sigma.Lex (· < ·) (fun _ => (· < ·)) (⟨w4 a, slotOf a⟩ : Σ _ : Fin 4, Fin 3)
        ⟨w4 b, slotOf b⟩ at h
      generalize hwa : w4 a = wa at h ha
      generalize hwb : w4 b = wb at h hb
      cases h with
      | left _ _ hlt =>
        have h1 : wa.val < wb.val := hlt
        show a.val < b.val; omega
      | right _ _ hlt =>
        have h1 : (slotOf a).val < (slotOf b).val := hlt
        show a.val < b.val; omega
    · intro hab
      rcases lt_or_eq_of_le (w4_monotone (le_of_lt hab)) with hlt | heq
      · exact Sigma.Lex.left _ _ hlt
      · have hs : slotOf a < slotOf b := by
          have ha : 3 * (w4 a).val + (slotOf a).val = a.val := by dsimp [w4, slotOf]; omega
          have hb : 3 * (w4 b).val + (slotOf b).val = b.val := by dsimp [w4, slotOf]; omega
          have hval : a.val < b.val := hab
          rw [heq] at ha; show (slotOf a).val < (slotOf b).val; omega
        change Sigma.Lex (· < ·) (fun _ => (· < ·)) (⟨w4 a, slotOf a⟩ : Σ _ : Fin 4, Fin 3)
          ⟨w4 b, slotOf b⟩
        rw [heq]
        exact Sigma.Lex.right _ _ hs
  let f : Fin 12 ≃o Places xWord :=
    { toFun := fun i => toLex ⟨w4 i, slotOf i⟩
      invFun := fun p => pos4 (ofLex p).1 (ofLex p).2
      left_inv := fun i => pos4_w4_slotOf i
      right_inv := fun p => by
        obtain ⟨⟨v, r⟩, rfl⟩ := toLex.surjective p
        change toLex (⟨w4 (pos4 v r), slotOf (pos4 v r)⟩ : Σ _ : Fin 4, Fin 3) =
          toLex (⟨v, r⟩ : Σ _ : Fin 4, Fin 3)
        simp only [w4_pos4, slotOf_pos4]
      map_rel_iff' := fun {a b} => by
        change (toLex (⟨w4 a, slotOf a⟩ : Σ v : Fin 4, Fin (xWord v).len) ≤
          toLex (⟨w4 b, slotOf b⟩ : Σ v : Fin 4, Fin (xWord v).len)) ↔ a ≤ b
        rw [le_iff_eq_or_lt, le_iff_eq_or_lt, hlt_iff]
        constructor
        · rintro (heq | hlt)
          · left
            have := congrArg (fun p : Places xWord => pos4 (ofLex p).1 (ofLex p).2) heq
            simpa [pos4_w4_slotOf] using this
          · exact Or.inr hlt
        · rintro (rfl | hlt)
          · exact Or.inl rfl
          · exact Or.inr hlt }
  have hidx : ∀ i : Fin 12,
      JetWord.index xWord (Fin.cast hsz.symm i) = toLex ⟨w4 i, slotOf i⟩ := by
    have hiso : (JetWord.index xWord).symm.trans (Fin.castOrderIso hsz) = f.symm :=
      Subsingleton.elim _ _
    intro i
    have h1 := congrArg (fun g : Places xWord ≃o Fin 12 => g (f i)) hiso
    simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply] at h1
    have h2 := congrArg (Fin.castOrderIso hsz).symm h1
    simp only [OrderIso.symm_apply_apply] at h2
    have h3 := congrArg (JetWord.index xWord) h2
    simp only [OrderIso.apply_symm_apply] at h3
    exact h3.symm
  refine howner_eq (JetWord.size xWord) hsz (JetWord.owner xWord) (labels xWord) ?_ ?_
  · intro i
    change (ofLex (JetWord.index xWord (Fin.cast hsz.symm i))).1 = w4 i
    rw [hidx i]; rfl
  · intro i
    change (xWord (ofLex (JetWord.index xWord (Fin.cast hsz.symm i))).1).label
        (ofLex (JetWord.index xWord (Fin.cast hsz.symm i))).2 = .openF (hcsQLab A q i)
    rw [hidx i]
    simp only [ofLex_toLex, xWord, hcsWord, hcsQLab]
    generalize slotOf i = s
    fin_cases s <;> rfl

private theorem hcsCycSum_perm (A : TracedSuperAlg) (ρ : Equiv.Perm (Fin 4)) (hρ0 : ρ 0 = 0) :
    hcsCycSum A (ρ 2) = hcsCycSum A 2 := by
  unfold hcsCycSum
  let eQ : (Fin 4 → A.Index × A.Index × A.Index) ≃ (Fin 4 → A.Index × A.Index × A.Index) :=
    Equiv.arrowCongr ρ (Equiv.refl _)
  rw [← Equiv.sum_comp eQ]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hprod_eq :
      (∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (eQ q v).1 (eQ q v).2.1 (eQ q v).2.2) =
      ∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).1 (q v).2.1 (q v).2.2 := by
    simpa [eQ] using ρ.symm.prod_comp fun v => (3 : ℂ)⁻¹ * superCubic A (q v).1 (q v).2.1 (q v).2.2
  rw [hprod_eq]
  by_cases hcub : ∀ v : Fin 4, A.cubic (q v).1 (q v).2.1 (q v).2.2 ≠ 0
  · refine congrArg ((∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).1 (q v).2.1 (q v).2.2) • ·) ?_
    let moveM : Matching w4 ≃ Matching w4 :=
      (relabel ρ w4).trans (blockPerm_reindex ρ).equiv
    have hmem_move : ∀ p : Matching w4, isCycleType (moveM p) (ρ 2) ↔ isCycleType p 2 := by
      intro p
      have hcard_eq : (moveM p).val.card = p.val.card := by
        simp [moveM, Reindex.equiv, Reindex.move, relabel]
      have hL_eq : (graph (moveM p)).Laman 3 0 ↔ (graph p).Laman 3 0 := by
        let p' : Matching (ρ ∘ w4) := relabel ρ w4 p
        let e0 : Fin p.val.card ≃ Fin (moveM p).val.card := (blockPerm_reindex ρ).edges p'
        have hedge : ∀ S : Finset (Fin 4),
            ((graph (moveM p)).edgeList S).length = ((graph p).edgeList (S.map ρ.symm.toEmbedding)).length := by
          intro S
          rw [← Graph.edgeSet_card, ← Graph.edgeSet_card]
          refine Finset.card_bij (fun e _ => e0.symm e) ?_ (fun _ _ _ _ h => e0.symm.injective h) ?_
          · intro e he
            simp only [Graph.mem_edgeSet, Finset.mem_map, Equiv.coe_toEmbedding] at he ⊢
            change w4 (ofLex (label ((blockPerm_reindex ρ).move p') e)).1 ∈ S ∧
              w4 (ofLex (label ((blockPerm_reindex ρ).move p') e)).2 ∈ S at he
            change (∃ a ∈ S, ρ.symm a = w4 (ofLex (label p (e0.symm e))).1) ∧
              (∃ a ∈ S, ρ.symm a = w4 (ofLex (label p (e0.symm e))).2)
            have hlab : label ((blockPerm_reindex ρ).move p') e =
                transportEdge (blockPerm ρ) (label p' (e0.symm e)) := by
              have h1 := (blockPerm_reindex ρ).edges_apply p' (e0.symm e)
              have h2 : (blockPerm_reindex ρ).edges p' (e0.symm e) = e := e0.apply_symm_apply e
              rw [h2] at h1; exact h1
            rw [hlab, carry_ordered (p'.prop.ordered _ (label_mem p' (e0.symm e)))] at he
            have hw := (blockPerm_reindex ρ).owner
            split_ifs at he
            · simp only [ofLex_toLex, hw, Function.comp_apply] at he
              exact ⟨⟨_, he.2, ρ.symm_apply_apply _⟩, ⟨_, he.1, ρ.symm_apply_apply _⟩⟩
            · simp only [ofLex_toLex, hw, Function.comp_apply] at he
              exact ⟨⟨_, he.1, ρ.symm_apply_apply _⟩, ⟨_, he.2, ρ.symm_apply_apply _⟩⟩
          · intro e he
            refine ⟨e0 e, ?_, e0.symm_apply_apply e⟩
            simp only [Graph.mem_edgeSet, Finset.mem_map, Equiv.coe_toEmbedding] at he ⊢
            change (∃ a ∈ S, ρ.symm a = w4 (ofLex (label p e)).1) ∧
              (∃ a ∈ S, ρ.symm a = w4 (ofLex (label p e)).2) at he
            obtain ⟨⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩ := he
            have hlab := (blockPerm_reindex ρ).edges_apply p' e
            have hlp : label p' e = label p e := rfl
            change w4 (ofLex (label ((blockPerm_reindex ρ).move p') ((blockPerm_reindex ρ).edges p' e))).1 ∈ S ∧
              w4 (ofLex (label ((blockPerm_reindex ρ).move p') ((blockPerm_reindex ρ).edges p' e))).2 ∈ S
            rw [hlab, carry_ordered (p'.prop.ordered _ (label_mem p' e)), hlp]
            have hw := (blockPerm_reindex ρ).owner
            split_ifs
            · simp only [ofLex_toLex, hw, Function.comp_apply, ← h1, ← h2, Equiv.apply_symm_apply]
              exact ⟨hu2, hu1⟩
            · simp only [ofLex_toLex, hw, Function.comp_apply, ← h1, ← h2, Equiv.apply_symm_apply]
              exact ⟨hu1, hu2⟩
        constructor <;> intro hL
        · refine ⟨?_, fun S hS => ?_⟩
          · have hu : (Finset.univ : Finset (Fin 4)).map ρ.symm.toEmbedding = Finset.univ := by
              ext x; simp
            have := hL.1; unfold Graph.tau at this ⊢
            rw [hedge, hu] at this; exact this
          · have hS' := hL.2 (S.map ρ.toEmbedding) (by simpa using hS)
            have hm : (S.map ρ.toEmbedding).map ρ.symm.toEmbedding = S := by
              ext x; simp
            unfold Graph.tau at hS' ⊢
            rw [hedge, hm, Finset.card_map] at hS'; exact hS'
        · refine ⟨?_, fun S hS => ?_⟩
          · have hu : (Finset.univ : Finset (Fin 4)).map ρ.symm.toEmbedding = Finset.univ := by
              ext x; simp
            have := hL.1; unfold Graph.tau at this ⊢
            rw [hedge, hu]; exact this
          · have hS' := hL.2 (S.map ρ.symm.toEmbedding) (by simpa using hS)
            unfold Graph.tau at hS' ⊢
            rw [Finset.card_map] at hS'
            rw [hedge]; exact hS'
      have hno_eq :
          (∀ e ∈ (moveM p).val, ({w4 (ofLex e).1, w4 (ofLex e).2} : Finset (Fin 4)) ≠ {0, ρ 2}) ↔
          (∀ e ∈ p.val, ({w4 (ofLex e).1, w4 (ofLex e).2} : Finset (Fin 4)) ≠ {0, 2}) := by
        constructor
        · intro h e he h02
          have hm : transportEdge (blockPerm ρ) e ∈ (moveM p).val :=
            (blockPerm_reindex ρ).mem_move (relabel ρ w4 p) e |>.mpr he
          apply h _ hm
          rw [carry_ordered (p.prop.ordered e he)]
          have hw := (blockPerm_reindex ρ).owner
          have hmap : ({ρ (w4 (ofLex e).1), ρ (w4 (ofLex e).2)} : Finset (Fin 4)) = {0, ρ 2} := by
            have hi := congrArg (Finset.image ρ) h02
            simpa [hρ0] using hi
          split_ifs
          · simpa [hw, Finset.pair_comm] using hmap
          · simpa [hw] using hmap
        · intro h e he h02
          obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
          rw [Equiv.toEmbedding_apply, carry_ordered (p.prop.ordered e' he')] at h02
          have hw := (blockPerm_reindex ρ).owner
          have hmap : ({ρ (w4 (ofLex e').1), ρ (w4 (ofLex e').2)} : Finset (Fin 4)) = {0, ρ 2} := by
            split_ifs at h02
            · simpa [hw, Finset.pair_comm] using h02
            · simpa [hw] using h02
          apply h e' he'
          have hi := congrArg (Finset.image ρ.symm) hmap
          have h0s : ρ.symm 0 = 0 := (Equiv.symm_apply_eq ρ).mpr hρ0.symm
          simpa [h0s] using hi
      exact and_congr (by rw [hcard_eq]) (and_congr hL_eq hno_eq)
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp moveM]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hmem_move p]
    split_ifs with hct
    · let da : Fin 12 → DoubledField A := fun i => .openF (hcsQLab A q i)
      let da' : Fin 12 → DoubledField A := fun i => .openF (hcsQLab A (eQ q) i)
      have hda' : da' = da ∘ (blockPerm ρ).symm := by
        funext i
        simp only [da, da', Function.comp_apply, hcsQLab, eQ, Equiv.arrowCongr_apply,
          Equiv.refl_apply, blockPerm, Equiv.symm_mk, Equiv.coe_fn_mk, w4_pos4, slotOf_pos4]
      have hterm := (blockPerm_reindex ρ).term (relabel ρ w4 p)
        (s := oddPlaces (doubledOdd A) da) (η := (doubledPairing A).fields.coeff da)
        (η' := (doubledPairing A).fields.coeff da')
        (L := (doubledPairing A).fields.letters da)
        (L' := (doubledPairing A).fields.letters da')
        bcov_dim_pos ((doubledPairing A).fields.pair_parity da)
        (by rw [hda']; exact (doubledPairing A).fields.transports da (doubledPairing_compatible A) (blockPerm ρ))
        ((doubledPairing A).fields.super_letters da)
        (fun i => by rw [hda']; simp [Fields.letters])
        (1 : Alg (doubledOdd A) 3) (1 : Jets (Fin 12) 3)
      have hws : withinSign (oddPlaces (doubledOdd A) da) (ρ ∘ w4) (blockPerm ρ) = 1 :=
        withinSign_stable _ (blockPerm_stable ρ)
      have hodd_map : (oddPlaces (doubledOdd A) da).map (blockPerm ρ).toEmbedding =
          oddPlaces (doubledOdd A) da' := by
        rw [hda']; ext i; simp [oddPlaces]
      rw [hws, one_smul, map_one, hodd_map] at hterm
      have hstep : hcsWickTermIn A (hcsQLab A (eQ q)) (moveM p) =
          projDoubledAlg A
            (wickTerm (relabel ρ w4 p) (oddPlaces (doubledOdd A) da)
              ((doubledPairing A).fields.coeff da) ((doubledPairing A).fields.letters da) 1 0 1) :=
        congrArg (projDoubledAlg A) hterm
      rw [hstep]
      unfold hcsWickTermIn projDoubledAlg
      change bcovProjIn A (algToIn (doubledPairing A).odd 3 _) =
        bcovProjIn A (algToIn (doubledPairing A).odd 3 _)
      refine congrArg (bcovProjIn A) ?_
      have hpar : Parity (oddPlaces (doubledOdd A) da) w4 (3 + 0) := by
        intro v
        have hcnt : count (oddPlaces (doubledOdd A) da) w4 v =
            degree (bcovOdd A) (hcsWord A (q v)) := by
          unfold count degree oddPlaces
          refine Finset.card_bij (fun i _ => slotOf i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            rw [← hi.2]
            have hi1 := hi.1
            generalize hs : slotOf i = s at hi1 ⊢
            fin_cases s <;> simpa [da, hcsQLab, hcsWord, hs, doubledOdd, bcovOdd] using hi1
          · intro i hi j hj hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            rw [← pos4_w4_slotOf i, ← pos4_w4_slotOf j, hi.2, hj.2, hs]
          · intro r hr
            refine ⟨pos4 v r, ?_, slotOf_pos4 v r⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, w4_pos4] at hr ⊢
            refine ⟨?_, trivial⟩
            fin_cases r <;> simpa [da, hcsQLab, hcsWord, doubledOdd, bcovOdd] using hr
        rw [hcnt]
        have ho := hcsWord_degree_odd A (hcub v)
        have h3 : (-1 : ℂ) ^ (3 + 0) = -1 := by norm_num
        rw [h3]; exact ho
      have hd1 : ∀ a : Fin 3, (derivatives (doubledPairing A).odd 3).D a 1 = 0 := fun a => by
        have hl := (derivatives (doubledPairing A).odd 3).leibniz a 1 1
        rw [one_mul, mul_one] at hl
        have hsub := congrArg (fun x => x - (derivatives (doubledPairing A).odd 3).D a 1) hl
        simpa using hsub.symm
      have hperm := wickTerm_permute
        (π := ρ) (s := oddPlaces (doubledOdd A) da)
        (η := (doubledPairing A).fields.coeff da)
        (L := (doubledPairing A).fields.letters da)
        (hbar := (1 : Alg (doubledPairing A).odd 3)) (T := 0)
        hpar hd1 p (1 : Jets (Fin 12) 3)
      have hmk : (outputDerivatives (derivatives (doubledPairing A).odd 3)).mkQ
          (wickTerm (relabel ρ w4 p) (oddPlaces (doubledOdd A) da)
            ((doubledPairing A).fields.coeff da) ((doubledPairing A).fields.letters da) 1 0 1) =
          (outputDerivatives (derivatives (doubledPairing A).odd 3)).mkQ
          (wickTerm p (oddPlaces (doubledOdd A) da)
            ((doubledPairing A).fields.coeff da) ((doubledPairing A).fields.letters da) 1 0 1) :=
        (Submodule.Quotient.eq (outputDerivatives (derivatives (doubledPairing A).odd 3))).mpr hperm
      have hproj : algToIn (doubledPairing A).odd 3
          (wickTerm (relabel ρ w4 p) (oddPlaces (doubledOdd A) da)
            ((doubledPairing A).fields.coeff da) ((doubledPairing A).fields.letters da) 1 0 1) =
          algToIn (doubledPairing A).odd 3
          (wickTerm p (oddPlaces (doubledOdd A) da)
            ((doubledPairing A).fields.coeff da) ((doubledPairing A).fields.letters da) 1 0 1) :=
        congrArg (project (doubledPairing A).odd 3) hmk
      exact hproj
    · rfl
  · push Not at hcub
    obtain ⟨v0, hv0⟩ := hcub
    have hprod0 : ∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).1 (q v).2.1 (q v).2.2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v0) (by simp [superCubic, hv0])
    rw [hprod0, zero_smul, zero_smul]

private theorem intraPerm_move_injective :
    Function.Injective (fun τ : Fin 4 → Equiv.Perm (Fin 3) =>
      (intraPerm_reindex τ).move canonMatching) := by
  intro τ₁ τ₂ heq
  have hmove : ∀ (τ : Fin 4 → Equiv.Perm (Fin 3)) (v1 v2 : Fin 4) (r1 r2 : Fin 3), v1 < v2 →
      transportEdge (intraPerm τ) (toLex (pos4 v1 r1, pos4 v2 r2)) =
        toLex (pos4 v1 (τ v1 r1), pos4 v2 (τ v2 r2)) := by
    intro τ v1 v2 r1 r2 hv
    have hlt1 : (ofLex (toLex (pos4 v1 r1, pos4 v2 r2))).1 <
        (ofLex (toLex (pos4 v1 r1, pos4 v2 r2))).2 := by
      show 3 * v1.val + r1.val < 3 * v2.val + r2.val; have : v1.val < v2.val := hv; omega
    have hlt2 : pos4 v1 (τ v1 r1) < pos4 v2 (τ v2 r2) := by
      show 3 * v1.val + (τ v1 r1).val < 3 * v2.val + (τ v2 r2).val; have : v1.val < v2.val := hv; omega
    rw [carry_ordered hlt1]
    have ha : intraPerm τ (pos4 v1 r1) = pos4 v1 (τ v1 r1) := by simp [intraPerm]
    have hb : intraPerm τ (pos4 v2 r2) = pos4 v2 (τ v2 r2) := by simp [intraPerm]
    simp only [ofLex_toLex, ha, hb, hlt2.not_gt, ↓reduceIte]
  have hset :
      ({toLex (pos4 0 (τ₁ 0 1), pos4 1 (τ₁ 1 2)),
        toLex (pos4 0 (τ₁ 0 2), pos4 3 (τ₁ 3 1)),
        toLex (pos4 1 (τ₁ 1 1), pos4 2 (τ₁ 2 2)),
        toLex (pos4 2 (τ₁ 2 1), pos4 3 (τ₁ 3 2))} : Finset (Edge 12)) =
      {toLex (pos4 0 (τ₂ 0 1), pos4 1 (τ₂ 1 2)),
       toLex (pos4 0 (τ₂ 0 2), pos4 3 (τ₂ 3 1)),
       toLex (pos4 1 (τ₂ 1 1), pos4 2 (τ₂ 2 2)),
       toLex (pos4 2 (τ₂ 2 1), pos4 3 (τ₂ 3 2))} := by
    have hval := congrArg Subtype.val heq
    change canonMatching.val.map (transportEdge (intraPerm τ₁)).toEmbedding =
      canonMatching.val.map (transportEdge (intraPerm τ₂)).toEmbedding at hval
    simp only [canonMatching, Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply] at hval
    simpa only [show toLex ((1 : Fin 12), (5 : Fin 12)) = toLex (pos4 0 1, pos4 1 2) from rfl,
      show toLex ((2 : Fin 12), (10 : Fin 12)) = toLex (pos4 0 2, pos4 3 1) from rfl,
      show toLex ((4 : Fin 12), (8 : Fin 12)) = toLex (pos4 1 1, pos4 2 2) from rfl,
      show toLex ((7 : Fin 12), (11 : Fin 12)) = toLex (pos4 2 1, pos4 3 2) from rfl,
      hmove τ₁ 0 1 1 2 (by decide), hmove τ₁ 0 3 2 1 (by decide),
      hmove τ₁ 1 2 1 2 (by decide), hmove τ₁ 2 3 1 2 (by decide),
      hmove τ₂ 0 1 1 2 (by decide), hmove τ₂ 0 3 2 1 (by decide),
      hmove τ₂ 1 2 1 2 (by decide), hmove τ₂ 2 3 1 2 (by decide)] using hval
  have heq_edge : ∀ (v1 v2 : Fin 4) (r1 r2 s1 s2 : Fin 3),
      toLex (pos4 v1 r1, pos4 v2 r2) = toLex (pos4 v1 s1, pos4 v2 s2) → r1 = s1 ∧ r2 = s2 := by
    intro v1 v2 r1 r2 s1 s2 h
    have h1 := congrArg (fun e : Edge 12 => slotOf (ofLex e).1) h
    have h2 := congrArg (fun e : Edge 12 => slotOf (ofLex e).2) h
    simpa using And.intro h1 h2
  have hne_edge : ∀ (v1 v2 u1 u2 : Fin 4) (r1 r2 s1 s2 : Fin 3),
      (v1 ≠ u1 ∨ v2 ≠ u2) →
      toLex (pos4 v1 r1, pos4 v2 r2) ≠ toLex (pos4 u1 s1, pos4 u2 s2) := by
    intro v1 v2 u1 u2 r1 r2 s1 s2 hne h
    have h1 := congrArg (fun e : Edge 12 => w4 (ofLex e).1) h
    have h2 := congrArg (fun e : Edge 12 => w4 (ofLex e).2) h
    simp only [ofLex_toLex, w4_pos4] at h1 h2
    rcases hne with hv | hv <;> exact hv (by assumption)
  have h1mem : toLex (pos4 0 (τ₁ 0 1), pos4 1 (τ₁ 1 2)) ∈
      ({toLex (pos4 0 (τ₂ 0 1), pos4 1 (τ₂ 1 2)),
        toLex (pos4 0 (τ₂ 0 2), pos4 3 (τ₂ 3 1)),
        toLex (pos4 1 (τ₂ 1 1), pos4 2 (τ₂ 2 2)),
        toLex (pos4 2 (τ₂ 2 1), pos4 3 (τ₂ 3 2))} : Finset (Edge 12)) := by rw [← hset]; simp
  have h2mem : toLex (pos4 0 (τ₁ 0 2), pos4 3 (τ₁ 3 1)) ∈
      ({toLex (pos4 0 (τ₂ 0 1), pos4 1 (τ₂ 1 2)),
        toLex (pos4 0 (τ₂ 0 2), pos4 3 (τ₂ 3 1)),
        toLex (pos4 1 (τ₂ 1 1), pos4 2 (τ₂ 2 2)),
        toLex (pos4 2 (τ₂ 2 1), pos4 3 (τ₂ 3 2))} : Finset (Edge 12)) := by rw [← hset]; simp
  have h3mem : toLex (pos4 1 (τ₁ 1 1), pos4 2 (τ₁ 2 2)) ∈
      ({toLex (pos4 0 (τ₂ 0 1), pos4 1 (τ₂ 1 2)),
        toLex (pos4 0 (τ₂ 0 2), pos4 3 (τ₂ 3 1)),
        toLex (pos4 1 (τ₂ 1 1), pos4 2 (τ₂ 2 2)),
        toLex (pos4 2 (τ₂ 2 1), pos4 3 (τ₂ 3 2))} : Finset (Edge 12)) := by rw [← hset]; simp
  have h4mem : toLex (pos4 2 (τ₁ 2 1), pos4 3 (τ₁ 3 2)) ∈
      ({toLex (pos4 0 (τ₂ 0 1), pos4 1 (τ₂ 1 2)),
        toLex (pos4 0 (τ₂ 0 2), pos4 3 (τ₂ 3 1)),
        toLex (pos4 1 (τ₂ 1 1), pos4 2 (τ₂ 2 2)),
        toLex (pos4 2 (τ₂ 2 1), pos4 3 (τ₂ 3 2))} : Finset (Edge 12)) := by rw [← hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem h3mem h4mem
  have ⟨e01_1, e01_2⟩ : τ₁ 0 1 = τ₂ 0 1 ∧ τ₁ 1 2 = τ₂ 1 2 := by
    rcases h1mem with h | h | h | h
    · exact heq_edge 0 1 _ _ _ _ h
    · exact (hne_edge 0 1 0 3 _ _ _ _ (Or.inr (by decide)) h).elim
    · exact (hne_edge 0 1 1 2 _ _ _ _ (Or.inl (by decide)) h).elim
    · exact (hne_edge 0 1 2 3 _ _ _ _ (Or.inl (by decide)) h).elim
  have ⟨e03_1, e03_2⟩ : τ₁ 0 2 = τ₂ 0 2 ∧ τ₁ 3 1 = τ₂ 3 1 := by
    rcases h2mem with h | h | h | h
    · exact (hne_edge 0 3 0 1 _ _ _ _ (Or.inr (by decide)) h).elim
    · exact heq_edge 0 3 _ _ _ _ h
    · exact (hne_edge 0 3 1 2 _ _ _ _ (Or.inl (by decide)) h).elim
    · exact (hne_edge 0 3 2 3 _ _ _ _ (Or.inl (by decide)) h).elim
  have ⟨e12_1, e12_2⟩ : τ₁ 1 1 = τ₂ 1 1 ∧ τ₁ 2 2 = τ₂ 2 2 := by
    rcases h3mem with h | h | h | h
    · exact (hne_edge 1 2 0 1 _ _ _ _ (Or.inl (by decide)) h).elim
    · exact (hne_edge 1 2 0 3 _ _ _ _ (Or.inl (by decide)) h).elim
    · exact heq_edge 1 2 _ _ _ _ h
    · exact (hne_edge 1 2 2 3 _ _ _ _ (Or.inl (by decide)) h).elim
  have ⟨e23_1, e23_2⟩ : τ₁ 2 1 = τ₂ 2 1 ∧ τ₁ 3 2 = τ₂ 3 2 := by
    rcases h4mem with h | h | h | h
    · exact (hne_edge 2 3 0 1 _ _ _ _ (Or.inl (by decide)) h).elim
    · exact (hne_edge 2 3 0 3 _ _ _ _ (Or.inl (by decide)) h).elim
    · exact (hne_edge 2 3 1 2 _ _ _ _ (Or.inl (by decide)) h).elim
    · exact heq_edge 2 3 _ _ _ _ h
  have hperm3 : ∀ (σ₁ σ₂ : Equiv.Perm (Fin 3)), σ₁ 1 = σ₂ 1 → σ₁ 2 = σ₂ 2 → σ₁ = σ₂ := by
    intro σ₁ σ₂ h1 h2
    obtain ⟨σ, _, hu⟩ := existsUnique_perm_fin3 (σ₂ 1) (σ₂ 2) (σ₂.injective.ne (by decide))
    exact (hu σ₁ ⟨h1, h2⟩).trans (hu σ₂ ⟨rfl, rfl⟩).symm
  funext v; fin_cases v
  · exact hperm3 _ _ e01_1 e03_1
  · exact hperm3 _ _ e12_1 e01_2
  · exact hperm3 _ _ e23_1 e12_2
  · exact hperm3 _ _ e03_2 e23_2

private theorem hcs_canonMatching_eval (A : TracedSuperAlg)
    (q' : Fin 4 → A.Index × A.Index × A.Index) :
    (hcsVCoeff A (q' 0).1 (q' 0).2.1 (q' 0).2.2 * hcsVCoeff A (q' 1).1 (q' 1).2.1 (q' 1).2.2 *
     hcsVCoeff A (q' 2).1 (q' 2).2.1 (q' 2).2.2 * hcsVCoeff A (q' 3).1 (q' 3).2.1 (q' 3).2.2) •
      hcsWickTermIn A (hcsQLab A q') canonMatching =
    squareGraphWeight •
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita i j k •
          (hcsVCoeff A (q' 0).1 (q' 0).2.1 (q' 0).2.2 * hcsVCoeff A (q' 1).1 (q' 1).2.1 (q' 1).2.2 *
           hcsVCoeff A (q' 2).1 (q' 2).2.1 (q' 2).2.2 * hcsVCoeff A (q' 3).1 (q' 3).2.1 (q' 3).2.2 *
            A.invMetric (q' 0).2.1 (q' 1).2.2 * A.invMetric (q' 0).2.2 (q' 3).2.1 *
            A.invMetric (q' 1).2.1 (q' 2).2.2 * A.invMetric (q' 2).2.1 (q' 3).2.2) •
            algToIn (bcovOdd A) 3
              (derivA A i (q' 0).1 * derivA A j (q' 1).1 * derivA A k (q' 2).1 * fieldA A (q' 3).1) := by
  let da : Fin 12 → DoubledField A := fun i => .openF (hcsQLab A q' i)
  have hprod_eta :
      (∏ e ∈ canonMatching.val, (doubledPairing A).fields.coeff da e) =
      A.invMetric (q' 0).2.1 (q' 1).2.2 * A.invMetric (q' 0).2.2 (q' 3).2.1 *
      A.invMetric (q' 1).2.1 (q' 2).2.2 * A.invMetric (q' 2).2.1 (q' 3).2.2 := by
    have hnd : toLex ((1 : Fin 12), (5 : Fin 12)) ∉ ({toLex (2, 10), toLex (4, 8), toLex (7, 11)} : Finset (Edge 12)) ∧
        toLex ((2 : Fin 12), (10 : Fin 12)) ∉ ({toLex (4, 8), toLex (7, 11)} : Finset (Edge 12)) ∧
        toLex ((4 : Fin 12), (8 : Fin 12)) ≠ toLex (7, 11) := by decide
    change (∏ e ∈ ({toLex (1, 5), toLex (2, 10), toLex (4, 8), toLex (7, 11)} : Finset (Edge 12)),
      (doubledPairing A).fields.coeff da e) = _
    rw [Finset.prod_insert hnd.1, Finset.prod_insert hnd.2.1, Finset.prod_pair hnd.2.2]
    have hc : ∀ (i j : Fin 12), i < j →
        (doubledPairing A).fields.coeff da (toLex (i, j)) = A.invMetric (hcsQLab A q' i) (hcsQLab A q' j) := by
      intro i j hij
      unfold Fields.coeff
      rw [ofLex_toLex, ite_eq_right hij.ne]
      rfl
    rw [hc 1 5 (by decide), hc 2 10 (by decide), hc 4 8 (by decide), hc 7 11 (by decide)]
    have hq : hcsQLab A q' 1 = (q' 0).2.1 ∧ hcsQLab A q' 5 = (q' 1).2.2 ∧
        hcsQLab A q' 2 = (q' 0).2.2 ∧ hcsQLab A q' 10 = (q' 3).2.1 ∧
        hcsQLab A q' 4 = (q' 1).2.1 ∧ hcsQLab A q' 8 = (q' 2).2.2 ∧
        hcsQLab A q' 7 = (q' 2).2.1 ∧ hcsQLab A q' 11 = (q' 3).2.2 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
      hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2]
    ring
  by_cases hnz :
      hcsVCoeff A (q' 0).1 (q' 0).2.1 (q' 0).2.2 * hcsVCoeff A (q' 1).1 (q' 1).2.1 (q' 1).2.2 *
      hcsVCoeff A (q' 2).1 (q' 2).2.1 (q' 2).2.2 * hcsVCoeff A (q' 3).1 (q' 3).2.1 (q' 3).2.2 *
      A.invMetric (q' 0).2.1 (q' 1).2.2 * A.invMetric (q' 0).2.2 (q' 3).2.1 *
      A.invMetric (q' 1).2.1 (q' 2).2.2 * A.invMetric (q' 2).2.1 (q' 3).2.2 = 0
  · have hrhs0 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        leviCivita i j k •
          (hcsVCoeff A (q' 0).1 (q' 0).2.1 (q' 0).2.2 * hcsVCoeff A (q' 1).1 (q' 1).2.1 (q' 1).2.2 *
           hcsVCoeff A (q' 2).1 (q' 2).2.1 (q' 2).2.2 * hcsVCoeff A (q' 3).1 (q' 3).2.1 (q' 3).2.2 *
            A.invMetric (q' 0).2.1 (q' 1).2.2 * A.invMetric (q' 0).2.2 (q' 3).2.1 *
            A.invMetric (q' 1).2.1 (q' 2).2.2 * A.invMetric (q' 2).2.1 (q' 3).2.2) •
            algToIn (bcovOdd A) 3
              (derivA A i (q' 0).1 * derivA A j (q' 1).1 * derivA A k (q' 2).1 * fieldA A (q' 3).1) = 0 := by
      simp [hnz]
    rw [hrhs0, smul_zero]
    unfold hcsWickTermIn
    rw [wickTerm_apply, one_pow, one_mul, wickFactor, hprod_eta, map_smul, smul_smul]
    have h0 : (hcsVCoeff A (q' 0).1 (q' 0).2.1 (q' 0).2.2 * hcsVCoeff A (q' 1).1 (q' 1).2.1 (q' 1).2.2 *
        hcsVCoeff A (q' 2).1 (q' 2).2.1 (q' 2).2.2 * hcsVCoeff A (q' 3).1 (q' 3).2.1 (q' 3).2.2) *
        (diagonal (3 + 0) 4 *
          (signs (oddPlaces (doubledOdd A) da) (grouped w4) (grouped (rankOf canonMatching)) *
            (A.invMetric (q' 0).2.1 (q' 1).2.2 * A.invMetric (q' 0).2.2 (q' 3).2.1 *
             A.invMetric (q' 1).2.1 (q' 2).2.2 * A.invMetric (q' 2).2.1 (q' 3).2.2))) = 0 := by
      calc
        _ = (diagonal (3 + 0) 4 *
              signs (oddPlaces (doubledOdd A) da) (grouped w4) (grouped (rankOf canonMatching))) *
            (hcsVCoeff A (q' 0).1 (q' 0).2.1 (q' 0).2.2 * hcsVCoeff A (q' 1).1 (q' 1).2.1 (q' 1).2.2 *
             hcsVCoeff A (q' 2).1 (q' 2).2.1 (q' 2).2.2 * hcsVCoeff A (q' 3).1 (q' 3).2.1 (q' 3).2.2 *
              A.invMetric (q' 0).2.1 (q' 1).2.2 * A.invMetric (q' 0).2.2 (q' 3).2.1 *
              A.invMetric (q' 1).2.1 (q' 2).2.2 * A.invMetric (q' 2).2.1 (q' 3).2.2) := by ring
        _ = 0 := by rw [hnz, mul_zero]
    rw [h0, zero_smul]
  · have hv0 : hcsVCoeff A (q' 0).1 (q' 0).2.1 (q' 0).2.2 ≠ 0 := fun h => hnz (by simp [h])
    have hv1 : hcsVCoeff A (q' 1).1 (q' 1).2.1 (q' 1).2.2 ≠ 0 := fun h => hnz (by simp [h])
    have hv2 : hcsVCoeff A (q' 2).1 (q' 2).2.1 (q' 2).2.2 ≠ 0 := fun h => hnz (by simp [h])
    have hv3 : hcsVCoeff A (q' 3).1 (q' 3).2.1 (q' 3).2.2 ≠ 0 := fun h => hnz (by simp [h])
    have hv_ne : ∀ v : Fin 4, hcsVCoeff A (q' v).1 (q' v).2.1 (q' v).2.2 ≠ 0 := fun v => by
      fin_cases v; exacts [hv0, hv1, hv2, hv3]
    have he0_ne : A.invMetric (q' 0).2.1 (q' 1).2.2 ≠ 0 := fun h => hnz (by simp [h])
    have he1_ne : A.invMetric (q' 0).2.2 (q' 3).2.1 ≠ 0 := fun h => hnz (by simp [h])
    have he2_ne : A.invMetric (q' 1).2.1 (q' 2).2.2 ≠ 0 := fun h => hnz (by simp [h])
    have he3_ne : A.invMetric (q' 2).2.1 (q' 3).2.2 ≠ 0 := fun h => hnz (by simp [h])
    have hpar_e : ∀ a b : A.Index, A.invMetric a b ≠ 0 → A.isOdd a = A.isOdd b := by
      intro a b hab; by_contra hne; exact hab (A.invMetric_eq_zero_of_ne_parity hne)
    have hpar_v : ∀ v : Fin 4,
        ((!A.isOdd (q' v).1).toNat + (!A.isOdd (q' v).2.1).toNat + (!A.isOdd (q' v).2.2).toNat) % 2 = 1 := by
      intro v
      have hcv : A.cubic (q' v).1 (q' v).2.1 (q' v).2.2 ≠ 0 ∨
          A.cubic (q' v).1 (q' v).2.2 (q' v).2.1 ≠ 0 := by
        by_contra h0; push Not at h0
        exact hv_ne v (by simp [hcsVCoeff, superCubic, h0.1, h0.2])
      have hbool1 : ∀ b1 b2 b3 : Bool, (b1 != b2) = b3 →
          ((!b1).toNat + (!b2).toNat + (!b3).toNat) % 2 = 1 := by decide
      have hbool2 : ∀ b1 b2 b3 : Bool, (b1 != b3) = b2 →
          ((!b1).toNat + (!b2).toNat + (!b3).toNat) % 2 = 1 := by decide
      rcases hcv with h | h
      · exact hbool1 _ _ _ (cubic_parity_even A h)
      · exact hbool2 _ _ _ (cubic_parity_even A h)
    have hsigns1 : signs (oddPlaces (doubledOdd A) da) (grouped w4) (grouped (rankOf canonMatching)) = 1 :=
      signs_canonMatching_eq_one (fun i => doubledOdd A (da i))
        (by change (!A.isOdd (q' 0).2.1) = (!A.isOdd (q' 1).2.2); rw [hpar_e _ _ he0_ne])
        (by change (!A.isOdd (q' 0).2.2) = (!A.isOdd (q' 3).2.1); rw [hpar_e _ _ he1_ne])
        (by change (!A.isOdd (q' 1).2.1) = (!A.isOdd (q' 2).2.2); rw [hpar_e _ _ he2_ne])
        (by change (!A.isOdd (q' 2).2.1) = (!A.isOdd (q' 3).2.2); rw [hpar_e _ _ he3_ne])
        (hpar_v 0) (hpar_v 1) (hpar_v 2) (hpar_v 3)
    have hdiag : diagonal (3 + 0) 4 = -1 := by unfold diagonal; norm_num
    have hreal :
        projDoubledAlg A
          ((freeLetters canonMatching ((doubledPairing A).fields.letters da)).realize
            (applyI (graph canonMatching) 0 (freeOwner canonMatching) (arrange canonMatching 1))) =
        (-squareGraphWeight) •
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            leviCivita i j k •
              algToIn (bcovOdd A) 3
                (derivA A i (q' 0).1 * derivA A j (q' 1).1 * derivA A k (q' 2).1 * fieldA A (q' 3).1) := by
      rw [map_one]
      have hP : applyI (graph canonMatching) 0 (freeOwner canonMatching) 1 =
          (-squareGraphWeight) •
            MvPolynomial.rename (Prod.map (Fin.cast canonMatching_unused_card.symm) id) detJet4 := by
        have h1 := congrArg (MvPolynomial.rename (Prod.map (Fin.cast canonMatching_unused_card.symm) id))
          applyI_canonMatching_one
        rw [MvPolynomial.rename_rename, map_smul] at h1
        have hid : (Prod.map (Fin.cast canonMatching_unused_card.symm) (id : Fin 3 → Fin 3)) ∘
            (Prod.map (Fin.cast canonMatching_unused_card) id) = id := by
          funext ⟨a, b⟩; simp
        rw [hid, MvPolynomial.rename_id] at h1
        exact h1
      rw [hP, map_smul, map_smul]
      congr 1
      unfold detJet4
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, map_smul]
      congr 1
      let c0 : Fin (unused canonMatching).card := Fin.cast canonMatching_unused_card.symm 0
      let c1 : Fin (unused canonMatching).card := Fin.cast canonMatching_unused_card.symm 1
      let c2 : Fin (unused canonMatching).card := Fin.cast canonMatching_unused_card.symm 2
      let c3 : Fin (unused canonMatching).card := Fin.cast canonMatching_unused_card.symm 3
      have hren : MvPolynomial.rename (Prod.map (Fin.cast canonMatching_unused_card.symm) id)
          (MvPolynomial.X ((0 : Fin 4), i) * MvPolynomial.X ((1 : Fin 4), j) * MvPolynomial.X ((2 : Fin 4), k)) =
          tensorJets (fun r : Fin (unused canonMatching).card =>
            if r = c0 then MvPolynomial.X i
            else if r = c1 then MvPolynomial.X j
            else if r = c2 then MvPolynomial.X k
            else 1) := by
        rw [map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, MvPolynomial.rename_X]
        unfold tensorJets
        have hbij4 :
            ∏ r : Fin (unused canonMatching).card,
              MvPolynomial.rename (fun b => (r, b))
                (if r = c0 then (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ)
                  else if r = c1 then MvPolynomial.X j
                  else if r = c2 then MvPolynomial.X k else 1) =
            ∏ r : Fin 4,
              MvPolynomial.rename (fun b => (Fin.cast canonMatching_unused_card.symm r, b))
                (if r = 0 then (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ)
                  else if r = 1 then MvPolynomial.X j
                  else if r = 2 then MvPolynomial.X k else 1) := by
          refine Fintype.prod_equiv (finCongr canonMatching_unused_card) _ _ fun r => ?_
          have h0 : r = c0 ↔ finCongr canonMatching_unused_card r = 0 := by simp [c0, Fin.ext_iff]
          have h1 : r = c1 ↔ finCongr canonMatching_unused_card r = 1 := by simp [c1, Fin.ext_iff]
          have h2 : r = c2 ↔ finCongr canonMatching_unused_card r = 2 := by simp [c2, Fin.ext_iff]
          have hr : Fin.cast canonMatching_unused_card.symm (finCongr canonMatching_unused_card r) = r :=
            Fin.ext (by simp)
          simp only [h0, h1, h2]
          rw [hr]
        rw [hbij4, Fin.prod_univ_four]
        simp
      rw [hren]
      have hfl_eq : freeLetters canonMatching ((doubledPairing A).fields.letters da) =
          (doubledPairing A).fields.letters (da ∘ freeLabel canonMatching) := rfl
      rw [hfl_eq, realize_tensorJets_eq_orderedProduct (doubledPairing A)]
      have hord4 : ∀ (u : Fin (unused canonMatching).card → Alg (doubledPairing A).odd 3),
          orderedProduct u = u c0 * u c1 * u c2 * u c3 := by
        have hgen : ∀ (m : ℕ) (hm : m = 4) (u : Fin m → Alg (doubledPairing A).odd 3),
            orderedProduct u =
              u (Fin.cast hm.symm 0) * u (Fin.cast hm.symm 1) *
              u (Fin.cast hm.symm 2) * u (Fin.cast hm.symm 3) := by
          intro m hm; subst hm; intro u
          simp [orderedProduct, mul_assoc]
        exact hgen (unused canonMatching).card canonMatching_unused_card
      rw [hord4]
      have hc_ne : c1 ≠ c0 ∧ c2 ≠ c0 ∧ c2 ≠ c1 ∧ c3 ≠ c0 ∧ c3 ≠ c1 ∧ c3 ≠ c2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
          exact absurd (congrArg Fin.val h) (by decide)
      simp only [↓reduceIte, hc_ne.1, hc_ne.2.1, hc_ne.2.2.1, hc_ne.2.2.2.1, hc_ne.2.2.2.2.1,
        hc_ne.2.2.2.2.2, Function.comp_apply, c0, c1, c2, c3, canonMatching_freeLabel,
        polyDeriv_X, map_one, one_apply_eq_self]
      have hda0 : da (pos4 0 0) = .openF (q' 0).1 := rfl
      have hda1 : da (pos4 1 0) = .openF (q' 1).1 := rfl
      have hda2 : da (pos4 2 0) = .openF (q' 2).1 := rfl
      have hda3 : da (pos4 3 0) = .openF (q' 3).1 := rfl
      rw [hda0, hda1, hda2, hda3]
      have hproj_alg : ∀ z : Alg (doubledPairing A).odd 3,
          projDoubledAlg A z = algToIn (bcovOdd A) 3 (projDoubledAlgHom A z) := by
        intro z
        let z' : Alg (doubledOdd A) 3 := z
        change (totalsOp (bcovOdd A) 3).mkQ (bcovProjOp A (remove (doubledOdd A) 3 z')) =
          (totalsOp (bcovOdd A) 3).mkQ (remove (bcovOdd A) 3 (bcovProjAlg A z'))
        congr 1; apply Subtype.ext
        change bcovProjAlg A (remove (doubledOdd A) 3 z').val =
          (remove (bcovOdd A) 3 (bcovProjAlg A z')).val
        rw [remove_val, remove_val, map_sub, AlgHom.commutes, bcovProjAlg_constant]
      have hpd : ∀ (a : Fin 3) (z : Alg (doubledPairing A).odd 3),
          projDoubledAlgHom A ((derivatives (doubledPairing A).odd 3).D a z) =
            (derivatives (bcovOdd A) 3).D a (projDoubledAlgHom A z) :=
        fun a z => bcovProjAlg_deriv A a z
      have hpo : ∀ a : A.Index, projDoubledAlgHom A (jet (doubledPairing A).odd (.openF a) 0) =
          jet (bcovOdd A) (.openF a) 0 := fun a => by
        change bcovProjAlg A (jet (doubledOdd A) (.openF a) 0) = _
        simp [bcovProjAlg, lift_jet]
      rw [hproj_alg, map_mul (projDoubledAlgHom A), map_mul (projDoubledAlgHom A),
        map_mul (projDoubledAlgHom A), hpd, hpd, hpd, hpo, hpo, hpo, hpo]
      rfl
    unfold hcsWickTermIn
    rw [wickTerm_apply, one_pow, one_mul, wickFactor, hprod_eta, hsigns1, hdiag, one_mul,
      map_smul, hreal]
    rw [smul_smul, smul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1; ring

/-- **The bracket of four Chern–Simons vertices with one loop.** -/
theorem hcs_oneLoop_4gon_eq (K : ℕ) :
    let A := TracedSuperAlg.glSuper K
    (Nat.factorial 4 : ℂ)⁻¹ •
      ∑ q : Fin 4 → A.Index × A.Index × A.Index,
        (∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).1 (q v).2.1 (q v).2.2) •
          ∑ p : Matching (JetWord.owner (fun v : Fin 4 => hcsWord A (q v))) with
              loops 4 p.val.card = 1,
            (trivialPairing (bcovOdd A) 3 0).realizeClass
              (labels (fun v : Fin 4 => hcsWord A (q v)) ∘ freeLabel p)
              (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A)
                (labels (fun v : Fin 4 => hcsWord A (q v))) p
                (tensorJets (jets (fun v : Fin 4 => hcsWord A (q v)))))) =
      -(8 : ℂ)⁻¹ • openOneLoop4GonAnomaly K := by
  intro A
  simp_rw [hcs_reidx_sum_eq A]
  -- Split into the 3 cycle types `hcsCycSum A 2 + hcsCycSum A 3 + hcsCycSum A 1`.
  have hsplit3 :
      ∑ q : Fin 4 → A.Index × A.Index × A.Index,
        (∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).1 (q v).2.1 (q v).2.2) •
          ∑ p : Matching w4 with p.val.card = 4, hcsPhysTerm A (hcsQLab A q) p =
      hcsCycSum A 2 + hcsCycSum A 3 + hcsCycSum A 1 := by
    unfold hcsCycSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← smul_add, ← smul_add]
    refine congrArg ((∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).1 (q v).2.1 (q v).2.2) • ·) ?_
    have hfilter :
        ∑ p : Matching w4 with p.val.card = 4, hcsPhysTerm A (hcsQLab A q) p =
        ∑ p : Matching w4 with p.val.card = 4 ∧ (graph p).Laman 3 0,
          hcsWickTermIn A (hcsQLab A q) p := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hc : p.val.card = 4
      · rw [ite_eq_left hc, hcsPhysTerm_eq_wickTermIn A (hcsQLab A q) p hc]
        by_cases hL : (graph p).Laman 3 0
        · rw [ite_eq_left ⟨hc, hL⟩]
        · rw [ite_eq_right (fun h => hL h.2)]
          unfold hcsWickTermIn
          rw [wickTerm_apply]
          have happ0 : applyI (graph p) 0 (freeOwner p) (arrange p (1 : Jets (Fin 12) 3)) = 0 := by
            have hgc : ∀ (m : ℕ) (hm : m = 4) (G : Graph 4 m), ¬G.Laman 3 0 →
                ∀ (r : Fin (unused p).card → Fin 4) (P : Jets (Letter m (Fin (unused p).card)) 3),
                  applyI G 0 r P = 0 := by
              intro m hm; subst hm; intro G hGl r P; simp [applyI, hGl]
            exact hgc p.val.card hc (graph p) hL (freeOwner p) (arrange p (1 : Jets (Fin 12) 3))
          rw [happ0, map_zero, smul_zero, mul_zero, map_zero]
      · simp [hc]
    rw [hfilter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.val.card = 4 ∧ (graph p).Laman 3 0
    · rw [ite_eq_left h]
      rcases laman_matching_cycleType_partition p h.1 h.2 with ⟨h2, h3, h1⟩ | ⟨h2, h3, h1⟩ | ⟨h2, h3, h1⟩
      · simp [h2, h3, h1]
      · simp [h2, h3, h1]
      · simp [h2, h3, h1]
    · have h2 : ¬isCycleType p 2 := fun hc => h ⟨hc.1, hc.2.1⟩
      have h3 : ¬isCycleType p 3 := fun hc => h ⟨hc.1, hc.2.1⟩
      have h1 : ¬isCycleType p 1 := fun hc => h ⟨hc.1, hc.2.1⟩
      simp [h, h2, h3, h1]
  have hcyc3 : hcsCycSum A 3 = hcsCycSum A 2 := by
    simpa using hcsCycSum_perm A (Equiv.swap 2 3) (by decide)
  have hcyc1 : hcsCycSum A 1 = hcsCycSum A 2 := by
    simpa using hcsCycSum_perm A (Equiv.swap 1 2) (by decide)
  rw [hsplit3, hcyc3, hcyc1]
  have h3cyc : hcsCycSum A 2 + hcsCycSum A 2 + hcsCycSum A 2 = (3 : ℂ) • hcsCycSum A 2 := by
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num]; simp [add_smul]
  rw [h3cyc, smul_smul]
  -- The first type of cycles, by `intraPerm τ` and the value of `canonMatching`.
  have hcyc2_eq : hcsCycSum A 2 = -(openOneLoop4GonAnomaly K) := by
    unfold hcsCycSum
    have hreidx_p : ∀ q : Fin 4 → A.Index × A.Index × A.Index,
        ∑ p : Matching w4 with isCycleType p 2, hcsWickTermIn A (hcsQLab A q) p =
        ∑ τ : Fin 4 → Equiv.Perm (Fin 3),
          (∏ v : Fin 4, localSign3 A (fun r => hcsQLab A q (pos4 v (τ v r))) (τ v)) •
            hcsWickTermIn A (hcsQLab A q ∘ intraPerm τ) canonMatching := by
      intro q
      have hbij :
          ∑ p : Matching w4 with isCycleType p 2, hcsWickTermIn A (hcsQLab A q) p =
          ∑ τ : Fin 4 → Equiv.Perm (Fin 3),
            hcsWickTermIn A (hcsQLab A q) ((intraPerm_reindex τ).move canonMatching) := by
        symm
        refine Finset.sum_bij (fun τ _ => (intraPerm_reindex τ).move canonMatching)
          (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (cycleType2_bijective_intraPerm _).mpr ⟨τ, rfl, fun τ' h' => intraPerm_move_injective h'⟩⟩)
          (fun _ _ _ _ h => intraPerm_move_injective h)
          (fun p hp => by
            obtain ⟨τ, hτ, _⟩ := (cycleType2_bijective_intraPerm p).mp (Finset.mem_filter.mp hp).2
            exact ⟨τ, Finset.mem_univ _, hτ⟩)
          (fun _ _ => rfl)
      rw [hbij]
      refine Finset.sum_congr rfl fun τ _ => ?_
      let a0 : Fin 12 → A.Index := hcsQLab A q ∘ intraPerm τ
      let da0 : Fin 12 → DoubledField A := fun i => .openF (a0 i)
      let da : Fin 12 → DoubledField A := fun i => .openF (hcsQLab A q i)
      have hda : da = da0 ∘ (intraPerm τ).symm := by
        funext i; simp [da, da0, a0]
      have hterm := (intraPerm_reindex τ).term canonMatching
        (s := oddPlaces (doubledOdd A) da0) (η := (doubledPairing A).fields.coeff da0)
        (η' := (doubledPairing A).fields.coeff da)
        (L := (doubledPairing A).fields.letters da0)
        (L' := (doubledPairing A).fields.letters da)
        bcov_dim_pos ((doubledPairing A).fields.pair_parity da0)
        (by rw [hda]; exact (doubledPairing A).fields.transports da0 (doubledPairing_compatible A) (intraPerm τ))
        ((doubledPairing A).fields.super_letters da0)
        (fun i => by rw [hda]; simp [Fields.letters])
        (1 : Alg (doubledOdd A) 3) (1 : Jets (Fin 12) 3)
      have hodd_map : (oddPlaces (doubledOdd A) da0).map (intraPerm τ).toEmbedding =
          oddPlaces (doubledOdd A) da := by
        rw [hda]; ext i; simp [oddPlaces]
      rw [map_one, hodd_map] at hterm
      have hstep : hcsWickTermIn A (hcsQLab A q) ((intraPerm_reindex τ).move canonMatching) =
          withinSign (oddPlaces (doubledOdd A) da0) w4 (intraPerm τ) •
            hcsWickTermIn A a0 canonMatching := by
        have hc := congrArg (projDoubledAlg A) hterm
        rw [map_smul] at hc
        exact hc
      rw [hstep, withinSign_intraPerm A a0 τ]
      congr 1
    simp_rw [hreidx_p, Finset.smul_sum]
    rw [Finset.sum_comm]
    let permQ (τ : Fin 4 → Equiv.Perm (Fin 3)) :
        (Fin 4 → A.Index × A.Index × A.Index) ≃ (Fin 4 → A.Index × A.Index × A.Index) :=
      { toFun := fun q v =>
          let f : Fin 3 → A.Index := ![((q v).1), ((q v).2.1), ((q v).2.2)]
          (f (τ v 0), f (τ v 1), f (τ v 2))
        invFun := fun q' v =>
          let f : Fin 3 → A.Index := ![((q' v).1), ((q' v).2.1), ((q' v).2.2)]
          (f ((τ v).symm 0), f ((τ v).symm 1), f ((τ v).symm 2))
        left_inv := fun q => by
          funext v; dsimp only
          have hvec : ∀ (f : Fin 3 → A.Index) (x : Fin 3), ![f 0, f 1, f 2] x = f x :=
            fun f x => by fin_cases x <;> rfl
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
          · rw [hvec (fun r => ![(q v).1, (q v).2.1, (q v).2.2] (τ v r)), Equiv.apply_symm_apply]; rfl
          · rw [hvec (fun r => ![(q v).1, (q v).2.1, (q v).2.2] (τ v r)), Equiv.apply_symm_apply]; rfl
          · rw [hvec (fun r => ![(q v).1, (q v).2.1, (q v).2.2] (τ v r)), Equiv.apply_symm_apply]; rfl
        right_inv := fun q' => by
          funext v; dsimp only
          have hvec : ∀ (f : Fin 3 → A.Index) (x : Fin 3), ![f 0, f 1, f 2] x = f x :=
            fun f x => by fin_cases x <;> rfl
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
          · rw [hvec (fun r => ![(q' v).1, (q' v).2.1, (q' v).2.2] ((τ v).symm r)), Equiv.symm_apply_apply]; rfl
          · rw [hvec (fun r => ![(q' v).1, (q' v).2.1, (q' v).2.2] ((τ v).symm r)), Equiv.symm_apply_apply]; rfl
          · rw [hvec (fun r => ![(q' v).1, (q' v).2.1, (q' v).2.2] ((τ v).symm r)), Equiv.symm_apply_apply]; rfl }
    have hreidx_q : ∀ τ : Fin 4 → Equiv.Perm (Fin 3),
        ∑ q : Fin 4 → A.Index × A.Index × A.Index,
          (∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).1 (q v).2.1 (q v).2.2) •
            ((∏ v : Fin 4, localSign3 A (fun r => hcsQLab A q (pos4 v (τ v r))) (τ v)) •
              hcsWickTermIn A (hcsQLab A q ∘ intraPerm τ) canonMatching) =
        ∑ q' : Fin 4 → A.Index × A.Index × A.Index,
          (∏ v : Fin 4, (3 : ℂ)⁻¹ *
            (localSign3 A ![(q' v).1, (q' v).2.1, (q' v).2.2] (τ v) *
              superCubic A (![(q' v).1, (q' v).2.1, (q' v).2.2] ((τ v).symm 0))
                (![(q' v).1, (q' v).2.1, (q' v).2.2] ((τ v).symm 1))
                (![(q' v).1, (q' v).2.1, (q' v).2.2] ((τ v).symm 2)))) •
            hcsWickTermIn A (hcsQLab A q') canonMatching := by
      intro τ
      rw [← Equiv.sum_comp (permQ τ).symm]
      refine Finset.sum_congr rfl fun q' _ => ?_
      have hqlab_vec : ∀ (q : Fin 4 → A.Index × A.Index × A.Index) (v : Fin 4) (r : Fin 3),
          hcsQLab A q (pos4 v r) = ![(q v).1, (q v).2.1, (q v).2.2] r := by
        intro q v r; fin_cases r <;> simp [hcsQLab]
      have hloc_eq : ∀ v : Fin 4,
          (fun r : Fin 3 => hcsQLab A ((permQ τ).symm q') (pos4 v (τ v r))) =
            ![(q' v).1, (q' v).2.1, (q' v).2.2] := by
        intro v; funext r
        rw [hqlab_vec]
        dsimp only [permQ, Equiv.symm_mk, Equiv.coe_fn_mk]
        have hvec : ∀ (f : Fin 3 → A.Index) (x : Fin 3), ![f 0, f 1, f 2] x = f x :=
          fun f x => by fin_cases x <;> rfl
        rw [hvec (fun s => ![(q' v).1, (q' v).2.1, (q' v).2.2] ((τ v).symm s)), Equiv.symm_apply_apply]
      have hlab_eq : hcsQLab A ((permQ τ).symm q') ∘ intraPerm τ = hcsQLab A q' := by
        funext i
        have hi : intraPerm τ i = pos4 (w4 i) (τ (w4 i) (slotOf i)) := rfl
        rw [Function.comp_apply, hi, congrFun (hloc_eq (w4 i)) (slotOf i),
          ← hqlab_vec q' (w4 i) (slotOf i), pos4_w4_slotOf]
      rw [hlab_eq, smul_smul, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [hloc_eq v]
      dsimp only [permQ, Equiv.symm_mk, Equiv.coe_fn_mk]
      ring
    simp_rw [hreidx_q]
    rw [Finset.sum_comm]
    have hsum_τ : ∀ q' : Fin 4 → A.Index × A.Index × A.Index,
        ∑ τ : Fin 4 → Equiv.Perm (Fin 3),
          (∏ v : Fin 4, (3 : ℂ)⁻¹ *
            (localSign3 A ![(q' v).1, (q' v).2.1, (q' v).2.2] (τ v) *
              superCubic A (![(q' v).1, (q' v).2.1, (q' v).2.2] ((τ v).symm 0))
                (![(q' v).1, (q' v).2.1, (q' v).2.2] ((τ v).symm 1))
                (![(q' v).1, (q' v).2.1, (q' v).2.2] ((τ v).symm 2)))) •
            hcsWickTermIn A (hcsQLab A q') canonMatching =
        (hcsVCoeff A (q' 0).1 (q' 0).2.1 (q' 0).2.2 * hcsVCoeff A (q' 1).1 (q' 1).2.1 (q' 1).2.2 *
         hcsVCoeff A (q' 2).1 (q' 2).2.1 (q' 2).2.2 * hcsVCoeff A (q' 3).1 (q' 3).2.1 (q' 3).2.2) •
          hcsWickTermIn A (hcsQLab A q') canonMatching := by
      intro q'
      rw [← Finset.sum_smul]
      congr 1
      rw [← Fintype.prod_sum (fun (v : Fin 4) (σ : Equiv.Perm (Fin 3)) =>
        (3 : ℂ)⁻¹ * (localSign3 A ![(q' v).1, (q' v).2.1, (q' v).2.2] σ *
          superCubic A (![(q' v).1, (q' v).2.1, (q' v).2.2] (σ.symm 0))
            (![(q' v).1, (q' v).2.1, (q' v).2.2] (σ.symm 1))
            (![(q' v).1, (q' v).2.1, (q' v).2.2] (σ.symm 2))))]
      rw [Fin.prod_univ_four]
      have hv_eq : ∀ v : Fin 4,
          ∑ σ : Equiv.Perm (Fin 3),
            (3 : ℂ)⁻¹ * (localSign3 A ![(q' v).1, (q' v).2.1, (q' v).2.2] σ *
              superCubic A (![(q' v).1, (q' v).2.1, (q' v).2.2] (σ.symm 0))
                (![(q' v).1, (q' v).2.1, (q' v).2.2] (σ.symm 1))
                (![(q' v).1, (q' v).2.1, (q' v).2.2] (σ.symm 2))) =
          hcsVCoeff A (q' v).1 (q' v).2.1 (q' v).2.2 := by
        intro v
        rw [← Finset.mul_sum, sum_perm_superCubic]
        dsimp only [hcsVCoeff]; ring
      rw [hv_eq 0, hv_eq 1, hv_eq 2, hv_eq 3]
    simp_rw [hsum_τ, hcs_canonMatching_eval A]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hsw1 : ∀ i : Fin 3,
        ∑ q' : Fin 4 → A.Index × A.Index × A.Index, ∑ j : Fin 3, ∑ k : Fin 3,
          leviCivita i j k •
            (hcsVCoeff A (q' 0).1 (q' 0).2.1 (q' 0).2.2 * hcsVCoeff A (q' 1).1 (q' 1).2.1 (q' 1).2.2 *
             hcsVCoeff A (q' 2).1 (q' 2).2.1 (q' 2).2.2 * hcsVCoeff A (q' 3).1 (q' 3).2.1 (q' 3).2.2 *
              A.invMetric (q' 0).2.1 (q' 1).2.2 * A.invMetric (q' 0).2.2 (q' 3).2.1 *
              A.invMetric (q' 1).2.1 (q' 2).2.2 * A.invMetric (q' 2).2.1 (q' 3).2.2) •
              algToIn (bcovOdd A) 3
                (derivA A i (q' 0).1 * derivA A j (q' 1).1 * derivA A k (q' 2).1 * fieldA A (q' 3).1) =
        ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
          algToIn (bcovOdd A) 3 (adjQuadTrace K (fieldA A) (derivA A k) (derivA A j) (derivA A i)) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.smul_sum]
      refine congrArg (leviCivita i j k • ·) ?_
      have hmap : ∑ q' : Fin 4 → A.Index × A.Index × A.Index,
          (hcsVCoeff A (q' 0).1 (q' 0).2.1 (q' 0).2.2 * hcsVCoeff A (q' 1).1 (q' 1).2.1 (q' 1).2.2 *
           hcsVCoeff A (q' 2).1 (q' 2).2.1 (q' 2).2.2 * hcsVCoeff A (q' 3).1 (q' 3).2.1 (q' 3).2.2 *
            A.invMetric (q' 0).2.1 (q' 1).2.2 * A.invMetric (q' 0).2.2 (q' 3).2.1 *
            A.invMetric (q' 1).2.1 (q' 2).2.2 * A.invMetric (q' 2).2.1 (q' 3).2.2) •
            algToIn (bcovOdd A) 3
              (derivA A i (q' 0).1 * derivA A j (q' 1).1 * derivA A k (q' 2).1 * fieldA A (q' 3).1) =
          algToIn (bcovOdd A) 3 (∑ q' : Fin 4 → A.Index × A.Index × A.Index,
            (hcsVCoeff A (q' 0).1 (q' 0).2.1 (q' 0).2.2 * hcsVCoeff A (q' 1).1 (q' 1).2.1 (q' 1).2.2 *
             hcsVCoeff A (q' 2).1 (q' 2).2.1 (q' 2).2.2 * hcsVCoeff A (q' 3).1 (q' 3).2.1 (q' 3).2.2 *
              A.invMetric (q' 0).2.1 (q' 1).2.2 * A.invMetric (q' 0).2.2 (q' 3).2.1 *
              A.invMetric (q' 1).2.1 (q' 2).2.2 * A.invMetric (q' 2).2.1 (q' 3).2.2) •
              (derivA A i (q' 0).1 * derivA A j (q' 1).1 * derivA A k (q' 2).1 * fieldA A (q' 3).1)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun q' _ => (map_smul _ _ _).symm
      rw [hmap]
      exact congrArg (algToIn (bcovOdd A) 3)
        (gl_fourVertex_contract_eq_adjQuadTrace K (derivA A i) (derivA A j) (derivA A k)
          (fieldA A) (derivA_homog A i) (derivA_homog A j) (derivA_homog A k) (fieldA_homog A))
    simp_rw [hsw1]
    unfold openOneLoop4GonAnomaly
    rw [← smul_neg]
    congr 1
    trans ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
      leviCivita i j k • algToIn (bcovOdd A) 3 (adjQuadTrace K (fieldA A) (derivA A k) (derivA A j) (derivA A i))
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    trans ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      leviCivita i j k • algToIn (bcovOdd A) 3 (adjQuadTrace K (fieldA A) (derivA A k) (derivA A j) (derivA A i))
    · exact Finset.sum_comm
    trans ∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3,
      leviCivita i j k • algToIn (bcovOdd A) 3 (adjQuadTrace K (fieldA A) (derivA A k) (derivA A j) (derivA A i))
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [leviCivita_swap_13, neg_smul]
  rw [hcyc2_eq, smul_neg]
  have hfrac : (Nat.factorial 4 : ℂ)⁻¹ * 3 = (8 : ℂ)⁻¹ := by norm_num [Nat.factorial]
  rw [hfrac, ← neg_smul]

end BCOV
end

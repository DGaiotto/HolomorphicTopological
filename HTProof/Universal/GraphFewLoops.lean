module

public import HTProof.Universal.GraphLoops
public import HTProof.Universal.GraphContract
public import HTProof.Universal.GraphLaman

/-!
# The number of vertices of a Laman graph, and the graphs with one loop

Layer U. A connected Laman graph with `b` loops in the dimension `d = H + T` has `2 + (d - 1) b` vertices
(`Graph.laman_vertex_eq_of_connected`).

For three holomorphic directions a graph with one loop has four vertices and four edges. Two of its edges have different pairs of ends
(`Graph.laman_oneLoop_no_parallel`), and each vertex belongs to two edges (`Graph.laman_oneLoop_deg_eq_two`).
-/

@[expose] public section
noncomputable section

namespace HTProof

open Graph

section Vertices

variable {n m H T k : ℕ}

/-- The relation between the numbers of vertices, edges and loops of a connected Laman graph. -/
theorem Graph.laman_vertex_eq_of_connected (G : Graph (n + 1) m) (hd : 0 < H + T)
    (hG : G.Connected) (hτ : G.tau H T Finset.univ = 0) :
    n = 1 + (H + T - 1) * Pairing.loops (n + 1) m := by
  have he : (G.edgeList Finset.univ).length = m := by simp [Graph.edgeList]
  have hge : n ≤ m := by
    have hb := Pairing.edge_bound G hG
    omega
  have hloop : Pairing.loops (n + 1) m = m - n := by
    unfold Pairing.loops
    omega
  rw [Graph.tau, he, Finset.card_univ, Fintype.card_fin] at hτ
  have hpos : 1 ≤ H + T := hd
  zify [hpos, hge] at hloop ⊢
  push_cast at hτ
  nlinarith

end Vertices

/-! ### Laman graphs with four vertices and four edges -/

section OneLoopLaman

variable {n m : ℕ}

/-- Two vertices are joined by at most one edge. -/
theorem Graph.laman_oneLoop_edgeSet_card (G : Graph 4 4) (hL : G.Laman 3 0)
    {S : Finset (Fin 4)} (hS : S.card = 2) : (G.edgeSet S).card ≤ 1 := by
  have htau := hL.2 S (by omega)
  rw [Graph.tau, ← Graph.edgeSet_card, hS] at htau
  omega

/-- Two different edges have different pairs of ends. -/
theorem Graph.laman_oneLoop_no_parallel (G : Graph 4 4) (hL : G.Laman 3 0) {e₁ e₂ : Fin 4}
    (hpair : ({G.src e₁, G.tgt e₁} : Finset (Fin 4)) = {G.src e₂, G.tgt e₂}) :
    e₁ = e₂ := by
  by_contra hne
  let S : Finset (Fin 4) := {G.src e₁, G.tgt e₁}
  have hScard : S.card = 2 := Finset.card_pair (G.src_ne_tgt e₁)
  have he1 : e₁ ∈ G.edgeSet S := by
    rw [Graph.mem_edgeSet]
    simp [S]
  have he2 : e₂ ∈ G.edgeSet S := by
    have h1 : G.src e₂ ∈ S := by dsimp only [S]; rw [hpair]; simp
    have h2 : G.tgt e₂ ∈ S := by dsimp only [S]; rw [hpair]; simp
    exact (G.mem_edgeSet S e₂).mpr ⟨h1, h2⟩
  have hge2 : 2 ≤ (G.edgeSet S).card := by
    have hsub : ({e₁, e₂} : Finset (Fin 4)) ⊆ G.edgeSet S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at hc
  have hle1 := G.laman_oneLoop_edgeSet_card hL hScard
  omega

/-- The edges at a vertex. -/
def Graph.incidentEdges (G : Graph n m) (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun e => G.src e = v ∨ G.tgt e = v

theorem Graph.incident_add_edgeSet_erase (G : Graph n m) (v : Fin n) :
    (G.incidentEdges v).card + (G.edgeSet (Finset.univ.erase v)).card = m := by
  have hdisj : Disjoint (G.incidentEdges v) (G.edgeSet (Finset.univ.erase v)) := by
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    simp only [Graph.incidentEdges, Graph.mem_edgeSet, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase] at he1 he2
    rcases he1 with h | h
    · exact he2.1.1 h
    · exact he2.2.1 h
  have hunion : G.incidentEdges v ∪ G.edgeSet (Finset.univ.erase v) = Finset.univ := by
    ext e
    simp only [Finset.mem_union, Graph.incidentEdges, Graph.mem_edgeSet, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase, and_true, iff_true]
    by_cases hs : G.src e = v
    · exact Or.inl (Or.inl hs)
    · by_cases ht : G.tgt e = v
      · exact Or.inl (Or.inr ht)
      · exact Or.inr ⟨hs, ht⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

theorem Graph.sum_incidentEdges (G : Graph n m) :
    ∑ v : Fin n, (G.incidentEdges v).card = 2 * m := by
  have hstep : ∀ e : Fin m,
      (Finset.univ.filter fun v : Fin n => G.src e = v ∨ G.tgt e = v).card = 2 := fun e => by
    have heq : (Finset.univ.filter fun v : Fin n => G.src e = v ∨ G.tgt e = v) =
        {G.src e, G.tgt e} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, eq_comm]
    rw [heq, Finset.card_pair (G.src_ne_tgt e)]
  have hdouble :
      ∑ v : Fin n, (G.incidentEdges v).card =
      ∑ e : Fin m, (Finset.univ.filter fun v : Fin n => G.src e = v ∨ G.tgt e = v).card := by
    simp only [Graph.incidentEdges, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hdouble]
  simp [hstep, mul_comm]

/-- Each vertex belongs to at least two edges. -/
theorem Graph.laman_oneLoop_deg_ge_two (G : Graph 4 4) (hL : G.Laman 3 0) (v : Fin 4) :
    2 ≤ (G.incidentEdges v).card := by
  have hcard : (Finset.univ.erase v : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have htau := hL.2 (Finset.univ.erase v) (by omega)
  rw [Graph.tau, ← Graph.edgeSet_card, hcard] at htau
  have hsum := G.incident_add_edgeSet_erase v
  omega

/-- **Each vertex belongs to two edges.** -/
theorem Graph.laman_oneLoop_deg_eq_two (G : Graph 4 4) (hL : G.Laman 3 0) (v : Fin 4) :
    (G.incidentEdges v).card = 2 := by
  have hge : ∀ u : Fin 4, 2 ≤ (G.incidentEdges u).card := G.laman_oneLoop_deg_ge_two hL
  have hsum : ∑ u : Fin 4, (G.incidentEdges u).card = 8 := by
    simpa using G.sum_incidentEdges
  have h0 := hge 0
  have h1 := hge 1
  have h2 := hge 2
  have h3 := hge 3
  have hexp : ∑ u : Fin 4, (G.incidentEdges u).card =
      (G.incidentEdges 0).card + (G.incidentEdges 1).card +
      (G.incidentEdges 2).card + (G.incidentEdges 3).card := by
    simp [Fin.sum_univ_four]
  rw [hexp] at hsum
  fin_cases v
  · change (G.incidentEdges 0).card = 2; omega
  · change (G.incidentEdges 1).card = 2; omega
  · change (G.incidentEdges 2).card = 2; omega
  · change (G.incidentEdges 3).card = 2; omega

/-- The other end of an edge. -/
def Graph.otherEnd (G : Graph n m) (v : Fin n) (e : Fin m) : Fin n :=
  if G.src e = v then G.tgt e else G.src e

theorem Graph.otherEnd_ne (G : Graph n m) {v : Fin n} {e : Fin m}
    (he : e ∈ G.incidentEdges v) : G.otherEnd v e ≠ v := by
  simp only [Graph.incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  unfold Graph.otherEnd
  split_ifs with hs
  · rw [← hs]; exact (G.src_ne_tgt e).symm
  · rcases he with h | h
    · exact (hs h).elim
    · rw [← h]; exact G.src_ne_tgt e

theorem Graph.endpoints_eq_pair (G : Graph n m) {v : Fin n} {e : Fin m}
    (he : e ∈ G.incidentEdges v) :
    ({G.src e, G.tgt e} : Finset (Fin n)) = {v, G.otherEnd v e} := by
  simp only [Graph.incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  unfold Graph.otherEnd
  split_ifs with hs
  · rw [hs]
  · rcases he with h | h
    · exact (hs h).elim
    · rw [h, Finset.pair_comm]

end OneLoopLaman

end HTProof
end

module

public import BCOV.MultiTrace

/-!
# Counting the edges of a Laman matching

Suppose that the graph of a matching satisfies the Laman condition in holomorphic dimension 3. Then
`2 E + 4 = 3 V` for its numbers `E` of pairs and `V` of vertices, and `2 E(S) + 4 ≤ 3 |S|` for the
number `E(S)` of pairs inside a set `S` of at least two vertices (`matching_laman`).

`level_bound` applies these relations to the vertices that carry a closed letter. For a given
function `b`, the level of a vertex `v` is `b v + closedAt w κ v`. Suppose that each vertex other
than `v₀` has `b v = 0` and no closed letter, or `b v = 1` and one closed letter, or level at least
3. Then the sum of all levels, minus twice the number of closed pairs, plus `n - 1`, exceeds the
level of `v₀`, unless `n = 1` and the vertex other than `v₀` has level 0, or has `b v = 1` and one
closed letter while no pair of the matching is open.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### The Laman condition for a matching -/

/-- The number `τ` of a set of vertices, in terms of the pairs of the matching inside it. -/
theorem tau_graph {l n : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w)
    (S : Finset (Fin (n + 1))) :
    (graph p).tau 3 0 S = 3 * (S.card : ℤ) -
      2 * ((p.val.filter fun e => w (ofLex e).1 ∈ S ∧ w (ofLex e).2 ∈ S).card : ℤ) - 4 := by
  have h : (p.val.filter fun e => w (ofLex e).1 ∈ S ∧ w (ofLex e).2 ∈ S).card =
      ((graph p).edgeSet S).card := by
    rw [← cut_inner_card S p]
    refine congrArg Finset.card (Finset.ext fun e => ?_)
    change _ ↔ e ∈ p.val.filter (internal w S)
    rw [Finset.mem_filter, Finset.mem_filter]
    rfl
  rw [Graph.tau, ← Graph.edgeSet_card, ← h]
  push_cast
  ring

/-- The Laman condition for the graph of a matching, as relations between numbers of pairs and
numbers of vertices. -/
theorem matching_laman :
  ∀ {l n : ℕ} (w : Fin l → Fin (n + 1)) (p : Matching w), (graph p).Laman 3 0 →
    2 * p.val.card + 4 = 3 * (n + 1) ∧
    ∀ S : Finset (Fin (n + 1)), 2 ≤ S.card →
      2 * (p.val.filter fun e => w (ofLex e).1 ∈ S ∧ w (ofLex e).2 ∈ S).card + 4 ≤ 3 * S.card := by
  intro l n w p hL
  refine ⟨?_, fun S hS => ?_⟩
  · have h := hL.1
    rw [tau_graph] at h
    simp only [Finset.mem_univ, and_self, Finset.filter_true, Finset.card_univ,
      Fintype.card_fin] at h
    push_cast at h
    omega
  · have h := hL.2 S hS
    rw [tau_graph] at h
    omega

/-! ### Pairs of closed letters -/

/-- Each pair of a matching is open or closed, according to its first letter. -/
theorem card_openEdges_add_card_closedEdges {l n : ℕ} {w : Fin l → Fin (n + 1)}
    (κ : Fin l → Kind) (p : Matching w) :
    (openEdges κ p).card + (closedEdges κ p).card = p.val.card :=
  Finset.card_filter_add_card_filter_not _

section

variable {l n : ℕ} {w : Fin l → Fin (n + 1)} {κ : Fin l → Kind} {p : Matching w}

/-- The vertex of a closed letter has a positive number of closed letters. -/
private theorem closedAt_ne_zero {i : Fin l} (h : κ i ≠ none) : closedAt w κ (w i) ≠ 0 :=
  Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, h⟩)

private theorem mem_closedEdges {e : Edge l} :
    e ∈ closedEdges κ p ↔ e ∈ p.val ∧ κ (ofLex e).1 ≠ none := Finset.mem_filter

/-- Both ends of a closed pair are closed letters. -/
private theorem closed_ends (hκ : Unmixed κ p) {e : Edge l} (he : e ∈ closedEdges κ p) :
    κ (ofLex e).1 ≠ none ∧ κ (ofLex e).2 ≠ none := by
  obtain ⟨h, h₁⟩ := mem_closedEdges.mp he
  exact ⟨h₁, fun h₂ => h₁ ((hκ e h).mpr h₂)⟩

/-- The vertex `v₀` together with the vertices that carry a closed letter. -/
private def closedVerts (w : Fin l → Fin (n + 1)) (κ : Fin l → Kind) (v₀ : Fin (n + 1)) :
    Finset (Fin (n + 1)) := insert v₀ ((Finset.univ.erase v₀).filter fun v => closedAt w κ v ≠ 0)

private theorem closedVerts_card (v₀ : Fin (n + 1)) :
    (closedVerts w κ v₀).card =
      ∑ v ∈ Finset.univ.erase v₀, (if closedAt w κ v ≠ 0 then 1 else 0) + 1 := by
  rw [closedVerts, Finset.card_insert_of_notMem, Finset.card_filter]
  exact fun h => Finset.notMem_erase v₀ _ (Finset.mem_filter.mp h).1

private theorem mem_closedVerts {v₀ v : Fin (n + 1)} (h : closedAt w κ v ≠ 0) :
    v ∈ closedVerts w κ v₀ := by
  by_cases hv : v = v₀
  · exact hv ▸ Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, h⟩)

/-- Both ends of a closed pair belong to these vertices. -/
private theorem closedEdges_subset (hκ : Unmixed κ p) (v₀ : Fin (n + 1)) :
    closedEdges κ p ⊆ p.val.filter fun e =>
      w (ofLex e).1 ∈ closedVerts w κ v₀ ∧ w (ofLex e).2 ∈ closedVerts w κ v₀ := by
  intro e he
  obtain ⟨h₁, h₂⟩ := closed_ends hκ he
  exact Finset.mem_filter.mpr ⟨(mem_closedEdges.mp he).1,
    mem_closedVerts (closedAt_ne_zero h₁), mem_closedVerts (closedAt_ne_zero h₂)⟩

/-- If only `v₀` can carry closed letters, there is no closed pair. -/
private theorem closedEdges_card_eq_zero (hκ : Unmixed κ p) (v₀ : Fin (n + 1))
    (h : (closedVerts w κ v₀).card < 2) : (closedEdges κ p).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨hp, h₁, h₂⟩ := Finset.mem_filter.mp (closedEdges_subset hκ v₀ he)
  exact absurd (Finset.one_lt_card.mpr ⟨_, h₁, _, h₂, p.prop.separate e hp⟩) (by omega)

/-- The end of a pair that lies away from `v₀`; the first one, if both do. -/
private def awayEnd (w : Fin l → Fin (n + 1)) (v₀ : Fin (n + 1)) (e : Edge l) : Fin l :=
  if w (ofLex e).1 = v₀ then (ofLex e).2 else (ofLex e).1

private theorem awayEnd_mem (v₀ : Fin (n + 1)) (e : Edge l) : awayEnd w v₀ e ∈ ends e := by
  unfold awayEnd ends
  split_ifs <;> simp

private theorem awayEnd_ne (v₀ : Fin (n + 1)) {e : Edge l} (he : e ∈ p.val) :
    w (awayEnd w v₀ e) ≠ v₀ := by
  unfold awayEnd
  split_ifs with h
  · exact fun h' => p.prop.separate e he (h.trans h'.symm)
  · exact h

/-- Each closed pair uses a closed letter away from `v₀`, and different pairs use different
letters. -/
private theorem closedEdges_card_le (hκ : Unmixed κ p) (v₀ : Fin (n + 1)) :
    (closedEdges κ p).card ≤ ∑ v ∈ Finset.univ.erase v₀, closedAt w κ v := by
  have h : (closedEdges κ p).card ≤
      (Finset.univ.filter fun i => w i ∈ Finset.univ.erase v₀ ∧ κ i ≠ none).card := by
    refine Finset.card_le_card_of_injOn (awayEnd w v₀) (fun e he => ?_) fun e he f hf hef => ?_
    · have hp := (mem_closedEdges.mp he).1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨awayEnd_ne v₀ hp, Finset.mem_univ _⟩, ?_⟩)
      obtain ⟨h₁, h₂⟩ := closed_ends hκ he
      unfold awayEnd
      split_ifs <;> assumption
    · by_contra hne
      refine Finset.disjoint_left.mp (p.prop.unique e (mem_closedEdges.mp he).1 f
        (mem_closedEdges.mp hf).1 hne) (awayEnd_mem (w := w) v₀ e) ?_
      rw [hef]
      exact awayEnd_mem v₀ f
  refine h.trans (le_of_eq ?_)
  rw [Finset.card_eq_sum_card_fiberwise (f := w) (t := Finset.univ.erase v₀)
    (fun i hi => (Finset.mem_filter.mp hi).2.1)]
  refine Finset.sum_congr rfl fun v hv => ?_
  unfold closedAt
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, h⟩, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨hv, h⟩, rfl⟩

end

/-! ### The level of a contraction -/

/-- If some vertex `u` other than `v₀` does not have `b u = 1` and one closed letter, then three
times the number of vertices other than `v₀` that carry a closed letter is less than the sum of the
levels of the vertices other than `v₀`, plus `n`. -/
private theorem three_mul_card_lt {l n : ℕ} {w : Fin l → Fin (n + 1)} {κ : Fin l → Kind}
    {b : Fin (n + 1) → ℕ} {v₀ : Fin (n + 1)}
    (hv : ∀ v, v ≠ v₀ → (b v = 0 ∧ closedAt w κ v = 0) ∨ (b v = 1 ∧ closedAt w κ v = 1) ∨
      3 ≤ b v + closedAt w κ v)
    {u : Fin (n + 1)} (hu : u ≠ v₀) (hu' : ¬(b u = 1 ∧ closedAt w κ u = 1)) :
    3 * ∑ v ∈ Finset.univ.erase v₀, (if closedAt w κ v ≠ 0 then 1 else 0) <
      ∑ v ∈ Finset.univ.erase v₀, (b v + closedAt w κ v) + n := by
  have hn : ∑ _v ∈ Finset.univ.erase v₀, 1 = n := by simp
  have h : ∑ v ∈ Finset.univ.erase v₀, 3 * (if closedAt w κ v ≠ 0 then 1 else 0) <
      ∑ v ∈ Finset.univ.erase v₀, (b v + closedAt w κ v + 1) := by
    refine Finset.sum_lt_sum (fun v h => ?_) ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩, ?_⟩
    · have := hv v (Finset.ne_of_mem_erase h)
      split_ifs <;> omega
    · have := hv u hu
      split_ifs <;> omega
  rwa [← Finset.mul_sum, Finset.sum_add_distrib, hn] at h

/-- The sum of the levels, minus twice the number of closed pairs, plus `n - 1`, exceeds the level
of `v₀`. For `n = 1` there are two exceptions: the other vertex has level 0, or it is a disk with
one closed letter and no pair is open. -/
theorem level_bound :
  ∀ {l n : ℕ} (w : Fin l → Fin (n + 1)) (p : Matching w) (κ : Fin l → Kind)
    (b : Fin (n + 1) → ℕ), (graph p).Laman 3 0 → Unmixed κ p →
    ∀ v₀, (∀ v, v ≠ v₀ → (b v = 0 ∧ closedAt w κ v = 0) ∨ (b v = 1 ∧ closedAt w κ v = 1) ∨
      3 ≤ b v + closedAt w κ v) →
    (n = 1 ∧ ∀ v, v ≠ v₀ → (b v = 0 ∧ closedAt w κ v = 0) ∨
      (b v = 1 ∧ closedAt w κ v = 1 ∧ (openEdges κ p).card = 0)) ∨
    b v₀ + closedAt w κ v₀ + 1 + 2 * (closedEdges κ p).card ≤
      ∑ v, (b v + closedAt w κ v) + (n - 1) := by
  intro l n w p κ b hL hκ v₀ hv
  obtain ⟨hE, hS⟩ := matching_laman w p hL
  have hoc := card_openEdges_add_card_closedEdges κ p
  have hsum := Finset.add_sum_erase Finset.univ (fun v => b v + closedAt w κ v)
    (Finset.mem_univ v₀)
  have hn : ∑ _v ∈ Finset.univ.erase v₀, 1 = n := by simp
  by_cases hall : ∀ v, v ≠ v₀ → b v = 1 ∧ closedAt w κ v = 1
  · -- each other vertex has one closed letter, so there are at most `n` closed pairs
    have h₁ : ∑ v ∈ Finset.univ.erase v₀, closedAt w κ v = n :=
      (Finset.sum_congr rfl fun v h => (hall v (Finset.ne_of_mem_erase h)).2).trans hn
    have h₂ : ∑ v ∈ Finset.univ.erase v₀, b v = n :=
      (Finset.sum_congr rfl fun v h => (hall v (Finset.ne_of_mem_erase h)).1).trans hn
    have h₃ := closedEdges_card_le hκ v₀
    rw [Finset.sum_add_distrib] at hsum
    by_cases h : n = 1 ∧ (openEdges κ p).card = 0
    · exact .inl ⟨h.1, fun v hv' => .inr ⟨(hall v hv').1, (hall v hv').2, h.2⟩⟩
    · right
      omega
  · push Not at hall
    obtain ⟨u, hu, hu'⟩ := hall
    have h₁ := three_mul_card_lt hv hu (fun h => hu' h.1 h.2)
    have h₂ := closedVerts_card (w := w) (κ := κ) v₀
    by_cases h₃ : 2 ≤ (closedVerts w κ v₀).card
    · -- the closed pairs lie inside a set of at least two vertices, so the Laman bound applies
      right
      have h₄ := hS _ h₃
      have h₅ := Finset.card_le_card (closedEdges_subset hκ v₀)
      omega
    · -- no vertex other than `v₀` carries a closed letter, so there is no closed pair
      have h₄ := closedEdges_card_eq_zero hκ v₀ (not_le.mp h₃)
      by_cases h₅ : ∀ v, v ≠ v₀ → b v = 0 ∧ closedAt w κ v = 0
      · by_cases h₆ : n = 1
        · exact .inl ⟨h₆, fun v hv' => .inl (h₅ v hv')⟩
        · right
          omega
      · right
        push Not at h₅
        obtain ⟨x, hx, hx'⟩ := h₅
        have h₆ := Finset.single_le_sum (f := fun v => b v + closedAt w κ v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
        have h₇ : 0 < b x + closedAt w κ x := by
          rcases Nat.eq_zero_or_pos (b x) with h | h
          · have := hx' h
            omega
          · omega
        omega

end BCOV
end

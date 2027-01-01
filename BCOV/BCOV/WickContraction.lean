module

public import BCOV.MultiTrace

/-!
# Contracting the pairs of a matching in an ordered product of letters

The factor `wickFactor` of a matching of the letters of an ordered product is the Koszul sign that compares the order of the letters
with the order in which the pairs of the matching come first, times the product of the scalar pairings of the edges. Here this number is obtained by
removing the pairs one after the other with left partial super-derivatives, the source letter of an
edge before its target letter.

The argument is for letters with arbitrary labels in `Alg odd H`. An ordered product may be
rearranged, up to the Koszul sign, so that the two letters of the first edge come first, then those
of the second edge, and so on, and the free letters last. In this order each contraction acts on the
two letters in front. If the marks are distinct, the partial derivative with respect to the letter
in front removes this letter and vanishes on all others.

`contract_matching` is the statement for `Alg odd H`, and `wick_contraction` is its special case for
the fields of the open-closed theory at rank `K`.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

namespace WickContraction

variable {ι : Type} {odd : ι → Bool} {H : ℕ}

/-! ### Products of letters along a list -/

section Letters

variable {α : Type} (a : α → ι) (q : α → Fin H → ℕ)

/-- The product, along a list, of the letters with labels `a` and marks `q`. -/
def letterProd (odd : ι → Bool) (u : List α) : Alg odd H :=
  (u.map fun x => jet odd (a x) (q x)).prod

theorem letterProd_cons (x : α) (u : List α) :
    letterProd a q odd (x :: u) = jet odd (a x) (q x) * letterProd a q odd u := by
  rw [letterProd, List.map_cons, List.prod_cons, letterProd]

/-- A partial derivative at a mark that does not occur kills a product of letters. -/
theorem diffJet_letterProd_eq_zero (i : ι) (m : Fin H → ℕ) (u : List α) (h : ∀ x ∈ u, q x ≠ m) :
    diffJet odd H i m (letterProd a q odd u) = 0 := by
  induction u with
  | nil => exact diffJet_one i m
  | cons x u ih =>
    rw [letterProd_cons, diffJet_mul, diffJet_jet,
      ite_eq_right fun hh => h x List.mem_cons_self hh.2, zero_mul, zero_add,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), mul_zero]

/-- A partial derivative at the mark of the letter in front removes this letter, if the mark does
not occur in the rest and the labels agree. -/
theorem diffJet_letterProd_cons (i : ι) (x : α) (u : List α) (h : ∀ y ∈ u, q y ≠ q x) :
    diffJet odd H i (q x) (letterProd a q odd (x :: u)) =
      if a x = i then letterProd a q odd u else 0 := by
  rw [letterProd_cons, diffJet_mul, diffJet_jet, diffJet_letterProd_eq_zero a q i _ u h, mul_zero,
    add_zero]
  by_cases hx : a x = i <;> simp [hx]

end Letters

/-- An ordered product of letters is their product along the list of all places. -/
theorem orderedProduct_eq_letterProd {l : ℕ} (a : Fin l → ι) (q : Fin l → Fin H → ℕ) :
    (orderedProduct fun i => jet odd (a i) (q i)) = letterProd a q odd (List.finRange l) :=
  orderedProduct_eq_list_prod _

/-! ### One contraction -/

/-- Contraction of the letter marked `s`, with label in `S`, with the letter marked `t`, with label
in `S'`. The letter marked `s` is removed first. -/
def contraction (odd : ι → Bool) (c : ι → ι → ℂ) (S S' : Finset ι) (s t : Fin H → ℕ) :
    Alg odd H →ₗ[ℂ] Alg odd H :=
  ∑ i ∈ S, ∑ j ∈ S', c i j • (diffJet odd H j t).comp (diffJet odd H i s)

/-- The contraction of the two letters in front removes them and gives the pairing of their
labels. -/
theorem contraction_letterProd {α : Type} (a : α → ι) (q : α → Fin H → ℕ) (c : ι → ι → ℂ)
    {S S' : Finset ι} {x y : α} {u : List α} (hx : a x ∈ S) (hy : a y ∈ S') (hxy : q y ≠ q x)
    (hxu : ∀ z ∈ u, q z ≠ q x) (hyu : ∀ z ∈ u, q z ≠ q y) :
    contraction odd c S S' (q x) (q y) (letterProd a q odd (x :: y :: u)) =
      c (a x) (a y) • letterProd a q odd u := by
  have h (i : ι) : diffJet odd H i (q x) (letterProd a q odd (x :: y :: u)) =
      if a x = i then letterProd a q odd (y :: u) else 0 :=
    diffJet_letterProd_cons a q i x (y :: u) (List.forall_mem_cons.mpr ⟨hxy, hxu⟩)
  simp only [contraction, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, h]
  rw [Finset.sum_eq_single_of_mem (a x) hx, Finset.sum_eq_single_of_mem (a y) hy]
  · rw [ite_eq_left rfl, diffJet_letterProd_cons a q _ y u hyu, ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_left rfl, diffJet_letterProd_cons a q _ y u hyu, ite_eq_right hj.symm, smul_zero]
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right hi.symm, map_zero, smul_zero]

/-! ### Operators applied one after the other -/

section Fold

variable {V E : Type} [AddCommMonoid V] [Module ℂ V] (T : E → V →ₗ[ℂ] V)

/-- Linear operators applied one after the other commute with scalars. -/
theorem foldl_smul (es : List E) (c : ℂ) (x : V) :
    es.foldl (fun x e => T e x) (c • x) = c • es.foldl (fun x e => T e x) x := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, List.foldl_cons, map_smul, ih]

/-- If each operator removes its own pair from the front of a list without repetitions, up to a
scalar, then the operators applied one after the other remove all pairs. -/
private theorem foldl_pairs {α : Type} (η : E → ℂ) (x y : E → α) (F : List α → V)
    (hT : ∀ e u, (x e :: y e :: u).Nodup → T e (F (x e :: y e :: u)) = η e • F u) (es : List E)
    (v : List α) (h : ((es.flatMap fun e => [x e, y e]) ++ v).Nodup) :
    es.foldl (fun z e => T e z) (F ((es.flatMap fun e => [x e, y e]) ++ v)) =
      (es.map η).prod • F v := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he : ((e :: es).flatMap fun e => [x e, y e]) ++ v =
        x e :: y e :: ((es.flatMap fun e => [x e, y e]) ++ v) := by simp
    rw [he] at h ⊢
    rw [List.foldl_cons, hT e _ h, foldl_smul, ih h.of_cons.of_cons, smul_smul, List.map_cons,
      List.prod_cons]

end Fold

/-! ### Rearranging a product of letters -/

/-- The sign of a list is 1 if every pair in it is in the right order. -/
private theorem koszulPairs_eq_one {k : ℕ} (b : Fin k → Fin k → ℂ) (u : List (Fin k))
    (h : u.Pairwise fun i j => b i j = 1) : koszulPairs b u = 1 := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.pairwise_cons] at h
    rw [koszulPairs, ih h.2, mul_one]
    refine List.prod_eq_one fun z hz => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    exact h.1 j hj

private theorem ne_of_grouped {l m : ℕ} {r : Fin l → Fin m} {i j : Fin l} (h : grouped r i j) :
    i ≠ j := by
  rintro rfl
  simp [grouped] at h

/-- A Koszul sign has square 1. -/
theorem signs_mul_self {l : ℕ} (s : Finset (Fin l)) (a b : Order l) :
    signs s a b * signs s a b = 1 := by
  nth_rw 2 [signs_symm]
  rw [signs_trans]
  simp [signs, Koszul.flip]

/-- A product of letters in the order of their places may be rearranged to the order of a list that
contains every place and is sorted for the grouped order of `r`. The sign is the Koszul sign of the
change of order. -/
theorem letterProd_reorder {l n m : ℕ} (a : Fin l → ι) (q : Fin l → Fin H → ℕ)
    {w : Fin l → Fin (n + 1)} (hw : Monotone w) (r : Fin l → Fin m) {u : List (Fin l)}
    (hu : u.Pairwise (grouped r)) (hm : ∀ i, i ∈ u) :
    letterProd a q odd (List.finRange l) =
      signs (oddPlaces odd a) (grouped w) (grouped r) • letterProd a q odd u := by
  set s := oddPlaces odd a with hs
  let f : Fin l → Alg odd H := fun i => jet odd (a i) (q i)
  let b : Fin l → Fin l → ℂ := fun i j => if grouped r j i ∧ i ∈ s ∧ j ∈ s then -1 else 1
  have hb (i j : Fin l) : b i j • (f i * f j) = b j i • (f j * f i) := by
    by_cases hij : i = j
    · rw [hij]
    · have hc : f i * f j = (if i ∈ s ∧ j ∈ s then (-1 : ℂ) else 1) • (f j * f i) := by
        simpa [f, hs, oddPlaces, exchange] using Operator.commute odd (a i) (a j) (q i) (q j)
      have hr : grouped r j i ↔ ¬grouped r i j := grouped_rev hij r
      rw [hc, smul_smul]
      congr 1
      by_cases h₁ : grouped r i j <;> by_cases h₂ : i ∈ s <;> by_cases h₃ : j ∈ s <;>
        simp [b, hr, h₁, h₂, h₃]
  have hp : (List.finRange l).Perm u :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange l) (hu.imp ne_of_grouped)).mpr
      fun i => by simp [hm]
  have hone : koszulPairs b u = 1 := koszulPairs_eq_one b u <| hu.imp fun {i j} hij => by
    simp [b, (grouped_rev (ne_of_grouped hij) r).not.mpr (not_not.mpr hij)]
  have hk : koszulPairs b (List.finRange l) = signs s (grouped w) (grouped r) := by
    rw [← List.ofFn_id, pairs_ofFn, signs, ← Finset.prod_subset (Finset.subset_univ s)
      fun i _ hi => Finset.prod_eq_one fun j _ => by simp [b, hi]]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Finset.prod_subset (Finset.subset_univ s) fun j _ hj => by simp [b, hj]]
    refine Finset.prod_congr rfl fun j hj => ?_
    by_cases hij : i < j
    · have h₁ := (grouped_mono hw i j).mpr hij
      have h₂ := grouped_rev hij.ne r
      by_cases h₃ : grouped r i j <;> simp [b, hij, hi, hj, h₁, h₂, h₃, Koszul.flip]
    · simp [hij]
  have h := perm_pairs f b hb hp
  rw [hone, one_smul, hk] at h
  change (List.map f (List.finRange l)).prod = _ • (List.map f u).prod
  rw [← h, smul_smul, signs_mul_self, one_smul]

/-! ### The packed order of a matching -/

section Packed

variable {l n : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w)

/-- The places of the letters after packing: the two ends of each edge, in the order of the edges,
followed by the free places in their order. -/
def packed : List (Fin l) :=
  ((List.finRange p.val.card).flatMap fun e => [(ofLex (label p e)).1, (ofLex (label p e)).2]) ++
    (List.finRange (unused p).card).map (freeLabel p)

/-- Every place occurs in the packed list. -/
theorem mem_packed (i : Fin l) : i ∈ packed p := by
  obtain ⟨x, rfl⟩ := (position_bijective p).surjective i
  rw [packed, List.mem_append]
  rcases x with e | e | r
  · exact .inl (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, by simp [position]⟩)
  · exact .inl (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, by simp [position]⟩)
  · exact .inr (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)

/-- The free places have the last rank. -/
theorem rankOf_freeLabel (r : Fin (unused p).card) : rankOf p (freeLabel p r) = Fin.last _ :=
  (Within.rank_last p _).mpr ((unused p).orderEmbOfFin_mem rfl r)

/-- The packed list is sorted for the grouped order of `rankOf p`. -/
theorem packed_pairwise : (packed p).Pairwise (grouped (rankOf p)) := by
  have hr (e : Fin p.val.card) (x : Fin l)
      (hx : x ∈ [(ofLex (label p e)).1, (ofLex (label p e)).2]) : rankOf p x = e.castSucc :=
    (rank_fibre p e x).mpr (by simpa [ends] using hx)
  rw [packed, List.pairwise_append, List.pairwise_flatMap, List.pairwise_map]
  refine ⟨⟨fun e _ => ?_, ?_⟩, ?_, ?_⟩
  · rw [List.pairwise_pair]
    exact .inr ⟨(hr e _ (by simp)).trans (hr e _ (by simp)).symm,
      p.prop.ordered _ (label_mem p e)⟩
  · refine (List.pairwise_lt_finRange _).imp fun {e e'} he x hx y hy => .inl ?_
    rw [hr e x hx, hr e' y hy]
    exact Fin.castSucc_lt_castSucc_iff.mpr he
  · refine (List.pairwise_lt_finRange _).imp fun {r r'} h =>
      .inr ⟨?_, (freeLabel p).strictMono h⟩
    rw [rankOf_freeLabel, rankOf_freeLabel]
  · intro x hx y hy
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy
    refine .inl ?_
    rw [hr e x he, rankOf_freeLabel]
    exact Fin.castSucc_lt_last e

/-- No place occurs twice in the packed list. -/
theorem packed_nodup : (packed p).Nodup := (packed_pairwise p).imp ne_of_grouped

/-! ### Removing the pairs of a matching -/

/-- Contract the pairs of a matching one after the other in an ordered product of letters with
distinct marks. Each contraction is summed over the labels of its two letters, which range over
finite sets `S i` that contain the labels `a i`. The result is `wickFactor` times the ordered
product of the free letters. The two letters of a pair may have different parities. -/
theorem contract_matching (hw : Monotone w) (c : ι → ι → ℂ) (S : Fin l → Finset ι) (a : Fin l → ι)
    (ha : ∀ i, a i ∈ S i) (q : Fin l → Fin H → ℕ) (hq : Function.Injective q) :
    (List.finRange p.val.card).foldl
        (fun x e => contraction odd c (S (ofLex (label p e)).1) (S (ofLex (label p e)).2)
          (q (ofLex (label p e)).1) (q (ofLex (label p e)).2) x)
        (orderedProduct fun i => jet odd (a i) (q i)) =
      wickFactor (oddPlaces odd a) (fun e => c (a (ofLex e).1) (a (ofLex e).2)) p •
        orderedProduct fun r => jet odd (a (freeLabel p r)) (q (freeLabel p r)) := by
  have hfree : (orderedProduct fun r => jet odd (a (freeLabel p r)) (q (freeLabel p r))) =
      letterProd a q odd ((List.finRange (unused p).card).map (freeLabel p)) := by
    refine (orderedProduct_eq_letterProd (a ∘ freeLabel p) (q ∘ freeLabel p)).trans ?_
    rw [letterProd, letterProd, List.map_map]
    rfl
  let T (e : Fin p.val.card) : Alg odd H →ₗ[ℂ] Alg odd H :=
    contraction odd c (S (ofLex (label p e)).1) (S (ofLex (label p e)).2)
      (q (ofLex (label p e)).1) (q (ofLex (label p e)).2)
  let η (e : Edge l) : ℂ := c (a (ofLex e).1) (a (ofLex e).2)
  have hT (e : Fin p.val.card) (u : List (Fin l))
      (hu : ((ofLex (label p e)).1 :: (ofLex (label p e)).2 :: u).Nodup) :
      T e (letterProd a q odd ((ofLex (label p e)).1 :: (ofLex (label p e)).2 :: u)) =
        η (label p e) • letterProd a q odd u := by
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hu
    exact contraction_letterProd a q c (ha _) (ha _) (hq.ne (Ne.symm hu.1.1))
      (fun z hz => hq.ne (ne_of_mem_of_not_mem hz hu.1.2))
      (fun z hz => hq.ne (ne_of_mem_of_not_mem hz hu.2.1))
  rw [orderedProduct_eq_letterProd, hfree,
    letterProd_reorder a q hw (rankOf p) (packed_pairwise p) (mem_packed p)]
  change (List.finRange p.val.card).foldl (fun x e => T e x) _ = _
  rw [foldl_smul, packed, foldl_pairs T (fun e => η (label p e)) _ _ _ hT _ _ (packed_nodup p),
    smul_smul, wickFactor, ← prod_labels, Fin.prod_univ_def]

end Packed

end WickContraction

/-- Removing the pairs of a matching one after the other from an ordered product of letters with
distinct marks gives `wickFactor` times the ordered product of the free letters, at every
rank `K`. -/
theorem wick_contraction :
  ∀ (K : ℕ) {l n : ℕ} (w : Fin l → Fin (n + 1)), Monotone w → ∀ (p : Matching w)
    (κ : Fin l → Kind) (q : Fin l → DIdx), Function.Injective q →
    ∀ a ∈ labellings K κ,
    contractAll K p κ q (orderedProduct fun i => jet (bcovOdd (glSuper K)) (a i) (q i)) =
      wickFactor (oddPlaces (bcovOdd (glSuper K)) a)
          (fun e => pairLab K (a (ofLex e).1) (a (ofLex e).2)) p •
        orderedProduct fun r => jet (bcovOdd (glSuper K)) (a (freeLabel p r)) (q (freeLabel p r)) :=
  fun K _ _ _ hw p κ q hq a ha =>
  WickContraction.contract_matching p hw (pairLab K) (fun i => labelSet K (κ i)) a
    (Fintype.mem_piFinset.mp ha) q hq

end BCOV
end

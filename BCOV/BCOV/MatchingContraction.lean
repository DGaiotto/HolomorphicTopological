module

public import BCOV.TraceContraction

/-!
# Contracting all edges of a connected matching

One contraction of a multi-trace monomial is zero or a multiple of a multi-trace monomial
(`edge_contraction`). `matching_contraction` deduces the same for all contractions of a matching
whose graph is connected, taken one after the other. It finds the letters that are left and the
numbers of open and closed letters and the ghost number of the result. It bounds the number of
traces and finds its parity.

The proof is an induction over the list of edges. A function on the vertices records which of them
are already identified by an edge, and all letters of a trace sit at identified vertices. The number
of traces grows by at most one in an open contraction and by at most two in a closed one. Both
bounds are lower by two when the contraction identifies two classes of vertices. At the end there is
one class, because the graph is connected.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### The numbers of a monomial, read off its letters -/

section Letters

variable {α : Type}

/-- A number attached to the factors that is a sum over their letters is, for a monomial, the sum
over all letters. -/
private theorem sum_fac {M : Type} [AddCommMonoid M] (F : Fac α → M) (φ : Kind → M)
    (h : ∀ f, F f = (f.letters.map fun x => φ x.1).sum) (L : Mono α) :
    (List.map F L).sum = (L.letters.map fun x => φ x.1).sum := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    have hl : Mono.letters (f :: L) = f.letters ++ Mono.letters L := rfl
    rw [List.map_cons, List.sum_cons, ih, hl, List.map_append, List.sum_append, h]

/-- The number of open letters depends on the list of letters only. -/
theorem Mono.nO_eq_sum (L : Mono α) :
    L.nO = (L.letters.map fun x => if x.1 = none then 1 else 0).sum := by
  refine sum_fac Fac.nO (fun k => if k = none then 1 else 0) (fun f => ?_) L
  cases f with
  | closed I k x => simp [Fac.nO, Fac.letters]
  | trace w => simp [Fac.nO, Fac.letters, Function.comp_def]

/-- The number of closed letters depends on the list of letters only. -/
theorem Mono.nC_eq_sum (L : Mono α) :
    L.nC = (L.letters.map fun x => if x.1 = none then 0 else 1).sum := by
  refine sum_fac Fac.nC (fun k => if k = none then 0 else 1) (fun f => ?_) L
  cases f with
  | closed I k x => simp [Fac.nC, Fac.letters]
  | trace w => simp [Fac.nC, Fac.letters, Function.comp_def]

/-- The ghost number is the sum of the ghost numbers of the letters. -/
theorem Mono.gh_eq_sum (L : Mono α) : L.gh = (L.letters.map fun x => kindGh x.1).sum := by
  refine sum_fac Fac.gh kindGh (fun f => ?_) L
  cases f with
  | closed I k x => simp [Fac.gh, Fac.letters, kindGh]
  | trace w => simp [Fac.gh, Fac.letters, Function.comp_def, kindGh]

end Letters

/-! ### Contracting a list of edges -/

section List

variable {l : ℕ}

/-- Contract the letters joined by the edges of a list, one edge after the other. -/
private def contractList (K : ℕ) (κ : Fin l → Kind) (q : Fin l → DIdx) (es : List (Edge l))
    (x : Alg (bcovOdd (glSuper K)) 3) : Alg (bcovOdd (glSuper K)) 3 :=
  es.foldl (fun x e => edgeOp K (κ (ofLex e).1) (κ (ofLex e).2) (q (ofLex e).1) (q (ofLex e).2) x) x

private theorem contractList_cons (K : ℕ) (κ : Fin l → Kind) (q : Fin l → DIdx) (e : Edge l)
    (es : List (Edge l)) (x : Alg (bcovOdd (glSuper K)) 3) :
    contractList K κ q (e :: es) x = contractList K κ q es
      (edgeOp K (κ (ofLex e).1) (κ (ofLex e).2) (q (ofLex e).1) (q (ofLex e).2) x) := rfl

private theorem contractList_smul (K : ℕ) (κ : Fin l → Kind) (q : Fin l → DIdx)
    (es : List (Edge l)) (z : ℂ) (x : Alg (bcovOdd (glSuper K)) 3) :
    contractList K κ q es (z • x) = z • contractList K κ q es x := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih => rw [contractList_cons, contractList_cons, map_smul, ih]

private theorem contractList_zero (K : ℕ) (κ : Fin l → Kind) (q : Fin l → DIdx)
    (es : List (Edge l)) : contractList K κ q es 0 = 0 := by
  have h := contractList_smul K κ q es 0 0
  rwa [zero_smul, zero_smul] at h

/-- The number of classes into which a function divides a finite type. -/
private def classes {V : Type} [Fintype V] (cls : V → V) : ℕ := (Finset.univ.image cls).card

private theorem classes_id (V : Type) [Fintype V] : classes (id : V → V) = Fintype.card V := by
  unfold classes
  rw [Finset.image_id, Finset.card_univ]

private theorem classes_le_one {V : Type} [Fintype V] {cls : V → V} (h : ∀ x y, cls x = cls y) :
    classes cls ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
  exact h x y

/-- Identifying two classes lowers the number of classes by at most one, and does not lower it if
they agree. -/
private theorem classes_le_mergeTo {V : Type} [Fintype V] (cls : V → V) (a b : V) :
    2 * classes cls ≤
      2 * classes (mergeTo (cls a) (cls b) ∘ cls) + if cls a = cls b then 0 else 2 := by
  by_cases h : cls a = cls b
  · have he : mergeTo (cls a) (cls b) ∘ cls = cls := by
      funext x
      change (if cls x = cls b then cls a else cls x) = cls x
      split_ifs with hx
      · rw [h, hx]
      · rfl
    rw [he, ite_eq_left h, add_zero]
  · rw [ite_eq_right h]
    have hs : Finset.univ.image cls ⊆
        insert (cls b) (Finset.univ.image (mergeTo (cls a) (cls b) ∘ cls)) := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      by_cases hx : cls x = cls b
      · rw [hx]
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, ?_⟩)
        change (if cls x = cls b then cls a else cls x) = cls x
        rw [ite_eq_right hx]
    have h₁ : classes cls ≤ classes (mergeTo (cls a) (cls b) ∘ cls) + 1 :=
      (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    omega

/-- The two letters joined by an edge. -/
private def edgeLetters (κ : Fin l → Kind) (e : Edge l) : List (Kind × Fin l) :=
  [(κ (ofLex e).1, (ofLex e).1), (κ (ofLex e).2, (ofLex e).2)]

/-- Contracting a list of edges with disjoint ends. The function `cls` records which vertices are
identified at the beginning. The function `cls'` identifies these and also the ends of each edge. -/
private theorem contractList_evalMono {V : Type} [Fintype V] (w : Fin l → V)
    (κ : Fin l → Kind) (es : List (Edge l)) :
    ∀ (L : Mono (Fin l)) (cls : V → V), L.marks.Nodup → L.Good → L.TracesIn (cls ∘ w) →
      (es.flatMap fun e => [(ofLex e).1, (ofLex e).2]).Nodup →
      (∀ e ∈ es, (κ (ofLex e).1, (ofLex e).1) ∈ L.letters ∧
        (κ (ofLex e).2, (ofLex e).2) ∈ L.letters) →
      (∀ (K : ℕ) (q : Fin l → DIdx), Function.Injective q →
        contractList K κ q es (evalMono K q L) = 0) ∨
      ∃ (z : ℂ) (L' : Mono (Fin l)),
        (∀ (K : ℕ) (q : Fin l → DIdx), Function.Injective q →
          contractList K κ q es (evalMono K q L) = z • evalMono K q L') ∧
        L'.Good ∧ L.letters.Perm (es.flatMap (edgeLetters κ) ++ L'.letters) ∧
        (∀ e ∈ es, κ (ofLex e).1 = none ↔ κ (ofLex e).2 = none) ∧
        Even (L'.nH + L.nH + (es.map fun e => if κ (ofLex e).1 = none then 1 else 0).sum) ∧
        ∃ cls' : V → V, (∀ x y, cls x = cls y → cls' x = cls' y) ∧
          (∀ e ∈ es, cls' (w (ofLex e).1) = cls' (w (ofLex e).2)) ∧
          L'.nH + 2 * classes cls ≤
            L.nH + (es.map fun e => if κ (ofLex e).1 = none then 1 else 2).sum +
              2 * classes cls' := by
  induction es with
  | nil =>
    intro L cls hn hg ht hd hm
    exact .inr ⟨1, L, fun K q hq => (one_smul ℂ _).symm, hg, List.Perm.refl _, by simp, by simp,
      cls, fun _ _ h => h, by simp, by simp⟩
  | cons e es ih =>
    intro L cls hn hg ht hd hm
    have hd₁ : ((ofLex e).1 :: (ofLex e).2 ::
      es.flatMap fun e => [(ofLex e).1, (ofLex e).2]).Nodup := hd
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hd₁
    obtain ⟨⟨hst, hs⟩, ht', hd'⟩ := hd₁
    obtain ⟨hms, hmt⟩ := hm e List.mem_cons_self
    rcases edge_contraction L hn hg _ _ _ _ hst hms hmt with
      h0 | ⟨z, L₁, hz, hg₁, hp, hκ, ⟨r, hr⟩, hc⟩
    · refine .inl fun K q hq => ?_
      rw [contractList_cons, h0 K q hq, contractList_zero]
    obtain ⟨ht₁, hH⟩ := hc (cls ∘ w) ht
    have hn₁ : L₁.marks.Nodup := by
      have h := (hp.map Prod.snd).nodup_iff.mp hn
      rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at h
      exact h.2.2
    have hrest (x : Kind × Fin l) (hx : x ∈ L.letters)
        (hx' : x.2 ∈ es.flatMap fun e => [(ofLex e).1, (ofLex e).2]) : x ∈ L₁.letters := by
      rcases List.mem_cons.mp (hp.mem_iff.mp hx) with rfl | h
      · exact absurd hx' hs
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd hx' ht'
      · exact h
    have hm₁ : ∀ e ∈ es, (κ (ofLex e).1, (ofLex e).1) ∈ L₁.letters ∧
        (κ (ofLex e).2, (ofLex e).2) ∈ L₁.letters := fun f hf =>
      ⟨hrest _ (hm f (List.mem_cons_of_mem _ hf)).1 (List.mem_flatMap.mpr ⟨f, hf, by simp⟩),
        hrest _ (hm f (List.mem_cons_of_mem _ hf)).2 (List.mem_flatMap.mpr ⟨f, hf, by simp⟩)⟩
    rcases ih L₁ (mergeTo (cls (w (ofLex e).1)) (cls (w (ofLex e).2)) ∘ cls) hn₁ hg₁ ht₁ hd' hm₁
      with h0 | ⟨z', L', hz', hg', hp', hκ', ⟨r', hr'⟩, cls', hcc, hce, hcount⟩
    · refine .inl fun K q hq => ?_
      rw [contractList_cons, hz K q hq, contractList_smul, h0 K q hq, smul_zero]
    refine .inr ⟨z * z', L', fun K q hq => ?_, hg', ?_, ?_, ⟨r + r' - L₁.nH, ?_⟩, cls', ?_, ?_, ?_⟩
    · rw [contractList_cons, hz K q hq, contractList_smul, hz' K q hq, smul_smul]
    · exact hp.trans ((hp'.cons _).cons _)
    · exact List.forall_mem_cons.mpr ⟨hκ, hκ'⟩
    · rw [List.map_cons, List.sum_cons]
      omega
    · exact fun x y h => hcc x y (congrArg (mergeTo _ _) h)
    · refine List.forall_mem_cons.mpr ⟨hcc _ _ ?_, hce⟩
      change (if cls (w (ofLex e).1) = cls (w (ofLex e).2) then cls (w (ofLex e).1)
          else cls (w (ofLex e).1)) =
        if cls (w (ofLex e).2) = cls (w (ofLex e).2) then cls (w (ofLex e).1)
          else cls (w (ofLex e).2)
      rw [ite_self, ite_eq_left rfl]
    · have h := classes_le_mergeTo cls (w (ofLex e).1) (w (ofLex e).2)
      rw [List.map_cons, List.sum_cons]
      change L₁.nH + (if cls (w (ofLex e).1) = cls (w (ofLex e).2) then 0 else 2) ≤ _ at hH
      omega

end List

/-! ### The list of edges of a matching -/

section Edges

variable {l n : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w)

/-- The edges of a matching, in their order. -/
private def edgeList : List (Edge l) := (List.finRange p.val.card).map (label p)

private theorem mem_edgeList {e : Edge l} : e ∈ edgeList p ↔ e ∈ p.val := by
  unfold edgeList
  rw [List.mem_map]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact label_mem p i
  · intro h
    obtain ⟨i, hi⟩ := label_surj p e h
    exact ⟨i, List.mem_finRange i, hi⟩

private theorem edgeList_nodup : (edgeList p).Nodup :=
  (List.nodup_finRange _).map (label p).injective

/-- A sum over the list of edges is a sum over the matching. -/
private theorem sum_edgeList {M : Type} [AddCommMonoid M] (f : Edge l → M) :
    ((edgeList p).map f).sum = ∑ e ∈ p.val, f e := by
  have h : (edgeList p).toFinset = p.val := by
    ext e
    rw [List.mem_toFinset, mem_edgeList]
  rw [← h, List.sum_toFinset f (edgeList_nodup p)]

/-- The ends of the edges of a matching are distinct. -/
private theorem ends_nodup :
    ((edgeList p).flatMap fun e => [(ofLex e).1, (ofLex e).2]).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro e he
    have h := (p.prop.ordered e ((mem_edgeList p).mp he)).ne
    simp [h]
  · refine (edgeList_nodup p).pairwise_of_forall_ne fun e he f hf hne => ?_
    have h := p.prop.unique e ((mem_edgeList p).mp he) f ((mem_edgeList p).mp hf) hne
    intro x hx hy
    have hx' : x ∈ ends e := by simpa [ends] using hx
    exact Finset.disjoint_left.mp h hx' (by simpa [ends] using hy)

private theorem mem_ends_edgeList {i : Fin l} :
    (i ∈ (edgeList p).flatMap fun e => [(ofLex e).1, (ofLex e).2]) ↔ ∃ e ∈ p.val, i ∈ ends e := by
  rw [List.mem_flatMap]
  refine exists_congr fun e => ?_
  rw [mem_edgeList]
  simp [ends]

/-- A function on the vertices of a connected graph that agrees at the ends of each edge is
constant. -/
private theorem const_of_connected (hp : (graph p).Connected) {V : Type} (c : Fin (n + 1) → V)
    (h : ∀ e ∈ p.val, c (w (ofLex e).1) = c (w (ofLex e).2)) (x y : Fin (n + 1)) : c x = c y := by
  induction hp x y with
  | refl => rfl
  | tail _ ha ih =>
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ha
    · exact ih.trans (h _ (label_mem p i))
    · exact ih.trans (h _ (label_mem p i)).symm

private theorem contractAll_eq (K : ℕ) (κ : Fin l → Kind) (q : Fin l → DIdx)
    (x : Alg (bcovOdd (glSuper K)) 3) :
    contractAll K p κ q x = contractList K κ q (edgeList p) x := by
  unfold contractAll contractList edgeList
  rw [List.foldl_map]

/-- The sum over the letters of a monomial is the sum over the remaining letters and over the ends
of the edges. -/
private theorem sum_letters {M : Type} [AddCommMonoid M] (φ : Kind → M) {κ : Fin l → Kind}
    {L L' : Mono (Fin l)}
    (h : L.letters.Perm ((edgeList p).flatMap (edgeLetters κ) ++ L'.letters)) :
    (L'.letters.map fun x => φ x.1).sum +
        ∑ e ∈ p.val, (φ (κ (ofLex e).1) + φ (κ (ofLex e).2)) =
      (L.letters.map fun x => φ x.1).sum := by
  have he (es : List (Edge l)) : ((es.flatMap (edgeLetters κ)).map fun x => φ x.1).sum =
      (es.map fun e => φ (κ (ofLex e).1) + φ (κ (ofLex e).2)).sum := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
      simp [edgeLetters]
  rw [(h.map _).sum_eq, List.map_append, List.sum_append, he, sum_edgeList, add_comm]

/-- The open edges count one and the closed edges two. -/
private theorem sum_open_closed (κ : Fin l → Kind) :
    (∑ e ∈ p.val, if κ (ofLex e).1 = none then 1 else 2) =
      (openEdges κ p).card + 2 * (closedEdges κ p).card := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
    mul_comm]
  rfl

/-- Every edge between open letters has two open ends, and every other edge has none. -/
private theorem sum_open_ends {κ : Fin l → Kind} (h : Unmixed κ p) :
    (∑ e ∈ p.val, ((if κ (ofLex e).1 = none then 1 else 0) +
      if κ (ofLex e).2 = none then 1 else 0)) = 2 * (openEdges κ p).card := by
  unfold openEdges
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hk : κ (ofLex e).1 = none
  · simp [hk, (h e he).mp hk]
  · have hk' : κ (ofLex e).2 ≠ none := fun h' => hk ((h e he).mpr h')
    simp [hk, hk']

/-- Every edge between closed letters has two closed ends, and every other edge has none. -/
private theorem sum_closed_ends {κ : Fin l → Kind} (h : Unmixed κ p) :
    (∑ e ∈ p.val, ((if κ (ofLex e).1 = none then 0 else 1) +
      if κ (ofLex e).2 = none then 0 else 1)) = 2 * (closedEdges κ p).card := by
  unfold closedEdges
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hk : κ (ofLex e).1 = none
  · simp [hk, (h e he).mp hk]
  · have hk' : κ (ofLex e).2 ≠ none := fun h' => hk ((h e he).mpr h')
    simp [hk, hk']

end Edges

/-! ### All contractions of a connected matching -/

/-- Contracting all pairs of a connected matching turns a multi-trace monomial, with the letters of
each trace at one vertex, into zero or a multiple of a multi-trace monomial in the unpaired letters.
The factor does not depend on the rank. Every open edge removes two open letters and every closed
edge two closed letters. The number of traces grows by at most one for every open edge and two for
every closed edge, less two for every vertex but one, and its parity changes with every open
edge. -/
theorem matching_contraction :
  ∀ {l n : ℕ} (w : Fin l → Fin (n + 1)) (p : Matching w) (κ : Fin l → Kind) (L : Mono (Fin l)),
    L.Marked κ → L.Good → L.TracesIn w → (graph p).Connected →
    (∀ (K : ℕ) (q : Fin l → DIdx), Function.Injective q →
      contractAll K p κ q (evalMono K q L) = 0) ∨
    ∃ (c : ℂ) (L' : Mono (Fin l)),
      (∀ (K : ℕ) (q : Fin l → DIdx), Function.Injective q →
        contractAll K p κ q (evalMono K q L) = c • evalMono K q L') ∧
      L'.Good ∧ L'.marks.Nodup ∧ (∀ i, i ∈ L'.marks ↔ i ∈ unused p) ∧
      (∀ x ∈ L'.letters, κ x.2 = x.1) ∧ Unmixed κ p ∧
      L'.nO + 2 * (openEdges κ p).card = L.nO ∧
      L'.nC + 2 * (closedEdges κ p).card = L.nC ∧
      L'.gh + ∑ e ∈ p.val, (kindGh (κ (ofLex e).1) + kindGh (κ (ofLex e).2)) = L.gh ∧
      L'.nH + 2 * n ≤ L.nH + (openEdges κ p).card + 2 * (closedEdges κ p).card ∧
      Even (L'.nH + L.nH + (openEdges κ p).card) := by
  intro l n w p κ L hL hg ht hp
  have hmem (i : Fin l) : (κ i, i) ∈ L.letters := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hL.all i)
    rw [hL.kind x hx]
    exact hx
  rcases contractList_evalMono w κ (edgeList p) L id hL.nodup hg ht (ends_nodup p)
      (fun e _ => ⟨hmem _, hmem _⟩) with h0 | ⟨z, L', hz, hg', hp', hκ, hev, cls, -, hce, hc⟩
  · exact .inl fun K q hq => (contractAll_eq p K κ q _).trans (h0 K q hq)
  have hu : Unmixed κ p := fun e he => hκ e ((mem_edgeList p).mpr he)
  have hm : L.marks.Perm
      (((edgeList p).flatMap fun e => [(ofLex e).1, (ofLex e).2]) ++ L'.marks) := by
    have h := hp'.map Prod.snd
    rw [List.map_append, List.map_flatMap] at h
    exact h
  have hn := hm.nodup_iff.mp hL.nodup
  rw [List.nodup_append'] at hn
  refine .inr ⟨z, L', fun K q hq => (contractAll_eq p K κ q _).trans (hz K q hq), hg', hn.2.1,
    fun i => ?_, fun x hx => hL.kind x (hp'.mem_iff.mpr (List.mem_append_right _ hx)), hu,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold unused
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
    constructor
    · intro hi e he hie
      exact hn.2.2 ((mem_ends_edgeList p).mpr ⟨e, he, hie⟩) hi
    · intro hi
      refine (List.mem_append.mp (hm.mem_iff.mp (hL.all i))).resolve_left fun h => ?_
      obtain ⟨e, he, hie⟩ := (mem_ends_edgeList p).mp h
      exact hi e he hie
  · rw [Mono.nO_eq_sum, Mono.nO_eq_sum, ← sum_open_ends p hu]
    exact sum_letters p (fun k => if k = none then 1 else 0) hp'
  · rw [Mono.nC_eq_sum, Mono.nC_eq_sum, ← sum_closed_ends p hu]
    exact sum_letters p (fun k => if k = none then 0 else 1) hp'
  · rw [Mono.gh_eq_sum, Mono.gh_eq_sum]
    exact sum_letters p kindGh hp'
  · have h₁ : classes cls ≤ 1 := classes_le_one
      (const_of_connected p hp cls fun e he => hce e ((mem_edgeList p).mpr he))
    rw [classes_id, Fintype.card_fin, sum_edgeList, sum_open_closed] at hc
    omega
  · rw [sum_edgeList, ← Finset.card_filter] at hev
    exact hev

end BCOV
end

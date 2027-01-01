module

public import BCOV.BracketTerm
public import BCOV.MonoCoeff
public import BCOV.MonoGrading

/-!
# Universal brackets of multi-trace monomials

The evaluations of a universal local functional at all ranks determine it: a functional has finitely
many open degrees, and in open degree `p` the evaluation at rank `p` is injective.

The bracket of a tuple of multi-trace monomials along a matching is computed at rank `K` by a sum
over the labellings of all letters. Mark the letters of the monomials by their places in the
concatenated word and take the product of the monomials, in order. This is one monomial, each of
whose traces has all its letters at a single vertex, and its coefficients are the products of the
coefficients of the factors. So `bracket_term`, which is about one marked monomial, gives for every
matching a universal local functional that computes the bracket at every rank.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Faithfulness of the evaluations -/

/-- A universal local functional is the sum of its projections to finitely many open degrees. -/
theorem exists_sum_univOpenDegProjIn (x : UnivIn) :
    ∃ s : Finset ℕ, ∑ p ∈ s, univOpenDegProjIn p x = x := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∑ p ∈ s, univOpenDegProj p y.val = y.val :=
    ⟨_, gradeProjAlg_sum_eq univOdd 0 univOpenDegWeight y.val⟩
  refine ⟨s, ?_⟩
  rw [mkQ_eq_algToUnivIn]
  simp only [univOpenDegProjIn_algToUnivIn]
  rw [← map_sum, hs]

/-- A universal local functional that vanishes at every rank is zero. -/
theorem eval_faithful : ∀ x : UnivIn, (∀ K, evalUnivIn K x = 0) → x = 0 := by
  intro x hx
  obtain ⟨s, hs⟩ := exists_sum_univOpenDegProjIn x
  rw [← hs]
  refine Finset.sum_eq_zero fun p _ => ?_
  refine lqt_in_injective p p le_rfl ((openDeg_openDeg p p x).trans (ite_eq_left rfl)) ?_
  rw [← evalUnivIn_univOpenDegProjIn, hx p, map_zero]

/-- The universal bracket of given monomials along a given matching is unique. -/
theorem isBracket_unique {n : ℕ} {M : Fin (n + 1) → Mono DIdx}
    {h : ∀ v, 0 < (M v).letters.length}
    {C : ∀ K v, (Fin (M v).letters.length → BCOVField (glSuper K)) → ℂ}
    {p : Matching (owner (kindWords M h))} {Z Z' : UnivIn}
    (hZ : IsBracket M h C p Z) (hZ' : IsBracket M h C p Z') : Z = Z' := by
  apply sub_eq_zero.mp
  apply eval_faithful
  intro K
  rw [map_sub, ← hZ K, ← hZ' K, sub_self]

/-! ### Monomials and their marks -/

section Marks

variable {α β : Type}

private theorem fac_eq_of_map_eq (f : α → β) {x y : Fac α} (h : x.map f = y.map f)
    (hm : x.letters.map Prod.snd = y.letters.map Prod.snd) : x = y := by
  cases x with
  | closed I k x =>
    cases y with
    | closed J m y =>
      simp only [Fac.map, Fac.closed.injEq] at h
      simp only [Fac.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
      rw [h.1, h.2.1, hm]
    | trace w => simp [Fac.map] at h
  | trace w =>
    cases y with
    | closed J m y => simp [Fac.map] at h
    | trace w' =>
      have hs : ∀ u : List α, (Fac.trace u).letters.map Prod.snd = u := fun u => by
        simp [Fac.letters, Function.comp_def]
      rw [hs, hs] at hm
      rw [hm]

/-- A monomial is determined by its marks and its image under a map of marks. -/
private theorem mono_eq_of_map_eq (f : α → β) : ∀ {L L' : Mono α}, L.map f = L'.map f →
    L.marks = L'.marks → L = L'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [Mono.map] at h
  | _ :: _, [], h, _ => by simp [Mono.map] at h
  | x :: L, y :: L', h, hm => by
    have h' : x.map f = y.map f ∧ Mono.map f L = Mono.map f L' := by
      simpa [Mono.map] using h
    have hs : ∀ (z : Fac α) (N : Mono α), Mono.marks (z :: N) =
        z.letters.map Prod.snd ++ Mono.marks N := fun z N => by
      simp [Mono.marks, Mono.letters]
    rw [hs, hs] at hm
    have hl : (x.letters.map Prod.snd).length = (y.letters.map Prod.snd).length := by
      have := congrArg (fun z => z.letters.length) h'.1
      simpa [Fac.letters_map] using this
    obtain ⟨h₁, h₂⟩ := List.append_inj hm hl
    rw [fac_eq_of_map_eq f h'.1 h₁, mono_eq_of_map_eq f h'.2 h₂]

end Marks

/-! ### Concatenation of words -/

section Concat

variable {ι : Type} {n H : ℕ} (x : Fin n → JetWord ι H)

private theorem place_owner (i : Fin (size x)) :
    place x (owner x i) (ofLex (index x i)).2 = i :=
  (index x).symm_apply_apply i

/-- The letters of a tuple of words, in order, are the letters of each word in turn. -/
theorem finRange_size_eq_flatMap :
    List.finRange (size x) =
      (List.finRange n).flatMap fun v => (List.finRange (x v).len).map (place x v) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_finRange _) ?_ ?_
  · rw [List.pairwise_flatMap]
    refine ⟨fun v _ => (List.pairwise_lt_finRange _).map _ fun _ _ h => place_strict x v h, ?_⟩
    refine (List.pairwise_lt_finRange _).imp fun {v v'} h a ha b hb => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j', _, rfl⟩ := List.mem_map.mp hb
    exact (index x).symm.strictMono (Sigma.Lex.left _ _ h)
  · intro i
    simp only [List.mem_finRange, List.mem_flatMap, List.mem_map, true_and, true_iff]
    exact ⟨_, _, place_owner x i⟩

/-- An ordered product over the letters of a tuple of words is the ordered product over the words
of the ordered products over their letters. -/
theorem orderedProduct_eq_place {A : Type} [Ring A] (f : Fin (size x) → A) :
    orderedProduct f = orderedProduct fun v => orderedProduct fun k => f (place x v k) := by
  rw [orderedProduct_eq_list_prod, finRange_size_eq_flatMap, orderedProduct_eq_list_prod,
    List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun v _ => ?_)
  rw [Function.comp_apply, orderedProduct_eq_list_prod, List.map_map]
  rfl

private theorem orderedProduct_smul_family {A : Type} [Ring A] [Algebra ℂ A] {l : ℕ}
    (c : Fin l → ℂ) (f : Fin l → A) :
    orderedProduct (fun i => c i • f i) = (∏ i, c i) • orderedProduct f := by
  induction l with
  | zero => simp [orderedProduct]
  | succ l ih =>
    rw [orderedProduct, ih, Fin.prod_univ_succ, orderedProduct, smul_mul_smul_comm]

end Concat

/-! ### Concatenation of monomials -/

section Total

variable {n : ℕ} (X : Fin n → JetWord Kind 3)

/-- The product of a tuple of monomials, marked by the letters of the concatenated words. -/
private def totalMono (L₀ : ∀ v, Mono (Fin (X v).len)) : Mono (Fin (size X)) :=
  (List.finRange n).flatMap fun v => (L₀ v).map (place X v)

variable {X} (L₀ : ∀ v, Mono (Fin (X v).len))

private theorem mem_totalMono {f : Fac (Fin (size X))} :
    f ∈ totalMono X L₀ ↔ ∃ v, ∃ g ∈ L₀ v, g.map (place X v) = f := by
  simp [totalMono, Mono.map]

private theorem totalMono_letters :
    (totalMono X L₀).letters =
      (List.finRange n).flatMap fun v => (L₀ v).letters.map (Prod.map id (place X v)) := by
  unfold totalMono Mono.letters
  rw [List.flatMap_assoc]
  exact congrArg (fun g => List.flatMap g (List.finRange n))
    (funext fun v => Mono.letters_map (place X v) (L₀ v))

private theorem totalMono_marks (hm : ∀ v, (L₀ v).marks = List.finRange (X v).len) :
    (totalMono X L₀).marks = List.finRange (size X) := by
  unfold Mono.marks
  rw [totalMono_letters, List.map_flatMap, finRange_size_eq_flatMap]
  refine congrArg (fun g => List.flatMap g (List.finRange n)) (funext fun v => ?_)
  rw [← hm v, Mono.marks, List.map_map, List.map_map]
  rfl

private theorem totalMono_marked (hm : ∀ v, (L₀ v).marks = List.finRange (X v).len)
    (hk : ∀ v, ∀ x ∈ (L₀ v).letters, (X v).label x.2 = x.1) :
    (totalMono X L₀).Marked (labels X) where
  nodup := by rw [totalMono_marks L₀ hm]; exact List.nodup_finRange _
  all i := by rw [totalMono_marks L₀ hm]; exact List.mem_finRange i
  kind x hx := by
    rw [totalMono_letters] at hx
    obtain ⟨v, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (labels_place X v y.2).trans (hk v y hy)

private theorem totalMono_good (hG : ∀ v, (L₀ v).Good) : (totalMono X L₀).Good := by
  intro f hf
  obtain ⟨v, g, hg, rfl⟩ := (mem_totalMono L₀).mp hf
  exact (Fac.good_map _ g).mpr (hG v g hg)

private theorem totalMono_tracesIn : (totalMono X L₀).TracesIn (owner X) := by
  intro w hw
  obtain ⟨v, g, _, hg⟩ := (mem_totalMono L₀).mp hw
  cases g with
  | closed I k x => simp [Fac.map] at hg
  | trace u =>
    simp only [Fac.map, Fac.trace.injEq] at hg
    subst hg
    have ho : ∀ x ∈ u.map (place X v), owner X x = v := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact owner_place X v j
    exact fun x hx y hy => (ho x hx).trans (ho y hy).symm

/-- A sum over the factors of a product of monomials, for a quantity that does not depend on the
marks. -/
private theorem totalMono_sum {A β : Type} [AddCommMonoid A] (F : ∀ {α : Type}, Fac α → A)
    (hF : ∀ {α γ : Type} (f : α → γ) (x : Fac α), F (x.map f) = F x)
    (g : ∀ v, Fin (X v).len → β) :
    (List.map F (totalMono X L₀)).sum = ∑ v, (List.map F ((L₀ v).map (g v))).sum := by
  have hs : ∀ (l : List (Fin n)) (r : Fin n → List (Fac (Fin (size X)))),
      ((l.flatMap r).map F).sum = (l.map fun v => ((r v).map F).sum).sum := by
    intro l r
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  unfold totalMono
  rw [hs, ← List.sum_ofFn, List.ofFn_eq_map]
  refine congrArg (fun r => (List.map r (List.finRange n)).sum) (funext fun v => ?_)
  unfold Mono.map
  rw [List.map_map, List.map_map]
  exact congrArg (fun r => (List.map r (L₀ v)).sum)
    (funext fun x => (hF (place X v) x).trans (hF (g v) x).symm)

private theorem evalMono_totalMono (K : ℕ) (q : Fin (size X) → DIdx) :
    evalMono K q (totalMono X L₀) =
      orderedProduct fun v => evalMono K (q ∘ place X v) (L₀ v) := by
  rw [orderedProduct_eq_list_prod]
  unfold totalMono
  rw [evalMono, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  exact congrArg (fun g => (List.map g (List.finRange n)).prod)
    (funext fun v => evalMono_map K (place X v) q (L₀ v))

variable (X)

/-- A labelling of all the letters of a tuple of words is a tuple of labellings of the letters of
each word. -/
private theorem sum_labellings {β : Type*} [AddCommMonoid β] (K : ℕ)
    (F : (∀ v, Fin (X v).len → BCOVField (glSuper K)) → β) :
    ∑ a ∈ labellings K (labels X), F (fun v k => a (place X v k)) =
      ∑ b ∈ Fintype.piFinset fun v => labellings K (X v).label, F b := by
  refine Finset.sum_nbij' (fun a v k => a (place X v k))
    (fun b i => b (owner X i) (ofLex (index X i)).2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine Fintype.mem_piFinset.mpr fun v => Fintype.mem_piFinset.mpr fun k => ?_
    have := Fintype.mem_piFinset.mp ha (place X v k)
    rwa [labels_place] at this
  · intro b hb
    refine Fintype.mem_piFinset.mpr fun i => ?_
    exact Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hb (owner X i)) (ofLex (index X i)).2
  · intro a _
    funext i
    exact congrArg a (place_owner X i)
  · intro b _
    funext v k
    exact congrArg (fun p : Places X => b (ofLex p).1 (ofLex p).2)
      ((index X).apply_symm_apply (toLex ⟨v, k⟩))
  · intro a _
    rfl

variable {X}

/-- The coefficients of a product of monomials are the products of their coefficients. -/
private theorem totalMono_isCoeff (K : ℕ)
    (C : ∀ v, (Fin (X v).len → BCOVField (glSuper K)) → ℂ)
    (hC : ∀ v, IsCoeff K (L₀ v) (X v).label (C v)) :
    IsCoeff K (totalMono X L₀) (labels X) (fun a => ∏ v, C v fun k => a (place X v k)) := by
  intro q
  have hr : ∑ a ∈ labellings K (labels X), (∏ v, C v fun k => a (place X v k)) •
        (orderedProduct fun i => jet (bcovOdd (glSuper K)) (a i) (q i)) =
      ∑ b ∈ Fintype.piFinset fun v => labellings K (X v).label, (∏ v, C v (b v)) •
        orderedProduct fun v => orderedProduct fun k =>
          jet (bcovOdd (glSuper K)) (b v k) (q (place X v k)) := by
    rw [← sum_labellings X K fun b => (∏ v, C v (b v)) •
        orderedProduct fun v => orderedProduct fun k =>
          jet (bcovOdd (glSuper K)) (b v k) (q (place X v k))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [orderedProduct_eq_place X]
  have hl : (fun v => evalMono K (q ∘ place X v) (L₀ v)) = fun v =>
      ∑ b ∈ labellings K (X v).label, C v b • orderedProduct fun k =>
        jet (bcovOdd (glSuper K)) (b k) (q (place X v k)) := funext fun v => hC v _
  rw [hr, evalMono_totalMono, hl, orderedProduct_finset_sum]
  simp_rw [orderedProduct_smul_family]
  exact Finset.sum_bij (fun α _ v => (α v).val)
    (fun α _ => Fintype.mem_piFinset.mpr fun v => (α v).prop)
    (fun α _ α' _ h => funext fun v => Subtype.ext (congrFun h v))
    (fun b hb => ⟨fun v => ⟨b v, Fintype.mem_piFinset.mp hb v⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ => rfl

end Total

/-! ### Universal brackets -/

/-- The marked monomial in the definition of the coefficients does not depend on the rank. -/
private theorem exists_marked {L : Mono DIdx}
    {C : ∀ K, (Fin L.letters.length → BCOVField (glSuper K)) → ℂ}
    (hC : ∀ K, IsMonoCoeff K L (C K)) :
    ∃ L₀ : Mono (Fin L.letters.length), L₀.marks = List.finRange _ ∧
      L₀.map (fun i => (L.letters.get i).2) = L ∧
      (∀ x ∈ L₀.letters, (L.letters.get x.2).1 = x.1) ∧
      ∀ K, IsCoeff K L₀ (fun i => (L.letters.get i).1) (C K) := by
  obtain ⟨L₀, hm, hmap, hk, _, _⟩ := hC 0
  refine ⟨L₀, hm, hmap, hk, fun K => ?_⟩
  obtain ⟨L₁, hm', hmap', _, hc, _⟩ := hC K
  rwa [mono_eq_of_map_eq _ (hmap.trans hmap'.symm) (hm.trans hm'.symm)]

/-- The contribution of a matching to the bracket of a tuple of monomials is a universal local
functional, of the type dictated by the edges of the matching. -/
theorem universal_bracket :
  ∀ {n : ℕ} (M : Fin (n + 1) → Mono DIdx) (h : ∀ v, 0 < (M v).letters.length),
    (∀ v, (M v).Good) →
    ∀ (C : ∀ K v, (Fin (M v).letters.length → BCOVField (glSuper K)) → ℂ),
    (∀ K v, IsMonoCoeff K (M v) (C K v)) →
    ∀ p : Matching (owner (kindWords M h)), ∃ Z : UnivIn, IsBracket M h C p Z ∧
      (Z = 0 ∨ ((graph p).Laman 3 0 ∧ Unmixed (labels (kindWords M h)) p ∧
        ∃ o c t : ℕ, o + 2 * (openEdges (labels (kindWords M h)) p).card = ∑ v, (M v).nO ∧
          c + 2 * (closedEdges (labels (kindWords M h)) p).card = ∑ v, (M v).nC ∧
          t + 2 * n ≤ ∑ v, (M v).nH + (openEdges (labels (kindWords M h)) p).card +
            2 * (closedEdges (labels (kindWords M h)) p).card ∧
          Even (t + ∑ v, (M v).nH + (openEdges (labels (kindWords M h)) p).card) ∧
          Z ∈ typeSpan o c t (∑ v, (M v).gh - 2 * p.val.card))) := by
  intro n M h hG C hC p
  choose L₀ hm hmap hk hc using fun v => exists_marked fun K => hC K v
  have hG₀ : ∀ v, (L₀ v).Good := fun v => (Mono.good_map _ (L₀ v)).mp ((hmap v).symm ▸ hG v)
  obtain ⟨Z, hZ, ht⟩ := bracket_term (owner (kindWords M h)) (monotone_owner (kindWords M h))
    (labels (kindWords M h)) (totalMono (kindWords M h) L₀)
    (totalMono_marked (X := kindWords M h) L₀ hm hk)
    (totalMono_good (X := kindWords M h) L₀ hG₀)
    (totalMono_tracesIn (X := kindWords M h) L₀)
    (fun K a => ∏ v, C K v fun k => a (place (kindWords M h) v k))
    (fun K => totalMono_isCoeff (X := kindWords M h) L₀ K (C K) fun v => hc v K)
    (fun i => ((M (owner (kindWords M h) i)).letters.get (ofLex (index (kindWords M h) i)).2).2) p
  refine ⟨Z, fun K => ?_, ?_⟩
  · rw [← hZ K]
    symm
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (sum_labellings (kindWords M h) K _)
    have ha : labels (fun v => monoWord K (M v) (h v) fun k => a (place (kindWords M h) v k)) = a :=
      funext fun i => congrArg a (place_owner (kindWords M h) i)
    exact congrArg (fun a' : Fin (size (kindWords M h)) → BCOVField (glSuper K) =>
      (∏ v, C K v fun k => a (place (kindWords M h) v k)) •
        (trivialPairing (bcovOdd (glSuper K)) 3 0).realizeClass (a' ∘ freeLabel p)
          (jetClass _ _ ((bcovEmbedding (glSuper K)).effOutputPoly (doubledPairing (glSuper K))
            a' p (tensorJets (jets (kindWords M h)))))) ha.symm
  · have hs : ∀ {A : Type} [AddCommMonoid A] (F : ∀ {α : Type}, Fac α → A),
        (∀ {α γ : Type} (f : α → γ) (x : Fac α), F (x.map f) = F x) →
        (List.map F (totalMono (kindWords M h) L₀)).sum = ∑ v, (List.map F (M v)).sum := by
      intro A _ F hF
      refine (totalMono_sum (X := kindWords M h) L₀ F hF
        fun v i => ((M v).letters.get i).2).trans (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun N => (List.map F N).sum) (hmap v)
    have hO : (totalMono (kindWords M h) L₀).nO = ∑ v, (M v).nO := hs Fac.nO Fac.nO_map
    have hC' : (totalMono (kindWords M h) L₀).nC = ∑ v, (M v).nC := hs Fac.nC Fac.nC_map
    have hH : (totalMono (kindWords M h) L₀).nH = ∑ v, (M v).nH := hs Fac.nH Fac.nH_map
    have hg : (totalMono (kindWords M h) L₀).gh = ∑ v, (M v).gh := hs Fac.gh Fac.gh_map
    rwa [hO, hC', hH, hg] at ht

/-- The chosen contribution of a matching to the universal bracket computes the bracket at every
rank, and has the type dictated by the edges of the matching. -/
theorem bracketAt_spec :
  ∀ {n : ℕ} (M : Fin (n + 1) → Mono DIdx) (h : ∀ v, 0 < (M v).letters.length),
    (∀ v, (M v).Good) → ∀ p : Matching (owner (kindWords M h)),
    IsBracket M h (fun K v => monoCoeff K (M v)) p (bracketAt M h p) ∧
      (bracketAt M h p = 0 ∨ ((graph p).Laman 3 0 ∧ Unmixed (labels (kindWords M h)) p ∧
        ∃ o c t : ℕ, o + 2 * (openEdges (labels (kindWords M h)) p).card = ∑ v, (M v).nO ∧
          c + 2 * (closedEdges (labels (kindWords M h)) p).card = ∑ v, (M v).nC ∧
          t + 2 * n ≤ ∑ v, (M v).nH + (openEdges (labels (kindWords M h)) p).card +
            2 * (closedEdges (labels (kindWords M h)) p).card ∧
          Even (t + ∑ v, (M v).nH + (openEdges (labels (kindWords M h)) p).card) ∧
          bracketAt M h p ∈ typeSpan o c t (∑ v, (M v).gh - 2 * p.val.card))) := by
  intro n M h hG p
  obtain ⟨Z, hZ, ht⟩ := universal_bracket M h hG (fun K v => monoCoeff K (M v))
    (fun K v => monoCoeff_spec K (M v) (hG v)) p
  have hex : ∃ Z, IsBracket M h (fun K v => monoCoeff K (M v)) p Z := ⟨Z, hZ⟩
  have he : bracketAt M h p = Z :=
    (dite_eq_left hex : bracketAt M h p = Classical.choose hex).trans
      (isBracket_unique (Classical.choose_spec hex) hZ)
  rw [he]
  exact ⟨hZ, ht⟩

end BCOV
end

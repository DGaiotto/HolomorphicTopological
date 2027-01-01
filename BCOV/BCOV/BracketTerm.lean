module

public import BCOV.WickContraction
public import BCOV.MatchingContraction

/-!
# The contribution of one matching to a bracket

The bracket of multi-trace monomials is a sum over matchings. The contribution of one
matching is the value, at every rank, of one universal local functional, of the type dictated by the
edges of the matching (`bracket_term`).

* The propagator of an edge is the scalar pairing of the two labels times a polynomial `kindPoly` in
  the derivatives that depends on the kinds of the letters only (`bcov_effPair_eq`). So the output
  polynomial of a matching is its Wick factor times a polynomial `kindOutput`, which depends neither
  on the rank nor on the labels (`effOutputPoly_eq`).
* Expand `kindOutput` in monomials. By `wick_contraction` the signed sum over the labels that
  belongs to one monomial is the contracted multi-trace monomial, with the derivative indices of the
  free letters replaced by those of the monomial (`mapIdx`, `sum_wickFactor_smul`).
* By `matching_contraction` the contracted monomial is a multiple of one multi-trace monomial, with
  a factor that does not depend on the rank. Every edge with a nonzero propagator lowers the ghost
  number by two (`kindGh_add`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Change of the derivative indices -/

/-- Replace the derivative index `r` of every letter by `f r`. -/
def mapIdx (K : ℕ) (f : DIdx → DIdx) :
    Alg (bcovOdd (glSuper K)) 3 →ₐ[ℂ] Alg (bcovOdd (glSuper K)) 3 :=
  Operator.lift (bcovOdd (glSuper K)) (fun i r => jet (bcovOdd (glSuper K)) i (f r))
    (fun i j r s => commute (bcovOdd (glSuper K)) i j (f r) (f s))

theorem mapIdx_jet (K : ℕ) (f : DIdx → DIdx) (i : BCOVField (glSuper K)) (r : DIdx) :
    mapIdx K f (jet (bcovOdd (glSuper K)) i r) = jet (bcovOdd (glSuper K)) i (f r) :=
  Operator.lift_jet _ _ _ i r

theorem mapIdx_reflect (K : ℕ) (f : DIdx → DIdx) (x : Alg (bcovOdd (glSuper K)) 3) :
    mapIdx K f (reflectFields (bcovOdd (glSuper K)) 3 x) =
      reflectFields (bcovOdd (glSuper K)) 3 (mapIdx K f x) := by
  induction x using Operator.induction (bcovOdd (glSuper K)) with
  | c z => simp only [AlgHom.commutes]
  | j i r => rw [reflect_jet, map_smul, mapIdx_jet, reflect_jet]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

theorem mapIdx_evalTraceAlgFun (K : ℕ) (f : DIdx → DIdx) (w : List DIdx) :
    mapIdx K f (evalTraceAlgFun (glSuper K) w) = evalTraceAlgFun (glSuper K) (w.map f) :=
  algHom_evalTraceAlgFun (mapIdx_reflect K f) (fun a p => mapIdx_jet K f (.openF a) p) w

theorem mapIdx_evalMono {α : Type} (K : ℕ) (f : DIdx → DIdx) (q : α → DIdx) (L : Mono α) :
    mapIdx K f (evalMono K q L) = evalMono K (f ∘ q) L := by
  unfold evalMono
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  cases x with
  | closed I k x => exact mapIdx_jet K f (.closed I k) (q x)
  | trace w =>
    change mapIdx K f (evalTraceAlgFun (glSuper K) (w.map q)) =
      evalTraceAlgFun (glSuper K) (w.map (f ∘ q))
    rw [mapIdx_evalTraceAlgFun, List.map_map]

theorem mapIdx_orderedProduct (K : ℕ) (f : DIdx → DIdx) :
    ∀ {k : ℕ} (a : Fin k → BCOVField (glSuper K)) (q : Fin k → DIdx),
      mapIdx K f (orderedProduct fun r => jet (bcovOdd (glSuper K)) (a r) (q r)) =
        orderedProduct fun r => jet (bcovOdd (glSuper K)) (a r) (f (q r)) := by
  intro k
  induction k with
  | zero => intro a q; exact map_one _
  | succ k ih =>
    intro a q
    rw [orderedProduct, orderedProduct, map_mul, mapIdx_jet, ih (fun r => a r.succ)
      (fun r => q r.succ)]

/-! ### The propagator of an edge -/

/-- The polynomial in the derivatives that the propagator attaches to an edge between letters of the
given kinds. -/
def kindPoly : Kind → Kind → MvPolynomial (Fin 3) ℂ
  | none, none => 1
  | some (I, 0), some (J, 0) =>
      -∑ a : Fin 3, MvPolynomial.C (insertSign a J * shuffleSign I (insert a J)) * MvPolynomial.X a
  | _, _ => 0

/-- The propagator of an edge is the scalar pairing of the labels times a polynomial that depends on
the kinds only. -/
theorem bcov_effPair_eq (K : ℕ) {κs κt : Kind} {a b : BCOVField (glSuper K)}
    (ha : a ∈ labelSet K κs) (hb : b ∈ labelSet K κt) :
    (bcovEmbedding (glSuper K)).effPair (doubledPairing (glSuper K)) rfl a b =
      MvPolynomial.C (pairLab K a b) * kindPoly κs κt := by
  have h0 : ∀ c : ℂ, (0 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C c * 0 :=
    fun c => (mul_zero _).symm
  rcases κs with _ | ⟨I, k⟩ <;> rcases κt with _ | ⟨J, m⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
    rw [bcov_effPair_open]
    exact (mul_one _).symm
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    obtain rfl := Finset.mem_singleton.mp hb
    rw [bcov_effPair_open_closed]
    exact h0 _
  · obtain rfl := Finset.mem_singleton.mp ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
    rw [bcov_effPair_closed_open]
    cases k <;> exact h0 _
  · obtain rfl := Finset.mem_singleton.mp ha
    obtain rfl := Finset.mem_singleton.mp hb
    cases k with
    | succ k =>
      rw [bcov_effPair_higher_left]
      cases m <;> exact h0 _
    | zero =>
      cases m with
      | succ m =>
        rw [bcov_effPair_higher_right]
        exact h0 _
      | zero =>
        rw [bcov_effPair_closed_zero]
        change _ = MvPolynomial.C 1 * _
        rw [map_one, one_mul]
        rfl

/-- Two letters with a nonzero propagator have total ghost number two. -/
theorem kindGh_add {κs κt : Kind} (h : kindPoly κs κt ≠ 0) : kindGh κs + kindGh κt = 2 := by
  rcases κs with _ | ⟨I, _ | k⟩ <;> rcases κt with _ | ⟨J, _ | m⟩
  · rfl
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · have hex : ∃ a : Fin 3, insertSign a J * shuffleSign I (insert a J) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h
      change -∑ a : Fin 3, MvPolynomial.C (insertSign a J * shuffleSign I (insert a J)) *
        MvPolynomial.X a = 0
      simp [hall]
    obtain ⟨a, ha⟩ := hex
    have ha' : a ∉ J := fun hmem => ha (by simp [insertSign, hmem])
    have hc := card_add_eq_three_of_shuffleSign_ne_zero (right_ne_zero_of_mul ha)
    rw [Finset.card_insert_of_notMem ha'] at hc
    change (2 - (I.card : ℤ) - 2 * ((0 : ℕ) : ℤ)) + (2 - (J.card : ℤ) - 2 * ((0 : ℕ) : ℤ)) = 2
    omega
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim

/-! ### The output polynomial of a matching -/

/-- The polynomial of a matching in the derivatives of its free letters, without the Wick sign and
without the scalar pairings of the labels. -/
def kindOutput {l n : ℕ} {w : Fin l → Fin (n + 1)} (κ : Fin l → Kind) (p : Matching w)
    (U : Jets (Fin l) 3) : Jets (Fin (unused p).card) 3 :=
  if p.val.Nonempty ∧ (graph p).Laman 3 0 ∧ (unused p).Nonempty then
    diagonal (3 + 0) (n + 1) • applyI (graph p) 0 (freeOwner p)
      ((∏ e : Fin p.val.card,
          srcLift e (kindPoly (κ (ofLex (label p e)).1) (κ (ofLex (label p e)).2))) * arrange p U)
  else 0

private theorem applyI_smul {n m k H : ℕ} (G : Graph (n + 1) m) (T : ℕ) (r : Fin k → Fin (n + 1))
    (c : ℂ) (P : Jets (Letter m (Fin k)) H) : applyI G T r (c • P) = c • applyI G T r P :=
  (linearI G T r).map_smul c P

/-- If the propagator of every edge is a scalar times a fixed polynomial, the output polynomial of a
matching is its Wick factor times a fixed polynomial. -/
theorem effOutputPoly_of_effPair {ι₁ ι₂ : Type} {odd₁ : ι₁ → Bool} {n l H T : ℕ}
    (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H) {w : Fin l → Fin (n + 1)}
    (a : Fin l → ι₁) (p : Matching w) (U : Jets (Fin l) H) (η : Edge l → ℂ)
    (P : Fin p.val.card → MvPolynomial (Fin H) ℂ)
    (hE : ∀ e, E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2) =
      MvPolynomial.C (η (label p e)) * P e) :
    E.effOutputPoly G a p U = wickFactor (oddPlaces odd₁ a) η p •
      (if p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty then
        diagonal (H + T) (n + 1) • applyI (graph p) T (freeOwner p)
          ((∏ e : Fin p.val.card, srcLift e (P e)) * arrange p U)
      else 0) := by
  unfold JetEmbedding.effOutputPoly
  split_ifs with h
  · have hedge : (∏ e : Fin p.val.card, srcLift (k := (unused p).card) e
        (E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2))) =
        (∏ e ∈ p.val, η e) • ∏ e : Fin p.val.card, srcLift (k := (unused p).card) e (P e) := by
      rw [← prod_labels p η, MvPolynomial.smul_eq_C_mul, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [hE e, map_mul]
      congr 1
      exact MvPolynomial.rename_C _ _
    rw [hedge, smul_mul_assoc, applyI_smul, smul_smul, smul_smul]
    congr 1
    unfold wickFactor
    ring
  · exact (smul_zero _).symm

/-- The output polynomial of a matching is its Wick factor times a polynomial that depends on the
kinds of the letters only. -/
theorem effOutputPoly_eq (K : ℕ) {l n : ℕ} {w : Fin l → Fin (n + 1)} {κ : Fin l → Kind}
    {a : Fin l → BCOVField (glSuper K)} (ha : a ∈ labellings K κ) (p : Matching w)
    (U : Jets (Fin l) 3) :
    (bcovEmbedding (glSuper K)).effOutputPoly (doubledPairing (glSuper K)) a p U =
      wickFactor (oddPlaces (bcovOdd (glSuper K)) a)
        (fun e => pairLab K (a (ofLex e).1) (a (ofLex e).2)) p • kindOutput κ p U :=
  have ha' : ∀ i, a i ∈ labelSet K (κ i) := Fintype.mem_piFinset.mp ha
  effOutputPoly_of_effPair (doubledPairing (glSuper K)) (bcovEmbedding (glSuper K)) a p U
    (fun e => pairLab K (a (ofLex e).1) (a (ofLex e).2)) _
    fun _ => bcov_effPair_eq K (ha' _) (ha' _)

/-- The output polynomial vanishes if some edge joins letters of kinds without a propagator. -/
theorem kindOutput_eq_zero {l n : ℕ} {w : Fin l → Fin (n + 1)} (κ : Fin l → Kind) (p : Matching w)
    (U : Jets (Fin l) 3) {e : Edge l} (he : e ∈ p.val)
    (h : kindPoly (κ (ofLex e).1) (κ (ofLex e).2) = 0) : kindOutput κ p U = 0 := by
  obtain ⟨i, rfl⟩ := label_surj p e he
  unfold kindOutput
  split_ifs
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, map_zero]), zero_mul]
    change _ • linearI (graph p) 0 (freeOwner p) 0 = 0
    rw [map_zero, smul_zero]
  · rfl

/-- The output polynomial vanishes unless the graph of the matching is connected and Laman. -/
theorem kindOutput_eq_zero_of_not {l n : ℕ} {w : Fin l → Fin (n + 1)} (κ : Fin l → Kind)
    (p : Matching w) (U : Jets (Fin l) 3)
    (h : ¬((graph p).Connected ∧ (graph p).Laman 3 0)) : kindOutput κ p U = 0 := by
  have hz : ∀ {m : ℕ} (F : Graph (n + 1) m) (R : Jets (Letter m (Fin (unused p).card)) 3),
      ¬(F.Connected ∧ F.Laman 3 0) → applyI F 0 (freeOwner p) R = 0 := by
    intro m F R hF
    cases m with
    | zero => rfl
    | succ m => simp [applyI, hF]
  unfold kindOutput
  split_ifs
  · rw [hz _ _ h, smul_zero]
  · rfl

/-! ### Expansion in monomials -/

/-- The class of a polynomial in the derivatives of letters with labels `b`, as a linear combination
of ordered products of letters. -/
theorem realizeClass_eq_sum {ι : Type} (odd : ι → Bool) {k H : ℕ} (T : ℕ) (b : Fin k → ι)
    (Q : Jets (Fin k) H) :
    (trivialPairing odd H T).realizeClass b (jetClass _ _ Q) =
      ∑ m ∈ Q.support, Q.coeff m •
        algToIn odd H (orderedProduct fun r => jet odd (b r) fun j => m (r, j)) := by
  rw [realizeClass_eq_algToIn]
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Letters.realize_monomial, map_smul]
  rfl

private theorem foldl_linear {ι M : Type} [AddCommGroup M] [Module ℂ M] (E : ι → M →ₗ[ℂ] M) :
    ∀ l : List ι, ∃ F : M →ₗ[ℂ] M, ∀ x, l.foldl (fun x i => E i x) x = F x := by
  intro l
  induction l with
  | nil => exact ⟨LinearMap.id, fun _ => rfl⟩
  | cons i l ih =>
    obtain ⟨F, hF⟩ := ih
    exact ⟨F.comp (E i), fun x => hF (E i x)⟩

private theorem contractAll_linear (K : ℕ) {l n : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w)
    (κ : Fin l → Kind) (q : Fin l → DIdx) :
    ∃ F : Alg (bcovOdd (glSuper K)) 3 →ₗ[ℂ] Alg (bcovOdd (glSuper K)) 3,
      ∀ x, contractAll K p κ q x = F x :=
  foldl_linear (fun i => edgeOp K (κ (ofLex (label p i)).1) (κ (ofLex (label p i)).2)
    (q (ofLex (label p i)).1) (q (ofLex (label p i)).2)) _

/-- The signed sum over the labellings, with arbitrary derivative indices of the free letters, is
the image of the contracted monomial under a change of the derivative indices. -/
theorem sum_wickFactor_smul (K : ℕ) {l n : ℕ} {w : Fin l → Fin (n + 1)}
    (hw : Monotone w) (κ : Fin l → Kind) (L : Mono (Fin l))
    {C : (Fin l → BCOVField (glSuper K)) → ℂ} (hC : IsCoeff K L κ C) (p : Matching w)
    {q : Fin l → DIdx} (hq : Function.Injective q) (f : DIdx → DIdx) :
    ∑ a ∈ labellings K κ, C a • wickFactor (oddPlaces (bcovOdd (glSuper K)) a)
        (fun e => pairLab K (a (ofLex e).1) (a (ofLex e).2)) p •
          orderedProduct (fun r => jet (bcovOdd (glSuper K)) (a (freeLabel p r))
            (f (q (freeLabel p r)))) =
      mapIdx K f (contractAll K p κ q (evalMono K q L)) := by
  obtain ⟨F, hF⟩ := contractAll_linear K p κ q
  rw [hC q, hF, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_smul, ← hF, wick_contraction K w hw p κ q hq a ha, map_smul, map_smul,
    mapIdx_orderedProduct]

/-! ### The contribution of one matching -/

private theorem monoIn_map {α : Type} (q : α → DIdx) (L : Mono α) :
    monoIn (L.map q) = algToUnivIn (univMono q L) := by
  unfold monoIn
  rw [univMono_map]
  rfl

/-- The contribution of a matching at rank `K`, as the images of one contracted monomial under the
changes of derivative indices that belong to the monomials of the output polynomial. -/
private theorem sum_realizeClass (K : ℕ) {l n : ℕ} {w : Fin l → Fin (n + 1)}
    (hw : Monotone w) (κ : Fin l → Kind) (L : Mono (Fin l))
    {C : (Fin l → BCOVField (glSuper K)) → ℂ} (hC : IsCoeff K L κ C) (p : Matching w)
    (U : Jets (Fin l) 3) {q : Fin l → DIdx} (hq : Function.Injective q)
    (f : (Fin (unused p).card × Fin 3 →₀ ℕ) → DIdx → DIdx)
    (hf : ∀ m r, f m (q (freeLabel p r)) = fun j => m (r, j)) :
    ∑ a ∈ labellings K κ, C a • (trivialPairing (bcovOdd (glSuper K)) 3 0).realizeClass
        (a ∘ freeLabel p) (jetClass _ _ ((bcovEmbedding (glSuper K)).effOutputPoly
          (doubledPairing (glSuper K)) a p U)) =
      ∑ m ∈ (kindOutput κ p U).support, (kindOutput κ p U).coeff m •
        algToIn (bcovOdd (glSuper K)) 3
          (mapIdx K (f m) (contractAll K p κ q (evalMono K q L))) := by
  have hterm : ∀ a ∈ labellings K κ,
      C a • (trivialPairing (bcovOdd (glSuper K)) 3 0).realizeClass
        (a ∘ freeLabel p) (jetClass _ _ ((bcovEmbedding (glSuper K)).effOutputPoly
          (doubledPairing (glSuper K)) a p U)) =
      ∑ m ∈ (kindOutput κ p U).support, (kindOutput κ p U).coeff m •
        algToIn (bcovOdd (glSuper K)) 3 (C a • wickFactor (oddPlaces (bcovOdd (glSuper K)) a)
          (fun e => pairLab K (a (ofLex e).1) (a (ofLex e).2)) p •
            orderedProduct (fun r => jet (bcovOdd (glSuper K)) (a (freeLabel p r))
              (f m (q (freeLabel p r))))) := by
    intro a ha
    rw [effOutputPoly_eq K ha, map_smul, map_smul, realizeClass_eq_sum, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hf m, map_smul, Function.comp_apply]
    rw [smul_comm _ ((kindOutput κ p U).coeff m), smul_comm _ ((kindOutput κ p U).coeff m)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.smul_sum, ← map_sum, sum_wickFactor_smul K hw κ L hC p hq (f m)]

/-- The contribution of one matching to a bracket of multi-trace monomials is a universal local
functional, of the type dictated by the edges of the matching. -/
theorem bracket_term :
  ∀ {l n : ℕ} (w : Fin l → Fin (n + 1)), Monotone w → ∀ (κ : Fin l → Kind) (L : Mono (Fin l)),
    L.Marked κ → L.Good → L.TracesIn w →
    ∀ (C : ∀ K, (Fin l → BCOVField (glSuper K)) → ℂ), (∀ K, IsCoeff K L κ (C K)) →
    ∀ (q : Fin l → DIdx) (p : Matching w), ∃ Z : UnivIn,
      (∀ K, ∑ a ∈ labellings K κ, C K a •
          (trivialPairing (bcovOdd (glSuper K)) 3 0).realizeClass (a ∘ freeLabel p)
            (jetClass _ _ ((bcovEmbedding (glSuper K)).effOutputPoly (doubledPairing (glSuper K))
              a p (tensorJets fun i => orders (q i)))) = evalUnivIn K Z) ∧
      (Z = 0 ∨ ((graph p).Laman 3 0 ∧ Unmixed κ p ∧
        ∃ o c h : ℕ, o + 2 * (openEdges κ p).card = L.nO ∧
          c + 2 * (closedEdges κ p).card = L.nC ∧
          h + 2 * n ≤ L.nH + (openEdges κ p).card + 2 * (closedEdges κ p).card ∧
          Even (h + L.nH + (openEdges κ p).card) ∧
          Z ∈ typeSpan o c h (L.gh - 2 * p.val.card))) := by
  intro l n w hw κ L hL hG hT C hC q p
  set U : Jets (Fin l) 3 := tensorJets fun i => orders (q i)
  have hinj : Function.Injective (qDist l) := qDist_injective l
  -- the change of derivative indices that belongs to the exponents `m` of a monomial
  let f : (Fin (unused p).card × Fin 3 →₀ ℕ) → DIdx → DIdx := fun m =>
    Function.extend (fun r => qDist l (freeLabel p r)) (fun r j => m (r, j)) 0
  have hf : ∀ m r, f m (qDist l (freeLabel p r)) = fun j => m (r, j) := fun m r =>
    Function.Injective.extend_apply (hinj.comp (freeLabel p).injective) _ _ r
  have hsum := fun K => sum_realizeClass K hw κ L (hC K) p U hinj f hf
  by_cases hcon : (graph p).Connected ∧ (graph p).Laman 3 0
  swap
  · refine ⟨0, fun K => ?_, .inl rfl⟩
    rw [hsum K, kindOutput_eq_zero_of_not κ p U hcon, map_zero]
    exact Finset.sum_empty
  by_cases hed : ∃ e ∈ p.val, kindPoly (κ (ofLex e).1) (κ (ofLex e).2) = 0
  · obtain ⟨e, he, h0⟩ := hed
    refine ⟨0, fun K => ?_, .inl rfl⟩
    rw [hsum K, kindOutput_eq_zero κ p U he h0, map_zero]
    exact Finset.sum_empty
  push Not at hed
  rcases matching_contraction w p κ L hL hG hT hcon.1 with
    h0 | ⟨c, L', h1, hG', _, _, _, hun, hO, hC', hgh, hH, hev⟩
  · refine ⟨0, fun K => ?_, .inl rfl⟩
    rw [hsum K, map_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [h0 K _ hinj, map_zero, map_zero, smul_zero]
  · refine ⟨∑ m ∈ (kindOutput κ p U).support, ((kindOutput κ p U).coeff m * c) •
      monoIn (L'.map (f m ∘ qDist l)), fun K => ?_,
      .inr ⟨hcon.2, hun, L'.nO, L'.nC, L'.nH, hO, hC', hH, hev, ?_⟩⟩
    · rw [hsum K, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [h1 K _ hinj, map_smul, map_smul, mapIdx_evalMono, map_smul, monoIn_map,
        evalUnivIn_algToUnivIn, evalUnivAlg_univMono, smul_smul]
    · refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨_, (Mono.good_map _ _).mpr hG', Mono.nO_map _ _, Mono.nC_map _ _, Mono.nH_map _ _, ?_,
        rfl⟩
      have hedge : ∑ e ∈ p.val, (kindGh (κ (ofLex e).1) + kindGh (κ (ofLex e).2)) =
          2 * (p.val.card : ℤ) := by
        rw [Finset.sum_congr rfl fun e he => kindGh_add (hed e he), Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      rw [hedge] at hgh
      rw [Mono.gh_map]
      omega

end BCOV
end

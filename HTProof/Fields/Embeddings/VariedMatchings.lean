module

public import HTProof.Fields.Embeddings.DerivedBrackets
public import HTProof.Fields.Embeddings.VariedFields

/-!
# An odd linear map of the fields in a graph

Layer F. Consider a matching `p` of the letters `a_i` of some words, as in Wick's theorem: the pairs are the edges of a graph, and the free
letters are its external legs. Its value on a test field `φ` at the scale `L` is `jetMatchingValue`. Let an odd linear map `Q` of the fields act on
one of the letters (`markedValue`), and take the sum over all letters, with the sign of the odd letters in front.

* **Free letters** (`sum_free`): the terms in which `Q` acts on an external leg add up to the coefficient of `θ` in the value for the test field
  `φ + θ Q φ`, up to the sign `(-1)^(H+T)`.
* **Paired letters** (`sum_paired`): the terms in which `Q` acts on an end of an edge add up to zero, if `Q` annihilates the propagator. For this
  the words have to be images of words of a theory which is embedded by `E`, and one takes the sum over the terms of `E φ_i`. The condition
  `OddFieldMap.Annihilates` says that the polynomial propagator of `Q φ_γ` and `E φ_j` is zero. For a graded symmetric propagator it is enough
  to check it for one order of the two fields (`OddFieldMap.annihilates_of_left`).
* **All letters** (`sum_letters`): together, `Q` on all letters of the words is the variation of the test field.
-/

@[expose] public section
noncomputable section

namespace HTProof
open TensorProduct Grassmann
open scoped Classical

namespace Pairing

section FreeLetters
open Operator Koszul MvPolynomial Graph

variable {ι σ J K : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] {H T l n : ℕ} (G : PairingData ι H T)
  (Q : OddFieldMap G.odd H K) (φ : TestField G.odd H T σ J) (L : ℝ) {w : Fin l → Fin (n+1)}

/-- The value of a matching `p` of the letters `a`, with the polynomial `U` in their derivatives. -/
def jetMatchingValue (a : Fin l → ι) (p : Matching w) (U : Jets (Fin l) H) : Grassmann σ :=
  wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p •
    φ.exteriorValue (a ∘ freeLabel p) (freeOwner p) (graph p) L (arrange p U)

variable (a : Fin l → ι) (p : Matching w) (U : Jets (Fin l) H)

/-- The value after `Q` acts on the letter `q`, with the term `κ`. -/
def markedValue (q : Fin l) (κ : K) : Grassmann σ :=
  jetMatchingValue G φ L (Function.update a q (Q.target (a q) κ)) p (placeJet q (Q.poly (a q) κ) * U)

omit [Fintype K] in
/-- The parity of one letter changes. -/
theorem oddPlaces_marked (q : Fin l) (κ : K) :
    (∀ i, i ≠ q → (i ∈ oddPlaces G.odd (Function.update a q (Q.target (a q) κ)) ↔ i ∈ oddPlaces G.odd a)) ∧
    (q ∈ oddPlaces G.odd (Function.update a q (Q.target (a q) κ)) ↔ q ∉ oddPlaces G.odd a) := by
  constructor
  · intro i hi
    simp [oddPlaces, Function.update_of_ne hi]
  · simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self, Q.flip]
    cases G.odd (a q) <;> simp

/-- The numbers of odd letters in front of a free letter and behind it. -/
theorem free_signs (r : Fin (unused p).card) :
    wordPrefixSign G.odd a (freeLabel p r) * (-1 : ℂ) ^ ((oddPlaces G.odd a \ unused p).filter (freeLabel p r < ·)).card =
      wordPrefixSign G.odd (a ∘ freeLabel p) r * (-1 : ℂ) ^ (oddPlaces G.odd a \ unused p).card := by
  let s := oddPlaces G.odd a
  have hfree_pref : ((oddPlaces G.odd (a ∘ freeLabel p)).filter (· < r)).card =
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
  unfold wordPrefixSign
  rw [hfree_pref, ← pow_add, ← pow_add]
  change (-1 : ℂ) ^ ((s.filter (· < freeLabel p r)).card + _) = (-1 : ℂ) ^ (_ + (s \ unused p).card)
  rw [hsplit_lt, ← hpaired_tot, add_assoc]

/-- **The letters which are not paired**: the sum over the terms in which `Q` acts on a free letter is the coefficient of `θ` in the value
of the matching for the test field `φ + θ Q φ`. -/
theorem sum_free (hd : 0 < H + T) (hw : Monotone w) (h0 : 0 < (unused p).card) :
    ∑ r, ∑ κ, (wordPrefixSign G.odd a (freeLabel p r) * (-1 : ℂ) ^ (n * (H+T))) • markedValue G Q φ L a p U (freeLabel p r) κ =
      (-1 : ℂ) ^ (H+T) • firstCoeff σ (jetMatchingValue G (φ.varyBy Q) L a p U) := by
  rw [jetMatchingValue, map_smul, TestField.exteriorValue_varyBy Q φ (a ∘ freeLabel p) h0, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  let pos := freeLabel p r
  have hpos : pos ∈ unused p := (unused p).orderEmbOfFin_mem rfl r
  have hnot := (Finset.mem_filter.mp hpos).2
  let a' := Function.update a pos (Q.target (a pos) κ)
  have hlab : a' ∘ freeLabel p = Function.update (a ∘ freeLabel p) r (Q.target ((a ∘ freeLabel p) r) κ) := by
    funext r'
    by_cases hrr : r' = r
    · subst hrr; simp [a', pos]
    · simp [a', pos, Function.update_of_ne hrr, Function.update_of_ne ((freeLabel p).injective.ne hrr)]
  have harr : arrange p (placeJet pos (Q.poly (a pos) κ) * U) = freeLift r (Q.poly ((a ∘ freeLabel p) r) κ) * arrange p U := by
    rw [map_mul]
    congr 1
    unfold arrange placeJet freeLift
    rw [rename_rename]
    refine congrArg (fun f : Fin H → Positions p × Fin H => MvPolynomial.rename f (Q.poly (a pos) κ)) (funext fun b => ?_)
    have hpl : places p pos = .inr (.inr r) := (places p).apply_symm_apply (.inr (.inr r))
    simp [hpl]
  have hpair : ∏ e ∈ p.val, G.fields.coeff a' e = ∏ e ∈ p.val, G.fields.coeff a e := by
    refine Finset.prod_congr rfl fun e he => ?_
    have h1 : (ofLex e).1 ≠ pos := fun h => hnot e he (h ▸ by simp [ends])
    have h2 : (ofLex e).2 ≠ pos := fun h => hnot e he (h ▸ by simp [ends])
    simp only [Fields.coeff, a', Function.update_of_ne h1, Function.update_of_ne h2]
  have hwick : wickFactor (oddPlaces G.odd a') (G.fields.coeff a') p =
      (-1 : ℂ) ^ ((oddPlaces G.odd a \ unused p).filter (pos < ·)).card * wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p := by
    have hfl := oddPlaces_marked G Q a pos κ
    rw [wickFactor, wickFactor, signs_flip_free hw p (oddPlaces G.odd a) (oddPlaces G.odd a') pos hpos hfl.1 hfl.2, hpair, mul_assoc]
  change (wordPrefixSign G.odd a pos * (-1 : ℂ) ^ (n * (H+T))) • (wickFactor (oddPlaces G.odd a') (G.fields.coeff a') p •
    φ.exteriorValue (a' ∘ freeLabel p) (freeOwner p) (graph p) L (arrange p (placeJet pos (Q.poly (a pos) κ) * U))) = _
  rw [hlab, harr, hwick]
  simp only [smul_smul]
  congr 1
  by_cases h1 : wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p = 0
  · simp only [h1, mul_zero, zero_mul]
  have h2 : (-1 : ℂ) ^ (oddPlaces G.odd a \ unused p).card = (-1 : ℂ) ^ ((H+T-1) * p.val.card) := by
    refine paired_odd_card_pow a p fun e => G.parity _ _ fun h0 => h1 ?_
    rw [wickFactor, Finset.prod_eq_zero (label_mem p e), mul_zero]
    have hlt := p.prop.ordered _ (label_mem p e)
    rw [Fields.coeff, ite_eq_right hlt.ne]
    exact h0
  have h3 := free_signs G a p r
  rw [h2] at h3
  have h4 : (-1 : ℂ) ^ ((H+T-1) * p.val.card) * (-1 : ℂ) ^ (n * (H+T)) =
      (-1 : ℂ) ^ (H+T) * (-1 : ℂ) ^ ((H+T) * (n+1) + (H+T+1) * p.val.card) := by
    obtain ⟨d, hd'⟩ : ∃ d, H + T = d + 1 := ⟨H + T - 1, by omega⟩
    rw [hd', Nat.add_sub_cancel, ← pow_add, ← pow_add,
      show (d+1) + ((d+1) * (n+1) + (d+1+1) * p.val.card) = d * p.val.card + n * (d+1) + 2 * (d + 1 + p.val.card) by ring,
      pow_add _ (d * p.val.card + n * (d+1)), pow_mul _ 2]
    norm_num
  rw [show wordPrefixSign G.odd a pos * (-1 : ℂ) ^ (n * (H+T)) * ((-1 : ℂ) ^ ((oddPlaces G.odd a \ unused p).filter (pos < ·)).card *
      wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p) =
    (wordPrefixSign G.odd a pos * (-1 : ℂ) ^ ((oddPlaces G.odd a \ unused p).filter (pos < ·)).card) * (-1 : ℂ) ^ (n * (H+T)) *
      wickFactor (oddPlaces G.odd a) (G.fields.coeff a) p by ring, h3, mul_assoc (wordPrefixSign G.odd (a ∘ freeLabel p) r), h4]
  ring

end FreeLetters

section PairedLetters
open Operator Koszul MvPolynomial Graph

/-- A sum over the functions on a finite set is zero if the sums over the value at one point are zero. -/
theorem sum_eq_zero_of_partial_sums {I M : Type} [Fintype I] [DecidableEq I] {S : I → Type} [∀ i, Fintype (S i)] [AddCommMonoid M] (i₀ : I)
    (F : (∀ i, S i) → M) (h : ∀ α, ∑ s, F (Function.update α i₀ s) = 0) : ∑ α, F α = 0 := by
  let e := Equiv.piSplitAt i₀ S
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hs : Nonempty (S i₀)
  · obtain ⟨s₀⟩ := hs
    rw [← h (e.symm (s₀, y))]
    refine Finset.sum_congr rfl fun s _ => congrArg F (funext fun i => ?_)
    by_cases hi : i = i₀
    · subst hi; simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, hi]
  · rw [not_nonempty_iff] at hs
    simp

variable {ι₁ ι σ J K : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] {H T l n : ℕ} {odd₁ : ι₁ → Bool}

/-- **The odd map `Q` annihilates the propagator** between every field and the fields of the first theory, which are embedded by `E`: the
polynomial propagator of `Q φ_γ` and `E φ_j` is zero, for both orders of the two fields. -/
def OddFieldMap.Annihilates {G : PairingData ι H T} (Q : OddFieldMap G.odd H K) (E : JetEmbedding odd₁ G.odd H) : Prop :=
  (∀ γ j, ∑ κ, ∑ β : (E.coeff j).support, G.pair (Q.target γ κ) β.val • (Q.poly γ κ * substNeg H (E.coeff j β.val)) = 0) ∧
  (∀ γ j, ∑ κ, ∑ β : (E.coeff j).support, G.pair β.val (Q.target γ κ) • (E.coeff j β.val * substNeg H (Q.poly γ κ)) = 0)

end PairedLetters

section Criterion
open Operator Koszul MvPolynomial
variable {ι₁ ι K : Type} [Fintype K] {H T : ℕ} {odd₁ : ι₁ → Bool}

/-- The reflection of the momentum is an involution. -/
theorem substNeg_substNeg (P : MvPolynomial (Fin H) ℂ) : substNeg H (substNeg H P) = P := by
  have h : (substNeg H).comp (substNeg H) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro b
    simp
  exact DFunLike.congr_fun h P

/-- For a graded symmetric propagator one of the two conditions is enough. -/
theorem OddFieldMap.annihilates_of_left {G : PairingData ι H T} (hG : G.fields.Compatible) (Q : OddFieldMap G.odd H K)
    (E : JetEmbedding odd₁ G.odd H)
    (h : ∀ γ j, ∑ κ, ∑ β : (E.coeff j).support, G.pair (Q.target γ κ) β.val • (Q.poly γ κ * substNeg H (E.coeff j β.val)) = 0) :
    Q.Annihilates E := by
  refine ⟨h, fun γ j => ?_⟩
  let e : ℂ := (-1 : ℂ) ^ (H+T) * if (!G.odd γ) = true ∧ odd₁ j = true then -1 else 1
  have h1 := congrArg (fun P => e • substNeg H P) (h γ j)
  simp only [map_zero, smul_zero, map_sum, map_smul, map_mul, substNeg_substNeg, Finset.smul_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun β _ => ?_
  have h2 : G.pair β.val (Q.target γ κ) = e * G.pair (Q.target γ κ) β.val := by
    have h3 := hG (Q.target γ κ) β.val
    have h4 : Operator.exchange G.odd (Q.target γ κ) β.val = if (!G.odd γ) = true ∧ odd₁ j = true then (-1 : ℂ) else 1 := by
      simp only [Operator.exchange, Q.flip, E.parity_eq j β.val (Finsupp.mem_support_iff.mp β.prop)]
    rw [show e = (-1 : ℂ) ^ (H+T) * Operator.exchange G.odd (Q.target γ κ) β.val by rw [h4]]
    exact h3
  rw [h2, mul_smul, mul_comm (E.coeff j β.val)]

end Criterion

section PairedLetters
open Operator Koszul MvPolynomial Graph
variable {ι₁ ι σ J K : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] {H T l n : ℕ} {odd₁ : ι₁ → Bool}

/-- The momenta at the two ends of an edge are opposite. -/
theorem differences_src_tgt {m k : ℕ} (e : Fin m) (P R : MvPolynomial (Fin H) ℂ) :
    differences m (Fin k) H (srcLift e P * tgtLift e R) = differences m (Fin k) H (srcLift e (P * substNeg H R)) := by
  have h1 : (differences m (Fin k) H).comp (tgtLift e) = ((differences m (Fin k) H).comp (srcLift e)).comp (substNeg H) := by
    apply MvPolynomial.algHom_ext
    intro b
    simp [differences, tgtLift, srcLift, substNeg]
  rw [map_mul, map_mul (srcLift e), map_mul]
  exact congrArg _ (DFunLike.congr_fun h1 R)

/-- A polynomial in the derivatives of the letter at the source of an edge. -/
theorem arrange_source {w : Fin l → Fin (n+1)} (p : Matching w) (e : Fin p.val.card) (P : MvPolynomial (Fin H) ℂ) :
    arrange p (placeJet (ofLex (label p e)).1 P) = srcLift e P := by
  unfold arrange placeJet srcLift
  rw [rename_rename]
  refine congrArg (fun f : Fin H → Positions p × Fin H => MvPolynomial.rename f P) (funext fun b => ?_)
  have hpl : places p (ofLex (label p e)).1 = .inl e := (places p).apply_symm_apply (.inl e)
  simp [hpl]

/-- A polynomial in the derivatives of the letter at the target of an edge. -/
theorem arrange_target {w : Fin l → Fin (n+1)} (p : Matching w) (e : Fin p.val.card) (P : MvPolynomial (Fin H) ℂ) :
    arrange p (placeJet (ofLex (label p e)).2 P) = tgtLift e P := by
  unfold arrange placeJet tgtLift
  rw [rename_rename]
  refine congrArg (fun f : Fin H → Positions p × Fin H => MvPolynomial.rename f P) (funext fun b => ?_)
  have hpl : places p (ofLex (label p e)).2 = .inr (.inl e) := (places p).apply_symm_apply (.inr (.inl e))
  simp [hpl]

section Sum
variable {G : PairingData ι H T} (Q : OddFieldMap G.odd H K) (E : JetEmbedding odd₁ G.odd H) (φ : TestField G.odd H T σ J) (L : ℝ)
  {w : Fin l → Fin (n+1)} (a₁ : Fin l → ι₁) (p : Matching w) (U : Jets (Fin l) H)

/-- The labels of the letters for a choice of one term of `E φ_i` for each letter. -/
abbrev choiceLabels (α : (i : Fin l) → (E.coeff (a₁ i)).support) : Fin l → ι := fun i => (α i).val

/-- The polynomial in the derivatives of the letters for such a choice. -/
abbrev choicePoly (α : (i : Fin l) → (E.coeff (a₁ i)).support) : Jets (Fin l) H :=
  tensorJets (fun i => E.coeff (a₁ i) (α i).val) * U

/-- The embedding preserves the parities of the letters. -/
theorem oddPlaces_choice (α : (i : Fin l) → (E.coeff (a₁ i)).support) : oddPlaces G.odd (choiceLabels E a₁ α) = oddPlaces odd₁ a₁ := by
  ext i
  simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and, E.parity_eq (a₁ i) (α i).val (Finsupp.mem_support_iff.mp (α i).prop)]

omit [Fintype K] in
/-- One of the two ends `q`, `q'` of an edge `e₀`: the value as a function of the term `κ` of `Q` at `q` and of the term of `E` at `q'`. -/
theorem markedValue_edge (e₀ : Fin p.val.card) {q q' : Fin l} (hne : q ≠ q') (hq : q ∈ ends (label p e₀)) (hq' : q' ∈ ends (label p e₀))
    (α : (i : Fin l) → (E.coeff (a₁ i)).support) : ∃ (c : ℂ) (W : Jets (Positions p) H), ∀ κ (s : (E.coeff (a₁ q')).support),
      wordPrefixSign G.odd (choiceLabels E a₁ (Function.update α q' s)) q •
        markedValue G Q φ L (choiceLabels E a₁ (Function.update α q' s)) p (choicePoly E a₁ U (Function.update α q' s)) q κ =
      (c * G.fields.coeff (Function.update (Function.update (choiceLabels E a₁ α) q' s.val) q (Q.target (α q).val κ)) (label p e₀)) •
        φ.exteriorValue (choiceLabels E a₁ α ∘ freeLabel p) (freeOwner p) (graph p) L
          (arrange p (placeJet q (Q.poly (α q).val κ) * placeJet q' (E.coeff (a₁ q') s.val)) * W) := by
  let s₀ := if q ∈ oddPlaces odd₁ a₁ then (oddPlaces odd₁ a₁).erase q else insert q (oddPlaces odd₁ a₁)
  refine ⟨wordPrefixSign odd₁ a₁ q * (signs s₀ (grouped w) (grouped (rankOf p)) *
      ∏ e ∈ p.val.erase (label p e₀), G.fields.coeff (choiceLabels E a₁ α) e),
    arrange p ((∏ i ∈ Finset.univ.erase q', placeJet i (E.coeff (a₁ i) (α i).val)) * U), fun κ s => ?_⟩
  let α' := Function.update α q' s
  have h1 : choiceLabels E a₁ α' = Function.update (choiceLabels E a₁ α) q' s.val := by
    funext i
    by_cases hi : i = q'
    · subst hi; simp [α', choiceLabels]
    · simp [α', choiceLabels, Function.update_of_ne hi]
  have h2 : choiceLabels E a₁ α' q = (α q).val := by rw [h1, Function.update_of_ne hne]
  have h3 : oddPlaces G.odd (Function.update (choiceLabels E a₁ α') q (Q.target (choiceLabels E a₁ α' q) κ)) = s₀ := by
    have h := oddPlaces_marked G Q (choiceLabels E a₁ α') q κ
    rw [oddPlaces_choice E a₁ α'] at h
    ext i
    by_cases hi : i = q
    · subst hi
      rw [h.2]
      by_cases hs : i ∈ oddPlaces odd₁ a₁ <;> simp [s₀, hs]
    · rw [h.1 i hi]
      by_cases hs : q ∈ oddPlaces odd₁ a₁ <;> simp [s₀, hs, hi]
  have hdisj {e : Edge l} (he : e ∈ p.val.erase (label p e₀)) {x : Fin l} (hx : x ∈ ends e) : x ≠ q ∧ x ≠ q' := by
    have h := Finset.disjoint_left.mp (p.prop.unique _ (Finset.mem_of_mem_erase he) _ (label_mem p e₀) (Finset.ne_of_mem_erase he)) hx
    exact ⟨fun h0 => h (h0 ▸ hq), fun h0 => h (h0 ▸ hq')⟩
  have h4 : ∏ e ∈ p.val, G.fields.coeff (Function.update (choiceLabels E a₁ α') q (Q.target (choiceLabels E a₁ α' q) κ)) e =
      G.fields.coeff (Function.update (Function.update (choiceLabels E a₁ α) q' s.val) q (Q.target (α q).val κ)) (label p e₀) *
        ∏ e ∈ p.val.erase (label p e₀), G.fields.coeff (choiceLabels E a₁ α) e := by
    rw [← Finset.mul_prod_erase _ _ (label_mem p e₀), h2, h1]
    refine congrArg _ (Finset.prod_congr rfl fun e he => ?_)
    have h5 := hdisj he (x := (ofLex e).1) (by simp [ends])
    have h6 := hdisj he (x := (ofLex e).2) (by simp [ends])
    simp only [Fields.coeff, Function.update_of_ne h5.1, Function.update_of_ne h5.2, Function.update_of_ne h6.1, Function.update_of_ne h6.2]
  have h5 : Function.update (choiceLabels E a₁ α') q (Q.target (choiceLabels E a₁ α' q) κ) ∘ freeLabel p =
      choiceLabels E a₁ α ∘ freeLabel p := by
    funext r
    have hn := (Finset.mem_filter.mp ((unused p).orderEmbOfFin_mem rfl r)).2 (label p e₀) (label_mem p e₀)
    have h6 : freeLabel p r ≠ q := fun h => hn (h ▸ hq)
    have h7 : freeLabel p r ≠ q' := fun h => hn (h ▸ hq')
    rw [Function.comp_apply, Function.update_of_ne h6, h1, Function.update_of_ne h7]
    rfl
  have h6 : choicePoly E a₁ U α' = placeJet q' (E.coeff (a₁ q') s.val) *
      ((∏ i ∈ Finset.univ.erase q', placeJet i (E.coeff (a₁ i) (α i).val)) * U) := by
    have h7 : tensorJets (fun i => E.coeff (a₁ i) (α' i).val) = placeJet q' (E.coeff (a₁ q') s.val) *
        ∏ i ∈ Finset.univ.erase q', placeJet i (E.coeff (a₁ i) (α i).val) := by
      change ∏ i, placeJet i (E.coeff (a₁ i) (α' i).val) = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q')]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi => ?_)
      · simp only [α', Function.update_self]
      · simp only [α', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [choicePoly, h7, mul_assoc]
  unfold markedValue jetMatchingValue wickFactor
  rw [h3, h4, h5, h6, h2, show wordPrefixSign G.odd (choiceLabels E a₁ α') q = wordPrefixSign odd₁ a₁ q by
    rw [wordPrefixSign, oddPlaces_choice, wordPrefixSign], ← mul_assoc (placeJet q _), map_mul (arrange p) (_ * _), smul_smul]
  congr 1
  ring

/-- The value of the matching `p` with the free letters `b`, as a linear function of a polynomial in the momentum of the edge `e₀`. -/
def edgeMap (b : Fin (unused p).card → ι) (e₀ : Fin p.val.card) (W : Jets (Positions p) H) : MvPolynomial (Fin H) ℂ →ₗ[ℂ] Grassmann σ :=
  (φ.exteriorValue b (freeOwner p) (graph p) L).comp ((LinearMap.mulRight ℂ W).comp (srcLift e₀).toLinearMap)

/-- The value with the polynomials `P` and `R` at the two ends of an edge depends only on `P(X) R(-X)`. -/
theorem exteriorValue_edge (b : Fin (unused p).card → ι) (e₀ : Fin p.val.card) (W : Jets (Positions p) H) (P R : MvPolynomial (Fin H) ℂ) :
    φ.exteriorValue b (freeOwner p) (graph p) L
      (arrange p (placeJet (ofLex (label p e₀)).1 P * placeJet (ofLex (label p e₀)).2 R) * W) =
    edgeMap φ L p b e₀ W (P * substNeg H R) := by
  rw [map_mul (arrange p), arrange_source, arrange_target]
  unfold edgeMap TestField.exteriorValue
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  refine congrArg _ ?_
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply]
  exact (map_mul _ _ _).trans ((congrArg (· * _) (differences_src_tgt e₀ P R)).trans (map_mul _ _ _).symm)

omit [LinearOrder σ] [Fintype σ] in
/-- A sum over the terms of `Q` at one end and of `E` at the other end of an edge is zero if the polynomial propagator is zero. -/
theorem sum_edgeMap {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] (Λ : MvPolynomial (Fin H) ℂ →ₗ[ℂ] Grassmann σ) (c : ℂ) (f : I₁ → I₂ → ℂ)
    (Z : I₁ → I₂ → MvPolynomial (Fin H) ℂ) (h : ∑ i, ∑ j, f i j • Z i j = 0) :
    ∑ i, ∑ j, (c * f i j) • Λ (Z i j) = 0 := by
  have h1 := congrArg (fun x => c • Λ x) h
  simpa only [map_zero, smul_zero, map_sum, Finset.smul_sum, map_smul, smul_smul] using h1

/-- **The letters which are paired**: the sum over the terms in which `Q` acts on one end of an edge is zero, because `Q` annihilates the
propagator. The sum contains all choices of the terms of `E` for the letters. -/
theorem sum_paired (hQ : Q.Annihilates E) (q : Fin l) (hq : q ∉ unused p) :
    ∑ α : (i : Fin l) → (E.coeff (a₁ i)).support, ∑ κ, wordPrefixSign G.odd (choiceLabels E a₁ α) q •
      markedValue G Q φ L (choiceLabels E a₁ α) p (choicePoly E a₁ U α) q κ = 0 := by
  have hq0 : ∃ e₀, q ∈ ends (label p e₀) := by
    simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hq
    obtain ⟨e, he, hqe⟩ := hq
    obtain ⟨e₀, rfl⟩ := label_surj p e he
    exact ⟨e₀, hqe⟩
  obtain ⟨e₀, hqe⟩ := hq0
  have hlt := p.prop.ordered _ (label_mem p e₀)
  have h1 : (ofLex (label p e₀)).1 ∈ ends (label p e₀) := by simp [ends]
  have h2 : (ofLex (label p e₀)).2 ∈ ends (label p e₀) := by simp [ends]
  rcases Finset.mem_insert.mp hqe with h0 | h0
  · subst h0
    refine sum_eq_zero_of_partial_sums (ofLex (label p e₀)).2 _ fun α => ?_
    obtain ⟨c, W, hW⟩ := markedValue_edge Q E φ L a₁ p U e₀ hlt.ne h1 h2 α
    refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun s _ => ?_)).trans
      (sum_edgeMap (edgeMap φ L p (choiceLabels E a₁ α ∘ freeLabel p) e₀ W) c _ _
        (hQ.1 (α (ofLex (label p e₀)).1).val (a₁ (ofLex (label p e₀)).2)))
    rw [hW, exteriorValue_edge]
    congr 2
    rw [Fields.coeff, ite_eq_right hlt.ne, Function.update_self, Function.update_of_ne hlt.ne', Function.update_self]
    rfl
  · have h0 := Finset.mem_singleton.mp h0
    subst h0
    refine sum_eq_zero_of_partial_sums (ofLex (label p e₀)).1 _ fun α => ?_
    obtain ⟨c, W, hW⟩ := markedValue_edge Q E φ L a₁ p U e₀ hlt.ne' h2 h1 α
    refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun s _ => ?_)).trans
      (sum_edgeMap (edgeMap φ L p (choiceLabels E a₁ α ∘ freeLabel p) e₀ W) c _ _
        (hQ.2 (α (ofLex (label p e₀)).2).val (a₁ (ofLex (label p e₀)).1)))
    rw [hW, mul_comm (placeJet _ _), exteriorValue_edge]
    congr 2
    rw [Fields.coeff, ite_eq_right hlt.ne, Function.update_self, Function.update_of_ne hlt.ne, Function.update_self]
    rfl

end Sum

end PairedLetters

section AllLetters
open Operator Koszul MvPolynomial Graph

variable {ι₁ ι σ J K : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] {H T l n : ℕ} {odd₁ : ι₁ → Bool}
  {G : PairingData ι H T} (Q : OddFieldMap G.odd H K) (E : JetEmbedding odd₁ G.odd H) (φ : TestField G.odd H T σ J) (L : ℝ)
  {w : Fin l → Fin (n+1)} (a₁ : Fin l → ι₁) (p : Matching w) (U : Jets (Fin l) H)

/-- **The sum over all letters**: if `Q` annihilates the propagator, the sum over the terms in which `Q` acts on one of the letters is the
coefficient of `θ` in the value for the test field `φ + θ Q φ`. -/
theorem sum_letters (hQ : Q.Annihilates E) (hd : 0 < H + T) (hw : Monotone w) (h0 : 0 < (unused p).card) :
    ∑ α : (i : Fin l) → (E.coeff (a₁ i)).support, ∑ q, ∑ κ,
      (wordPrefixSign G.odd (choiceLabels E a₁ α) q * (-1 : ℂ) ^ (n * (H+T))) •
        markedValue G Q φ L (choiceLabels E a₁ α) p (choicePoly E a₁ U α) q κ =
      (-1 : ℂ) ^ (H+T) • ∑ α : (i : Fin l) → (E.coeff (a₁ i)).support,
        firstCoeff σ (jetMatchingValue G (φ.varyBy Q) L (choiceLabels E a₁ α) p (choicePoly E a₁ U α)) := by
  have h1 (α : (i : Fin l) → (E.coeff (a₁ i)).support) : ∑ q ∈ unused p, ∑ κ,
      (wordPrefixSign G.odd (choiceLabels E a₁ α) q * (-1 : ℂ) ^ (n * (H+T))) •
        markedValue G Q φ L (choiceLabels E a₁ α) p (choicePoly E a₁ U α) q κ =
      (-1 : ℂ) ^ (H+T) • firstCoeff σ (jetMatchingValue G (φ.varyBy Q) L (choiceLabels E a₁ α) p (choicePoly E a₁ U α)) := by
    rw [← sum_free G Q φ L _ p _ hd hw h0]
    have h2 : unused p = Finset.univ.map (freeLabel p).toEmbedding := (Finset.map_orderEmbOfFin_univ (unused p) rfl).symm
    conv_lhs => rw [h2]
    rw [Finset.sum_map]
    rfl
  have h3 : ∑ α : (i : Fin l) → (E.coeff (a₁ i)).support, ∑ q ∈ (unused p)ᶜ, ∑ κ,
      (wordPrefixSign G.odd (choiceLabels E a₁ α) q * (-1 : ℂ) ^ (n * (H+T))) •
        markedValue G Q φ L (choiceLabels E a₁ α) p (choicePoly E a₁ U α) q κ = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q hq => ?_
    have h4 := congrArg ((-1 : ℂ) ^ (n * (H+T)) • ·) (sum_paired Q E φ L a₁ p U hQ q (Finset.mem_compl.mp hq))
    simp only [smul_zero, Finset.smul_sum, smul_smul] at h4
    simpa only [mul_comm] using h4
  have h5 (α : (i : Fin l) → (E.coeff (a₁ i)).support) := (Finset.sum_add_sum_compl (unused p) fun q => ∑ κ,
    (wordPrefixSign G.odd (choiceLabels E a₁ α) q * (-1 : ℂ) ^ (n * (H+T))) •
      markedValue G Q φ L (choiceLabels E a₁ α) p (choicePoly E a₁ U α) q κ).symm
  rw [Finset.sum_congr rfl fun α _ => h5 α, Finset.sum_add_distrib, h3, add_zero, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ => h1 α

end AllLetters

end Pairing
end HTProof
end

module

public import HTProof.Fields.CoefficientWords
public import HTProof.Fields.Embeddings.Brackets
public import HTProof.Fields.ParameterMaps
public import HTProof.Fields.TreeLevel
public import HTProof.Fields.TwoWords
public import Mathlib.Data.List.Sort

/-!
# The binary bracket of a theory whose propagators contain derivatives

Layer F. For `ħ = 0` the brackets of more than two words are zero (`JetEmbedding.effWordBracket_classical_eq_zero`), and the bracket of two words
is a sum over their contractions: one letter of each word is removed, the polynomial propagator of the two letters acts by derivatives, and the
result has the sign for moving the letters (`JetEmbedding.effBinaryContraction`, `JetEmbedding.effWordBracket_binary_classical`). So for a ring of
even parameters with `ħ = 0` the sum `η g` is one half of the binary bracket (`JetEmbedding.eta_classical_comm`).

*Proof.* A Laman graph without loops has one edge (`laman_tree`). The value of a matching with one pair is known from `HTProof.Fields.SinglePair` and its sign
from `HTProof.Fields.TwoWords`. The polynomial propagator is an additional polynomial in the derivatives of the first letter.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Koszul LoopPolynomial Graph MvPolynomial TensorProduct

open scoped Classical

/-! ### Without loops only one contraction contributes -/

section ClassicalVanishing

variable {ι₁ ι₂ R : Type} [Ring R] [Algebra ℂ R] {odd₁ : ι₁ → Bool} {H T : ℕ}

/-- For `ħ = 0` a matching contributes only if it consists of one pair, between two words. -/
private theorem classical_term (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    (hd : 0 < H + T) {n l : ℕ} {w : Fin l → Fin (n + 1)} (a : Fin l → ι₁) (p : Matching w)
    (U : Jets (Fin l) H) (c : R) (h : ¬(n = 1 ∧ p.val.card = 1)) :
    (trivialPairing odd₁ H T).realizeClass (a ∘ freeLabel p)
      (jetClass _ _ (E.effOutputPoly G a p U)) ⊗ₜ[ℂ] ((0 : R) ^ loops (n + 1) p.val.card * c) =
        0 := by
  by_cases hl : loops (n + 1) p.val.card = 0
  · have hok : ¬(p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty) := fun hok =>
      h (laman_tree (graph p) hd
        (hok.2.1.connected hd (Finset.card_pos.mpr hok.1)) hok.2.1 hl)
    rw [JetEmbedding.effOutputPoly, ite_eq_right hok, map_zero, map_zero, TensorProduct.zero_tmul]
  · rw [zero_pow hl, zero_mul, TensorProduct.tmul_zero]

/-- For `ħ = 0` the bracket of more than two words is zero. -/
theorem JetEmbedding.effWordBracket_classical_eq_zero (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H) (hd : 0 < H + T)
    {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → JetWord ι₁ H) (t : Fin (n + 1) → ℕ)
    (r : Fin (n + 1) → R) :
    E.effWordBracket G x t r (0 : R) = 0 :=
  Finset.sum_eq_zero fun p _ => classical_term G E hd _ p _ _ (by omega)

/-- For `ħ = 0` the terms with more than two couplings are zero. -/
theorem JetEmbedding.effEtaOrder_classical_eq_zero {β : Type} [Fintype β]
    (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H) (hd : 0 < H + T)
    (X : β → JetWord ι₁ H) (v : β → ℕ) (c : β → R) {k : ℕ} (hk : 1 ≤ k) :
    E.effEtaOrder G X v c (0 : R) k = 0 := by
  rw [JetEmbedding.effEtaOrder, Finset.sum_eq_zero, smul_zero]
  intro e _
  exact E.effWordBracket_classical_eq_zero G hd (by omega : 2 ≤ k + 1) _ _ _

/-- For `ħ = 0` only the binary bracket contributes. -/
theorem JetEmbedding.effFiniteEta_classical {β : Type} [Fintype β]
    (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H) (hd : 0 < H + T)
    (X : β → JetWord ι₁ H) (v : β → ℕ) (c : β → R) (b : ℕ) :
    E.effFiniteEta G X v c (0 : R) b =
      if 2 < b then E.effEtaOrder G X v c (0 : R) 0 else 0 := by
  unfold JetEmbedding.effFiniteEta
  by_cases hb : 2 < b
  · rw [ite_eq_left hb]
    refine Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) fun k _ hk =>
      E.effEtaOrder_classical_eq_zero G hd X v c (Nat.pos_of_ne_zero hk)
  · rw [ite_eq_right hb, show b - 2 = 0 by omega, Finset.range_zero, Finset.sum_empty]

end ClassicalVanishing

/-! ### Words without one letter -/

section Rest

variable {ι : Type} {H : ℕ}

/-- The product of the letters of a word other than the letter `k`. -/
def wordRest (odd : ι → Bool) (y : JetWord ι H) (k : Fin y.len) : Alg odd H :=
  (((List.finRange y.len).filter (· ≠ k)).map
    fun r => polyDeriv odd (y.jet r) (jet odd (y.label r) 0)).prod

/-- An ordered product is the product of the list of its factors. -/
theorem orderedProduct_eq_list_prod {A : Type} [Ring A] {m : ℕ} (f : Fin m → A) :
    orderedProduct f = ((List.finRange m).map f).prod := by
  induction m with
  | zero =>
    rw [List.finRange_zero, List.map_nil, List.prod_nil]
    rfl
  | succ m ih =>
    rw [orderedProduct, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
      ih (fun r => f r.succ)]
    rfl

/-- The letters of a word other than `k`, in their order. -/
theorem wordRest_succAbove (odd : ι → Bool) {n : ℕ} (hn : 0 < n + 1) (a : Fin (n + 1) → ι)
    (P : Fin (n + 1) → MvPolynomial (Fin H) ℂ) (k : Fin (n + 1)) :
    wordRest odd ⟨n + 1, hn, a, P⟩ k = orderedProduct fun r : Fin n =>
      polyDeriv odd (P (k.succAbove r)) (jet odd (a (k.succAbove r)) 0) := by
  have h : (List.finRange (n + 1)).filter (· ≠ k) = (List.finRange n).map k.succAbove := by
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·))
      ((List.pairwise_lt_finRange _).filter _) ?_ fun r => ?_
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange n).imp fun h => k.strictMono_succAbove h
    · simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_map, decide_eq_true_eq]
      exact ⟨fun h => Fin.exists_succAbove_eq h, fun ⟨s, hs⟩ => hs ▸ Fin.succAbove_ne k s⟩
  rw [orderedProduct_eq_list_prod, wordRest]
  change (((List.finRange (n + 1)).filter (· ≠ k)).map _).prod = _
  rw [h, List.map_map]
  rfl

theorem wordPrefixSign_eq (odd : ι → Bool) {n : ℕ} (a : Fin (n + 1) → ι) (k : Fin (n + 1)) :
    wordPrefixSign odd a k = (-1) ^ oddBefore (odd ∘ a) k := by
  rw [wordPrefixSign, oddPlaces, Finset.filter_filter, Finset.card_filter, oddBefore]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  cases h : odd (a r) <;> by_cases hr : r < k <;> simp [h, hr]

theorem degree_eq (odd : ι → Bool) {n : ℕ} (hn : 0 < n + 1) (a : Fin (n + 1) → ι)
    (P : Fin (n + 1) → MvPolynomial (Fin H) ℂ) :
    degree odd ⟨n + 1, hn, a, P⟩ = oddTotal (odd ∘ a) := by
  rw [degree, oddPlaces, Finset.card_filter, oddTotal]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (if odd (a r) = true then 1 else 0) = (odd (a r)).toNat
  cases odd (a r) <;> rfl

/-- The sign for moving the letter `i` of the first word and the letter `j` of the second word to the front. -/
def binarySign (odd : ι → Bool) (y₀ y₁ : JetWord ι H)
    (i : Fin y₀.len) (j : Fin y₁.len) : ℂ :=
  (if odd (y₀.label i) = true then wordPrefixSign odd y₀.label i else 1) *
    (if odd (y₁.label j) = true then
      (-1 : ℂ) ^ (degree odd y₀ - (odd (y₀.label i)).toNat) *
        wordPrefixSign odd y₁.label j
     else 1)

/-- This sign if the first word is odd and the two letters have the same parity. -/
theorem binarySign_odd_same (odd : ι → Bool) (y₀ y₁ : JetWord ι H)
    (i : Fin y₀.len) (j : Fin y₁.len)
    (hdeg : (-1 : ℂ) ^ degree odd y₀ = -1)
    (hpar : odd (y₀.label i) = odd (y₁.label j)) :
    binarySign odd y₀ y₁ i j =
      if odd (y₀.label i) = true then
        wordPrefixSign odd y₀.label i * wordPrefixSign odd y₁.label j
      else 1 := by
  unfold binarySign
  rw [← hpar]
  cases ho : odd (y₀.label i)
  · simp
  · simp only [↓reduceIte, Bool.toNat_true]
    have hpos : 1 ≤ degree odd y₀ := by
      unfold degree
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩⟩
    have hsub : (-1 : ℂ) ^ (degree odd y₀ - 1) = 1 := by
      have heq : degree odd y₀ = (degree odd y₀ - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      rw [heq, pow_succ] at hdeg
      linear_combination -hdeg
    rw [hsub, one_mul]

theorem binarySign_eq_pairSign (odd : ι → Bool) {m n : ℕ} (hm : 0 < m + 1) (hn : 0 < n + 1)
    (a : Fin (m + 1) → ι) (P : Fin (m + 1) → MvPolynomial (Fin H) ℂ) (b : Fin (n + 1) → ι)
    (Q : Fin (n + 1) → MvPolynomial (Fin H) ℂ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    binarySign odd ⟨m + 1, hm, a, P⟩ ⟨n + 1, hn, b, Q⟩ i j = pairSign (odd ∘ a) (odd ∘ b) i j := by
  have h : oddTotal (odd ∘ a) = (odd (a i)).toNat + oddTotal ((odd ∘ a) ∘ i.succAbove) :=
    Fin.sum_univ_succAbove _ i
  rw [binarySign, degree_eq]
  change (if odd (a i) = true then wordPrefixSign odd a i else 1) *
    (if odd (b j) = true then (-1 : ℂ) ^ (oddTotal (odd ∘ a) - (odd (a i)).toNat) *
      wordPrefixSign odd b j else 1) = _
  rw [wordPrefixSign_eq, wordPrefixSign_eq, h, pairSign]
  simp only [Function.comp_apply, Nat.add_sub_cancel_left]
  cases odd (a i) <;> cases odd (b j) <;> simp [pow_add]

end Rest

/-! ### The value of one contraction -/

section OnePair

variable {ι₁ ι₂ : Type} {odd₁ : ι₁ → Bool} {H T l k m n : ℕ}

/-- A polynomial in the derivatives of one more letter. -/
private theorem rename_mul_tensorJets (u : Fin l → MvPolynomial (Fin H) ℂ) (s : Fin l)
    (F : MvPolynomial (Fin H) ℂ) :
    rename (fun c => (s, c)) F * tensorJets u = tensorJets (Function.update u s (F * u s)) := by
  rw [tensorJets, tensorJets, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self, map_mul, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun r hr => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

/-- A polynomial in the total derivatives acts by derivatives. -/
private theorem realize_total_poly (G : PairingData ι₁ H T) (a : Fin l → ι₁)
    (V : MvPolynomial (Fin H) ℂ) (Q : Jets (Fin l) H) :
    (G.fields.letters a).realize (aeval (fun c => total c) V * Q) =
      polyDeriv G.odd V ((G.fields.letters a).realize Q) := by
  induction V using MvPolynomial.induction_on generalizing Q with
  | C z =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, polyDeriv_C]
  | add V W hV hW => rw [map_add, add_mul, map_add, hV, hW, map_add, LinearMap.add_apply]
  | mul_X V c hV =>
    rw [map_mul (aeval _), aeval_X, mul_assoc, hV, Letters.realize_total, map_mul (polyDeriv _),
      mul_apply_eq_comp, polyDeriv_X]

/-- The value of one contraction of two consecutive words. -/
private theorem realize_pairPolynomial (G : PairingData ι₁ H T) (a : Fin (m + 1) → ι₁)
    (P : Fin (m + 1) → MvPolynomial (Fin H) ℂ) (b : Fin (n + 1) → ι₁)
    (Q : Fin (n + 1) → MvPolynomial (Fin H) ℂ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (G.fields.letters ((Fin.append a b : Fin _ → ι₁) ∘ survivors i j)).realize
        (pairPolynomial (side (m + 1) (n + 1)) (Fin.castAdd (n + 1) i) (Fin.natAdd (m + 1) j)
          (Fin.append P Q) (survivors i j)) =
      polyDeriv G.odd (substNeg H (P i) * Q j) (orderedProduct fun r : Fin m =>
          polyDeriv G.odd (P (i.succAbove r)) (jet G.odd (a (i.succAbove r)) 0)) *
        orderedProduct fun r : Fin n =>
          polyDeriv G.odd (Q (j.succAbove r)) (jet G.odd (b (j.succAbove r)) 0) := by
  have hm (c : Fin H) : momentum (side (m + 1) (n + 1) ∘ survivors i j) c =
      rename (Prod.map (Fin.castAdd n) id) (total c) := by
    rw [momentum, Fin.sum_univ_add, total, map_sum]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_)
      (Finset.sum_eq_zero fun r _ => ?_)).trans (add_zero _)
    · simp [survivors, side_left, rename_X]
    · simp [survivors, side_right]
  have h1 (V : MvPolynomial (Fin H) ℂ) :
      aeval (fun c => momentum (side (m + 1) (n + 1) ∘ survivors i j) c) V =
        rename (Prod.map (Fin.castAdd n) id) (aeval (fun c => total c) V) := by
    simp only [hm]
    exact (DFunLike.congr_fun (comp_aeval (R := ℂ) (fun c => (total c : Jets (Fin m) H))
      (rename (Prod.map (Fin.castAdd n) id))) V).symm
  have h2 (V : MvPolynomial (Fin H) ℂ) :
      aeval (fun c => -momentum (side (m + 1) (n + 1) ∘ survivors i j) c) V =
        aeval (fun c => momentum (side (m + 1) (n + 1) ∘ survivors i j) c) (substNeg H V) := by
    have h : (aeval fun c => momentum (side (m + 1) (n + 1) ∘ survivors i j) c).comp
        (substNeg H) = aeval fun c => -momentum (side (m + 1) (n + 1) ∘ survivors i j) c := by
      refine MvPolynomial.algHom_ext fun c => ?_
      simp [substNeg_X]
    exact (DFunLike.congr_fun h V).symm
  have hp : pairPolynomial (side (m + 1) (n + 1)) (Fin.castAdd (n + 1) i)
      (Fin.natAdd (m + 1) j) (Fin.append P Q) (survivors i j) =
      rename (Prod.map (Fin.castAdd n) id)
          (aeval (fun c => total c) (substNeg H (P i) * Q j) *
            tensorJets fun r => P (i.succAbove r)) *
        rename (Prod.map (Fin.natAdd m) id) (tensorJets fun r => Q (j.succAbove r)) := by
    rw [pairPolynomial, Fin.prod_univ_add, h2, ← map_mul, h1]
    simp only [Fin.append_left, Fin.append_right, survivors, Function.comp_apply, tensorJets,
      map_mul, map_prod, rename_rename, mul_assoc]
    rfl
  have hf : (G.fields.letters ((Fin.append a b : Fin _ → ι₁) ∘ survivors i j)).first =
      G.fields.letters (a ∘ i.succAbove) := by
    simp [Letters.first, Fields.letters, survivors]
  have hs : (G.fields.letters ((Fin.append a b : Fin _ → ι₁) ∘ survivors i j)).second =
      G.fields.letters (b ∘ j.succAbove) := by
    simp [Letters.second, Fields.letters, survivors]
  rw [hp, Letters.realize_append, hf, hs, realize_total_poly, realize_tensorJets_eq_orderedProduct,
    realize_tensorJets_eq_orderedProduct]
  rfl

/-- The local functional of one contraction, in terms of the enumeration `g` of the remaining letters. -/
private theorem effOutputPoly_onePair (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    (hd : 0 < H + T) {w : Fin l → Fin 2} (hw : Monotone w) {s t : Fin l}
    (hs : w s = 0) (ht : w t = 1) (a : Fin l → ι₁) (u : Fin l → MvPolynomial (Fin H) ℂ)
    {g : Fin k → Fin l} (hg : StrictMono g) (hu : ∀ i, (i ≠ s ∧ i ≠ t) ↔ ∃ r, g r = i) :
    (trivialPairing odd₁ H T).realizeClass (a ∘ freeLabel (onePair hw hs ht))
        (jetClass _ _ (E.effOutputPoly G a (onePair hw hs ht) (tensorJets u))) =
      if 0 < k then (diagonal (H + T) 2 * signs (oddPlaces odd₁ a) (grouped w)
          (grouped (rankOf (onePair hw hs ht)))) •
        algToIn odd₁ H (((trivialPairing odd₁ H T).fields.letters (a ∘ g)).realize
          (pairPolynomial w s t (Function.update u s (E.effPair G rfl (a s) (a t) * u s)) g))
      else 0 := by
  let p := onePair hw hs ht
  have hc : (unused p).card = k := by
    have h : unused p = Finset.univ.map ⟨g, hg.injective⟩ := by
      ext i
      simp [p, mem_unused_onePair, hu]
    rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hL : (graph p).Laman H T := (graph p : Graph 2 1).laman_one_edge H T
  by_cases hk : 0 < k
  swap
  · rw [ite_eq_right hk, JetEmbedding.effOutputPoly, ite_eq_right, map_zero, map_zero]
    rintro ⟨-, -, h⟩
    exact hk (hc ▸ Finset.card_pos.mpr h)
  let v := Function.update u s (E.effPair G rfl (a s) (a t) * u s)
  have hf := freeLabel_unique p hg (fun i => (mem_unused_onePair hw hs ht i).trans (hu i))
    (fun {k} f => algToIn odd₁ H (((trivialPairing odd₁ H T).fields.letters (a ∘ f)).realize
      (pairPolynomial w s t v f)))
  have he := Finset.mem_singleton.mp (label_mem p (⟨0, Nat.one_pos⟩ : Fin 1))
  have h1 : (ofLex (label p (⟨0, Nat.one_pos⟩ : Fin 1))).1 = s :=
    congrArg (fun e : Edge l => (ofLex e).1) he
  have h2 : (ofLex (label p (⟨0, Nat.one_pos⟩ : Fin 1))).2 = t :=
    congrArg (fun e : Edge l => (ofLex e).2) he
  have hplace : places p s = .inl (⟨0, Nat.one_pos⟩ : Fin 1) :=
    ((places p).symm_apply_eq.mp (show (places p).symm (.inl (⟨0, Nat.one_pos⟩ : Fin 1)) = s
      from h1)).symm
  -- the polynomial propagator acts on the first letter of the pair
  have hX : (∏ e : Fin p.val.card, srcLift (k := (unused p).card) e
      (E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2))) *
        arrange p (tensorJets u) = arrange p (tensorJets v) := by
    rw [← rename_mul_tensorJets, map_mul]
    congr 1
    refine (Fin.prod_univ_one _).trans ?_
    rw [arrange, rename_rename]
    change rename _ (E.effPair G rfl (a (ofLex (label p (⟨0, Nat.one_pos⟩ : Fin 1))).1)
      (a (ofLex (label p (⟨0, Nat.one_pos⟩ : Fin 1))).2)) = _
    rw [h1, h2]
    exact congrArg (fun f => rename f (E.effPair G rfl (a s) (a t)))
      (funext fun c => Prod.ext hplace.symm rfl)
  rw [ite_eq_left hk, JetEmbedding.effOutputPoly,
    ite_eq_left ⟨Finset.singleton_nonempty _, hL, Finset.card_pos.mp (hc ▸ hk)⟩, map_smul, map_smul,
    realizeClass_eq_algToIn, ← hf, ← wickJet_onePair hw hs ht hd v, hX]
  rfl

end OnePair

/-! ### The binary bracket -/

section BinaryContraction

variable {ι₁ ι₂ R : Type} [Ring R] [Algebra ℂ R] {odd₁ : ι₁ → Bool} {H T : ℕ}

/-- **The binary contraction of two words**: a sum over the pairs of letters. -/
def JetEmbedding.effBinaryContraction (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    (y₀ y₁ : JetWord ι₁ H) : In odd₁ H :=
  if 2 < y₀.len + y₁.len then
    ∑ i : Fin y₀.len, ∑ j : Fin y₁.len,
      (diagonal (H + T) 2 * binarySign odd₁ y₀ y₁ i j) •
        algToIn odd₁ H
          (polyDeriv odd₁ (substNeg H (E.effPair G rfl (y₀.label i) (y₁.label j) * y₀.jet i) *
              y₁.jet j)
            (wordRest odd₁ y₀ i) * wordRest odd₁ y₁ j)
  else 0

/-- The sum over the matchings of two words. -/
private theorem sum_matchings (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    (hd : 0 < H + T) {m n : ℕ} (hm : 0 < m + 1) (hn : 0 < n + 1) (a : Fin (m + 1) → ι₁)
    (P : Fin (m + 1) → MvPolynomial (Fin H) ℂ) (b : Fin (n + 1) → ι₁)
    (Q : Fin (n + 1) → MvPolynomial (Fin H) ℂ) :
    (∑ p : Matching (side (m + 1) (n + 1)) with p.val.card = 1,
      (trivialPairing odd₁ H T).realizeClass ((Fin.append a b : Fin _ → ι₁) ∘ freeLabel p)
        (jetClass _ _ (E.effOutputPoly G (Fin.append a b) p (tensorJets (Fin.append P Q))))) =
      E.effBinaryContraction G ⟨m + 1, hm, a, P⟩ ⟨n + 1, hn, b, Q⟩ := by
  let w := side (m + 1) (n + 1)
  let f : Fin (m + 1) → {s // w s = 0} := fun i => ⟨Fin.castAdd (n + 1) i, side_left i⟩
  let g : Fin (n + 1) → {t // w t = 1} := fun j => ⟨Fin.natAdd (m + 1) j, side_right j⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i i' h => Fin.castAdd_injective _ _ (congrArg Subtype.val h), ?_⟩
    rintro ⟨r, hr⟩
    induction r using Fin.addCases with
    | left r => exact ⟨r, rfl⟩
    | right r => exact absurd ((side_right r).symm.trans hr) (by decide)
  have hg : Function.Bijective g := by
    refine ⟨fun i i' h => Fin.natAdd_injective _ _ (congrArg Subtype.val h), ?_⟩
    rintro ⟨r, hr⟩
    induction r using Fin.addCases with
    | left r => exact absurd ((side_left r).symm.trans hr) (by decide)
    | right r => exact ⟨r, rfl⟩
  have key (i : Fin (m + 1)) (j : Fin (n + 1)) :
      (trivialPairing odd₁ H T).realizeClass ((Fin.append a b : Fin _ → ι₁) ∘
          freeLabel (onePair (side_mono (m + 1) (n + 1)) (side_left i) (side_right j)))
        (jetClass _ _ (E.effOutputPoly G (Fin.append a b)
          (onePair (side_mono (m + 1) (n + 1)) (side_left i) (side_right j))
            (tensorJets (Fin.append P Q)))) =
      if 0 < m + n then (diagonal (H + T) 2 *
          binarySign odd₁ ⟨m + 1, hm, a, P⟩ ⟨n + 1, hn, b, Q⟩ i j) •
        algToIn odd₁ H (polyDeriv odd₁ (substNeg H (E.effPair G rfl (a i) (b j) * P i) * Q j)
          (wordRest odd₁ ⟨m + 1, hm, a, P⟩ i) * wordRest odd₁ ⟨n + 1, hn, b, Q⟩ j)
      else 0 := by
    have hs : oddPlaces odd₁ (Fin.append a b) = Finset.univ.filter fun r =>
        (Fin.append (odd₁ ∘ a) (odd₁ ∘ b) : Fin _ → Bool) r = true := by
      ext r
      simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
      induction r using Fin.addCases <;> simp
    have hu : Function.update (Fin.append P Q) (Fin.castAdd (n + 1) i)
        (E.effPair G rfl (a i) (b j) * P i) =
          Fin.append (Function.update P i (E.effPair G rfl (a i) (b j) * P i)) Q := by
      funext r
      induction r using Fin.addCases with
      | left r =>
        rw [Fin.append_left]
        by_cases hr : r = i
        · subst hr
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hr,
            Function.update_of_ne fun h => hr (Fin.castAdd_injective _ _ h), Fin.append_left]
      | right r =>
        rw [Fin.append_right, Function.update_of_ne, Fin.append_right]
        intro h
        have := congrArg Fin.val h
        rw [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    rw [effOutputPoly_onePair G E hd (side_mono (m + 1) (n + 1)) (side_left i) (side_right j) _ _
      (survivors_mono i j) (mem_survivors i j), hs, signs_side, binarySign_eq_pairSign,
      Fin.append_left, Fin.append_right, Fin.append_left, hu,
      realize_pairPolynomial (trivialPairing odd₁ H T), Function.update_self, wordRest_succAbove,
      wordRest_succAbove]
    simp only [Function.update_of_ne (Fin.succAbove_ne i _)]
  rw [sum_onePair (side_mono (m + 1) (n + 1)), ← hf.sum_comp, JetEmbedding.effBinaryContraction]
  change (∑ i, _) = if 2 < (m + 1) + (n + 1) then _ else _
  by_cases h : 0 < m + n
  · rw [ite_eq_left (by omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hg.sum_comp]
    exact Finset.sum_congr rfl fun j _ => (key i j).trans (ite_eq_left h)
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hg.sum_comp]
    exact Finset.sum_eq_zero fun j _ => (key i j).trans (ite_eq_right h)

/-- **The bracket of two words for** `ħ = 0` is their binary contraction. -/
theorem JetEmbedding.effWordBracket_binary_classical (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H) (hd : 0 < H + T)
    (x : Fin 2 → JetWord ι₁ H) (t : Fin 2 → ℕ) (r : Fin 2 → R) :
    E.effWordBracket G x t r (0 : R) =
      E.effBinaryContraction G (x 0) (x 1) ⊗ₜ[ℂ]
        collect (degree odd₁ ∘ x) t r Finset.univ := by
  rw [JetEmbedding.effWordBracket]
  generalize collect (degree odd₁ ∘ x) t r Finset.univ = c
  -- only the matchings with one pair contribute
  have h1 : (∑ p : Matching (JetWord.owner x),
      (trivialPairing odd₁ H T).realizeClass (labels x ∘ freeLabel p)
        (jetClass _ _ (E.effOutputPoly G (labels x) p (tensorJets (jets x)))) ⊗ₜ[ℂ]
          ((0 : R) ^ loops 2 p.val.card * c)) =
      (∑ p : Matching (JetWord.owner x) with p.val.card = 1,
        (trivialPairing odd₁ H T).realizeClass (labels x ∘ freeLabel p)
          (jetClass _ _ (E.effOutputPoly G (labels x) p (tensorJets (jets x))))) ⊗ₜ[ℂ] c := by
    rw [TensorProduct.sum_tmul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · rw [hp, show loops 2 1 = 0 from rfl, pow_zero, one_mul]
    · exact classical_term G E hd _ p _ _ fun h => hp h.2
  refine h1.trans (congrArg (· ⊗ₜ[ℂ] c) ?_)
  -- the two words in one row
  have hx : x = ![x 0, x 1] := by
    funext v
    fin_cases v <;> rfl
  rw [hx]
  change _ = E.effBinaryContraction G (x 0) (x 1)
  generalize x 0 = y₀
  generalize x 1 = y₁
  obtain ⟨_ | m, hm, a, P⟩ := y₀
  · exact absurd hm (lt_irrefl 0)
  obtain ⟨_ | n, hn, b, Q⟩ := y₁
  · exact absurd hn (lt_irrefl 0)
  rw [← sum_matchings G E hd hm hn]
  have hr (v : Fin 2) : JetWord.Reads (side (m + 1) (n + 1)) (Fin.append a b) (Fin.append P Q) v
      ((![⟨m + 1, hm, a, P⟩, ⟨n + 1, hn, b, Q⟩] : Fin 2 → JetWord ι₁ H) v) := by
    fin_cases v
    · refine ⟨Fin.castAdd (n + 1), fun _ _ h => h, side_left, fun _ => Fin.append_left _ _ _,
        fun _ => Fin.append_left _ _ _, fun r hr => ?_⟩
      induction r using Fin.addCases with
      | left r => exact ⟨r, rfl⟩
      | right r => exact absurd ((side_right r).symm.trans hr) (by decide)
    · refine ⟨Fin.natAdd (m + 1), fun _ _ h => Nat.add_lt_add_left h _, side_right,
        fun _ => Fin.append_right _ _ _, fun _ => Fin.append_right _ _ _, fun r hr => ?_⟩
      induction r using Fin.addCases with
      | left r => exact absurd ((side_left r).symm.trans hr) (by decide)
      | right r => exact ⟨r, rfl⟩
  exact (JetWord.reads_unique (side (m + 1) (n + 1)) (Fin.append a b) (Fin.append P Q) _
    (side_mono (m + 1) (n + 1)) hr (fun {_} w A u _ => ∑ p : Matching w with p.val.card = 1,
      (trivialPairing odd₁ H T).realizeClass (A ∘ freeLabel p)
        (jetClass _ _ (E.effOutputPoly G A p (tensorJets u))))).symm

/-- **The sum** `η` **for** `ħ = 0` and even parameters: one half of the sum of the binary contractions. -/
theorem JetEmbedding.eta_classical_comm {R : Type} [CommRing R] [Algebra ℂ R]
    (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    (hd : 0 < H + T) (hG : G.fields.Compatible)
    (I : Ideal R) (b : ℕ) (hb : I ^ b = ⊥) (hb3 : 2 < b)
    (g : G.SpaceAt (commParameters I b hb 0) (H + T))
    {β : Type} [Fintype β] (X : β → JetWord ι₁ H) (c : β → R)
    (hp : ∀ i, (-1 : ℂ) ^ degree odd₁ (X i) = (-1 : ℂ) ^ (H + T))
    (hc : ∀ i, c i ∈ I)
    (he : (E.inMap.rTensor R) ((trivialPairing odd₁ H T).present X c) = g.val) :
    (G.eta hd hG (commParameters I b hb 0) g).val =
      (E.inMap.rTensor R)
        ((2 : ℂ)⁻¹ • ∑ i : β, ∑ j : β,
          E.effBinaryContraction G (X i) (X j) ⊗ₜ[ℂ] (c i * c j)) := by
  let P := commParameters I b hb (0 : R)
  have heta := E.eta_embedded_eq G hd hG P g X (fun _ => 0) c
    (fun i => by simpa using hp i) hc (fun i => by simp [P]) he
  rw [heta]
  refine congrArg (E.inMap.rTensor R) ?_
  change E.effFiniteEta G X (fun _ => 0) c (0 : R) b = _
  rw [E.effFiniteEta_classical G hd X (fun _ => 0) c b, ite_eq_left hb3, JetEmbedding.effEtaOrder,
    show (Nat.factorial (0 + 2) : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num, ← (finTwoArrowEquiv β).symm.sum_comp,
    Fintype.sum_prod_type]
  refine congrArg ((2 : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [E.effWordBracket_binary_classical G hd]
  exact congrArg (E.effBinaryContraction G (X i) (X j) ⊗ₜ[ℂ] ·) (collect_two _ _)

end BinaryContraction

end HTProof.Pairing
end

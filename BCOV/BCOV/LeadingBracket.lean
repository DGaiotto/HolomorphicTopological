module

public import BCOV.DiskMonomials
public import BCOV.LevelBound
public import BCOV.OpenProjection

/-!
# Brackets with the Chern-Simons action and with the disks

At rank `K` the binary bracket of two multi-trace monomials is the sum of the classical binary
contractions of their words, weighted by the coefficients of the monomials
(`evalUnivIn_bracket₂`): a matching of two words that satisfies the Laman condition has exactly one
pair. The matchings without open pairs give the closed channel of the binary contraction
(`evalUnivIn_closedBracket`), because they are the matchings that contribute when the pairing is
restricted to the closed fields.

* `lead_hcs`: the bracket of `STr(A A A)` with a monomial is three times the Chern-Simons
  differential of the monomial.
* `lead_disk`: the closed contractions of a monomial with the disks that couple to `μ_{I,k}`,
  `|I| = r`, vanish for `k > 0`. For `k = 0` they are the part of the closed differential
  `univDisk1ClosedDerivIn` that adds `r + 1` open letters.

The contractions of an arbitrary word with the Chern-Simons action and with the disks at `k = 0`
are known from `hcs_binary_eq_hcsDerivIn` and `disk1Closed_binary_eq_disk1ClosedDerivIn`, where the
action and the disks are given by explicit words with explicit coefficients. Since the coefficients
of an ordered expansion are unique, these are also the words and coefficients that enter the
bracket. It is enough to compare
the evaluations at all ranks (`eval_faithful`). The disks with different `r` are separated by the
number of open letters.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### The binary bracket of two words -/

private theorem collect_one {n : ℕ} (f : Fin n → ℕ) :
    collect f (fun _ => 0) (fun _ => (1 : ℂ)) Finset.univ = 1 := by
  have h : ∀ L : List (Fin n), koszulPairs (fun i j => interchange 0 (f j)) L = 1 := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih => rw [koszulPairs, ih]; simp [interchange]
  unfold collect
  rw [h]
  simp

/-- The contributions of all matchings of two words add up to the classical binary contraction. -/
theorem sum_matching_eq_effBinaryContraction {ι₁ ι₂ : Type} {odd₁ : ι₁ → Bool}
    (G : PairingData ι₂ 3 0) (E : JetEmbedding odd₁ G.odd 3) (x : Fin (1 + 1) → JetWord ι₁ 3) :
    ∑ p : Matching (owner x), (trivialPairing odd₁ 3 0).realizeClass (labels x ∘ freeLabel p)
        (jetClass _ _ (E.effOutputPoly G (labels x) p (tensorJets (jets x)))) =
      E.effBinaryContraction G (x 0) (x 1) := by
  have h := E.effWordBracket_binary_classical G (by norm_num) x (fun _ => 0) (fun _ => (1 : ℂ))
  rw [collect_one] at h
  have h' := congrArg (TensorProduct.rid ℂ _) h
  rw [TensorProduct.rid_tmul, one_smul] at h'
  rw [← h', JetEmbedding.effWordBracket, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [TensorProduct.rid_tmul, collect_one, mul_one]
  by_cases hL : (graph p).Laman 3 0
  · have hl : loops (1 + 1) p.val.card = 0 := by
      have hc := (matching_laman _ p hL).1
      unfold loops
      omega
    rw [hl, pow_zero, one_smul]
  · unfold JetEmbedding.effOutputPoly
    rw [ite_eq_right fun h => hL h.2.1, map_zero, map_zero, smul_zero]

/-! ### The closed channel as a contraction with a restricted pairing -/

/-- The pairing of the doubled theory, restricted to the closed fields. -/
private def closedPairing (A : TracedSuperAlg) : PairingData (DoubledField A) 3 0 where
  odd := (doubledPairing A).odd
  pair a b := match a with
    | .openF _ => 0
    | _ => (doubledPairing A).pair a b
  parity i j h := by
    cases i with
    | openF a => exact (h rfl).elim
    | alphaTilde I => exact (doubledPairing A).parity _ _ h
    | alpha I => exact (doubledPairing A).parity _ _ h
    | higher I k => exact (doubledPairing A).parity _ _ h

/-- The embedding of the physical fields, for the restricted pairing. -/
private def closedEmb (A : TracedSuperAlg) :
    JetEmbedding (bcovOdd A) (closedPairing A).odd 3 := bcovEmbedding A

private theorem bcovEmbedCoeff_closed_openF (A : TracedSuperAlg) (I : Finset (Fin 3)) (k : ℕ)
    (a : A.Index) : bcovEmbedCoeff A (.closed I k) (.openF a) = 0 := by
  cases k <;> simp [bcovEmbedCoeff]

private theorem closedEmb_effPair_closed (A : TracedSuperAlg) (I : Finset (Fin 3)) (k : ℕ)
    (y : BCOVField A) :
    (closedEmb A).effPair (closedPairing A) rfl (.closed I k) y =
      (bcovEmb A).effPair (doubledPairing A) rfl (.closed I k) y := by
  unfold JetEmbedding.effPair
  refine Finsupp.sum_congr fun α hα => ?_
  cases α with
  | openF a => exact (Finsupp.mem_support_iff.mp hα (bcovEmbedCoeff_closed_openF A I k a)).elim
  | alphaTilde J => rfl
  | alpha J => rfl
  | higher J m => rfl

private theorem closedEmb_effPair_open (A : TracedSuperAlg) (a : A.Index) (y : BCOVField A) :
    (closedEmb A).effPair (closedPairing A) rfl (.openF a) y = 0 := by
  unfold JetEmbedding.effPair closedEmb bcovEmbedding
  dsimp only [bcovEmbedCoeff]
  rw [Finsupp.sum_single_index (by simp [closedPairing])]
  exact Finset.sum_eq_zero fun β _ => by simp [closedPairing]

/-- The binary contraction for the restricted pairing is the closed channel. -/
private theorem effBinaryContraction_closedPairing (A : TracedSuperAlg)
    (y₀ y₁ : JetWord (BCOVField A) 3) :
    (closedEmb A).effBinaryContraction (closedPairing A) y₀ y₁ =
      closedChannelContraction A y₀ y₁ := by
  unfold JetEmbedding.effBinaryContraction closedChannelContraction
  split_ifs with hlen
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    cases hi : y₀.label i with
    | openF a =>
      rw [closedEmb_effPair_open]
      simp [isClosedField]
    | closed I k =>
      rw [closedEmb_effPair_closed]
      cases hj : y₁.label j with
      | closed J m => simp [isClosedField]
      | openF b =>
        have h0 : (bcovEmb A).effPair (doubledPairing A) rfl (.closed I k) (.openF b) = 0 :=
          bcov_effPair_closed_open A I k b
        rw [h0]
        simp [isClosedField]
  · rfl

/-- The output polynomial for the restricted pairing keeps the matchings without open pairs. -/
private theorem effOutputPoly_closedPairing (K : ℕ) {l n : ℕ} {w : Fin l → Fin (n + 1)}
    {κ : Fin l → Kind} {a : Fin l → BCOVField (glSuper K)} (ha : a ∈ labellings K κ)
    (p : Matching w) (U : Jets (Fin l) 3) :
    (closedEmb (glSuper K)).effOutputPoly (closedPairing (glSuper K)) a p U =
      if (openEdges κ p).card = 0 then
        (bcovEmb (glSuper K)).effOutputPoly (doubledPairing (glSuper K)) a p U else 0 := by
  have ha' : ∀ i, a i ∈ labelSet K (κ i) := Fintype.mem_piFinset.mp ha
  have hopen : ∀ i, κ i = none → ∃ d, a i = .openF d := by
    intro i hi
    have h := ha' i
    rw [hi] at h
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp h
    exact ⟨d, hd.symm⟩
  have hclosed : ∀ i, κ i ≠ none → ∃ I k, a i = .closed I k := by
    intro i hi
    obtain ⟨⟨I, k⟩, hk⟩ := Option.ne_none_iff_exists'.mp hi
    have h := ha' i
    rw [hk] at h
    exact ⟨I, k, Finset.mem_singleton.mp h⟩
  split_ifs with h
  · have hne : ∀ e : Fin p.val.card, κ (ofLex (label p e)).1 ≠ none := by
      intro e he
      have hm : label p e ∈ openEdges κ p := Finset.mem_filter.mpr ⟨label_mem p e, he⟩
      rw [Finset.card_eq_zero.mp h] at hm
      exact absurd hm (Finset.notMem_empty _)
    have hprod : (∏ e : Fin p.val.card, srcLift (k := (unused p).card) e
          ((closedEmb (glSuper K)).effPair (closedPairing (glSuper K)) rfl
            (a (ofLex (label p e)).1) (a (ofLex (label p e)).2))) =
        ∏ e : Fin p.val.card, srcLift (k := (unused p).card) e
          ((bcovEmb (glSuper K)).effPair (doubledPairing (glSuper K)) rfl
            (a (ofLex (label p e)).1) (a (ofLex (label p e)).2)) := by
      refine Finset.prod_congr rfl fun e _ => ?_
      obtain ⟨I, k, hk⟩ := hclosed _ (hne e)
      rw [hk, closedEmb_effPair_closed]
    unfold JetEmbedding.effOutputPoly
    rw [hprod]
  · obtain ⟨e, he⟩ := Finset.card_ne_zero.mp h
    obtain ⟨he, hκ⟩ := Finset.mem_filter.mp he
    obtain ⟨i, rfl⟩ := label_surj p e he
    obtain ⟨d, hd⟩ := hopen _ hκ
    unfold JetEmbedding.effOutputPoly
    split_ifs
    · rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [hd, closedEmb_effPair_open, map_zero]), zero_mul]
      change _ • linearI (graph p) 0 (freeOwner p) 0 = 0
      rw [map_zero, smul_zero]
    · rfl

/-! ### The binary brackets at rank `K` -/

private theorem sum_piFinset_two {α : Fin (1 + 1) → Type} {β : Type} [AddCommMonoid β]
    (S : ∀ v, Finset (α v)) (G : α 0 → α 1 → β) :
    ∑ a ∈ Fintype.piFinset S, G (a 0) (a 1) = ∑ a ∈ S 0, ∑ b ∈ S 1, G a b := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun a => (a 0, a 1))
    (fun b => (piFinTwoEquiv α).symm b) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have h := Fintype.mem_piFinset.mp ha
    exact Finset.mem_product.mpr ⟨h 0, h 1⟩
  · intro b hb
    obtain ⟨h₀, h₁⟩ := Finset.mem_product.mp hb
    exact Fintype.mem_piFinset.mpr (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)
  · intro a _
    exact (piFinTwoEquiv α).symm_apply_apply a
  · intro b _
    exact (piFinTwoEquiv α).apply_symm_apply b
  · intro a _
    rfl

private theorem labels_mem {K n : ℕ} (M : Fin (n + 1) → Mono DIdx)
    (h : ∀ v, 0 < (M v).letters.length)
    {a : ∀ v, Fin (M v).letters.length → BCOVField (glSuper K)}
    (ha : a ∈ Fintype.piFinset fun v => labellings K (kindWord (M v) (h v)).label) :
    labels (fun v => monoWord K (M v) (h v) (a v)) ∈ labellings K (labels (kindWords M h)) := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  exact Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp ha (owner (kindWords M h) i))
    (ofLex (index (kindWords M h) i)).2

/-- If the matchings in `S` contribute `Φ` to the bracket of any two words of the monomials `x` and
`y`, then they contribute to the bracket of `x` and `y` the sum of the values of `Φ` on their words,
weighted by the coefficients of the monomials. -/
private theorem evalUnivIn_sum_bracketAt (K : ℕ) {x y : Mono DIdx}
    (hx : 0 < x.letters.length) (hy : 0 < y.letters.length) (hxG : x.Good) (hyG : y.Good)
    (S : Finset (Matching (owner (kindWords (n := 1) ![x, y] (pair_pos hx hy)))))
    (Φ : JetWord (BCOVField (glSuper K)) 3 → JetWord (BCOVField (glSuper K)) 3 →
      In (bcovOdd (glSuper K)) 3)
    (h : ∀ a ∈ Fintype.piFinset fun v : Fin (1 + 1) =>
        labellings K (kindWord ((![x, y] : Fin 2 → Mono DIdx) v) (pair_pos hx hy v)).label,
      ∑ p ∈ S, (trivialPairing (bcovOdd (glSuper K)) 3 0).realizeClass
        (labels (fun v => monoWord K ((![x, y] : Fin 2 → Mono DIdx) v) (pair_pos hx hy v) (a v)) ∘
          freeLabel p)
        (jetClass _ _ ((bcovEmbedding (glSuper K)).effOutputPoly (doubledPairing (glSuper K))
          (labels fun v => monoWord K ((![x, y] : Fin 2 → Mono DIdx) v) (pair_pos hx hy v) (a v)) p
          (tensorJets (jets fun v =>
            monoWord K ((![x, y] : Fin 2 → Mono DIdx) v) (pair_pos hx hy v) (a v))))) =
      Φ (monoWord K x hx (a 0)) (monoWord K y hy (a 1))) :
    evalUnivIn K (∑ p ∈ S, bracketAt (n := 1) ![x, y] (pair_pos hx hy) p) =
      ∑ b ∈ monoLabellings K y, monoCoeff K y b • ∑ a ∈ monoLabellings K x, monoCoeff K x a •
        Φ (monoWord K x hx a) (monoWord K y hy b) := by
  have hG : ∀ v : Fin (1 + 1), ((![x, y] : Fin 2 → Mono DIdx) v).Good :=
    Fin.forall_fin_two.mpr ⟨hxG, hyG⟩
  rw [map_sum, Finset.sum_congr rfl fun p _ =>
    ((bracketAt_spec (n := 1) ![x, y] (pair_pos hx hy) hG p).1 K).symm, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a ha => ?_).trans ((sum_piFinset_two
    (fun v : Fin (1 + 1) => monoLabellings K ((![x, y] : Fin 2 → Mono DIdx) v))
    fun a b => (monoCoeff K x a * monoCoeff K y b) •
      Φ (monoWord K x hx a) (monoWord K y hy b)).trans ?_)
  · rw [← Finset.smul_sum, Fin.prod_univ_two]
    exact congrArg (_ • ·) (h a ha)
  · refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm, mul_smul]

/-- The binary bracket at rank `K` is the sum of the contractions of the words of the two
monomials, weighted by the coefficients of the monomials. -/
theorem evalUnivIn_bracket₂ (K : ℕ) {x y : Mono DIdx}
    (hx : 0 < x.letters.length) (hy : 0 < y.letters.length) (hxG : x.Good) (hyG : y.Good) :
    evalUnivIn K (bracket₂ x y hx hy) =
      ∑ b ∈ monoLabellings K y, monoCoeff K y b •
        ∑ a ∈ monoLabellings K x, monoCoeff K x a •
          (bcovEmb (glSuper K)).effBinaryContraction (doubledPairing (glSuper K))
            (monoWord K x hx a) (monoWord K y hy b) :=
  evalUnivIn_sum_bracketAt K hx hy hxG hyG Finset.univ _ fun a _ =>
    sum_matching_eq_effBinaryContraction (doubledPairing (glSuper K)) (bcovEmb (glSuper K))
      fun v => monoWord K ((![x, y] : Fin 2 → Mono DIdx) v) (pair_pos hx hy v) (a v)

/-- The closed contractions of two monomials at rank `K` are given by the closed channel of the
contractions of their words. -/
theorem evalUnivIn_closedBracket (K : ℕ) {x y : Mono DIdx}
    (hx : 0 < x.letters.length) (hy : 0 < y.letters.length) (hxG : x.Good) (hyG : y.Good) :
    evalUnivIn K (closedBracket x y) =
      ∑ b ∈ monoLabellings K y, monoCoeff K y b •
        ∑ a ∈ monoLabellings K x, monoCoeff K x a •
          closedChannelContraction (glSuper K) (monoWord K x hx a) (monoWord K y hy b) := by
  rw [closedBracket, dite_eq_left ⟨hx, hy⟩]
  refine evalUnivIn_sum_bracketAt K hx hy hxG hyG _ _ fun a ha => ?_
  rw [Finset.sum_filter]
  refine Eq.trans ?_ ((sum_matching_eq_effBinaryContraction (closedPairing (glSuper K))
    (closedEmb (glSuper K)) fun v => monoWord K ((![x, y] : Fin 2 → Mono DIdx) v)
      (pair_pos hx hy v) (a v)).trans (effBinaryContraction_closedPairing (glSuper K) _ _))
  refine Finset.sum_congr rfl fun p _ => ?_
  have hl := labels_mem (n := 1) ![x, y] (pair_pos hx hy) ha
  have he := effOutputPoly_closedPairing K hl p
    (tensorJets (jets fun v => monoWord K ((![x, y] : Fin 2 → Mono DIdx) v)
      (pair_pos hx hy v) (a v)))
  refine Eq.trans ?_ (congrArg (fun P => (trivialPairing (bcovOdd (glSuper K)) 3 0).realizeClass
    (labels (fun v => monoWord K ((![x, y] : Fin 2 → Mono DIdx) v) (pair_pos hx hy v) (a v)) ∘
      freeLabel p) (jetClass _ _ P)) he).symm
  split_ifs
  · rfl
  · rw [map_zero, map_zero]

/-! ### Coefficients of the Chern-Simons action and of the disks -/

/-- Suppose that the labellings of the letters are the values of an injective map `e`, and that the
ordered expansion of a monomial at one tuple of distinct derivative indices has coefficients `D`.
Then a sum over the labellings, weighted by the coefficients of the monomial, is a sum over the
parameters of `e`, weighted by `D`. -/
private theorem sum_coeff_eq {K l : ℕ} {β : Type} [Fintype β] {κ : Fin l → Kind}
    {C : (Fin l → BCOVField (glSuper K)) → ℂ} (e : β → Fin l → BCOVField (glSuper K))
    (he : Function.Injective e) (hs : ∀ a, a ∈ labellings K κ ↔ ∃ b, e b = a) (D : β → ℂ)
    (q : Fin l → DIdx) (hq : Function.Injective q)
    (h : ∑ a ∈ labellings K κ,
        C a • orderedProduct (fun i => jet (bcovOdd (glSuper K)) (a i) (q i)) =
      ∑ b, D b • orderedProduct (fun i => jet (bcovOdd (glSuper K)) (e b i) (q i)))
    {M : Type} [AddCommMonoid M] [Module ℂ M] (Φ : (Fin l → BCOVField (glSuper K)) → M) :
    ∑ a ∈ labellings K κ, C a • Φ a = ∑ b, D b • Φ (e b) := by
  have hsum : ∀ {M : Type} [AddCommMonoid M] (F : (Fin l → BCOVField (glSuper K)) → M),
      ∑ a ∈ labellings K κ, F a = ∑ b, F (e b) := by
    intro M _ F
    have hm : labellings K κ = Finset.univ.map ⟨e, he⟩ := by
      ext a
      rw [hs]
      simp
    rw [hm, Finset.sum_map]
    rfl
  have hC : ∀ b, C (e b) = D b := by
    have h' := orderedProduct_coeff_unique q hq (labellings K κ) C (Function.extend e D 0) (by
      rw [h, hsum]
      exact Finset.sum_congr rfl fun b _ => by rw [he.extend_apply])
    intro b
    rw [h' (e b) ((hs _).mpr ⟨b, rfl⟩), he.extend_apply]
  rw [hsum]
  exact Finset.sum_congr rfl fun b _ => by rw [hC]

private theorem mem_labelSet_none {K : ℕ} {a : BCOVField (glSuper K)} :
    a ∈ labelSet K none ↔ ∃ u, .openF u = a := by
  simp [labelSet]

private theorem mem_labelSet_some {K : ℕ} {I : Finset (Fin 3)} {k : ℕ}
    {a : BCOVField (glSuper K)} : a ∈ labelSet K (some (I, k)) ↔ .closed I k = a := by
  rw [labelSet, Finset.mem_singleton, eq_comm]

private theorem jet_openF_zero (K : ℕ) (u : (glSuper K).Index) :
    jet (bcovOdd (glSuper K)) (.openF u) 0 = openJet (glSuper K) u := rfl

private theorem jet_openF_single (K : ℕ) (c : Fin 3) (u : (glSuper K).Index) :
    jet (bcovOdd (glSuper K)) (.openF u) (Pi.single c 1) = openDerivJet (glSuper K) c u := by
  unfold openDerivJet openJet
  rw [step, zero_add]

private theorem evalTraceAlgFun_one (K : ℕ) :
    evalTraceAlgFun (glSuper K) [0] =
      ∑ u : (glSuper K).Index, (glSuper K).str ((glSuper K).basis u) • openJet (glSuper K) u := rfl

private theorem evalTraceAlgFun_two (K : ℕ) (c : Fin 3) :
    evalTraceAlgFun (glSuper K) [0, Pi.single c 1] =
      matStr (glSuper K) (matMul (glSuper K) (fieldA (glSuper K)) (derivA (glSuper K) c)) := by
  unfold evalTraceAlgFun derivA fieldA
  simp only [evalMatWordFun, jet_openF_single, jet_openF_zero]

private theorem evalTraceAlgFun_three (K : ℕ) (c d : Fin 3) :
    evalTraceAlgFun (glSuper K) [0, Pi.single c 1, Pi.single d 1] =
      matStr (glSuper K) (matMul (glSuper K) (matMul (glSuper K) (fieldA (glSuper K))
        (derivA (glSuper K) c)) (derivA (glSuper K) d)) := by
  rw [matMul_assoc]
  unfold evalTraceAlgFun derivA fieldA
  simp only [evalMatWordFun, jet_openF_single, jet_openF_zero]

/-- A trace of three letters has the coefficients `superCubic`. -/
private theorem sum_trace_three {K : ℕ} {κ : Fin 3 → Kind} (hκ : ∀ i, κ i = none)
    {C : (Fin 3 → BCOVField (glSuper K)) → ℂ}
    (hC : IsCoeff K [.trace (List.finRange 3)] κ C) {M : Type} [AddCommMonoid M] [Module ℂ M]
    (Φ : (Fin 3 → BCOVField (glSuper K)) → M) :
    ∑ a ∈ labellings K κ, C a • Φ a =
      ∑ p : (glSuper K).Index × (glSuper K).Index × (glSuper K).Index,
        superCubic (glSuper K) p.1 p.2.1 p.2.2 • Φ ![.openF p.1, .openF p.2.1, .openF p.2.2] := by
  let e : (glSuper K).Index × (glSuper K).Index × (glSuper K).Index → Fin 3 →
      BCOVField (glSuper K) := fun p => ![.openF p.1, .openF p.2.1, .openF p.2.2]
  let q : Fin 3 → DIdx := ![0, Pi.single 0 1, Pi.single 1 1]
  have hq : Function.Injective q := by decide
  have he : Function.Injective e := by
    rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ h
    have h0 := BCOVField.openF.inj (congrFun h 0)
    have h1 := BCOVField.openF.inj (congrFun h 1)
    have h2 := BCOVField.openF.inj (congrFun h 2)
    exact Prod.ext h0 (Prod.ext h1 h2)
  have hs : ∀ a, a ∈ labellings K κ ↔ ∃ p, e p = a := by
    intro a
    simp only [labellings, Fintype.mem_piFinset, hκ, mem_labelSet_none, Fin.forall_fin_succ,
      Fin.forall_fin_zero, and_true]
    constructor
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
      refine ⟨(u, v, w), funext fun i => ?_⟩
      fin_cases i
      · exact hu
      · exact hv
      · exact hw
    · rintro ⟨p, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  refine sum_coeff_eq e he hs (fun p => superCubic (glSuper K) p.1 p.2.1 p.2.2) q hq
    ((hC q).symm.trans ?_) Φ
  have hev : evalMono K q [.trace (List.finRange 3)] =
      evalTraceAlgFun (glSuper K) [0, Pi.single 0 1, Pi.single 1 1] := mul_one _
  rw [hev, evalTraceAlgFun_three, matStr_fieldA_derivA_derivA]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => ?_
  rw [← jet_openF_zero, ← jet_openF_single, ← jet_openF_single]
  simp [orderedProduct, e, q, mul_assoc]

/-- A closed letter times a trace has the coefficients of the trace. These are read off from the
expansion of the trace at one tuple of distinct derivative indices. -/
private theorem sum_closed_trace {K m : ℕ} {β : Type} [Fintype β]
    {d : β → Fin m → (glSuper K).Index} (hd : Function.Bijective d) {D : β → ℂ}
    {q : Fin m → DIdx} (hq : Function.Injective q) {x₀ : DIdx} (hx₀ : ∀ i, q i ≠ x₀)
    (hT : evalTraceAlgFun (glSuper K) (List.ofFn q) =
      ∑ b, D b • orderedProduct fun i => jet (bcovOdd (glSuper K)) (.openF (d b i)) (q i))
    {I : Finset (Fin 3)} {k : ℕ} {κ : Fin (m + 1) → Kind} (h₀ : κ 0 = some (I, k))
    (hκ : ∀ i : Fin m, κ i.succ = none) {C : (Fin (m + 1) → BCOVField (glSuper K)) → ℂ}
    (hC : IsCoeff K [.closed I k 0, .trace ((List.finRange m).map Fin.succ)] κ C)
    {M : Type} [AddCommMonoid M] [Module ℂ M] (Φ : (Fin (m + 1) → BCOVField (glSuper K)) → M) :
    ∑ a ∈ labellings K κ, C a • Φ a =
      ∑ b, D b • Φ (Fin.cons (.closed I k) fun i => .openF (d b i)) := by
  have he : Function.Injective fun b : β =>
      (Fin.cons (.closed I k) fun i => .openF (d b i) : Fin (m + 1) → BCOVField (glSuper K)) := by
    intro b b' h
    refine hd.1 (funext fun i => BCOVField.openF.inj ?_)
    simpa using congrFun h i.succ
  have hs : ∀ a, a ∈ labellings K κ ↔ ∃ b : β, (Fin.cons (.closed I k) fun i => .openF (d b i) :
      Fin (m + 1) → BCOVField (glSuper K)) = a := by
    intro a
    simp only [labellings, Fintype.mem_piFinset, Fin.forall_fin_succ, h₀, hκ, mem_labelSet_none,
      mem_labelSet_some]
    constructor
    · rintro ⟨h, h'⟩
      choose u hu using h'
      obtain ⟨b, rfl⟩ := hd.2 u
      exact ⟨b, funext (Fin.cases h hu)⟩
    · rintro ⟨b, rfl⟩
      exact ⟨rfl, fun i => ⟨_, rfl⟩⟩
  have hq' : Function.Injective (Fin.cons x₀ q : Fin (m + 1) → DIdx) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => hx₀ i hi, hq⟩
  refine sum_coeff_eq _ he hs D _ hq' ((hC _).symm.trans ?_) Φ
  have hev : evalMono K (Fin.cons x₀ q : Fin (m + 1) → DIdx)
      [.closed I k 0, .trace ((List.finRange m).map Fin.succ)] =
      jet (bcovOdd (glSuper K)) (.closed I k) x₀ * evalTraceAlgFun (glSuper K) (List.ofFn q) := by
    rw [List.ofFn_eq_map]
    simp [evalMono, evalFac, Function.comp_def]
  rw [hev, hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm, orderedProduct]
  rfl

/-- A monomial with a single trace is determined by its marks. -/
private theorem eq_of_map_trace {α β : Type} (f : α → β) {L₀ : Mono α} {w : List β}
    (h : L₀.map f = [.trace w]) : L₀ = [.trace L₀.marks] := by
  obtain ⟨g, rfl, hg⟩ := List.map_eq_singleton_iff.mp h
  cases g with
  | closed I k x => simp [Fac.map] at hg
  | trace v => simp [Mono.marks, Mono.letters, Fac.letters, Function.comp_def]

/-- A monomial with one closed letter and one trace is determined by its marks. -/
private theorem eq_of_map_closed_trace {l : ℕ} {β : Type} (f : Fin (l + 1) → β)
    {L₀ : Mono (Fin (l + 1))} (h₁ : L₀.marks = List.finRange (l + 1)) {I : Finset (Fin 3)} {k : ℕ}
    {x : β} {w : List β} (h₂ : L₀.map f = [.closed I k x, .trace w]) :
    L₀ = [.closed I k 0, .trace ((List.finRange l).map Fin.succ)] := by
  obtain ⟨g, L, rfl, hg, hL⟩ := List.map_eq_cons_iff.mp h₂
  obtain ⟨g', rfl, hg'⟩ := List.map_eq_singleton_iff.mp hL
  cases g with
  | trace v => simp [Fac.map] at hg
  | closed J m y =>
    cases g' with
    | closed J m y => simp [Fac.map] at hg'
    | trace v =>
      simp only [Fac.map, Fac.closed.injEq] at hg
      obtain ⟨rfl, rfl, _⟩ := hg
      have h : Mono.marks [.closed J m y, .trace v] = y :: v := by
        simp [Mono.marks, Mono.letters, Fac.letters, Function.comp_def]
      rw [h, List.finRange_succ] at h₁
      obtain ⟨rfl, rfl⟩ := List.cons.inj h₁
      rfl

private theorem good_trace {w : List DIdx} (hw : w ≠ []) : Mono.Good [.trace w] := by
  intro f hf
  rw [List.mem_singleton.mp hf]
  exact hw

/-- The trace in a disk with one closed insertion is not empty. -/
theorem good_closed_trace {I : Finset (Fin 3)} {k : ℕ} {x : DIdx} {w : List DIdx}
    (hw : w ≠ []) : Mono.Good [.closed I k x, .trace w] := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · trivial
  · rw [List.mem_singleton.mp hf]
    exact hw

private theorem jetWord_congr {ι : Type} {H n : ℕ} {h h' : 0 < n} {a a' : Fin n → ι}
    {u u' : Fin n → MvPolynomial (Fin H) ℂ} (ha : a = a') (hu : u = u') :
    (⟨n, h, a, u⟩ : JetWord ι H) = ⟨n, h', a', u'⟩ := by
  subst ha hu
  rfl

private theorem orders_single_eq_X (c : Fin 3) :
    orders (Pi.single c 1 : DIdx) = MvPolynomial.X c := by
  fin_cases c <;> simp [orders, Fin.prod_univ_three]

/-- `STr(A A A)` is presented by the words `hcsWord` with coefficients `superCubic`. -/
private theorem sum_hcsMono (K : ℕ) {M : Type} [AddCommMonoid M] [Module ℂ M]
    (Φ : JetWord (BCOVField (glSuper K)) 3 → M) :
    ∑ a ∈ monoLabellings K hcsMono, monoCoeff K hcsMono a • Φ (monoWord K hcsMono hcsMono_pos a) =
      ∑ p : (glSuper K).Index × (glSuper K).Index × (glSuper K).Index,
        superCubic (glSuper K) p.1 p.2.1 p.2.2 • Φ (hcsWord (glSuper K) p) := by
  obtain ⟨L₀, h₁, h₂, _, hC, _⟩ := monoCoeff_spec K hcsMono (good_trace (by simp))
  have hL := eq_of_map_trace _ h₂
  rw [h₁] at hL
  rw [hL] at hC
  have hκ : ∀ i : Fin 3, (hcsMono.letters.get i).1 = none := by
    intro i
    fin_cases i <;> rfl
  refine (sum_trace_three hκ hC fun a => Φ (monoWord K hcsMono hcsMono_pos a)).trans ?_
  refine Finset.sum_congr rfl fun p _ => congrArg (fun w => _ • Φ w) ?_
  refine jetWord_congr rfl (funext fun i => ?_)
  change Fin 3 at i
  fin_cases i <;> exact orders_zero

/-- The monomial `μ_{∅,0} STr(A)`. -/
private def diskMono₀ : Mono DIdx := [.closed ∅ 0 0, .trace [0]]

/-- The monomial `μ_{{b},0} STr(A ∂_b A)`. -/
private def diskMono₁ (b : Fin 3) : Mono DIdx := [.closed {b} 0 0, .trace [0, Pi.single b 1]]

/-- The monomial `μ_{{b,c},0} STr(A ∂_b A ∂_c A)`. -/
private def diskMono₂ (b c : Fin 3) : Mono DIdx :=
  [.closed {b, c} 0 0, .trace [0, Pi.single b 1, Pi.single c 1]]

private theorem diskMono₀_pos : 0 < diskMono₀.letters.length := Nat.succ_pos _
private theorem diskMono₁_pos (b : Fin 3) : 0 < (diskMono₁ b).letters.length := Nat.succ_pos _
private theorem diskMono₂_pos (b c : Fin 3) : 0 < (diskMono₂ b c).letters.length := Nat.succ_pos _

/-- `μ_{∅,0} STr(A)` is presented by the words `disk0Word`. -/
private theorem sum_diskMono₀ (K : ℕ) {M : Type} [AddCommMonoid M] [Module ℂ M]
    (Φ : JetWord (BCOVField (glSuper K)) 3 → M) :
    ∑ a ∈ monoLabellings K diskMono₀, monoCoeff K diskMono₀ a •
        Φ (monoWord K diskMono₀ diskMono₀_pos a) =
      ∑ u : (glSuper K).Index,
        (glSuper K).str ((glSuper K).basis u) • Φ (disk0Word (glSuper K) u) := by
  obtain ⟨L₀, h₁, h₂, _, hC, _⟩ := monoCoeff_spec K diskMono₀ (good_closed_trace (by simp))
  rw [eq_of_map_closed_trace (l := 1) _ h₁ h₂] at hC
  have hd : Function.Bijective fun (u : (glSuper K).Index) => (![u] : Fin 1 → (glSuper K).Index) :=
    ⟨fun u v h => congrFun h 0, fun a => ⟨a 0, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩⟩
  have hq : Function.Injective (![0] : Fin 1 → DIdx) := by decide
  have hx : ∀ i, (![0] : Fin 1 → DIdx) i ≠ Pi.single 2 1 := by decide
  refine (sum_closed_trace (m := 1) hd hq hx (D := fun u => (glSuper K).str ((glSuper K).basis u))
    ?_ rfl (fun i => by fin_cases i; rfl) hC
    fun a => Φ (monoWord K diskMono₀ diskMono₀_pos a)).trans ?_
  · refine (evalTraceAlgFun_one K).trans (Finset.sum_congr rfl fun u _ => ?_)
    rw [← jet_openF_zero]
    simp [orderedProduct]
  · refine Finset.sum_congr rfl fun u _ => congrArg (fun w => _ • Φ w) ?_
    refine jetWord_congr (funext fun i => ?_) (funext fun i => ?_) <;> change Fin 2 at i <;>
      fin_cases i
    · rfl
    · rfl
    · exact orders_zero
    · exact orders_zero

/-- `μ_{{b},0} STr(A ∂_b A)` is presented by the words `disk10Word`. -/
private theorem sum_diskMono₁ (K : ℕ) (b : Fin 3) {M : Type} [AddCommMonoid M]
    [Module ℂ M] (Φ : JetWord (BCOVField (glSuper K)) 3 → M) :
    ∑ a ∈ monoLabellings K (diskMono₁ b), monoCoeff K (diskMono₁ b) a •
        Φ (monoWord K (diskMono₁ b) (diskMono₁_pos b) a) =
      ∑ p : (glSuper K).Index × (glSuper K).Index,
        (glSuper K).metric p.1 p.2 • Φ (disk10Word (glSuper K) (b, p)) := by
  obtain ⟨L₀, h₁, h₂, _, hC, _⟩ := monoCoeff_spec K (diskMono₁ b) (good_closed_trace (by simp))
  rw [eq_of_map_closed_trace (l := 2) _ h₁ h₂] at hC
  have hd : Function.Bijective fun (p : (glSuper K).Index × (glSuper K).Index) =>
      (![p.1, p.2] : Fin 2 → (glSuper K).Index) :=
    ⟨fun p r h => Prod.ext (congrFun h 0) (congrFun h 1),
      fun a => ⟨(a 0, a 1), funext fun i => by fin_cases i <;> rfl⟩⟩
  have hq : Function.Injective (![0, Pi.single 0 1] : Fin 2 → DIdx) := by decide
  have hx : ∀ i, (![0, Pi.single 0 1] : Fin 2 → DIdx) i ≠ Pi.single 2 1 := by decide
  refine (sum_closed_trace (m := 2) hd hq hx (D := fun p => (glSuper K).metric p.1 p.2)
    ?_ rfl (fun i => by fin_cases i <;> rfl) hC
    fun a => Φ (monoWord K (diskMono₁ b) (diskMono₁_pos b) a)).trans ?_
  · refine (evalTraceAlgFun_two K 0).trans ?_
    rw [matStr_fieldA_derivA, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← jet_openF_zero, ← jet_openF_single]
    simp [orderedProduct]
  · refine Finset.sum_congr rfl fun p _ => congrArg (fun w => _ • Φ w) ?_
    refine jetWord_congr (funext fun i => ?_) (funext fun i => ?_) <;> change Fin 3 at i <;>
      fin_cases i
    · rfl
    · rfl
    · rfl
    · exact orders_zero
    · exact orders_zero
    · exact orders_single_eq_X b

/-- `μ_{{b,c},0} STr(A ∂_b A ∂_c A)` is presented by the words `disk20Word`. -/
private theorem sum_diskMono₂ (K : ℕ) (b c : Fin 3) {M : Type}
    [AddCommMonoid M] [Module ℂ M] (Φ : JetWord (BCOVField (glSuper K)) 3 → M) :
    ∑ a ∈ monoLabellings K (diskMono₂ b c), monoCoeff K (diskMono₂ b c) a •
        Φ (monoWord K (diskMono₂ b c) (diskMono₂_pos b c) a) =
      ∑ p : (glSuper K).Index × (glSuper K).Index × (glSuper K).Index,
        superCubic (glSuper K) p.1 p.2.1 p.2.2 • Φ (disk20Word (glSuper K) (b, c, p)) := by
  obtain ⟨L₀, h₁, h₂, _, hC, _⟩ := monoCoeff_spec K (diskMono₂ b c) (good_closed_trace (by simp))
  rw [eq_of_map_closed_trace (l := 3) _ h₁ h₂] at hC
  have hd : Function.Bijective
      fun (p : (glSuper K).Index × (glSuper K).Index × (glSuper K).Index) =>
        (![p.1, p.2.1, p.2.2] : Fin 3 → (glSuper K).Index) :=
    ⟨fun p r h => Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2)),
      fun a => ⟨(a 0, a 1, a 2), funext fun i => by fin_cases i <;> rfl⟩⟩
  have hq : Function.Injective (![0, Pi.single 0 1, Pi.single 1 1] : Fin 3 → DIdx) := by decide
  have hx : ∀ i, (![0, Pi.single 0 1, Pi.single 1 1] : Fin 3 → DIdx) i ≠ Pi.single 2 1 := by decide
  refine (sum_closed_trace (m := 3) hd hq hx
    (D := fun p => superCubic (glSuper K) p.1 p.2.1 p.2.2)
    ?_ rfl (fun i => by fin_cases i <;> rfl) hC
    fun a => Φ (monoWord K (diskMono₂ b c) (diskMono₂_pos b c) a)).trans ?_
  · refine (evalTraceAlgFun_three K 0 1).trans ?_
    rw [matStr_fieldA_derivA_derivA]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => ?_
    rw [← jet_openF_zero, ← jet_openF_single, ← jet_openF_single]
    simp [orderedProduct, mul_assoc]
  · refine Finset.sum_congr rfl fun p _ => congrArg (fun w => _ • Φ w) ?_
    refine jetWord_congr (funext fun i => ?_) (funext fun i => ?_) <;> change Fin 4 at i <;>
      fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact orders_zero
    · exact orders_zero
    · exact orders_single_eq_X b
    · exact orders_single_eq_X c

/-! ### The bracket with the Chern-Simons action -/

/-- The binary bracket of `STr(A A A)` with a monomial is three times the Chern-Simons differential
of the monomial. -/
theorem lead_hcs :
  ∀ (y : Mono DIdx) (hy : 0 < y.letters.length), y.Good →
    bracket₂ hcsMono y hcsMono_pos hy = (3 : ℂ) • univHcsDerivIn (monoIn y) := by
  intro y hy hyG
  apply sub_eq_zero.mp
  apply eval_faithful
  intro K
  rw [map_sub, sub_eq_zero, map_smul, evalUnivIn_univHcsDerivIn,
    evalUnivIn_bracket₂ K hcsMono_pos hy (good_trace (by simp)) hyG,
    (monoCoeff_spec K y hyG).evalUnivIn_monoIn hy, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := hcs_binary_eq_hcsDerivIn (glSuper K) (monoWord K y hy b)
  simp only [mul_smul] at h
  rw [← Finset.smul_sum] at h
  rw [map_smul, ← h, smul_comm (3 : ℂ), smul_smul (3 : ℂ), mul_inv_cancel₀ three_ne_zero, one_smul]
  exact congrArg (_ • ·) (sum_hcsMono K fun w =>
    (bcovEmb (glSuper K)).effBinaryContraction (doubledPairing (glSuper K)) w (monoWord K y hy b))

/-! ### The number of open letters -/

private theorem univOpenDegProjIn_typeSpan {o c h : ℕ} {g : ℤ} {x : UnivIn}
    (hx : x ∈ typeSpan o c h g) (N : ℕ) :
    univOpenDegProjIn N x = if N = o then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, _, hO, _, _, _, rfl⟩ := hx
    rw [monoIn_openDeg, hO]
    simp only [eq_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul c x _ hx => rw [map_smul, hx]; split_ifs <;> simp

private theorem univOpenDegProjIn_sum {ι : Type} {s : Finset ι} {f : ι → UnivIn} {N o : ℕ}
    (h : ∀ i ∈ s, univOpenDegProjIn N (f i) = if N = o then f i else 0) :
    univOpenDegProjIn N (∑ i ∈ s, f i) = if N = o then ∑ i ∈ s, f i else 0 := by
  rw [map_sum, Finset.sum_congr rfl h]
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

private theorem univOpenDegProjIn_sum_filter {ι : Type} [Fintype ι] {P : ι → Prop}
    [DecidablePred P] {f : ι → UnivIn} {N o : ℕ}
    (h : ∀ i, P i → univOpenDegProjIn N (f i) = if N = o then f i else 0) :
    univOpenDegProjIn N (∑ i ∈ Finset.univ.filter P, f i) =
      if N = o then ∑ i ∈ Finset.univ.filter P, f i else 0 :=
  univOpenDegProjIn_sum fun i hi => h i (Finset.mem_filter.mp hi).2

/-- The closed contractions preserve the number of open letters. -/
theorem univOpenDegProjIn_closedBracket {x y : Mono DIdx}
    (hxG : x.Good) (hyG : y.Good) (N : ℕ) :
    univOpenDegProjIn N (closedBracket x y) =
      if N = x.nO + y.nO then closedBracket x y else 0 := by
  unfold closedBracket
  by_cases h : 0 < x.letters.length ∧ 0 < y.letters.length
  · rw [dite_eq_left h]
    refine univOpenDegProjIn_sum_filter fun p hp => ?_
    rcases (bracketAt_spec (n := 1) ![x, y] (pair_pos h.1 h.2)
      (Fin.forall_fin_two.mpr ⟨hxG, hyG⟩) p).2 with
      h0 | ⟨_, _, o, c, t, hO, _, _, _, hs⟩
    · rw [h0, map_zero, ite_self]
    · rw [hp, Fin.sum_univ_two] at hO
      have ho : o = x.nO + y.nO := hO
      subst ho
      exact univOpenDegProjIn_typeSpan hs N
  · rw [dite_eq_right h, map_zero, ite_self]

/-! ### The closed contractions with the disks -/

/-- A word whose closed letters have no propagator has no closed contractions. -/
private theorem closedChannelContraction_eq_zero (A : TracedSuperAlg)
    {y₀ : JetWord (BCOVField A) 3}
    (h : ∀ i, isClosedField A (y₀.label i) = true → isDeadClosed A (y₀.label i) = true)
    (y₁ : JetWord (BCOVField A) 3) : closedChannelContraction A y₀ y₁ = 0 := by
  unfold closedChannelContraction
  split_ifs
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hc
    · rw [bcov_effPair_deadClosed_left A (h i hc.1)]
      simp
    · rfl
  · rfl

/-- If every closed letter `μ_{I,k}` of `x` has `k > 0` or `|I| = 3`, then `x` has no closed
contractions. -/
theorem closedBracket_eq_zero {x y : Mono DIdx}
    (hx : 0 < x.letters.length) (hy : 0 < y.letters.length) (hxG : x.Good) (hyG : y.Good)
    (h : ∀ z ∈ x.letters, ∀ I k, z.1 = some (I, k) → I = Finset.univ ∨ 0 < k) :
    closedBracket x y = 0 := by
  apply eval_faithful
  intro K
  rw [evalUnivIn_closedBracket K hx hy hxG hyG]
  refine Finset.sum_eq_zero fun b _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a ha => ?_)
  rw [closedChannelContraction_eq_zero, smul_zero]
  intro i hi
  have hm : a i ∈ labelSet K (x.letters.get i).1 := Fintype.mem_piFinset.mp ha i
  change isClosedField _ (a i) = true at hi
  change isDeadClosed _ (a i) = true
  cases hκ : (x.letters.get i).1 with
  | none =>
    rw [hκ] at hm
    obtain ⟨u, hu⟩ := mem_labelSet_none.mp hm
    rw [← hu] at hi
    exact absurd hi (by simp [isClosedField])
  | some z =>
    obtain ⟨I, k⟩ := z
    rw [hκ] at hm
    rw [← mem_labelSet_some.mp hm]
    exact decide_eq_true (h _ (List.get_mem _ _) I k hκ)

private theorem closedBracket_closed_trace_eq_zero
    {I : Finset (Fin 3)} {k : ℕ} {x : DIdx} {w : List DIdx} (h : I = Finset.univ ∨ 0 < k)
    (hG : Mono.Good [.closed I k x, .trace w]) {y : Mono DIdx} (hy : 0 < y.letters.length)
    (hyG : y.Good) : closedBracket [.closed I k x, .trace w] y = 0 := by
  refine closedBracket_eq_zero (Nat.succ_pos _) hy hG hyG fun z hz J m hJ => ?_
  have hz' : z = (some (I, k), x) ∨ ∃ p ∈ w, (none, p) = z := by
    simpa [Mono.letters, Fac.letters] using hz
  rcases hz' with rfl | ⟨p, _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hJ)
    exact h
  · exact absurd hJ (by simp)

/-- The closed contractions of a disk with a monomial. -/
private def diskClosed (r : Fin 4) (k : ℕ) (y : Mono DIdx) : UnivIn :=
  (diskMono r k).sum fun x z => z • closedBracket x y

private theorem diskClosed_eq_zero
    {r : Fin 4} {k : ℕ} (h : r = 3 ∨ 0 < k) {y : Mono DIdx} (hy : 0 < y.letters.length)
    (hyG : y.Good) : diskClosed r k y = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  have hG := (disk_type r k x hx).1
  obtain ⟨I, w, rfl, hI, -, -⟩ := exists_of_mem_diskMono_support hx
  dsimp only
  rw [closedBracket_closed_trace_eq_zero
    (h.imp_left fun hr => Finset.eq_univ_of_card I (by rw [hI, hr]; rfl)) hG hy hyG, smul_zero]

private theorem univOpenDegProjIn_diskClosed (r : Fin 4)
    {y : Mono DIdx} (hyG : y.Good) (N : ℕ) :
    univOpenDegProjIn N (diskClosed r 0 y) =
      if N = y.nO + r.val + 1 then diskClosed r 0 y else 0 := by
  refine univOpenDegProjIn_sum fun x hx => ?_
  obtain ⟨hG, _, hO, _⟩ := disk_type r 0 x hx
  have ho : x.nO + y.nO = y.nO + r.val + 1 := by omega
  dsimp only
  rw [map_smul, univOpenDegProjIn_closedBracket hG hyG, ho]
  split_ifs
  · rfl
  · exact smul_zero _

private theorem diskClosed_eq (r : Fin 4) (k : ℕ) (y : Mono DIdx) :
    diskClosed r k y = Finsupp.linearCombination ℂ (fun x => closedBracket x y) (diskMono r k) :=
  (Finsupp.linearCombination_apply ℂ _).symm

private theorem diskClosed_zero (y : Mono DIdx) :
    diskClosed 0 0 y = closedBracket diskMono₀ y := by
  have h : diskMono 0 0 = Finsupp.single diskMono₀ 1 :=
    congrArg (Finsupp.single diskMono₀) (by norm_num)
  rw [diskClosed_eq, h, Finsupp.linearCombination_single, one_smul]

private theorem diskClosed_one (y : Mono DIdx) :
    diskClosed 1 0 y = ∑ b : Fin 3, (-(2 : ℂ)⁻¹) • closedBracket (diskMono₁ b) y := by
  have h : diskMono 1 0 = ∑ b : Fin 3, Finsupp.single (diskMono₁ b) (-(2 : ℂ)⁻¹) :=
    Finset.sum_congr rfl fun b _ => congrArg (Finsupp.single (diskMono₁ b)) (by norm_num)
  rw [diskClosed_eq, h, map_sum]
  exact Finset.sum_congr rfl fun b _ => Finsupp.linearCombination_single _ _ _

private theorem diskClosed_two (y : Mono DIdx) :
    diskClosed 2 0 y = ∑ b : Fin 3, ∑ c : Fin 3,
      (-(6 : ℂ)⁻¹ * pairSign b c) • closedBracket (diskMono₂ b c) y := by
  have h : diskMono 2 0 = ∑ b : Fin 3, ∑ c : Fin 3,
      Finsupp.single (diskMono₂ b c) (-(6 : ℂ)⁻¹ * pairSign b c) := by
    refine (Fin.sum_univ_one _).trans (Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => congrArg (Finsupp.single (diskMono₂ b c)) ?_)
    norm_num [Nat.factorial]
  rw [diskClosed_eq, h, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => Finsupp.linearCombination_single _ _ _

private theorem sum_smul_swap {ι κ M : Type} [AddCommGroup M] [Module ℂ M] (s : Finset ι)
    (t : Finset κ) (C : ι → ℂ) (z : κ → ℂ) (T : κ → ι → M) :
    ∑ c ∈ t, z c • ∑ b ∈ s, C b • T c b = ∑ b ∈ s, C b • ∑ c ∈ t, z c • T c b := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => smul_comm _ _ _

/-- The closed contractions of a monomial with all disks at `k = 0` add up to its closed
differential. -/
private theorem sum_diskClosed {y : Mono DIdx} (hy : 0 < y.letters.length) (hyG : y.Good) :
    ∑ r : Fin 4, diskClosed r 0 y = univDisk1ClosedDerivIn (monoIn y) := by
  rw [Fin.sum_univ_four, diskClosed_eq_zero (.inl rfl) hy hyG, add_zero,
    diskClosed_zero, diskClosed_one, diskClosed_two]
  apply sub_eq_zero.mp
  apply eval_faithful
  intro K
  rw [map_sub, sub_eq_zero, evalUnivIn_univDisk1ClosedDerivIn,
    (monoCoeff_spec K y hyG).evalUnivIn_monoIn hy]
  let T₀ := fun b => ∑ u : (glSuper K).Index, (glSuper K).str ((glSuper K).basis u) •
    closedChannelContraction (glSuper K) (disk0Word (glSuper K) u) (monoWord K y hy b)
  let T₁ := fun (c : Fin 3) b => ∑ p : (glSuper K).Index × (glSuper K).Index,
    (glSuper K).metric p.1 p.2 • closedChannelContraction (glSuper K)
      (disk10Word (glSuper K) (c, p)) (monoWord K y hy b)
  let T₂ := fun (c d : Fin 3) b =>
    ∑ p : (glSuper K).Index × (glSuper K).Index × (glSuper K).Index,
      superCubic (glSuper K) p.1 p.2.1 p.2.2 • closedChannelContraction (glSuper K)
        (disk20Word (glSuper K) (c, d, p)) (monoWord K y hy b)
  have hw : ∀ b, disk1ClosedDerivIn (glSuper K)
      ((trivialPairing (bcovOdd (glSuper K)) 3 0).wordClass (monoWord K y hy b)) =
      T₀ b + (∑ c : Fin 3, (-(2 : ℂ)⁻¹) • T₁ c b) +
        ∑ c : Fin 3, ∑ d : Fin 3, (-(6 : ℂ)⁻¹ * pairSign c d) • T₂ c d b := by
    intro b
    rw [wordClass_eq_algToIn, ← disk1Closed_binary_eq_disk1ClosedDerivIn]
    simp only [Fintype.sum_prod_type, Finset.smul_sum, mul_smul, T₀, T₁, T₂]
  have h₀ : evalUnivIn K (closedBracket diskMono₀ y) =
      ∑ b ∈ monoLabellings K y, monoCoeff K y b • T₀ b :=
    (evalUnivIn_closedBracket K diskMono₀_pos hy (good_closed_trace (by simp)) hyG).trans
      (Finset.sum_congr rfl fun b _ => congrArg (_ • ·) (sum_diskMono₀ K fun w =>
        closedChannelContraction (glSuper K) w (monoWord K y hy b)))
  have h₁ : ∀ c, evalUnivIn K (closedBracket (diskMono₁ c) y) =
      ∑ b ∈ monoLabellings K y, monoCoeff K y b • T₁ c b := fun c =>
    (evalUnivIn_closedBracket K (diskMono₁_pos c) hy (good_closed_trace (by simp)) hyG).trans
      (Finset.sum_congr rfl fun b _ => congrArg (_ • ·) (sum_diskMono₁ K c fun w =>
        closedChannelContraction (glSuper K) w (monoWord K y hy b)))
  have h₂ : ∀ c d, evalUnivIn K (closedBracket (diskMono₂ c d) y) =
      ∑ b ∈ monoLabellings K y, monoCoeff K y b • T₂ c d b := fun c d =>
    (evalUnivIn_closedBracket K (diskMono₂_pos c d) hy (good_closed_trace (by simp)) hyG).trans
      (Finset.sum_congr rfl fun b _ => congrArg (_ • ·) (sum_diskMono₂ K c d fun w =>
        closedChannelContraction (glSuper K) w (monoWord K y hy b)))
  have e₁ := sum_smul_swap (monoLabellings K y) Finset.univ (monoCoeff K y)
    (fun _ : Fin 3 => -(2 : ℂ)⁻¹) T₁
  have e₂ : ∑ c : Fin 3, ∑ d : Fin 3, (-(6 : ℂ)⁻¹ * pairSign c d) •
      ∑ b ∈ monoLabellings K y, monoCoeff K y b • T₂ c d b =
      ∑ b ∈ monoLabellings K y, monoCoeff K y b •
        ∑ c : Fin 3, ∑ d : Fin 3, (-(6 : ℂ)⁻¹ * pairSign c d) • T₂ c d b := by
    rw [Finset.sum_congr rfl fun c _ => sum_smul_swap (monoLabellings K y) Finset.univ
      (monoCoeff K y) (fun d => -(6 : ℂ)⁻¹ * pairSign c d) (T₂ c), Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.smul_sum.symm
  simp only [map_add, map_sum, map_smul, h₀, h₁, h₂, hw]
  rw [e₁, e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [smul_add, smul_add]

/-- The closed contractions of a monomial with the disks at `k = 0` are the components of its
closed differential, separated by the number of open letters. The disks at `k > 0` have no closed
contractions. -/
theorem lead_disk :
  ∀ (r : Fin 4) (k : ℕ) (y : Mono DIdx), 0 < y.letters.length → y.Good →
    ((diskMono r k).sum fun x z => z • closedBracket x y) =
      if k = 0 then univOpenDegProjIn (y.nO + r.val + 1) (univDisk1ClosedDerivIn (monoIn y))
      else 0 := by
  intro r k y hy hyG
  change diskClosed r k y = _
  split_ifs with hk
  · subst hk
    rw [← sum_diskClosed hy hyG, map_sum, Finset.sum_eq_single r]
    · rw [univOpenDegProjIn_diskClosed r hyG, ite_eq_left rfl]
    · intro s _ hs
      rw [univOpenDegProjIn_diskClosed s hyG, ite_eq_right]
      intro h
      exact hs (Fin.ext (by omega))
    · exact fun h => (h (Finset.mem_univ r)).elim
  · exact diskClosed_eq_zero (.inr (Nat.pos_of_ne_zero hk)) hy hyG

end BCOV
end

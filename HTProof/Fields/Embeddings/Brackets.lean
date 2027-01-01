module

public import HTProof.Fields.Embeddings.Maps
public import HTProof.Fields.EtaField
public import HTProof.Fields.EtaNatural
public import HTProof.Fields.MatchOutput

/-!
# The brackets of theories whose propagators contain derivatives

Layer F. Let `E` be a linear map from the fields of one theory to derivatives of the fields of a theory `G` (`JetEmbedding`). The brackets of
`G` on the images are given by the same sum over graphs, in which each edge has the polynomial propagator `E.effPair`
(`JetEmbedding.eta_embedded_eq`). So the brackets preserve the image if `E` has a left inverse (`JetEmbedding.eta_mem_range`).

*Proof.* A word is mapped to a sum of words of the same length and parity (`JetEmbedding.embedWord`). The derivatives at the free ends can be
taken out of the integral (`applyI_freeLift_mul`). Those at the two ends of an edge are multiplied, after the change of the sign of the
momentum at one end (`applyI_src_tgt_mul`), and the sum over the fields at this edge gives the polynomial propagator.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Koszul LoopPolynomial Graph MvPolynomial TensorProduct

open scoped Classical

section TrivialPairing

/-- A theory without propagators for given fields. It gives the words and the couplings in these fields. -/
abbrev trivialPairing {ι : Type} (odd : ι → Bool) (H T : ℕ) : PairingData ι H T where
  odd := odd
  pair _ _ := 0
  parity _ _ h := (h rfl).elim

theorem trivialPairing_odd {ι : Type} (odd : ι → Bool) (H T : ℕ) :
    (trivialPairing odd H T).odd = odd := rfl

end TrivialPairing

section RealizeExpansion

variable {ι ι₁ ι₂ : Type} {H T : ℕ}

/-- An ordered product of sums. -/
theorem orderedProduct_finset_sum {A : Type} [Ring A] {m : ℕ} {κ : Fin m → Type*}
    (s : ∀ r : Fin m, Finset (κ r)) (f : ∀ r : Fin m, κ r → A) :
    orderedProduct (fun r => ∑ α ∈ s r, f r α) =
      ∑ α : (r : Fin m) → s r, orderedProduct (fun r => f r (α r).val) := by
  induction m with
  | zero =>
    simp [orderedProduct]
  | succ m ih =>
    rw [orderedProduct, ih (fun r => s r.succ) (fun r => f r.succ),
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_coe_sort (s 0), ← Fintype.sum_prod_type']
    let e : ((s 0) × ((r : Fin m) → s r.succ)) ≃ ((r : Fin (m + 1)) → s r) :=
      { toFun := fun p r => Fin.cases p.1 p.2 r
        invFun := fun g => (g 0, fun r => g r.succ)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun g => by funext r; refine Fin.cases rfl (fun _ => rfl) r }
    exact Fintype.sum_equiv e _ _ fun ⟨a, g⟩ => by
      simp [e, orderedProduct]

/-- The ordered product of the letters of a word, with polynomials in the derivatives. -/
theorem realize_tensorJets_eq_orderedProduct (G : PairingData ι H T) {l : ℕ}
    (a : Fin l → ι) (u : Fin l → MvPolynomial (Fin H) ℂ) :
    (G.fields.letters a).realize (tensorJets u) =
      orderedProduct (fun r => polyDeriv G.odd (u r) (jet G.odd (a r) 0)) := by
  have hmult : ∀ (k : ℕ) (a : Fin k → ι) (u : Fin k → MvPolynomial (Fin H) ℂ),
      (G.fields.letters a).realize (tensorJets u) =
        orderedProduct (fun r => polyDeriv G.odd (u r) (jet G.odd (a r) 0)) := by
    intro k
    induction k with
    | zero =>
      intro a u
      simp [tensorJets, orderedProduct]
      rw [show (1 : Jets (Fin 0) H) = monomial 0 1 from rfl, Letters.realize_monomial,
        one_smul, Letters.word, orderedProduct]
    | succ k ih =>
      intro a u
      have hdecomp : ∀ (P : MvPolynomial (Fin H) ℂ) (v : Fin k → MvPolynomial (Fin H) ℂ),
          (G.fields.letters a).realize (tensorJets (Fin.cons P v)) =
            polyDeriv G.odd P (jet G.odd (a 0) 0) *
              (G.fields.letters (a ∘ Fin.succ)).realize (tensorJets v) := by
        intro P v
        have hstep : ∀ (p : Fin H →₀ ℕ) (q : Fin k × Fin H →₀ ℕ),
            (G.fields.letters a).realize (tensorJets (Fin.cons (orders p) (separate q))) =
              polyDeriv G.odd (orders p) (jet G.odd (a 0) 0) *
                (G.fields.letters (a ∘ Fin.succ)).realize (tensorJets (separate q)) := by
          intro p q
          let pq : Fin (k + 1) × Fin H →₀ ℕ :=
            Finsupp.equivFunOnFinite.symm fun x => Fin.cases (p x.2) (fun r => q (r, x.2)) x.1
          have hsep : Fin.cons (orders p) (separate q) = separate pq := by
            funext r
            refine Fin.cases ?_ (fun r' => ?_) r
            · simp [orders, separate, pq]
            · simp [separate, pq]
          rw [hsep, tensor_separate, Letters.realize_monomial, one_smul, Letters.word,
            orderedProduct, tensor_separate, Letters.realize_monomial, one_smul, Letters.word,
            polyDeriv_orders_jet, zero_add]
          rfl
        have hP : P = ∑ p ∈ P.support, P.coeff p • orders p := by
          conv_lhs => rw [P.as_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [show monomial p (P.coeff p) = P.coeff p • monomial p (1 : ℂ) by
              rw [smul_monomial, smul_eq_mul, mul_one],
            ← prod_X_pow_eq_monomial]
          apply congrArg (P.coeff p • ·)
          exact Finset.prod_subset (Finset.subset_univ p.support) fun b _ hb => by
            rw [Finsupp.notMem_support_iff.mp hb, pow_zero]
        have htens : ∀ (P' : MvPolynomial (Fin H) ℂ) (v' : Fin k → MvPolynomial (Fin H) ℂ),
            tensorJets (Fin.cons P' v') =
              rename (fun b => ((0 : Fin (k + 1)), b)) P' *
                rename (Prod.map Fin.succ id) (tensorJets v') := by
          intro P' v'
          unfold tensorJets
          rw [Fin.prod_univ_succ, map_prod]
          congr 1
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [rename_rename]
          rfl
        rw [htens, ← separate_sum (tensorJets v), map_sum, Finset.mul_sum, map_sum,
          map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [map_smul, mul_smul_comm, map_smul, map_smul, mul_smul_comm]
        congr 1
        rw [← htens]
        conv_lhs => rw [hP]
        conv_rhs => rw [hP]
        rw [htens, map_sum, Finset.sum_mul, map_sum, map_sum, LinearMap.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, smul_mul_assoc, map_smul, map_smul, LinearMap.smul_apply, smul_mul_assoc,
          ← htens, hstep p q.val]
      have hu : u = Fin.cons (u 0) (u ∘ Fin.succ) := by
        funext r; refine Fin.cases rfl (fun _ => rfl) r
      rw [hu, hdecomp, ih, orderedProduct]
      rfl
  exact hmult l a u

/-- The homomorphism commutes with polynomials in the derivatives. -/
theorem JetEmbedding.algMap_polyDeriv {odd₁ : ι₁ → Bool} {odd₂ : ι₂ → Bool}
    (E : JetEmbedding odd₁ odd₂ H) (P : MvPolynomial (Fin H) ℂ) (x : Alg odd₁ H) :
    E.algMap (polyDeriv odd₁ P x) = polyDeriv odd₂ P (E.algMap x) := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C c => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P b hP =>
    simp only [map_mul, mul_apply_eq_comp, polyDeriv_X]
    rw [hP, E.algMap_deriv]

/-- The image of a word as a sum over the fields which occur in the images of its letters. -/
theorem JetEmbedding.algMap_realize_tensorJets {odd₁ : ι₁ → Bool}
    (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H) {l : ℕ}
    (a : Fin l → ι₁) (u : Fin l → MvPolynomial (Fin H) ℂ) :
    E.algMap (((trivialPairing odd₁ H T).fields.letters a).realize (tensorJets u)) =
      ∑ α : (r : Fin l) → (E.coeff (a r)).support,
        (G.fields.letters (fun r => (α r).val)).realize
          (tensorJets (fun r => E.coeff (a r) (α r).val * u r)) := by
  rw [realize_tensorJets_eq_orderedProduct (trivialPairing odd₁ H T)]
  have hprod_map : ∀ {m : ℕ} (f : Fin m → Alg odd₁ H),
      E.algMap (orderedProduct f) = orderedProduct (fun r => E.algMap (f r)) := by
    intro m f
    induction m with
    | zero => simp [orderedProduct]
    | succ m ih => rw [orderedProduct, map_mul, ih, orderedProduct]
  change E.algMap (orderedProduct fun r => polyDeriv odd₁ (u r) (jet odd₁ (a r) 0)) = _
  rw [hprod_map]
  have hgen : ∀ r : Fin l,
      E.algMap (polyDeriv odd₁ (u r) (jet odd₁ (a r) 0)) =
        ∑ β ∈ (E.coeff (a r)).support,
          polyDeriv G.odd (E.coeff (a r) β * u r) (jet G.odd β 0) := by
    intro r
    rw [E.algMap_polyDeriv, E.algMap_jet, JetEmbedding.jetImg]
    have h0 : orders (0 : Fin H → ℕ) = 1 := by
      unfold orders; simp
    rw [h0, map_one, one_apply_eq_self]
    unfold JetEmbedding.genImg
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_comm (E.coeff (a r) β) (u r), map_mul, mul_apply_eq_comp]
  have hfn : (fun r => E.algMap (polyDeriv odd₁ (u r) (jet odd₁ (a r) 0))) =
      (fun r => ∑ β ∈ (E.coeff (a r)).support,
        polyDeriv G.odd (E.coeff (a r) β * u r) (jet G.odd β 0)) := funext hgen
  rw [hfn, orderedProduct_finset_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [realize_tensorJets_eq_orderedProduct G]

/-- The image of the local functional of a word. -/
theorem JetEmbedding.inMap_realizeClass {odd₁ : ι₁ → Bool}
    (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H) {l : ℕ} (hl : 0 < l)
    (a : Fin l → ι₁) (P : Jets (Fin l) H) :
    E.inMap ((trivialPairing odd₁ H T).realizeClass a (jetClass l H P)) =
      ∑ α : (r : Fin l) → (E.coeff (a r)).support,
        G.realizeClass (fun r => (α r).val)
          (jetClass l H (tensorJets (fun r => E.coeff (a r) (α r).val) * P)) := by
  rw [← separate_sum P]
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  have hconst₁ : constant odd₁ H
      (((trivialPairing odd₁ H T).fields.letters a).realize (tensorJets (separate p.val))) = 0 := by
    cases l with
    | zero => omega
    | succ l =>
      rw [tensor_separate, Letters.realize_monomial, one_smul, Letters.word, orderedProduct,
        map_mul]
      change constant odd₁ H (jet odd₁ (a 0) _) * _ = 0
      rw [constant_jet, zero_mul]
  have hconst₂ : ∀ α : (r : Fin l) → (E.coeff (a r)).support,
      constant G.odd H
        ((G.fields.letters (fun r => (α r).val)).realize
          (tensorJets (fun r => E.coeff (a r) (α r).val * separate p.val r))) = 0 := by
    intro α
    rw [realize_tensorJets_eq_orderedProduct G]
    cases l with
    | zero => omega
    | succ l =>
      rw [orderedProduct, map_mul, polyDeriv_constant G.odd _ (constant_jet _ _ 0), zero_mul]
  have htens_mul : ∀ α : (r : Fin l) → (E.coeff (a r)).support,
      tensorJets (fun r => E.coeff (a r) (α r).val) * tensorJets (separate p.val) =
        tensorJets (fun r => E.coeff (a r) (α r).val * separate p.val r) := by
    intro α
    unfold tensorJets
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => (map_mul _ _ _).symm
  simp_rw [htens_mul]
  rw [PairingData.realizeClass_apply]
  change (totalsOp G.odd H).mkQ (E.opMap (remove odd₁ H
    (((trivialPairing odd₁ H T).fields.letters a).realize (tensorJets (separate p.val))))) = _
  have hrm : (remove odd₁ H (((trivialPairing odd₁ H T).fields.letters a).realize
      (tensorJets (separate p.val)))).val =
      ((trivialPairing odd₁ H T).fields.letters a).realize (tensorJets (separate p.val)) := by
    rw [remove_val, hconst₁, map_zero, sub_zero]
  have hop : E.opMap (remove odd₁ H (((trivialPairing odd₁ H T).fields.letters a).realize
      (tensorJets (separate p.val)))) =
      ∑ α : (r : Fin l) → (E.coeff (a r)).support,
        remove G.odd H ((G.fields.letters (fun r => (α r).val)).realize
          (tensorJets (fun r => E.coeff (a r) (α r).val * separate p.val r))) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change E.algMap (remove odd₁ H _).val = _
    rw [hrm, E.algMap_realize_tensorJets G]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [remove_val, hconst₂ α, map_zero, sub_zero]
  rw [hop, map_sum]
  rfl

end RealizeExpansion

/-- The sign `(-1)^n`, where `n` is the number of odd letters before the position `pos`. -/
def wordPrefixSign {ι : Type} (odd : ι → Bool) {l : ℕ} (a : Fin l → ι) (pos : Fin l) : ℂ :=
  (-1 : ℂ) ^ ((oddPlaces odd a).filter (· < pos)).card

section EmbedWords

variable {ι₁ ι₂ : Type} {odd₁ : ι₁ → Bool} {odd₂ : ι₂ → Bool} {H T : ℕ}

/-- The choices of a field in the image of each letter of a word. -/
abbrev JetEmbedding.EmbedChoice (E : JetEmbedding odd₁ odd₂ H) (y : JetWord ι₁ H) :=
  (r : Fin y.len) → (E.coeff (y.label r)).support

/-- The word for such a choice. -/
def JetEmbedding.embedWord (E : JetEmbedding odd₁ odd₂ H) (y : JetWord ι₁ H)
    (α : E.EmbedChoice y) : JetWord ι₂ H where
  len := y.len
  pos := y.pos
  label r := (α r).val
  jet r := E.coeff (y.label r) (α r).val * y.jet r

theorem JetEmbedding.embedWord_odd (E : JetEmbedding odd₁ odd₂ H) (y : JetWord ι₁ H)
    (α : E.EmbedChoice y) (r : Fin y.len) :
    odd₂ ((E.embedWord y α).label r) = odd₁ (y.label r) :=
  E.parity_eq (y.label r) (α r).val (Finsupp.mem_support_iff.mp (α r).prop)

theorem JetEmbedding.embedWord_degree (E : JetEmbedding odd₁ odd₂ H) (y : JetWord ι₁ H)
    (α : E.EmbedChoice y) :
    degree odd₂ (E.embedWord y α) = degree odd₁ y := by
  change (Finset.univ.filter fun r : Fin y.len => odd₂ ((E.embedWord y α).label r) = true).card =
    (Finset.univ.filter fun r : Fin y.len => odd₁ (y.label r) = true).card
  congr 1
  ext r
  simp [E.embedWord_odd y α]

theorem JetEmbedding.inMap_wordClass (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H) (y : JetWord ι₁ H) :
    E.inMap ((trivialPairing odd₁ H T).wordClass y) =
      ∑ α : E.EmbedChoice y, G.wordClass (E.embedWord y α) := by
  unfold PairingData.wordClass
  rw [E.inMap_realizeClass G y.pos y.label (tensorJets y.jet)]
  refine Finset.sum_congr rfl fun α _ => ?_
  have ht : tensorJets (fun r => E.coeff (y.label r) (α r).val) * tensorJets y.jet =
      tensorJets (E.embedWord y α).jet := by
    unfold tensorJets JetEmbedding.embedWord
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => (map_mul _ _ _).symm
  rw [ht]
  rfl

end EmbedWords

section ApplyIFactorization

variable {n m k H T : ℕ}

/-- A polynomial in the derivatives at the source of an edge. -/
def srcLift (e : Fin m) : MvPolynomial (Fin H) ℂ →ₐ[ℂ] Jets (Letter m (Fin k)) H :=
  MvPolynomial.rename fun b => (.inl e, b)

/-- A polynomial in the derivatives at the target of an edge. -/
def tgtLift (e : Fin m) : MvPolynomial (Fin H) ℂ →ₐ[ℂ] Jets (Letter m (Fin k)) H :=
  MvPolynomial.rename fun b => (.inr (.inl e), b)

/-- A polynomial in the derivatives of a free letter. -/
def freeLift (r : Fin k) : MvPolynomial (Fin H) ℂ →ₐ[ℂ] Jets (Letter m (Fin k)) H :=
  MvPolynomial.rename fun b => (.inr (.inr r), b)

/-- A polynomial in the derivatives of one letter. -/
def placeJet {l : ℕ} (r : Fin l) : MvPolynomial (Fin H) ℂ →ₐ[ℂ] Jets (Fin l) H :=
  MvPolynomial.rename fun b => (r, b)

/-- A polynomial in the momentum of one edge. -/
def edgePoly (e : Fin m) : MvPolynomial (Fin H) ℂ →ₐ[ℂ] Jets (Fin m) H :=
  MvPolynomial.rename fun b => (e, b)

theorem substitute_srcLift (x : Fin k × Fin H → ℂ) (e : Fin m) (P : MvPolynomial (Fin H) ℂ) :
    substitute m x (srcLift e P) = edgePoly e P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [srcLift, edgePoly, substitute]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P b hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [srcLift, edgePoly, substitute]

theorem substitute_tgtLift (x : Fin k × Fin H → ℂ) (e : Fin m) (P : MvPolynomial (Fin H) ℂ) :
    substitute m x (tgtLift e P) = edgePoly e (substNeg H P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [tgtLift, edgePoly, substitute, substNeg]
  | add P Q hP hQ => rw [map_add, map_add, map_add, map_add, hP, hQ]
  | mul_X P b hP =>
    rw [map_mul, map_mul, map_mul, map_mul, hP]
    simp [tgtLift, edgePoly, substitute, substNeg_X]

theorem substitute_freeLift (x : Fin k × Fin H → ℂ) (r : Fin k) (P : MvPolynomial (Fin H) ℂ) :
    substitute m x (freeLift r P) = MvPolynomial.C (MvPolynomial.eval x (placeJet r P)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [freeLift, placeJet, substitute]
  | add P Q hP hQ => rw [map_add, map_add, map_add, map_add, map_add, hP, hQ]
  | mul_X P b hP =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, hP]
    simp [freeLift, placeJet, substitute]

/-- **The derivatives of the free letters** can be taken out of the integral. -/
theorem applyI_freeLift_mul (F : Graph (n + 1) m) (T : ℕ) (r : Fin k → Fin (n + 1))
    (j : Fin k) (P : MvPolynomial (Fin H) ℂ) (Q : Jets (Letter m (Fin k)) H) :
    applyI F T r (freeLift j P * Q) = placeJet j P * applyI F T r Q := by
  cases m with
  | zero => simp [applyI]
  | succ m =>
    by_cases h : F.Connected ∧ F.Laman H T
    · rw [applyI_eq F h.1 h.2, applyI_eq F h.1 h.2]
      apply MvPolynomial.funext
      intro x
      rw [eval_contract, map_mul (MvPolynomial.eval x), eval_contract]
      change F.Iz h.1 h.2 (fun v => remainder r x v.castSucc) 0 (substitute _ x (freeLift j P * Q)) = _
      rw [map_mul, substitute_freeLift, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
      rfl
    · simp [applyI, h]

/-- The same for all free letters. -/
theorem applyI_prod_freeLift_mul (F : Graph (n + 1) m) (T : ℕ) (r : Fin k → Fin (n + 1))
    (u : Fin k → MvPolynomial (Fin H) ℂ) (Q : Jets (Letter m (Fin k)) H) :
    applyI F T r ((∏ j : Fin k, freeLift j (u j)) * Q) =
      tensorJets u * applyI F T r Q := by
  have haux : ∀ (s : Finset (Fin k)) (Q : Jets (Letter m (Fin k)) H),
      applyI F T r ((∏ j ∈ s, freeLift j (u j)) * Q) =
        (∏ j ∈ s, placeJet j (u j)) * applyI F T r Q := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro Q; simp
    | insert j s hj ih =>
      intro Q
      rw [Finset.prod_insert hj, mul_assoc, applyI_freeLift_mul, ih,
        Finset.prod_insert hj, mul_assoc]
  exact haux Finset.univ Q

/-- **The derivatives at the two ends of an edge** are multiplied, after the change of the sign of the momentum at the target. -/
theorem applyI_src_tgt_mul (F : Graph (n + 1) m) (T : ℕ) (r : Fin k → Fin (n + 1))
    (e : Fin m) (P Q : MvPolynomial (Fin H) ℂ) (R : Jets (Letter m (Fin k)) H) :
    applyI F T r (srcLift e P * tgtLift e Q * R) =
      applyI F T r (srcLift e (P * substNeg H Q) * R) := by
  cases m with
  | zero => exact e.elim0
  | succ m =>
    by_cases h : F.Connected ∧ F.Laman H T
    · rw [applyI_eq F h.1 h.2, applyI_eq F h.1 h.2]
      apply MvPolynomial.funext
      intro x
      rw [eval_contract, eval_contract]
      change F.Iz h.1 h.2 (fun v => remainder r x v.castSucc) 0 (substitute _ x _) =
        F.Iz h.1 h.2 (fun v => remainder r x v.castSucc) 0 (substitute _ x _)
      congr 1
      rw [map_mul, map_mul, map_mul, substitute_srcLift, substitute_tgtLift, substitute_srcLift,
        map_mul]
    · simp [applyI, h]

/-- The same for all edges. -/
theorem applyI_prod_src_tgt_mul (F : Graph (n + 1) m) (T : ℕ) (r : Fin k → Fin (n + 1))
    (P Q : Fin m → MvPolynomial (Fin H) ℂ) (R : Jets (Letter m (Fin k)) H) :
    applyI F T r ((∏ e : Fin m, srcLift e (P e)) * (∏ e : Fin m, tgtLift e (Q e)) * R) =
      applyI F T r ((∏ e : Fin m, srcLift e (P e * substNeg H (Q e))) * R) := by
  have haux : ∀ (s : Finset (Fin m)) (R : Jets (Letter m (Fin k)) H),
      applyI F T r ((∏ e ∈ s, srcLift e (P e) * tgtLift e (Q e)) * R) =
        applyI F T r ((∏ e ∈ s, srcLift e (P e * substNeg H (Q e))) * R) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro R; simp
    | insert e s he ih =>
      intro R
      rw [Finset.prod_insert he, mul_assoc, applyI_src_tgt_mul,
        show srcLift e (P e * substNeg H (Q e)) * ((∏ i ∈ s, srcLift i (P i) * tgtLift i (Q i)) * R) =
          (∏ i ∈ s, srcLift i (P i) * tgtLift i (Q i)) * (srcLift e (P e * substNeg H (Q e)) * R) by ring,
        ih, Finset.prod_insert he]
      congr 1
      ring
  rw [← Finset.prod_mul_distrib]
  exact haux Finset.univ R

/-- The polynomials of the letters in the order of a matching: those at the sources, at the targets and at the free letters. -/
theorem arrange_tensorJets_split {l : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w)
    (v : Fin l → MvPolynomial (Fin H) ℂ) :
    arrange p (tensorJets v) =
      (∏ e : Fin p.val.card, srcLift e (v ((ofLex (label p e)).1))) *
      (∏ e : Fin p.val.card, tgtLift e (v ((ofLex (label p e)).2))) *
      (∏ r : Fin (unused p).card, freeLift r (v (freeLabel p r))) := by
  unfold tensorJets
  rw [map_prod]
  have hplace : ∀ i : Fin l,
      arrange p (MvPolynomial.rename (fun b => (i, b)) (v i)) =
        MvPolynomial.rename (fun b => (places p i, b)) (v i) := by
    intro i
    unfold arrange
    rw [rename_rename]
    rfl
  simp_rw [hplace]
  rw [Fintype.prod_equiv (places p) _
      (fun pos => MvPolynomial.rename (fun b => (pos, b)) (v ((places p).symm pos)))
      (fun i => by simp)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
  rfl

end ApplyIFactorization

section EffectiveBracket

variable {ι₁ ι₂ R : Type} [Ring R] [Algebra ℂ R] {odd₁ : ι₁ → Bool}
  {n l H T : ℕ}

/-- The polynomial of a matching, in which each edge has the polynomial propagator. -/
def JetEmbedding.effOutputPoly (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    {w : Fin l → Fin (n + 1)} (a : Fin l → ι₁) (p : Matching w) (U : Jets (Fin l) H) :
    Jets (Fin (unused p).card) H :=
  if p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty then
    (diagonal (H + T) (n + 1) *
      signs (oddPlaces odd₁ a) (grouped w) (grouped (rankOf p))) •
      applyI (graph p) T (freeOwner p)
        ((∏ e : Fin p.val.card,
            srcLift e (E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2))) *
          arrange p U)
  else 0

/-- The bracket of words with the polynomial propagator. -/
def JetEmbedding.effWordBracket (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    (x : Fin (n + 1) → JetWord ι₁ H) (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R) (h : R) :
    In odd₁ H ⊗[ℂ] R :=
  ∑ p : Matching (JetWord.owner x),
    (trivialPairing odd₁ H T).realizeClass (labels x ∘ freeLabel p)
      (jetClass _ _ (E.effOutputPoly G (labels x) p (tensorJets (jets x)))) ⊗ₜ[ℂ]
      (h ^ loops (n + 1) p.val.card * collect (degree odd₁ ∘ x) t r Finset.univ)

/-- The terms of `η` with `k + 2` couplings. -/
def JetEmbedding.effEtaOrder (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    {β : Type} [Fintype β] (X : β → JetWord ι₁ H) (v : β → ℕ) (c : β → R) (h : R) (k : ℕ) :
    In odd₁ H ⊗[ℂ] R :=
  (Nat.factorial (k + 2) : ℂ)⁻¹ •
    ∑ e : Fin (k + 2) → β, E.effWordBracket G (X ∘ e) (v ∘ e) (c ∘ e) h

/-- The sum `η` with the polynomial propagator. -/
def JetEmbedding.effFiniteEta (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    {β : Type} [Fintype β] (X : β → JetWord ι₁ H) (v : β → ℕ) (c : β → R) (h : R) (b : ℕ) :
    In odd₁ H ⊗[ℂ] R :=
  ∑ k ∈ Finset.range (b - 2), E.effEtaOrder G X v c h k

/-- A product of sums over the edges. -/
private theorem sum_prod_srcLift {m k : ℕ} {κ : Fin m → Type*} [∀ e, Fintype (κ e)]
    (f : ∀ e : Fin m, κ e → MvPolynomial (Fin H) ℂ) :
    ∑ α : (e : Fin m) → κ e, (∏ e : Fin m, srcLift (k := k) e (f e (α e))) =
      ∏ e : Fin m, srcLift (k := k) e (∑ c : κ e, f e c) := by
  have h := (Fintype.prod_sum (fun e (c : κ e) => srcLift (k := k) e (f e c))).symm
  rw [h]
  exact Finset.prod_congr rfl fun e _ => (map_sum (srcLift (k := k) e) _ _).symm

/-- The sum over the fields at the edges of a matching gives the polynomial propagators. -/
theorem JetEmbedding.sum_embedChoice_output (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H)
    {w : Fin l → Fin (n + 1)} (a : Fin l → ι₁) (p : Matching w)
    (U : Jets (Fin l) H) :
    ∑ α : (i : Fin l) → (E.coeff (a i)).support,
      G.realizeClass (fun r => (α (freeLabel p r)).val)
        (G.output (fun i => (α i).val) 1 p
          (tensorJets (fun i => E.coeff (a i) (α i).val) * U)) =
      E.inMap ((trivialPairing odd₁ H T).realizeClass (a ∘ freeLabel p)
        (jetClass _ _ (E.effOutputPoly G a p U))) := by
  by_cases hcond : p.val.Nonempty ∧ (graph p).Laman H T ∧ (unused p).Nonempty
  · have hodd_eq : ∀ α : (i : Fin l) → (E.coeff (a i)).support,
        oddPlaces G.odd (fun i => (α i).val) = oddPlaces odd₁ a := by
      intro α
      ext i
      simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [E.parity_eq (a i) (α i).val (Finsupp.mem_support_iff.mp (α i).prop)]
    have hlhs : ∀ α : (i : Fin l) → (E.coeff (a i)).support,
        G.realizeClass (fun r => (α (freeLabel p r)).val)
          (G.output (fun i => (α i).val) 1 p
            (tensorJets (fun i => E.coeff (a i) (α i).val) * U)) =
        (diagonal (H + T) (n + 1) *
          signs (oddPlaces odd₁ a) (grouped w) (grouped (rankOf p))) •
        G.realizeClass (fun r => (α (freeLabel p r)).val)
          (jetClass _ _
            (tensorJets (fun r => E.coeff (a (freeLabel p r)) (α (freeLabel p r)).val) *
              applyI (graph p) T (freeOwner p)
                ((∏ e : Fin p.val.card,
                    srcLift e
                      (G.pair (α (ofLex (label p e)).1).val (α (ofLex (label p e)).2).val •
                        (E.coeff (a (ofLex (label p e)).1) (α (ofLex (label p e)).1).val *
                          substNeg H (E.coeff (a (ofLex (label p e)).2)
                            (α (ofLex (label p e)).2).val)))) *
                  arrange p U))) := by
      intro α
      rw [PairingData.output, ite_eq_left hcond, one_pow, one_smul, map_smul, hodd_eq α]
      unfold wickFactor
      rw [← mul_assoc, mul_smul]
      congr 1
      have hprod_coeff : (∏ e ∈ p.val, G.fields.coeff (fun i => (α i).val) e) =
          ∏ e : Fin p.val.card,
            G.pair (α (ofLex (label p e)).1).val (α (ofLex (label p e)).2).val := by
        rw [← Finset.prod_coe_sort p.val]
        refine Fintype.prod_equiv (p.val.orderIsoOfFin rfl).toEquiv.symm _ _ fun e => ?_
        have hlt : (ofLex e.val).1 < (ofLex e.val).2 := p.prop.ordered _ e.prop
        have heq : label p ((p.val.orderIsoOfFin rfl).toEquiv.symm e) = e.val :=
          congrArg Subtype.val ((p.val.orderIsoOfFin rfl).toEquiv.apply_symm_apply e)
        rw [heq]
        unfold Fields.coeff
        rw [ite_eq_right hlt.ne]
        rfl
      rw [hprod_coeff]
      rw [← map_smul, ← map_smul]
      congr 1
      congr 1
      unfold wickJet
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
        arrange_tensorJets_split p]
      change (∏ e : Fin p.val.card,
          G.pair (α (ofLex (label p e)).1).val (α (ofLex (label p e)).2).val) •
          applyI (graph p) T (freeOwner p)
            ((∏ e, srcLift e _) * (∏ e, tgtLift e _) * (∏ r, freeLift r _) * arrange p U) = _
      have hrearr :
          (∏ e : Fin p.val.card, srcLift e (E.coeff (a (ofLex (label p e)).1) (α (ofLex (label p e)).1).val)) *
          (∏ e : Fin p.val.card, tgtLift e (E.coeff (a (ofLex (label p e)).2) (α (ofLex (label p e)).2).val)) *
          (∏ r : Fin (unused p).card, freeLift r (E.coeff (a (freeLabel p r)) (α (freeLabel p r)).val)) *
          arrange p U =
          (∏ r : Fin (unused p).card, freeLift r (E.coeff (a (freeLabel p r)) (α (freeLabel p r)).val)) *
          ((∏ e : Fin p.val.card, srcLift e (E.coeff (a (ofLex (label p e)).1) (α (ofLex (label p e)).1).val)) *
           (∏ e : Fin p.val.card, tgtLift e (E.coeff (a (ofLex (label p e)).2) (α (ofLex (label p e)).2).val)) *
           arrange p U) := by ring
      rw [hrearr, applyI_prod_freeLift_mul, applyI_prod_src_tgt_mul, ← mul_smul_comm]
      congr 1
      change (∏ e : Fin p.val.card,
          G.pair (α (ofLex (label p e)).1).val (α (ofLex (label p e)).2).val) •
          linearI (graph p) T (freeOwner p) _ = linearI (graph p) T (freeOwner p) _
      rw [← map_smul, ← smul_mul_assoc]
      congr 2
      have hsmul_prod : ∀ (c : Fin p.val.card → ℂ) (f : Fin p.val.card → Jets (Positions p) H),
          (∏ e, c e) • (∏ e, f e) = ∏ e, c e • f e := by
        intro c f
        have h1 : ∀ s : Finset (Fin p.val.card),
            (∏ e ∈ s, c e) • (∏ e ∈ s, f e) = ∏ e ∈ s, c e • f e := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert e s he ih =>
            rw [Finset.prod_insert he, Finset.prod_insert he, Finset.prod_insert he,
              ← ih, smul_mul_smul_comm]
        exact h1 Finset.univ
      rw [hsmul_prod]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [map_smul]
    simp_rw [hlhs]
    rw [← Finset.smul_sum]
    let FreeBox := (r : Fin (unused p).card) → (E.coeff (a (freeLabel p r))).support
    let EdgeBox := (e : Fin p.val.card) →
      (E.coeff (a (ofLex (label p e)).1)).support × (E.coeff (a (ofLex (label p e)).2)).support
    have hcast_val : ∀ {i j : Fin l} (heq : i = j) (s : (E.coeff (a i)).support),
        (heq ▸ s : (E.coeff (a j)).support).val = s.val := by
      intro i j heq s; subst heq; rfl
    let splitEquiv : ((i : Fin l) → (E.coeff (a i)).support) ≃ FreeBox × EdgeBox :=
      { toFun := fun α =>
          (fun r => α (freeLabel p r),
           fun e => (α (ofLex (label p e)).1, α (ofLex (label p e)).2))
        invFun := fun ⟨αF, αE⟩ i =>
          match hpos : places p i with
          | .inl e =>
              have hi : (ofLex (label p e)).1 = i := by
                have := congrArg (places p).symm hpos
                simpa [places, position] using this.symm
              hi ▸ (αE e).1
          | .inr (.inl e) =>
              have hi : (ofLex (label p e)).2 = i := by
                have := congrArg (places p).symm hpos
                simpa [places, position] using this.symm
              hi ▸ (αE e).2
          | .inr (.inr r) =>
              have hi : freeLabel p r = i := by
                have := congrArg (places p).symm hpos
                simpa [places, position] using this.symm
              hi ▸ αF r
        left_inv := fun α => by
          funext i
          apply Subtype.ext
          dsimp only
          split
          · rename_i e hpos
            have hi : (ofLex (label p e)).1 = i := by
              have := congrArg (places p).symm hpos
              simpa [places, position] using this.symm
            rw [hcast_val hi]; subst hi; rfl
          · rename_i e hpos
            have hi : (ofLex (label p e)).2 = i := by
              have := congrArg (places p).symm hpos
              simpa [places, position] using this.symm
            rw [hcast_val hi]; subst hi; rfl
          · rename_i r hpos
            have hi : freeLabel p r = i := by
              have := congrArg (places p).symm hpos
              simpa [places, position] using this.symm
            rw [hcast_val hi]; subst hi; rfl
        right_inv := fun ⟨αF, αE⟩ => by
          refine Prod.ext (funext fun r => Subtype.ext ?_) (funext fun e => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
          · dsimp only
            split
            · rename_i e hpos
              have hp : places p (freeLabel p r) = .inr (.inr r) :=
                (places p).apply_symm_apply (.inr (.inr r))
              rw [hp] at hpos; cases hpos
            · rename_i e hpos
              have hp : places p (freeLabel p r) = .inr (.inr r) :=
                (places p).apply_symm_apply (.inr (.inr r))
              rw [hp] at hpos; cases hpos
            · rename_i r' hpos
              have hp : places p (freeLabel p r) = .inr (.inr r) :=
                (places p).apply_symm_apply (.inr (.inr r))
              rw [hp] at hpos
              have hrr : r' = r := by cases hpos; rfl
              subst hrr
              exact hcast_val rfl _
          · dsimp only
            split
            · rename_i e' hpos
              have hp : places p (ofLex (label p e)).1 = .inl e :=
                (places p).apply_symm_apply (.inl e)
              rw [hp] at hpos
              have hee : e' = e := by cases hpos; rfl
              subst hee
              exact hcast_val rfl _
            · rename_i e' hpos
              have hp : places p (ofLex (label p e)).1 = .inl e :=
                (places p).apply_symm_apply (.inl e)
              rw [hp] at hpos; cases hpos
            · rename_i r' hpos
              have hp : places p (ofLex (label p e)).1 = .inl e :=
                (places p).apply_symm_apply (.inl e)
              rw [hp] at hpos; cases hpos
          · dsimp only
            split
            · rename_i e' hpos
              have hp : places p (ofLex (label p e)).2 = .inr (.inl e) :=
                (places p).apply_symm_apply (.inr (.inl e))
              rw [hp] at hpos; cases hpos
            · rename_i e' hpos
              have hp : places p (ofLex (label p e)).2 = .inr (.inl e) :=
                (places p).apply_symm_apply (.inr (.inl e))
              rw [hp] at hpos
              have hee : e' = e := by cases hpos; rfl
              subst hee
              exact hcast_val rfl _
            · rename_i r' hpos
              have hp : places p (ofLex (label p e)).2 = .inr (.inl e) :=
                (places p).apply_symm_apply (.inr (.inl e))
              rw [hp] at hpos; cases hpos }
    have hsplit := Fintype.sum_equiv splitEquiv
      (fun α : (i : Fin l) → (E.coeff (a i)).support =>
        G.realizeClass (fun r => (α (freeLabel p r)).val)
          (jetClass _ _
            (tensorJets (fun r => E.coeff (a (freeLabel p r)) (α (freeLabel p r)).val) *
              applyI (graph p) T (freeOwner p)
                ((∏ e : Fin p.val.card,
                    srcLift e
                      (G.pair (α (ofLex (label p e)).1).val (α (ofLex (label p e)).2).val •
                        (E.coeff (a (ofLex (label p e)).1) (α (ofLex (label p e)).1).val *
                          substNeg H (E.coeff (a (ofLex (label p e)).2) (α (ofLex (label p e)).2).val)))) *
                  arrange p U))))
      (fun q : FreeBox × EdgeBox =>
        G.realizeClass (fun r => (q.1 r).val)
          (jetClass _ _
            (tensorJets (fun r => E.coeff (a (freeLabel p r)) (q.1 r).val) *
              applyI (graph p) T (freeOwner p)
                ((∏ e : Fin p.val.card,
                    srcLift e
                      (G.pair (q.2 e).1.val (q.2 e).2.val •
                        (E.coeff (a (ofLex (label p e)).1) (q.2 e).1.val *
                          substNeg H (E.coeff (a (ofLex (label p e)).2) (q.2 e).2.val)))) *
                  arrange p U))))
      (fun _ => rfl)
    rw [hsplit]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ αF : FreeBox,
        ∑ αE : EdgeBox,
          G.realizeClass (fun r => (αF r).val)
            (jetClass _ _
              (tensorJets (fun r => E.coeff (a (freeLabel p r)) (αF r).val) *
                applyI (graph p) T (freeOwner p)
                  ((∏ e : Fin p.val.card,
                      srcLift e
                        (G.pair (αE e).1.val (αE e).2.val •
                          (E.coeff (a (ofLex (label p e)).1) (αE e).1.val *
                            substNeg H (E.coeff (a (ofLex (label p e)).2) (αE e).2.val)))) *
                    arrange p U))) =
        G.realizeClass (fun r => (αF r).val)
          (jetClass _ _
            (tensorJets (fun r => E.coeff (a (freeLabel p r)) (αF r).val) *
              applyI (graph p) T (freeOwner p)
                ((∏ e : Fin p.val.card,
                    srcLift e (E.effPair G rfl (a (ofLex (label p e)).1) (a (ofLex (label p e)).2))) *
                  arrange p U))) := by
      intro αF
      rw [← map_sum, ← map_sum, ← Finset.mul_sum]
      congr 1; congr 1; congr 1
      change ∑ αE : EdgeBox, linearI (graph p) T (freeOwner p) _ =
        linearI (graph p) T (freeOwner p) _
      rw [← map_sum, ← Finset.sum_mul]
      congr 2
      refine (sum_prod_srcLift (k := (unused p).card)
        (κ := fun e => (E.coeff (a (ofLex (label p e)).1)).support ×
          (E.coeff (a (ofLex (label p e)).2)).support)
        (fun e c => G.pair c.1.val c.2.val •
          (E.coeff (a (ofLex (label p e)).1) c.1.val *
            substNeg H (E.coeff (a (ofLex (label p e)).2) c.2.val)))).trans ?_
      refine Finset.prod_congr rfl fun e _ => ?_
      congr 1
      unfold JetEmbedding.effPair
      rw [Finsupp.sum, Fintype.sum_prod_type, ← Finset.sum_coe_sort (E.coeff (a (ofLex (label p e)).1)).support]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finsupp.sum, ← Finset.sum_coe_sort (E.coeff (a (ofLex (label p e)).2)).support]
    simp_rw [hinner]
    unfold JetEmbedding.effOutputPoly
    rw [ite_eq_left hcond, map_smul, map_smul, map_smul]
    congr 1
    rw [E.inMap_realizeClass G (Finset.card_pos.mpr hcond.2.2) (a ∘ freeLabel p)]
    rfl
  · unfold JetEmbedding.effOutputPoly
    rw [ite_eq_right hcond, map_zero, map_zero, map_zero]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [PairingData.output, ite_eq_right hcond, map_zero]

/-- **The bracket of the images of words.** -/
theorem JetEmbedding.embedded_wordBracket_eq (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H) (hd : 0 < H + T)
    (x : Fin (n + 1) → JetWord ι₁ H) (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R) (h : R) :
    ∑ α : (j : Fin (n + 1)) → E.EmbedChoice (x j),
      G.wordBracket hd (fun j => E.embedWord (x j) (α j)) t r h =
      (E.inMap.rTensor R) (E.effWordBracket G x t r h) := by
  let reidx : ((j : Fin (n + 1)) → E.EmbedChoice (x j)) ≃
      ((i : Fin (size x)) → (E.coeff (labels x i)).support) :=
    { toFun := fun α i => α (JetWord.owner x i) (ofLex (JetWord.index x i)).2
      invFun := fun β j k =>
        have hlab : labels x (JetWord.place x j k) = (x j).label k := JetWord.labels_place x j k
        hlab ▸ β (JetWord.place x j k)
      left_inv := fun α => by
        funext j k
        have hidx : JetWord.index x (JetWord.place x j k) = toLex ⟨j, k⟩ :=
          (JetWord.index x).apply_symm_apply (toLex ⟨j, k⟩)
        apply Subtype.ext
        have hcast : ∀ {a b : ι₁} (heq : a = b) (s : (E.coeff a).support),
            (heq ▸ s : (E.coeff b).support).val = s.val := by
          intro a b heq s; subst heq; rfl
        dsimp only
        refine (hcast _ _).trans ?_
        have hpair : ofLex (JetWord.index x (JetWord.place x j k)) = (⟨j, k⟩ : Σ i, Fin (x i).len) := by
          rw [hidx]; rfl
        exact congrArg (fun q : Σ i, Fin (x i).len => (α q.1 q.2).val) hpair
      right_inv := fun β => by
        funext i
        apply Subtype.ext
        have hcast : ∀ {a b : ι₁} (heq : a = b) (s : (E.coeff a).support),
            (heq ▸ s : (E.coeff b).support).val = s.val := by
          intro a b heq s; subst heq; rfl
        dsimp only
        rw [hcast]
        have hpl : JetWord.place x (JetWord.owner x i) (ofLex (JetWord.index x i)).2 = i :=
          (JetWord.index x).symm_apply_apply i
        exact congrArg (fun i' => (β i').val) hpl }
  have hterm : ∀ α : (j : Fin (n + 1)) → E.EmbedChoice (x j),
      G.wordBracket hd (fun j => E.embedWord (x j) (α j)) t r h =
      ∑ p : Matching (JetWord.owner x),
        G.realizeClass (fun q => (reidx α (freeLabel p q)).val)
          (G.output (fun i => (reidx α i).val) 1 p
            (tensorJets (fun i => E.coeff (labels x i) (reidx α i).val) *
              tensorJets (jets x))) ⊗ₜ[ℂ]
          (h ^ loops (n + 1) p.val.card * collect (degree odd₁ ∘ x) t r Finset.univ) := by
    intro α
    rw [PairingData.wordBracket, PairingData.gradedBracket_word]
    have hdeg : degree G.odd ∘ (fun j => E.embedWord (x j) (α j)) = degree odd₁ ∘ x := by
      funext j
      exact E.embedWord_degree (x j) (α j)
    rw [hdeg]
    have ht : tensorJets (jets (fun j => E.embedWord (x j) (α j))) =
        tensorJets (fun i => E.coeff (labels x i) (reidx α i).val) * tensorJets (jets x) := by
      unfold tensorJets
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← map_mul]
      rfl
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [PairingData.gradedOutput, PairingData.loopOutput, times_tmul, LinearMap.rTensor_tmul, ht]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  unfold JetEmbedding.effWordBracket
  change _ = (LinearMap.rTensor R E.inMap) (∑ p : Matching (JetWord.owner x), _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.rTensor_tmul, ← TensorProduct.sum_tmul]
  congr 1
  exact (Fintype.sum_equiv reidx _
    (fun β => G.realizeClass (fun q => (β (freeLabel p q)).val)
      (G.output (fun i => (β i).val) 1 p
        (tensorJets (fun i => E.coeff (labels x i) (β i).val) * tensorJets (jets x))))
    (fun _ => rfl)).trans
    (E.sum_embedChoice_output G (labels x) p (tensorJets (jets x)))

/-- **The brackets on the image**: the sum `η` of the image of a coupling is the image of the sum with the polynomial propagator. -/
theorem JetEmbedding.eta_embedded_eq (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H) (hd : 0 < H + T)
    (hG : G.fields.Compatible) (P : Parameters R)
    (g : G.SpaceAt P (H + T)) {β : Type} [Fintype β]
    (X : β → JetWord ι₁ H) (v : β → ℕ) (c : β → R)
    (hp : ∀ i, (-1 : ℂ) ^ (degree odd₁ (X i) + v i) = (-1 : ℂ) ^ (H + T))
    (hc : ∀ i, c i ∈ P.ideal)
    (ht : ∀ i, P.parity (c i) = (-1 : ℂ) ^ v i • c i)
    (he : (E.inMap.rTensor R) ((trivialPairing odd₁ H T).present X c) = g.val) :
    (G.eta hd hG P g).val =
      (E.inMap.rTensor R) (E.effFiniteEta G X v c P.hbar P.bound) := by
  let γ := (i : β) × E.EmbedChoice (X i)
  let Y : γ → JetWord ι₂ H := fun s => E.embedWord (X s.1) s.2
  let u : γ → ℕ := fun s => v s.1
  let r : γ → R := fun s => c s.1
  have hpres : G.present Y r = g.val := by
    rw [← he]
    change ∑ s : γ, G.wordClass (Y s) ⊗ₜ[ℂ] r s =
      (LinearMap.rTensor R E.inMap) (∑ i : β, ((trivialPairing odd₁ H T).wordClass (X i) : In odd₁ H) ⊗ₜ[ℂ] c i)
    rw [map_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, E.inMap_wordClass G (X i), TensorProduct.sum_tmul]
  rw [G.eta_eq hd hG P g Y u r P.nil
    (fun s => by rw [E.embedWord_degree]; exact hp s.1)
    (fun s => hc s.1) (fun s => ht s.1) hpres]
  rw [PairingData.finiteEta, JetEmbedding.effFiniteEta, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PairingData.etaOrder, JetEmbedding.effEtaOrder, map_smul, map_sum]
  congr 1
  let equivTuple : (Fin (k + 2) → γ) ≃
      (e : Fin (k + 2) → β) × ((j : Fin (k + 2)) → E.EmbedChoice (X (e j))) :=
    { toFun := fun f => ⟨fun j => (f j).1, fun j => (f j).2⟩
      invFun := fun ⟨e, α⟩ j => ⟨e j, α j⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  refine (Fintype.sum_equiv equivTuple _
    (fun q => G.wordBracket hd (fun j => E.embedWord (X (q.1 j)) (q.2 j)) (v ∘ q.1) (c ∘ q.1) P.hbar)
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact E.embedded_wordBracket_eq G hd (X ∘ e) (v ∘ e) (c ∘ e) P.hbar

/-- The brackets preserve the image of the embedding. -/
theorem JetEmbedding.eta_mem_range (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H) (hd : 0 < H + T)
    (hG : G.fields.Compatible)
    (projIn : In G.odd H →ₗ[ℂ] In odd₁ H)
    (hproj_left : ∀ x, projIn (E.inMap x) = x)
    (hproj_refl : ∀ x, reflectIn odd₁ H (projIn x) = projIn (reflectIn G.odd H x))
    (P : Parameters R) (g : G.SpaceAt P (H + T))
    (hg : g.val ∈ LinearMap.range (E.inMap.rTensor R)) :
    (G.eta hd hG P g).val ∈ LinearMap.range (E.inMap.rTensor R) := by
  obtain ⟨g₁, hg₁⟩ := hg
  have hg₁_eq : (projIn.rTensor R) g.val = g₁ := by
    rw [← hg₁, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have hcomp : projIn.comp E.inMap = LinearMap.id := LinearMap.ext hproj_left
    rw [hcomp, LinearMap.rTensor_id, LinearMap.id_apply]
  have hg₁_mem : g₁ ∈ couplings P.parity odd₁ H P.ideal (H + T) := by
    rw [← hg₁_eq]
    have hgp := g.prop
    unfold couplings at hgp ⊢
    rw [Submodule.mem_inf] at hgp ⊢
    constructor
    · obtain ⟨y, hy⟩ := hgp.1
      refine ⟨(projIn.rTensor _) y, ?_⟩
      rw [← hy]
      clear hy
      induction y using TensorProduct.inductionOn with
      | tmul a r => simp
      | add x y hx hy => simp [map_add, hx, hy]
    · have hpar := hgp.2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
        LinearMap.id_apply] at hpar ⊢
      have hcomm : ∀ z : In G.odd H ⊗[ℂ] R,
          TensorProduct.map (reflectIn odd₁ H) P.parity.toLinearMap ((projIn.rTensor R) z) =
            (projIn.rTensor R) (TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a r =>
          simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, hproj_refl]
        | add x y hx hy => simp [map_add, hx, hy]
      rw [hcomm, hpar, map_smul]
  obtain ⟨β, _, X, v, c, hp, hc, ht, hpres⟩ :=
    (trivialPairing odd₁ H T).coupling_presentation P.parity P.ideal (H + T) P.invol P.stable hg₁_mem
  refine ⟨E.effFiniteEta G X v c P.hbar P.bound, ?_⟩
  exact (E.eta_embedded_eq G hd hG P g X v c hp hc ht (by rw [hpres, hg₁])).symm

end EffectiveBracket

section AlgToIn

variable {ι : Type} {odd : ι → Bool} {H T : ℕ}

theorem realizeClass_eq_algToIn {l : ℕ} (a : Fin l → ι) (P : Jets (Fin l) H) :
    (trivialPairing odd H T).realizeClass a (jetClass _ _ P) =
      algToIn odd H (((trivialPairing odd H T).fields.letters a).realize P) := rfl

theorem wordClass_eq_algToIn (y : JetWord ι H) :
    (trivialPairing odd H T).wordClass y =
      algToIn odd H (orderedProduct fun r => polyDeriv odd (y.jet r) (jet odd (y.label r) 0)) := by
  rw [PairingData.wordClass, realizeClass_eq_algToIn, realize_tensorJets_eq_orderedProduct]

end AlgToIn

end HTProof.Pairing
end

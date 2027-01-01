module

public import HTProof.Fields.ConnectedAmplitude
public import HTProof.Fields.Embeddings.VariedMatchings
public import HTProof.Fields.ShiftedExpansion
public import HTProof.Fields.SingleMark

/-!
# An odd linear map of the fields on the words of a coupling

Layer D. Let an odd linear map `Q` of the fields define the derivation `D` of the functionals (`OddFieldMap.deriv`), and let a coupling `g` be
given by words `Y_b` with coefficients. Then `D g` is given by the words in which `Q` acts on one letter (`derivWords`, `present_deriv`). In the
sum over the connected matchings for the coupling `g + θ D g` only the tuples with one marked word contribute to the coefficient of `θ`
(`sum_one_mark`), and they give the sum over all letters of the words of `g` (`order_variation`). If the words are images of words of a theory
which is embedded by `E`, and if `Q` annihilates the propagator, this is the coefficient of `θ` for the test field `φ + θ Q φ`
(`sum_embedded`).

The signs are those of the odd letters in front of the marked one: inside its word and in the words before it, and of the parameters
(`coeff_marked`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open TensorProduct Grassmann
open scoped Classical

namespace Pairing

section MarkedWords
open Operator Koszul MvPolynomial Graph JetWord

variable {ι : Type} {n H : ℕ}

/-- A word in which the letter at `pos` is replaced by the field `a`, and its derivatives are multiplied by `P`. -/
def markWord (y : JetWord ι H) (pos : Fin y.len) (a : ι) (P : MvPolynomial (Fin H) ℂ) : JetWord ι H where
  len := y.len
  pos := y.pos
  label := Function.update y.label pos a
  jet := Function.update y.jet pos (P * y.jet pos)

/-- The words in which one letter of the word `v₀` is replaced. The lengths are those of `x`, also for the definition. -/
abbrev markWords (x : Fin (n+1) → JetWord ι H) (v₀ : Fin (n+1)) (pos : Fin (x v₀).len) (a : ι) (P : MvPolynomial (Fin H) ℂ) :
    Fin (n+1) → JetWord ι H := fun i =>
  { len := (x i).len
    pos := (x i).pos
    label := if h : i = v₀ then Function.update (x i).label (h ▸ pos) a else (x i).label
    jet := if h : i = v₀ then Function.update (x i).jet (h ▸ pos) (P * (x i).jet (h ▸ pos)) else (x i).jet }

variable (x : Fin (n+1) → JetWord ι H) (v₀ : Fin (n+1)) (pos : Fin (x v₀).len) (a : ι) (P : MvPolynomial (Fin H) ℂ)

/-- They are the words `x`, where the word `v₀` is replaced. -/
theorem markWords_eq : markWords x v₀ pos a P = Function.update x v₀ (markWord (x v₀) pos a P) := by
  funext i
  by_cases h : i = v₀
  · subst h
    simp [markWords, markWord]
  · simp [markWords, h]

/-- The labels of all letters after one of them is replaced. -/
theorem markWords_labels : labels (markWords x v₀ pos a P) = Function.update (labels x) (place x v₀ pos) a := by
  funext (i : Fin (size x))
  obtain ⟨⟨u, r⟩, rfl⟩ : ∃ p : Σ u : Fin (n + 1), Fin (x u).len, i = place x p.1 p.2 :=
    ⟨ofLex (index x i), by simp [place]⟩
  have hidx : index x (place x u r) = toLex ⟨u, r⟩ := (index x).apply_symm_apply _
  have hLHS : labels (markWords x v₀ pos a P) (place x u r) = (markWords x v₀ pos a P u).label r := by
    unfold labels
    change (markWords x v₀ pos a P (ofLex (index x (place x u r))).1).label (ofLex (index x (place x u r))).2 = _
    generalize index x (place x u r) = q at hidx ⊢
    subst hidx
    rfl
  rw [hLHS]
  by_cases hu : u = v₀
  · subst u
    simp only [↓reduceDIte]
    by_cases hr : r = pos
    · subst r; simp
    · have hne : place x v₀ r ≠ place x v₀ pos := (place_strict x v₀).injective.ne hr
      rw [Function.update_of_ne hr, Function.update_of_ne hne, labels_place]
  · have hne : place x u r ≠ place x v₀ pos := fun h =>
      hu (by have := congrArg (JetWord.owner x) h; simpa [owner_place] using this)
    simp only [hu, ↓reduceDIte, Function.update_of_ne hne, labels_place]

/-- A factor at one letter of a product of polynomials of the letters. -/
theorem tensorJets_update {l : ℕ} (u : Fin l → MvPolynomial (Fin H) ℂ) (q : Fin l) (P : MvPolynomial (Fin H) ℂ) :
    tensorJets (Function.update u q (P * u q)) = placeJet q P * tensorJets u := by
  change ∏ i, placeJet i (Function.update u q (P * u q) i) = placeJet q P * ∏ i, placeJet i (u i)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), ← mul_assoc, ← map_mul,
    Function.update_self]
  refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The polynomials in the derivatives of all letters after one of them is replaced. -/
theorem markWords_jets : tensorJets (jets (markWords x v₀ pos a P)) = placeJet (place x v₀ pos) P * tensorJets (jets x) := by
  have hjets : jets (markWords x v₀ pos a P) = Function.update (jets x) (place x v₀ pos) (P * jets x (place x v₀ pos)) := by
    funext (i : Fin (size x))
    obtain ⟨⟨u, r⟩, rfl⟩ : ∃ p : Σ u : Fin (n + 1), Fin (x u).len, i = place x p.1 p.2 :=
      ⟨ofLex (index x i), by simp [place]⟩
    have hidx : index x (place x u r) = toLex ⟨u, r⟩ := (index x).apply_symm_apply _
    have hLHS : jets (markWords x v₀ pos a P) (place x u r) = (markWords x v₀ pos a P u).jet r := by
      unfold jets
      change (markWords x v₀ pos a P (ofLex (index x (place x u r))).1).jet (ofLex (index x (place x u r))).2 = _
      generalize index x (place x u r) = q at hidx ⊢
      subst hidx
      rfl
    rw [hLHS]
    by_cases hu : u = v₀
    · subst u
      simp only [↓reduceDIte]
      by_cases hr : r = pos
      · subst r; simp [jets_place]
      · have hne : place x v₀ r ≠ place x v₀ pos := (place_strict x v₀).injective.ne hr
        rw [Function.update_of_ne hr, Function.update_of_ne hne, jets_place]
    · have hne : place x u r ≠ place x v₀ pos := fun h =>
        hu (by have := congrArg (JetWord.owner x) h; simpa [owner_place] using this)
      simp only [hu, ↓reduceDIte, Function.update_of_ne hne, jets_place]
  rw [hjets]
  exact tensorJets_update _ _ _

end MarkedWords

section Derivation
open Operator Koszul MvPolynomial Graph JetWord

variable {ι K : Type} [Fintype K] {H T n : ℕ} {odd : ι → Bool} (Q : OddFieldMap odd H K)

/-- The coefficients of `Q`, in the form used for derivations. -/
def OddFieldMap.coeffs (i : ι) : ι →₀ MvPolynomial (Fin H) ℂ := ∑ κ, Finsupp.single (Q.target i κ) (Q.poly i κ)

/-- The terms of `Q` change the parity. -/
theorem OddFieldMap.coeffs_flip (i j : ι) (h : Q.coeffs i j ≠ 0) : odd j = !odd i := by
  rw [OddFieldMap.coeffs, Finsupp.finsetSum_apply] at h
  obtain ⟨κ, -, hκ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hj : Q.target i κ = j
  · rw [← hj, Q.flip]
  · rw [Finsupp.single_eq_of_ne' hj] at hκ
    exact (hκ rfl).elim

/-- **The derivation of the polynomials in the fields** with the values `D φ_i = ∑_κ P_{i,κ}(∂) φ_{t(i,κ)}`. -/
def OddFieldMap.deriv : OddJetDeriv odd H := OddJetDeriv.ofCoeff Q.coeffs Q.coeffs_flip

/-- A linear function of the coefficients of `(Q φ)_i`. -/
theorem OddFieldMap.sum_coeffs {M : Type} [AddCommGroup M] [Module ℂ M] (i : ι) (f : ι → MvPolynomial (Fin H) ℂ →ₗ[ℂ] M) :
    ∑ k : (Q.coeffs i).support, f k.val (Q.coeffs i k.val) = ∑ κ, f (Q.target i κ) (Q.poly i κ) := by
  have h1 : (Q.coeffs i).sum (fun k P => f k P) = ∑ κ, f (Q.target i κ) (Q.poly i κ) := by
    rw [OddFieldMap.coeffs, ← Finsupp.sum_finsetSum_index (fun _ => map_zero _) fun _ _ _ => map_add _ _ _]
    exact Finset.sum_congr rfl fun κ _ => Finsupp.sum_single_index (map_zero _)
  rw [← h1, Finsupp.sum, ← Finset.sum_coe_sort (Q.coeffs i).support]

/-- **The derivation of a word** is the sum over its letters, with the sign of the odd letters in front. -/
theorem OddFieldMap.deriv_wordClass (T : ℕ) (y : JetWord ι H) :
    Q.deriv.toIn ((trivialPairing odd H T).wordClass y) = ∑ s : Fin y.len × K, wordPrefixSign odd y.label s.1 •
      (trivialPairing odd H T).wordClass (markWord y s.1 (Q.target (y.label s.1) s.2) (Q.poly (y.label s.1) s.2)) := by
  rw [OddFieldMap.deriv, OddJetDeriv.ofCoeff_toIn_wordClass (T := T), Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pos _ => ?_
  let f (k : ι) : MvPolynomial (Fin H) ℂ →ₗ[ℂ] In odd H := wordPrefixSign odd y.label pos •
    ((trivialPairing odd H T).realizeClass (Function.update y.label pos k)).comp ((jetClass y.len H).comp
      ((LinearMap.mulRight ℂ (tensorJets y.jet)).comp (placeJet pos).toLinearMap))
  have hf (k : ι) (P : MvPolynomial (Fin H) ℂ) : f k P =
      wordPrefixSign odd y.label pos • (trivialPairing odd H T).wordClass (markWord y pos k P) := by
    change wordPrefixSign odd y.label pos • (trivialPairing odd H T).realizeClass _ (jetClass _ H (placeJet pos P * tensorJets y.jet)) = _
    rw [← tensorJets_update]
    rfl
  refine Eq.trans (Finset.sum_congr rfl fun k _ => (hf k.val _).symm) ((Q.sum_coeffs (y.label pos) f).trans ?_)
  exact Finset.sum_congr rfl fun κ _ => hf _ _

end Derivation

section Compare
open Operator MvPolynomial
variable {ι₁ ι K : Type} [Fintype K] {H : ℕ} {odd₁ : ι₁ → Bool} {odd₂ : ι → Bool}

/-- The values of the derivation on the fields. -/
theorem OddFieldMap.deriv_gen (Q : OddFieldMap odd₂ H K) (i : ι) :
    Q.deriv.gen i = ∑ κ, polyDeriv odd₂ (Q.poly i κ) (jet odd₂ (Q.target i κ) 0) := by
  have h := Q.sum_coeffs i fun k => (LinearMap.applyₗ (jet odd₂ k 0)).comp (polyDeriv odd₂ (H := H)).toLinearMap
  refine Eq.trans ?_ h
  change (Q.coeffs i).sum (fun k P => polyDeriv odd₂ P (jet odd₂ k 0)) = _
  rw [Finsupp.sum, ← Finset.sum_coe_sort (Q.coeffs i).support]
  rfl

/-- Two derivations which agree on the fields of the first theory commute with the embedding. -/
theorem JetEmbedding.toAlg_algMap (E : JetEmbedding odd₁ odd₂ H) (D₁ : OddJetDeriv odd₁ H) (D₂ : OddJetDeriv odd₂ H)
    (h : ∀ i, D₂.toAlg (E.genImg i) = E.algMap (D₁.gen i)) (x : Alg odd₁ H) : D₂.toAlg (E.algMap x) = E.algMap (D₁.toAlg x) := by
  induction x using Operator.induction odd₁ with
  | c z => rw [AlgHom.commutes, D₂.toAlg_scalar, D₁.toAlg_scalar, map_zero]
  | j i p =>
    rw [E.algMap_jet, JetEmbedding.jetImg, D₂.toAlg_polyDeriv, h, D₁.toAlg_jet, OddJetDeriv.onJet, E.algMap_polyDeriv]
  | mul x y hx hy => rw [map_mul, D₂.toAlg_mul, hx, hy, D₁.toAlg_mul, map_add, map_mul, map_mul, E.algMap_reflect]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The same for local functionals. -/
theorem JetEmbedding.toIn_inMap (E : JetEmbedding odd₁ odd₂ H) (D₁ : OddJetDeriv odd₁ H) (D₂ : OddJetDeriv odd₂ H)
    (h : ∀ i, D₂.toAlg (E.genImg i) = E.algMap (D₁.gen i)) (x : In odd₁ H) : D₂.toIn (E.inMap x) = E.inMap (D₁.toIn x) := by
  obtain ⟨y, rfl⟩ := (totalsOp odd₁ H).mkQ_surjective x
  change (totalsOp odd₂ H).mkQ (D₂.toOp (E.opMap y)) = (totalsOp odd₂ H).mkQ (E.opMap (D₁.toOp y))
  exact congrArg _ (Subtype.ext (E.toAlg_algMap D₁ D₂ h y.val))

end Compare

section Coefficients
open Operator Koszul MvPolynomial Graph JetWord OddExtension

variable {ι R K : Type} [Ring R] [Algebra ℂ R] {n H T : ℕ}

/-- The product of the coefficients is linear in each of them. -/
theorem Koszul.collect_update_smul {n : ℕ} (f t : Fin n → ℕ) (r : Fin n → R) (v₀ : Fin n) (c : ℂ) (y : R) :
    collect f t (Function.update r v₀ (c • y)) Finset.univ = c • collect f t (Function.update r v₀ y) Finset.univ := by
  unfold collect
  rw [smul_comm]
  refine congrArg (_ • ·) ?_
  have hlist : ∀ (M : List (Fin n)), M.Nodup → v₀ ∈ M →
      (M.map (Function.update r v₀ (c • y))).prod = c • (M.map (Function.update r v₀ y)).prod := by
    intro M hnd hmem
    induction M with
    | nil => cases hmem
    | cons a M ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hmem with rfl | hL
      · have heqL : M.map (Function.update r v₀ (c • y)) = M.map (Function.update r v₀ y) := by
          refine List.map_congr_left fun b hb => ?_
          have hne : b ≠ v₀ := fun h => hnd.1 (h ▸ hb)
          simp [Function.update_of_ne hne]
        rw [Function.update_self, Function.update_self, heqL, smul_mul_assoc]
      · have hne : a ≠ v₀ := fun h => hnd.1 (h ▸ hL)
        rw [Function.update_of_ne hne, Function.update_of_ne hne, ih hnd.2 hL, mul_smul_comm]
  exact hlist _ (indices_nodup _) ((mem_indices _ _).mpr (Finset.mem_univ v₀))

/-- The sign for moving the derivation to a letter: a sign inside of the word, and the parities of the words before it. -/
theorem wordPrefixSign_place {odd : ι → Bool} (x : Fin (n + 1) → JetWord ι H) (v₀ : Fin (n + 1)) (pos : Fin (x v₀).len) :
    wordPrefixSign odd (x v₀).label pos * (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), degree odd (x i)) =
      wordPrefixSign odd (labels x) (place x v₀ pos) := wordPrefixSign_mul_owner_pow x v₀ pos

/-- The parity of a word changes if the parity of one letter changes. -/
theorem markWord_degree {odd : ι → Bool} (y : JetWord ι H) (pos : Fin y.len) (a : ι) (ha : odd a = !odd (y.label pos))
    (P : MvPolynomial (Fin H) ℂ) : (-1 : ℂ) ^ degree odd (markWord y pos a P) = -(-1 : ℂ) ^ degree odd y := by
  refine card_pow_flip_one (oddPlaces odd y.label) (oddPlaces odd (Function.update y.label pos a)) pos (fun i hi => ?_) ?_
  · simp [oddPlaces, Function.update_of_ne hi]
  · simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self, ha]
    cases odd (y.label pos) <;> simp

end Coefficients

section Variation
open Operator Koszul MvPolynomial Graph JetWord OddExtension IntegralSum TestIntegral PairingData

variable {ι σ J R K : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] {H T k : ℕ}
  (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (L : ℝ)

/-- The value of a matching of the letters of `k + 2` words, with the coefficients of the words. -/
theorem value_connectedTerm_eq (h : R) (x : Fin (k+2) → JetWord ι H) (t : Fin (k+2) → ℕ) (r : Fin (k+2) → R)
    (p : Matching (JetWord.owner x)) :
    value (TestIntegral.effective L) (G.connectedTerm φ h x t r p) =
      if (graph p).Connected ∧ 0 < (unused p).card then
        jetMatchingValue G φ L (labels x) p (tensorJets (jets x)) ⊗ₜ[ℂ]
          (h ^ loops (k+2) p.val.card * collect (degree G.odd ∘ x) t r Finset.univ)
      else 0 := by
  rw [G.graphAmplitude_eq, graphAmplitude]
  split_ifs with hp
  · rw [LinearMap.smul_apply, jetMatchingValue, ← TensorProduct.smul_tmul']
    rfl
  · rfl

variable (P : Parameters R) (Q : OddFieldMap G.odd H K)

omit [Fintype K] in
/-- The coefficient of `θ` in the product of the coefficients of the words, if `Q` acts on a letter of the word `v₀`. -/
theorem coeff_marked (x : Fin (k+2) → JetWord ι H) (t : Fin (k+2) → ℕ) (r : Fin (k+2) → R)
    (hp : ∀ i, (-1 : ℂ) ^ (degree G.odd (x i) + t i) = (-1 : ℂ) ^ (H+T)) (ht : ∀ i, P.parity (r i) = (-1 : ℂ) ^ t i • r i)
    (v₀ : Fin (k+2)) (pos : Fin (x v₀).len) (κ : K) (c : ℂ) (m : ℕ) :
    coeff P.parity (P.extend.hbar ^ m * collect (degree G.odd ∘ markWords x v₀ pos (Q.target ((x v₀).label pos) κ) (Q.poly ((x v₀).label pos) κ))
      (Function.update t v₀ (t v₀ + 1)) (Function.update (base P.parity ∘ r) v₀ (c • mark P.parity (r v₀))) Finset.univ) =
      (c * (-1 : ℂ) ^ (∑ i ∈ Finset.univ.filter (· < v₀), degree G.odd (x i)) * (-1 : ℂ) ^ ((k+1) * (H+T))) •
        (P.hbar ^ m * collect (degree G.odd ∘ x) t r Finset.univ) := by
  have h1 : ∀ i, i ≠ v₀ → (degree G.odd ∘ markWords x v₀ pos (Q.target ((x v₀).label pos) κ) (Q.poly ((x v₀).label pos) κ)) i =
      (degree G.odd ∘ x) i := by
    intro i hi
    simp [markWords_eq, Function.update_of_ne hi]
  have h2 : (-1 : ℂ) ^ (degree G.odd ∘ markWords x v₀ pos (Q.target ((x v₀).label pos) κ) (Q.poly ((x v₀).label pos) κ)) v₀ =
      -(-1 : ℂ) ^ (degree G.odd ∘ x) v₀ := by
    simp only [Function.comp_apply, markWords_eq, Function.update_self]
    exact markWord_degree _ _ _ (Q.flip _ _) _
  rw [Koszul.collect_update_smul, collect_update_mark (H := H) (T := T) P (degree G.odd ∘ x) _ t r v₀ hp ht h1 h2,
    show P.extend.hbar = base P.parity P.hbar from rfl, ← map_pow, mul_smul_comm, mul_smul_comm, base_mul_mark, map_smul, map_smul,
    coeff_mark, smul_smul, mul_assoc]
  rfl

end Variation

section OneMark

/-- A sum over the tuples of elements of `β` and marked elements, if only the tuples with exactly one marked element contribute. -/
theorem sum_one_mark {β M : Type} [Fintype β] [AddCommMonoid M] {γ : β → Type} [∀ b, Fintype (γ b)] {n : ℕ}
    (F : (Fin n → β ⊕ (Σ b, γ b)) → M) (h0 : ∀ z, OddExtension.marks (Sum.isRight ∘ z) ≠ 1 → F z = 0) :
    ∑ z, F z = ∑ e : Fin n → β, ∑ v₀, ∑ q : γ (e v₀), F (Function.update (Sum.inl ∘ e) v₀ (Sum.inr ⟨e v₀, q⟩)) := by
  let f : (Σ e : Fin n → β, Σ v₀, γ (e v₀)) → Fin n → β ⊕ (Σ b, γ b) := fun q =>
    Function.update (Sum.inl ∘ q.1) q.2.1 (Sum.inr ⟨q.1 q.2.1, q.2.2⟩)
  have hf : Function.Injective f := by
    rintro ⟨e₁, v₁, q₁⟩ ⟨e₂, v₂, q₂⟩ heq
    have hv : v₁ = v₂ := by
      have h1 := congrFun heq v₁
      by_contra hne
      simp [f, Function.update_of_ne hne] at h1
    subst v₂
    have he : e₁ = e₂ := by
      funext j
      by_cases hj : j = v₁
      · subst j
        have h1 := congrFun heq v₁
        simp only [f, Function.update_self, Sum.inr.injEq] at h1
        exact congrArg Sigma.fst h1
      · have h1 := congrFun heq j
        simp [f, Function.update_of_ne hj] at h1
        exact h1
    subst e₂
    have h1 := congrFun heq v₁
    simp only [f, Function.update_self, Sum.inr.injEq] at h1
    have h2 : q₁ = q₂ := eq_of_heq (Sigma.mk.inj h1).2
    rw [h2]
  have h1 : ∑ q, F (f q) = ∑ z, F z := by
    refine Fintype.sum_of_injective f hf _ _ (fun z hz => h0 z fun hm => hz ?_) fun _ => rfl
    obtain ⟨v₀, hv₀⟩ := (OddExtension.marks_one _).mp hm
    have h2 : (z v₀).isRight = true := (hv₀ v₀).mpr rfl
    obtain ⟨⟨b₀, q⟩, hq⟩ := Sum.isRight_iff.mp h2
    let e : Fin n → β := fun j => if j = v₀ then b₀ else (z j).elim id Sigma.fst
    have he : e v₀ = b₀ := by simp [e]
    have h3 : ∃ q' : γ (e v₀), (⟨e v₀, q'⟩ : Σ b, γ b) = ⟨b₀, q⟩ := by rw [he]; exact ⟨q, rfl⟩
    obtain ⟨q', hq'⟩ := h3
    refine ⟨⟨e, v₀, q'⟩, funext fun j => ?_⟩
    by_cases hj : j = v₀
    · subst hj
      simp only [f, Function.update_self, hq', hq]
    · have h4 : (z j).isRight ≠ true := fun h => hj ((hv₀ j).mp h)
      rcases hz : z j with b | s
      · simp [f, e, hj, hz]
      · simp [hz] at h4
  rw [← h1, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun e _ => Fintype.sum_sigma _

end OneMark

section CouplingSide
open Operator Koszul MvPolynomial Graph JetWord OddExtension IntegralSum TestIntegral PairingData

variable {ι σ J R K β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] [Fintype β] {H T k : ℕ}
  (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (L : ℝ) (P : Parameters R) (Q : OddFieldMap G.odd H K)

/-- The terms with the connected matchings of `k + 2` words, as functions of the value of each matching. -/
def connectedSum (s : ℕ → ℂ) (x : Fin (k+2) → JetWord ι H) (c : R) (f : Matching (JetWord.owner x) → Grassmann σ) : Response σ R :=
  ∑ p : Matching (JetWord.owner x), if (graph p).Connected ∧ 0 < (unused p).card then
    s p.val.card • (f p ⊗ₜ[ℂ] (P.hbar ^ loops (k+2) p.val.card * c)) else 0

omit [Fintype K] in
/-- The terms with `θ` in which `Q` acts on the letter `pos` of the word `v₀`. -/
theorem marked_matchings (s : ℕ → ℂ) (x : Fin (k+2) → JetWord ι H) (t : Fin (k+2) → ℕ) (r : Fin (k+2) → R)
    (hp : ∀ i, (-1 : ℂ) ^ (degree G.odd (x i) + t i) = (-1 : ℂ) ^ (H+T)) (ht : ∀ i, P.parity (r i) = (-1 : ℂ) ^ t i • r i)
    (v₀ : Fin (k+2)) (pos : Fin (x v₀).len) (κ : K) (c : ℂ) :
    ∑ p, s p.val.card • (coeff P.parity).lTensor _ (value (TestIntegral.effective L) (G.connectedTerm φ P.extend.hbar
      (markWords x v₀ pos (Q.target ((x v₀).label pos) κ) (Q.poly ((x v₀).label pos) κ)) (Function.update t v₀ (t v₀ + 1))
        (Function.update (base P.parity ∘ r) v₀ ((c * wordPrefixSign G.odd (x v₀).label pos) • mark P.parity (r v₀))) p)) =
      connectedSum P s x (collect (degree G.odd ∘ x) t r Finset.univ) fun p =>
        (c * (wordPrefixSign G.odd (labels x) (place x v₀ pos) * (-1 : ℂ) ^ ((k+1) * (H+T)))) •
          markedValue G Q φ L (labels x) p (tensorJets (jets x)) (place x v₀ pos) κ := by
  unfold connectedSum
  refine Finset.sum_congr rfl fun (p : Matching (JetWord.owner x)) _ => ?_
  let x' := markWords x v₀ pos (Q.target ((x v₀).label pos) κ) (Q.poly ((x v₀).label pos) κ)
  let p' : Matching (JetWord.owner x') := p
  refine (congrArg (fun z => s p.val.card • (coeff P.parity).lTensor _ z) (value_connectedTerm_eq G φ L P.extend.hbar x' _ _ p')).trans ?_
  by_cases h0 : (graph p).Connected ∧ 0 < (unused p).card
  · refine (congrArg (fun z => s p.val.card • (coeff P.parity).lTensor _ z) (ite_eq_left h0)).trans ?_
    rw [ite_eq_left h0]
    have h1 : jetMatchingValue G φ L (labels x') p' (tensorJets (jets x')) =
        markedValue G Q φ L (labels x) p (tensorJets (jets x)) (place x v₀ pos) κ := by
      have h2 := markWords_labels x v₀ pos (Q.target ((x v₀).label pos) κ) (Q.poly ((x v₀).label pos) κ)
      have h3 := markWords_jets x v₀ pos (Q.target ((x v₀).label pos) κ) (Q.poly ((x v₀).label pos) κ)
      unfold markedValue
      rw [labels_place]
      exact (congrArg₂ (fun a (U : Jets (Fin (size x)) H) => jetMatchingValue G φ L a p U) h2 h3)
    refine congrArg (s p.val.card • ·) ((LinearMap.lTensor_tmul _ _ _ _).trans ?_)
    have h4 := coeff_marked G P Q x t r hp ht v₀ pos κ (c * wordPrefixSign G.odd (x v₀).label pos) (loops (k+2) p.val.card)
    refine (congrArg₂ (fun (a : Grassmann σ) (b : R) => a ⊗ₜ[ℂ] b) h1 h4).trans ?_
    rw [TensorProduct.tmul_smul, ← wordPrefixSign_place, ← TensorProduct.smul_tmul']
    congr 1
    ring
  · refine (congrArg (fun z => s p.val.card • (coeff P.parity).lTensor _ z) (ite_eq_right h0)).trans ?_
    rw [ite_eq_right h0, map_zero, smul_zero]

end CouplingSide

section OrderSum
open Operator Koszul MvPolynomial Graph JetWord OddExtension IntegralSum TestIntegral PairingData

variable {ι σ J R K β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] [Fintype β] {H T k : ℕ}
  (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (L : ℝ) (P : Parameters R) (Q : OddFieldMap G.odd H K)

omit [LinearOrder σ] [Fintype σ] in
/-- The sum over the matchings is additive in the values of the matchings. -/
theorem connectedSum_sum {I : Type} [Fintype I] (s : ℕ → ℂ) (x : Fin (k+2) → JetWord ι H) (c : R)
    (f : I → Matching (JetWord.owner x) → Grassmann σ) :
    ∑ i, connectedSum P s x c (f i) = connectedSum P s x c fun p => ∑ i, f i p := by
  unfold connectedSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rw [TensorProduct.sum_tmul, Finset.smul_sum]
  · exact Finset.sum_const_zero

omit [LinearOrder σ] [Fintype σ] in
/-- It is linear in the values of the matchings. -/
theorem connectedSum_smul (a : ℂ) (s : ℕ → ℂ) (x : Fin (k+2) → JetWord ι H) (c : R) (f : Matching (JetWord.owner x) → Grassmann σ) :
    a • connectedSum P s x c f = connectedSum P s x c fun p => a • f p := by
  unfold connectedSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rw [← TensorProduct.smul_tmul', smul_comm]
  · exact smul_zero _

/-- The sum over the letters of all words. -/
theorem sum_places {M : Type} [AddCommMonoid M] (x : Fin (k+2) → JetWord ι H) (f : Fin (size x) → M) :
    ∑ v₀, ∑ pos : Fin (x v₀).len, f (place x v₀ pos) = ∑ q, f q := by
  rw [← Fintype.sum_sigma (fun q : Σ v₀ : Fin (k+2), Fin (x v₀).len => f (place x q.1 q.2))]
  let e : (Σ v₀ : Fin (k+2), Fin (x v₀).len) ≃ Fin (size x) := toLex.trans (index x).symm.toEquiv
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The coefficient of `θ` in the sum over the connected matchings of `k + 2` words. -/
def thetaSum (s : ℕ → ℂ) (x : Fin (k+2) → JetWord ι H) (t : Fin (k+2) → ℕ) (c : Fin (k+2) → Ext P.parity) : Response σ R :=
  ∑ p, s p.val.card • (coeff P.parity).lTensor _ (value (TestIntegral.effective L) (G.connectedTerm φ P.extend.hbar x t c p))

variable (Y : β → JetWord ι H) (u : β → ℕ) (r : β → R)

/-- The words of `D g`. -/
def derivWords (q : Σ b, Fin (Y b).len × K) : JetWord ι H :=
  markWord (Y q.1) q.2.1 (Q.target ((Y q.1).label q.2.1) q.2.2) (Q.poly ((Y q.1).label q.2.1) q.2.2)

/-- The coefficients of the words of `D g`. -/
def derivCoeffs (q : Σ b, Fin (Y b).len × K) : R := wordPrefixSign G.odd (Y q.1).label q.2.1 • r q.1

/-- **The words of `D g`.** -/
theorem present_deriv : G.present (derivWords G Q Y) (derivCoeffs G (K := K) Y r) = (Q.deriv.toIn.rTensor R) (G.present Y r) := by
  rw [PairingData.present, PairingData.present, map_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.rTensor_tmul]
  have h := Q.deriv_wordClass T (Y b)
  refine Eq.trans ?_ (congrArg (· ⊗ₜ[ℂ] r b) h.symm)
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [derivCoeffs, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rfl

variable (hp : ∀ i, (-1 : ℂ) ^ (degree G.odd (Y i) + u i) = (-1 : ℂ) ^ (H+T)) (ht : ∀ i, P.parity (r i) = (-1 : ℂ) ^ u i • r i)

include hp in
omit [Fintype K] [Fintype β] in
/-- The words of `D g` have the opposite total parity. -/
theorem derivWords_parity (q : Σ b, Fin (Y b).len × K) :
    (-1 : ℂ) ^ (degree G.odd (derivWords G Q Y q) + u q.1) = (-1 : ℂ) ^ (H+T+1) := by
  rw [pow_add, derivWords, markWord_degree _ _ _ (Q.flip _ _), neg_mul, ← pow_add, hp, pow_succ, mul_neg_one]

include ht in
omit [Fintype K] [Fintype β] in
/-- The parities of the coefficients do not change. -/
theorem derivCoeffs_parity (q : Σ b, Fin (Y b).len × K) :
    P.parity (derivCoeffs G Y r q) = (-1 : ℂ) ^ u q.1 • derivCoeffs G Y r q := by
  rw [derivCoeffs, map_smul, ht, smul_comm]

include hp ht in
omit [Fintype K] [Fintype β] in
/-- The coefficients of the words of `θ D g`, with `θ` on the right. -/
theorem extendCoeff_deriv (q : Σ b, Fin (Y b).len × K) :
    G.extendCoeff P r (derivWords G Q Y) (derivCoeffs G Y r) (Sum.inr q) =
      ((-1 : ℂ) ^ (H+T+1) * wordPrefixSign G.odd (Y q.1).label q.2.1) • mark P.parity (r q.1) := by
  have h1 : gen P.parity = mark P.parity 1 := by
    change _ = base P.parity 1 * gen P.parity
    rw [map_one, one_mul]
  change (-1 : ℂ) ^ degree G.odd (derivWords G Q Y q) • (gen P.parity * base P.parity (derivCoeffs G Y r q)) = _
  rw [h1, mark_mul_base, one_mul, derivCoeffs_parity G P Y u r ht, map_smul, smul_smul, ← pow_add, derivWords_parity G Q Y u hp,
    derivCoeffs, map_smul, smul_smul]

end OrderSum

section OrderVariation
open Operator Koszul MvPolynomial Graph JetWord OddExtension IntegralSum TestIntegral PairingData

variable {ι σ J R K β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] [Fintype β] {H T k : ℕ}
  (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (L : ℝ) (P : Parameters R) (Q : OddFieldMap G.odd H K)
  (Y : β → JetWord ι H) (u : β → ℕ) (r : β → R)
  (hp : ∀ i, (-1 : ℂ) ^ (degree G.odd (Y i) + u i) = (-1 : ℂ) ^ (H+T)) (ht : ∀ i, P.parity (r i) = (-1 : ℂ) ^ u i • r i)

include hp ht in
/-- **The terms with `k + 2` words**: the coefficient of `θ` is the sum over the letters on which `Q` acts. -/
theorem order_variation (s : ℕ → ℂ) :
    ∑ z : Fin (k+2) → β ⊕ (Σ b, Fin (Y b).len × K), thetaSum G φ L P s (Sum.elim Y (derivWords G Q Y) ∘ z)
        (shiftedDegree u (fun q : Σ b, Fin (Y b).len × K => u q.1) ∘ z) (G.extendCoeff P r (derivWords G Q Y) (derivCoeffs G Y r) ∘ z) =
      (-1 : ℂ) ^ (H+T+1) • ∑ e : Fin (k+2) → β, connectedSum P s (Y ∘ e) (collect (degree G.odd ∘ (Y ∘ e)) (u ∘ e) (r ∘ e) Finset.univ)
        fun p => ∑ q, ∑ κ, (wordPrefixSign G.odd (labels (Y ∘ e)) q * (-1 : ℂ) ^ ((k+1) * (H+T))) •
          markedValue G Q φ L (labels (Y ∘ e)) p (tensorJets (jets (Y ∘ e))) q κ := by
  rw [sum_one_mark _ fun z hz => ?_, Finset.smul_sum]
  swap
  · refine Finset.sum_eq_zero fun p _ => ?_
    rw [G.shiftedTerm_zero φ P Y r (derivWords G Q Y) (derivCoeffs G Y r) z _ p _ (Or.inl hz), smul_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  let x := Y ∘ e
  have h1 (v₀ : Fin (k+2)) (q : Fin (Y (e v₀)).len × K) :
      thetaSum G φ L P s (Sum.elim Y (derivWords G Q Y) ∘ Function.update (Sum.inl ∘ e) v₀ (Sum.inr ⟨e v₀, q⟩))
        (shiftedDegree u (fun q : Σ b, Fin (Y b).len × K => u q.1) ∘ Function.update (Sum.inl ∘ e) v₀ (Sum.inr ⟨e v₀, q⟩))
        (G.extendCoeff P r (derivWords G Q Y) (derivCoeffs G Y r) ∘ Function.update (Sum.inl ∘ e) v₀ (Sum.inr ⟨e v₀, q⟩)) =
      connectedSum P s x (collect (degree G.odd ∘ x) (u ∘ e) (r ∘ e) Finset.univ) fun p =>
        ((-1 : ℂ) ^ (H+T+1) * (wordPrefixSign G.odd (labels x) (place x v₀ q.1) * (-1 : ℂ) ^ ((k+1) * (H+T)))) •
          markedValue G Q φ L (labels x) p (tensorJets (jets x)) (place x v₀ q.1) q.2 := by
    rw [← marked_matchings G φ L P Q s x (u ∘ e) (r ∘ e) (fun i => hp (e i)) (fun i => ht (e i)) v₀ q.1 q.2 ((-1 : ℂ) ^ (H+T+1))]
    have hX : Sum.elim Y (derivWords G Q Y) ∘ Function.update (Sum.inl ∘ e) v₀ (Sum.inr ⟨e v₀, q⟩) =
        markWords x v₀ q.1 (Q.target ((x v₀).label q.1) q.2) (Q.poly ((x v₀).label q.1) q.2) := by
      rw [markWords_eq]
      funext j
      by_cases hj : j = v₀
      · subst hj; simp [derivWords, x]
      · simp [Function.update_of_ne hj, x]
    have hT : shiftedDegree u (fun q : Σ b, Fin (Y b).len × K => u q.1) ∘ Function.update (Sum.inl ∘ e) v₀ (Sum.inr ⟨e v₀, q⟩) =
        Function.update (u ∘ e) v₀ ((u ∘ e) v₀ + 1) := by
      funext j
      by_cases hj : j = v₀
      · subst hj; simp [shiftedDegree]
      · simp [shiftedDegree, Function.update_of_ne hj]
    have hC : G.extendCoeff P r (derivWords G Q Y) (derivCoeffs G Y r) ∘ Function.update (Sum.inl ∘ e) v₀ (Sum.inr ⟨e v₀, q⟩) =
        Function.update (base P.parity ∘ (r ∘ e)) v₀
          (((-1 : ℂ) ^ (H+T+1) * wordPrefixSign G.odd (x v₀).label q.1) • mark P.parity ((r ∘ e) v₀)) := by
      funext j
      by_cases hj : j = v₀
      · subst hj
        rw [Function.comp_apply, Function.update_self, Function.update_self, extendCoeff_deriv G P Q Y u r hp ht]
        rfl
      · rw [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hj]
        rfl
    rw [hX, hT, hC]
    rfl
  rw [Finset.sum_congr rfl fun v₀ _ => Finset.sum_congr rfl fun q _ => h1 v₀ q, connectedSum_smul]
  simp only [connectedSum_sum]
  refine congrArg (connectedSum P s x _) (funext fun p => ?_)
  rw [Finset.smul_sum, ← sum_places x]
  refine Finset.sum_congr rfl fun v₀ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pos _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun κ _ => (smul_smul _ _ _).symm

end OrderVariation

section EmbeddedWords
open Operator Koszul MvPolynomial Graph JetWord OddExtension IntegralSum TestIntegral PairingData

variable {ι₁ ι σ J R K β : Type} [Ring R] [Algebra ℂ R] [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] [Fintype β] {H T k n : ℕ}
  {odd₁ : ι₁ → Bool}

/-- The sum over the terms of `E` for the letters of some words, as a sum over functions on the set of all letters. -/
theorem sum_embedWords {odd₂ : ι → Bool} (E : JetEmbedding odd₁ odd₂ H) {M : Type} [AddCommMonoid M] (x : Fin (n+1) → JetWord ι₁ H)
    (F : (Fin (size x) → ι) → Jets (Fin (size x)) H → M) :
    ∑ α : (j : Fin (n+1)) → E.EmbedChoice (x j), F (labels (fun j => E.embedWord (x j) (α j)))
        (tensorJets (jets (fun j => E.embedWord (x j) (α j)))) =
      ∑ α : (i : Fin (size x)) → (E.coeff (labels x i)).support, F (fun i => (α i).val)
        (tensorJets (fun i => E.coeff (labels x i) (α i).val) * tensorJets (jets x)) := by
  have hcast : ∀ {a b : ι₁} (heq : a = b) (s : (E.coeff a).support), (heq ▸ s : (E.coeff b).support).val = s.val := by
    intro a b heq s; subst heq; rfl
  let reidx : ((j : Fin (n + 1)) → E.EmbedChoice (x j)) ≃ ((i : Fin (size x)) → (E.coeff (labels x i)).support) :=
    { toFun := fun α i => α (JetWord.owner x i) (ofLex (JetWord.index x i)).2
      invFun := fun β j k =>
        have hlab : labels x (JetWord.place x j k) = (x j).label k := JetWord.labels_place x j k
        hlab ▸ β (JetWord.place x j k)
      left_inv := fun α => by
        funext j k
        have hidx : JetWord.index x (JetWord.place x j k) = toLex ⟨j, k⟩ :=
          (JetWord.index x).apply_symm_apply (toLex ⟨j, k⟩)
        apply Subtype.ext
        dsimp only
        refine (hcast _ _).trans ?_
        have hpair : ofLex (JetWord.index x (JetWord.place x j k)) = (⟨j, k⟩ : Σ i, Fin (x i).len) := by
          rw [hidx]; rfl
        exact congrArg (fun q : Σ i, Fin (x i).len => (α q.1 q.2).val) hpair
      right_inv := fun β => by
        funext i
        apply Subtype.ext
        dsimp only
        rw [hcast]
        have hpl : JetWord.place x (JetWord.owner x i) (ofLex (JetWord.index x i)).2 = i :=
          (JetWord.index x).symm_apply_apply i
        exact congrArg (fun i' => (β i').val) hpl }
  refine Fintype.sum_equiv reidx _ _ fun α => ?_
  have ht : tensorJets (jets (fun j => E.embedWord (x j) (α j))) =
      tensorJets (fun i => E.coeff (labels x i) (reidx α i).val) * tensorJets (jets x) := by
    unfold tensorJets
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← map_mul]
    rfl
  exact congrArg (F (fun i => (reidx α i).val)) ht

variable {G : PairingData ι H T} (Q : OddFieldMap G.odd H K) (E : JetEmbedding odd₁ G.odd H) (φ : TestField G.odd H T σ J) (L : ℝ)
  (P : Parameters R)

/-- **The terms with `k + 2` words of the first theory**: if `Q` annihilates the propagator, the sum over the letters on which `Q` acts is
the coefficient of `θ` for the test field `φ + θ Q φ`. -/
theorem sum_embedded (hQ : Q.Annihilates E) (hd : 0 < H + T) (s : ℕ → ℂ) (x : Fin (k+2) → JetWord ι₁ H) (C : R) :
    ∑ α : (j : Fin (k+2)) → E.EmbedChoice (x j), connectedSum P s (fun j => E.embedWord (x j) (α j)) C (fun p =>
        ∑ q, ∑ κ, (wordPrefixSign G.odd (labels (fun j => E.embedWord (x j) (α j))) q * (-1 : ℂ) ^ ((k+1) * (H+T))) •
          markedValue G Q φ L (labels (fun j => E.embedWord (x j) (α j))) p (tensorJets (jets (fun j => E.embedWord (x j) (α j)))) q κ) =
      (-1 : ℂ) ^ (H+T) • ∑ α : (j : Fin (k+2)) → E.EmbedChoice (x j), connectedSum P s (fun j => E.embedWord (x j) (α j)) C (fun p =>
        firstCoeff σ (jetMatchingValue G (φ.varyBy Q) L (labels (fun j => E.embedWord (x j) (α j))) p
          (tensorJets (jets (fun j => E.embedWord (x j) (α j)))))) := by
  let D (p : Matching (JetWord.owner x)) (z : Grassmann σ) : Response σ R := if (graph p).Connected ∧ 0 < (unused p).card then
    s p.val.card • (z ⊗ₜ[ℂ] (P.hbar ^ loops (k+2) p.val.card * C)) else 0
  have h1 (f : ((j : Fin (k+2)) → E.EmbedChoice (x j)) → Matching (JetWord.owner x) → Grassmann σ) :
      ∑ α, ∑ p, D p (f α p) = ∑ p, D p (∑ α, f α p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [D]
    split_ifs
    · rw [TensorProduct.sum_tmul, Finset.smul_sum]
    · exact Finset.sum_const_zero
  have h2 (p : Matching (JetWord.owner x)) (a : ℂ) (z : Grassmann σ) : a • D p z = D p (a • z) := by
    simp only [D]
    split_ifs
    · rw [← TensorProduct.smul_tmul', smul_comm]
    · exact smul_zero _
  refine (h1 _).trans (Eq.trans ?_ (congrArg _ (h1 _)).symm)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h2]
  by_cases h0 : (graph p).Connected ∧ 0 < (unused p).card
  · refine congrArg (D p) ?_
    refine (sum_embedWords E x fun a U => ∑ q, ∑ κ, (wordPrefixSign G.odd a q * (-1 : ℂ) ^ ((k+1) * (H+T))) •
      markedValue G Q φ L a p U q κ).trans (Eq.trans ?_ (congrArg _ (sum_embedWords E x fun a U =>
        firstCoeff σ (jetMatchingValue G (φ.varyBy Q) L a p U))).symm)
    exact sum_letters Q E φ L (labels x) p (tensorJets (jets x)) hQ hd (JetWord.monotone_owner x) h0.2
  · simp only [D, ite_eq_right h0]

end EmbeddedWords

end Pairing
end HTProof
end

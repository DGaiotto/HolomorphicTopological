module

public import BCOV.UniversalBracket
public import Mathlib.Algebra.DualNumber

/-!
# `eta` of a coupling presented by multi-trace monomials

At rank `K` a coupling `∑ M i ⊗ r i` of multi-trace monomials is a finite sum of jet words, one for
each labelling of the letters of `M i` by fields. `JetEmbedding.eta_embedded_eq` writes `eta` of
such a sum in terms of the brackets of the words. Summing over the labellings first gives the
universal brackets `ubracket`, which do not depend on `K`:

* `sum_effWordBracket`: the sum over all labellings of the brackets of words is the value at rank
  `K` of the universal bracket.
* `universal_eta`: the formula for `eta` in terms of the universal brackets.

The bracket of words is graded symmetric in its entries. We transfer this to the brackets of
the words in the fields of BCOV theory and to the universal brackets:

* `effWordBracket_permute`, `ubracket_permute`: the bracket does not change when its entries and
  their coefficients are permuted together.
* `bracket_symm`: the binary bracket of two monomials is graded symmetric. The coefficients are dual
  numbers, so that a monomial of even ghost number can be given an odd coefficient of square zero.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### The parity of a monomial and of its words -/

theorem Mono.neg_one_pow_par (L : Mono DIdx) :
    (-1 : ℂ) ^ L.par = if Even L.gh then 1 else -1 := by
  unfold Mono.par
  split_ifs <;> simp

/-- A word whose labelling has a nonzero coefficient has the parity of the monomial. -/
theorem IsMonoCoeff.degree_pow {K : ℕ} {L : Mono DIdx}
    {C : (Fin L.letters.length → BCOVField (glSuper K)) → ℂ} (hC : IsMonoCoeff K L C)
    (h : 0 < L.letters.length) {a : Fin L.letters.length → BCOVField (glSuper K)} (ha : C a ≠ 0) :
    (-1 : ℂ) ^ degree (bcovOdd (glSuper K)) (monoWord K L h a) = (-1 : ℂ) ^ L.par := by
  obtain ⟨_, _, _, _, _, hp⟩ := hC
  rw [L.neg_one_pow_par]
  exact hp a ha

/-! ### Collecting coefficients -/

section Collect

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- `collect` depends on the degrees of the words only through their parity. -/
theorem collect_congr_neg_one_pow {n : ℕ} {f f' t : Fin n → ℕ}
    (hf : ∀ i, (-1 : ℂ) ^ f i = (-1 : ℂ) ^ f' i) (r : Fin n → R) (B : Finset (Fin n)) :
    collect f t r B = collect f' t r B := by
  have h : (fun i j => interchange (t i) (f j)) = fun i j => interchange (t i) (f' j) := by
    funext i j
    rw [interchange, interchange, mul_comm, mul_comm (t i), pow_mul, pow_mul, hf]
  rw [collect, collect, h]

/-- `collect` is multilinear in the coefficients. -/
theorem collect_smul_coeff {n : ℕ} (f t : Fin n → ℕ) (c : Fin n → ℂ) (r : Fin n → R) :
    collect f t (fun i => c i • r i) Finset.univ = (∏ i, c i) • collect f t r Finset.univ := by
  have h (l : List (Fin n)) :
      (l.map fun i => c i • r i).prod = (l.map c).prod • (l.map r).prod := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih, smul_smul, mul_comm]
  rw [collect, collect, h, indices_prod, smul_comm]

/-- The effective bracket of words is multilinear in the coefficients. -/
theorem effWordBracket_smul_coeff {ι₁ ι₂ : Type} {odd₁ : ι₁ → Bool} {n H T : ℕ}
    (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H) (x : Fin (n + 1) → JetWord ι₁ H)
    (t : Fin (n + 1) → ℕ) (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → R) (hb : R) :
    E.effWordBracket G x t (fun i => c i • r i) hb =
      (∏ i, c i) • E.effWordBracket G x t r hb := by
  rw [JetEmbedding.effWordBracket, JetEmbedding.effWordBracket, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [collect_smul_coeff, mul_smul_comm, TensorProduct.tmul_smul]

end Collect

/-! ### The sum over the labellings of a tuple of monomials -/

/-- A Laman matching of `n + 1` vertices in dimension three has `(n - 1) / 2` loops. -/
theorem loops_eq_of_laman {l n : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w)
    (hp : (graph p).Laman 3 0) : loops (n + 1) p.val.card = (n - 1) / 2 := by
  have h := laman_degree (graph p) (by norm_num : 0 < 3 + 0) hp
  unfold loops
  omega

section Labellings

variable {n : ℕ} (M : Fin (n + 1) → Mono DIdx) (h : ∀ v, 0 < (M v).letters.length)

/-- The class of the contribution of the matching `p` to the bracket of the words of the monomials
`M` with labels `a`. -/
private def matchClass (K : ℕ) (a : ∀ v, Fin (M v).letters.length → BCOVField (glSuper K))
    (p : Matching (owner (kindWords M h))) : In (bcovOdd (glSuper K)) 3 :=
  (trivialPairing (bcovOdd (glSuper K)) 3 0).realizeClass
    (labels (fun v => monoWord K (M v) (h v) (a v)) ∘ freeLabel p)
    (jetClass _ _ ((bcovEmbedding (glSuper K)).effOutputPoly (doubledPairing (glSuper K))
      (labels fun v => monoWord K (M v) (h v) (a v)) p
      (tensorJets (jets fun v => monoWord K (M v) (h v) (a v)))))

private theorem sum_matchClass (hG : ∀ v, (M v).Good) (K : ℕ)
    (p : Matching (owner (kindWords M h))) :
    ∑ a ∈ Fintype.piFinset (fun v => monoLabellings K (M v)),
      (∏ v, monoCoeff K (M v) (a v)) • matchClass M h K a p = evalUnivIn K (bracketAt M h p) :=
  (bracketAt_spec M h hG p).1 K

variable {R : Type} [Ring R] [Algebra ℂ R] (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R) (hb : R)

private theorem effWordBracket_monoWord (hG : ∀ v, (M v).Good) (K : ℕ)
    (a : ∀ v, Fin (M v).letters.length → BCOVField (glSuper K)) :
    (∏ v, monoCoeff K (M v) (a v)) •
      (bcovEmb (glSuper K)).effWordBracket (doubledPairing (glSuper K))
        (fun v => monoWord K (M v) (h v) (a v)) t r hb =
    ∑ p : Matching (owner (kindWords M h)),
      ((∏ v, monoCoeff K (M v) (a v)) • matchClass M h K a p) ⊗ₜ[ℂ]
        (hb ^ loops (n + 1) p.val.card * collect (fun v => (M v).par) t r Finset.univ) := by
  by_cases ha : ∏ v, monoCoeff K (M v) (a v) = 0
  · simp only [ha, zero_smul, TensorProduct.zero_tmul, Finset.sum_const_zero]
  · have hdeg : ∀ v, (-1 : ℂ) ^ (degree (bcovOdd (glSuper K)) ∘
        fun v => monoWord K (M v) (h v) (a v)) v = (-1 : ℂ) ^ (M v).par := fun v =>
      (monoCoeff_spec K (M v) (hG v)).degree_pow (h v)
        (Finset.prod_ne_zero_iff.mp ha v (Finset.mem_univ v))
    rw [JetEmbedding.effWordBracket, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [collect_congr_neg_one_pow hdeg, TensorProduct.smul_tmul']
    rfl

/-- The sum over all labellings of the effective brackets of words is the value of the universal
bracket. Only Laman matchings contribute, so the power of the loop parameter depends on the number
of entries alone. -/
theorem sum_effWordBracket (hG : ∀ v, (M v).Good) (K : ℕ) :
    ∑ a ∈ Fintype.piFinset (fun v => monoLabellings K (M v)),
      (∏ v, monoCoeff K (M v) (a v)) •
        (bcovEmb (glSuper K)).effWordBracket (doubledPairing (glSuper K))
          (fun v => monoWord K (M v) (h v) (a v)) t r hb =
      evalUnivIn K (ubracket M h) ⊗ₜ[ℂ]
        (hb ^ ((n - 1) / 2) * collect (fun v => (M v).par) t r Finset.univ) := by
  rw [Finset.sum_congr rfl fun a _ => effWordBracket_monoWord M h t r hb hG K a,
    Finset.sum_comm, ubracket, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← TensorProduct.sum_tmul, sum_matchClass M h hG K p]
  rcases (bracketAt_spec M h hG p).2 with h3 | ⟨h3, _⟩
  · rw [h3, map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
  · rw [loops_eq_of_laman p h3]

end Labellings

/-! ### The presentation of a coupling by words -/

/-- The labellings of a monomial at rank `K` with nonzero coefficient. -/
private def monoSupport (K : ℕ) (L : Mono DIdx) :
    Finset (Fin L.letters.length → BCOVField (glSuper K)) :=
  (monoLabellings K L).filter fun a => monoCoeff K L a ≠ 0

private theorem sum_pi_coe {m : ℕ} {κ : Fin m → Type} {V : Type*} [AddCommMonoid V]
    (S : ∀ j, Finset (κ j)) (f : (∀ j, κ j) → V) :
    ∑ a : (∀ j, S j), f (fun j => (a j).val) = ∑ a ∈ Fintype.piFinset S, f a :=
  Finset.sum_bij' (fun a _ j => (a j).val)
    (fun a ha j => ⟨a j, Fintype.mem_piFinset.mp ha j⟩)
    (fun a _ => Fintype.mem_piFinset.mpr fun j => (a j).prop) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Labellings with coefficient zero do not contribute to a sum over tuples. -/
private theorem sum_monoSupport (K : ℕ) {m : ℕ} (M : Fin m → Mono DIdx) {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (f : (∀ j, Fin (M j).letters.length → BCOVField (glSuper K)) → V) :
    ∑ a ∈ Fintype.piFinset (fun j => monoSupport K (M j)),
      (∏ j, monoCoeff K (M j) (a j)) • f a =
    ∑ a ∈ Fintype.piFinset (fun j => monoLabellings K (M j)),
      (∏ j, monoCoeff K (M j) (a j)) • f a := by
  refine Finset.sum_subset
    (Fintype.piFinset_subset _ _ fun j => Finset.filter_subset _ _) fun a ha hn => ?_
  rw [Fintype.mem_piFinset] at ha hn
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  have h0 : monoCoeff K (M j) (a j) = 0 := by
    by_contra h0
    exact hj (Finset.mem_filter.mpr ⟨ha j, h0⟩)
  rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_smul]

section Presentation

variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι] (K : ℕ) (M : ι → Mono DIdx)
  (h : ∀ i, 0 < (M i).letters.length) (r : ι → R)

/-- The words of the monomials `M` at rank `K`: a monomial and a labelling of its letters. -/
private abbrev WordIndex {ι : Type} (M : ι → Mono DIdx) : Type := Σ i, monoSupport K (M i)

private def indexWord (s : WordIndex K M) : JetWord (BCOVField (glSuper K)) 3 :=
  monoWord K (M s.1) (h s.1) s.2.val

private def indexCoeff (s : WordIndex K M) : R := monoCoeff K (M s.1) s.2.val • r s.1

/-- The words with their coefficients present the coupling `∑ M i ⊗ r i`. -/
private theorem present_index (hG : ∀ i, (M i).Good) :
    (trivialPairing (bcovOdd (glSuper K)) 3 0).present (indexWord K M h) (indexCoeff K M r) =
      (evalUnivIn K).rTensor R (∑ i, monoIn (M i) ⊗ₜ[ℂ] r i) := by
  rw [map_sum, PairingData.present, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.rTensor_tmul, (monoCoeff_spec K (M i) (hG i)).evalUnivIn_monoIn (h i),
    TensorProduct.sum_tmul]
  have h1 : ∑ a ∈ monoSupport K (M i), (monoCoeff K (M i) a •
        (trivialPairing (bcovOdd (glSuper K)) 3 0).wordClass (monoWord K (M i) (h i) a)) ⊗ₜ[ℂ] r i =
      ∑ a ∈ monoLabellings K (M i), (monoCoeff K (M i) a •
        (trivialPairing (bcovOdd (glSuper K)) 3 0).wordClass (monoWord K (M i) (h i) a)) ⊗ₜ[ℂ]
          r i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hn => ?_
    have h0 : monoCoeff K (M i) a = 0 := by
      by_contra h0
      exact hn (Finset.mem_filter.mpr ⟨ha, h0⟩)
    rw [h0, zero_smul, TensorProduct.zero_tmul]
  refine Eq.trans ?_ ((Finset.sum_coe_sort (monoSupport K (M i)) fun a => (monoCoeff K (M i) a •
    (trivialPairing (bcovOdd (glSuper K)) 3 0).wordClass
      (monoWord K (M i) (h i) a)) ⊗ₜ[ℂ] r i).trans h1)
  exact Finset.sum_congr rfl fun a _ => (TensorProduct.smul_tmul _ _ _).symm

/-- The order `k + 2` of `eta` in the presentation by words. -/
private theorem effEtaOrder_index (hG : ∀ i, (M i).Good)
    (v : ι → ℕ) (hb : R) (k : ℕ) :
    (bcovEmb (glSuper K)).effEtaOrder (doubledPairing (glSuper K)) (indexWord K M h)
        (fun s => v s.1) (indexCoeff K M r) hb k =
      ((k + 2).factorial : ℂ)⁻¹ • ∑ e : Fin (k + 2) → ι,
        evalUnivIn K (ubracket (M ∘ e) (fun j => h (e j))) ⊗ₜ[ℂ]
          (hb ^ (k / 2) * collect (fun j => (M (e j)).par) (v ∘ e) (r ∘ e) Finset.univ) := by
  rw [JetEmbedding.effEtaOrder]
  congr 1
  let split : (Fin (k + 2) → WordIndex K M) ≃
      (e : Fin (k + 2) → ι) × ((j : Fin (k + 2)) → monoSupport K (M (e j))) :=
    { toFun := fun f => ⟨fun j => (f j).1, fun j => (f j).2⟩
      invFun := fun ⟨e, a⟩ j => ⟨e j, a j⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  refine (Fintype.sum_equiv split _
    (fun q => (bcovEmb (glSuper K)).effWordBracket (doubledPairing (glSuper K))
      (fun j => monoWord K (M (q.1 j)) (h (q.1 j)) (q.2 j).val) (v ∘ q.1)
      (fun j => monoCoeff K (M (q.1 j)) (q.2 j).val • r (q.1 j)) hb) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 := sum_effWordBracket (M ∘ e) (fun j => h (e j)) (v ∘ e) (r ∘ e) hb
    (fun j => hG (e j)) K
  have h2 := sum_monoSupport K (M ∘ e) fun a =>
    (bcovEmb (glSuper K)).effWordBracket (doubledPairing (glSuper K))
      (fun j => monoWord K (M (e j)) (h (e j)) (a j)) (v ∘ e) (r ∘ e) hb
  refine Eq.trans ?_ ((sum_pi_coe _ _).trans (h2.trans h1))
  exact Finset.sum_congr rfl fun a _ => effWordBracket_smul_coeff _ _ _ _ _ (r ∘ e) _

end Presentation

/-- **`eta` of a coupling presented by multi-trace monomials** is given by the universal brackets,
at every rank and over every parameter ring. -/
theorem universal_eta :
  ∀ {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) {ι : Type} [Fintype ι]
    (M : ι → Mono DIdx) (h : ∀ i, 0 < (M i).letters.length), (∀ i, (M i).Good) →
    ∀ (v : ι → ℕ) (r : ι → R), (∀ i, Even ((M i).par + v i + 1)) → (∀ i, r i ∈ P.ideal) →
    (∀ i, P.parity (r i) = (-1 : ℂ) ^ v i • r i) →
    ∀ (K : ℕ) (g : (doubledPairing (glSuper K)).SpaceAt P (3 + 0)),
    g.val = phys K R (∑ i, monoIn (M i) ⊗ₜ[ℂ] r i) →
    ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K)) P
        g).val =
      phys K R (∑ k ∈ Finset.range (P.bound - 2), ((k + 2).factorial : ℂ)⁻¹ •
        ∑ e : Fin (k + 2) → ι, ubracket (M ∘ e) (fun j => h (e j)) ⊗ₜ[ℂ]
          (P.hbar ^ (k / 2) * collect (fun j => (M (e j)).par) (v ∘ e) (r ∘ e) Finset.univ)) := by
  intro R _ _ P ι _ M h hG v r hp hr ht K g hg
  have he : ((bcovEmb (glSuper K)).inMap.rTensor R)
      ((trivialPairing (bcovOdd (glSuper K)) 3 0).present (indexWord K M h) (indexCoeff K M r)) =
        g.val := by
    rw [present_index K M h r hG, hg, phys, LinearMap.rTensor_comp_apply]
  rw [(bcovEmb (glSuper K)).eta_embedded_eq (doubledPairing (glSuper K)) bcov_dim_pos
    (doubledPairing_compatible (glSuper K)) P g (indexWord K M h) (fun s => v s.1)
    (indexCoeff K M r) ?_ ?_ ?_ he]
  · rw [phys, LinearMap.rTensor_comp_apply]
    congr 1
    rw [JetEmbedding.effFiniteEta, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [effEtaOrder_index K M h r hG, map_smul, map_sum]
    congr 1
  · intro s
    have h1 := (monoCoeff_spec K (M s.1) (hG s.1)).degree_pow (h s.1)
      (Finset.mem_filter.mp s.2.prop).2
    rw [pow_add]
    refine (congrArg (· * _) h1).trans ?_
    rw [← pow_add]
    have h2 := hp s.1
    rw [Nat.even_add_one, Nat.not_even_iff_odd] at h2
    rw [h2.neg_one_pow]
    norm_num
  · intro s
    rw [indexCoeff, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hr s.1)
  · intro s
    rw [indexCoeff, map_smul, ht, smul_comm]

/-! ### Graded symmetry -/

/-- The embedding of the physical local functionals in the doubled theory stays injective with
coefficients in `R`. -/
theorem inMap_rTensor_injective (A : TracedSuperAlg) (R : Type) [Ring R] [Algebra ℂ R] :
    Function.Injective ((bcovEmb A).inMap.rTensor R) := by
  let proj : In (doubledPairing A).odd 3 →ₗ[ℂ] In (bcovOdd A) 3 := bcovProjIn A
  have h : proj.comp (bcovEmb A).inMap = LinearMap.id := LinearMap.ext (bcovProjIn_comp_inMap A)
  refine Function.LeftInverse.injective (g := proj.rTensor R) fun x => ?_
  rw [← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_id, LinearMap.id_apply]

/-- The effective bracket of words does not change when the words and their coefficients are
permuted together. The Koszul sign of the permutation is part of `collect`. -/
theorem effWordBracket_permute (A : TracedSuperAlg) {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ}
    (x : Fin (n + 1) → JetWord (BCOVField A) 3) (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R)
    (hb : R) (π : Equiv.Perm (Fin (n + 1)))
    (hp : TotalParity (degree (bcovOdd A) ∘ x) t (3 + 0)) (hr : SuperCommutes t r) :
    (bcovEmb A).effWordBracket (doubledPairing A) (x ∘ π.symm) (t ∘ π.symm) (r ∘ π.symm) hb =
      (bcovEmb A).effWordBracket (doubledPairing A) x t r hb := by
  apply inMap_rTensor_injective A R
  rw [← JetEmbedding.embedded_wordBracket_eq (doubledPairing A) (bcovEmb A) bcov_dim_pos,
    ← JetEmbedding.embedded_wordBracket_eq (doubledPairing A) (bcovEmb A) bcov_dim_pos]
  symm
  refine Fintype.sum_equiv
    (Equiv.piCongrLeft' (fun j => (bcovEmb A).EmbedChoice (x j)) π) _ _ fun α => ?_
  refine ((doubledPairing A).wordBracket_permute bcov_dim_pos hb
    (fun j => (bcovEmb A).embedWord (x j) (α j)) t r π (doubledPairing_compatible A) ?_ hr).symm
  intro j
  have h := (bcovEmb A).embedWord_degree (x j) (α j)
  rw [Function.comp_apply, h]
  exact hp j

/-- The universal bracket of monomials does not change when the monomials and their coefficients are
permuted together. -/
theorem ubracket_permute {R : Type} [Ring R] [Algebra ℂ R]
    {n : ℕ} (M : Fin (n + 1) → Mono DIdx) (h : ∀ v, 0 < (M v).letters.length)
    (hG : ∀ v, (M v).Good) (K : ℕ) (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R) (hb : R)
    (π : Equiv.Perm (Fin (n + 1))) (hp : TotalParity (fun v => (M v).par) t (3 + 0))
    (hr : SuperCommutes t r) :
    evalUnivIn K (ubracket (M ∘ π.symm) fun v => h (π.symm v)) ⊗ₜ[ℂ]
        (hb ^ ((n - 1) / 2) *
          collect (fun v => (M (π.symm v)).par) (t ∘ π.symm) (r ∘ π.symm) Finset.univ) =
      evalUnivIn K (ubracket M h) ⊗ₜ[ℂ]
        (hb ^ ((n - 1) / 2) * collect (fun v => (M v).par) t r Finset.univ) := by
  have h1 := sum_effWordBracket M h t r hb hG K
  have h2 := sum_effWordBracket (M ∘ π.symm) (fun v => h (π.symm v)) (t ∘ π.symm) (r ∘ π.symm) hb
    (fun v => hG (π.symm v)) K
  refine h2.symm.trans (Eq.trans ?_ h1)
  symm
  refine Finset.sum_equiv
    (Equiv.piCongrLeft' (fun v => Fin (M v).letters.length → BCOVField (glSuper K)) π) ?_ ?_
  · intro a
    rw [Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact (π.symm.forall_congr_right (q := fun v => a v ∈ monoLabellings K (M v))).symm
  · intro a _
    have h3 : ∏ v, monoCoeff K ((M ∘ π.symm) v) (a (π.symm v)) = ∏ v, monoCoeff K (M v) (a v) :=
      Equiv.prod_comp π.symm fun v => monoCoeff K (M v) (a v)
    by_cases ha : ∏ v, monoCoeff K (M v) (a v) = 0
    · exact ((congrArg (· • _) ha).trans (zero_smul _ _)).trans
        ((congrArg (· • _) (h3.trans ha)).trans (zero_smul _ _)).symm
    · have h6 : TotalParity (degree (bcovOdd (glSuper K)) ∘
          fun v => monoWord K (M v) (h v) (a v)) t (3 + 0) := by
        intro v
        have h4 := (monoCoeff_spec K (M v) (hG v)).degree_pow (h v)
          (Finset.prod_ne_zero_iff.mp ha v (Finset.mem_univ v))
        have h5 := hp v
        rw [pow_add] at h5 ⊢
        rw [← h5]
        exact congrArg (· * _) h4
      have h7 := effWordBracket_permute (glSuper K) (fun v => monoWord K (M v) (h v) (a v)) t r hb
        π h6 hr
      exact (congrArg₂ (· • ·) h3 h7).symm

theorem tmul_left_cancel_of_ne_zero {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {x y : V} {w : W} (hw : w ≠ 0) (h : x ⊗ₜ[ℂ] w = y ⊗ₜ[ℂ] w) : x = y := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ W, φ w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw ((Module.forall_dual_apply_eq_zero_iff ℂ w).mp hc)
  have h1 := congrArg (fun z => TensorProduct.rid ℂ V (φ.lTensor V z)) h
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h1
  exact smul_right_injective V hφ h1

theorem ubracket_congr {n : ℕ} {M M' : Fin (n + 1) → Mono DIdx} (e : M = M')
    (h : ∀ v, 0 < (M v).letters.length) (h' : ∀ v, 0 < (M' v).letters.length) :
    ubracket M h = ubracket M' h' := by
  subst e
  rfl

private theorem pair_swap {α : Type} (x y : α) :
    (![x, y] : Fin 2 → α) ∘ (Equiv.swap (0 : Fin 2) 1).symm = ![y, x] :=
  funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)

/-- Exchanging the entries of the binary bracket multiplies the coefficient `s` of `y`, of degree
`t`, by `(-1)^t`. Here `x` has odd ghost number and coefficient `1`. -/
theorem evalUnivIn_bracket₂_swap {R : Type} [Ring R]
    [Algebra ℂ R] (x y : Mono DIdx) (hx : 0 < x.letters.length) (hy : 0 < y.letters.length)
    (hxG : x.Good) (hyG : y.Good) (hodd : Odd x.gh) (K : ℕ) (t : ℕ) (s : R)
    (ht : (-1 : ℂ) ^ (y.par + t) = -1) (hs : s * s = (-1 : ℂ) ^ (t * t) • (s * s)) :
    evalUnivIn K (bracket₂ y x hy hx) ⊗ₜ[ℂ] ((-1 : ℂ) ^ t • s) =
      evalUnivIn K (bracket₂ x y hx hy) ⊗ₜ[ℂ] s := by
  have hxp : x.par = 1 := ite_eq_right (Int.not_even_iff_odd.mpr hodd)
  have hp : TotalParity (fun v => ((![x, y] : Fin 2 → Mono DIdx) v).par) ![0, t] (3 + 0) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change (-1 : ℂ) ^ (x.par + 0) = (-1 : ℂ) ^ (3 + 0)
      rw [hxp]
      norm_num
    · change (-1 : ℂ) ^ (y.par + t) = (-1 : ℂ) ^ (3 + 0)
      rw [ht]
      norm_num
  have hr : SuperCommutes ![0, t] ![(1 : R), s] := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · change (1 : R) * 1 = (-1 : ℂ) ^ (0 * 0) • ((1 : R) * 1)
      simp
    · change (1 : R) * s = (-1 : ℂ) ^ (0 * t) • (s * 1)
      simp
    · change s * 1 = (-1 : ℂ) ^ (t * 0) • (1 * s)
      simp
    · exact hs
  have h1 := ubracket_permute (n := 1) ![x, y] (pair_pos hx hy)
    (Fin.forall_fin_two.mpr ⟨hxG, hyG⟩) K ![0, t] ![(1 : R), s] 1 (Equiv.swap 0 1) hp hr
  have h2 : ubracket (n := 1) (![x, y] ∘ (Equiv.swap (0 : Fin 2) 1).symm)
      (fun v => pair_pos hx hy ((Equiv.swap (0 : Fin 2) 1).symm v)) =
        ubracket (n := 1) ![y, x] (pair_pos hy hx) :=
    ubracket_congr (pair_swap x y) _ _
  have h3 : collect
      (fun v => ((![x, y] : Fin 2 → Mono DIdx) ((Equiv.swap (0 : Fin 2) 1).symm v)).par)
      (![0, t] ∘ (Equiv.swap (0 : Fin 2) 1).symm)
      (![(1 : R), s] ∘ (Equiv.swap (0 : Fin 2) 1).symm) Finset.univ = (-1 : ℂ) ^ t • s := by
    rw [Koszul.collect_two_signed, pair_swap, pair_swap]
    have h5 : ((![x, y] : Fin 2 → Mono DIdx) ((Equiv.swap (0 : Fin 2) 1).symm 1)).par = 1 := by
      rw [show (Equiv.swap (0 : Fin 2) 1).symm 1 = 0 by simp]
      exact hxp
    rw [h5]
    change (-1 : ℂ) ^ (t * 1) • (s * 1) = _
    rw [mul_one, mul_one]
  have h4 : collect (fun v => ((![x, y] : Fin 2 → Mono DIdx) v).par) ![0, t] ![(1 : R), s]
      Finset.univ = s := by
    rw [Koszul.collect_two_signed]
    change (-1 : ℂ) ^ (0 * y.par) • ((1 : R) * s) = s
    rw [zero_mul, pow_zero, one_smul, one_mul]
  rw [h2, h3, h4, one_pow, one_mul, one_mul] at h1
  exact h1

/-- **The binary bracket of two monomials is graded symmetric.** -/
theorem bracket_symm :
  ∀ (x y : Mono DIdx) (hx : 0 < x.letters.length) (hy : 0 < y.letters.length), x.Good → y.Good →
    Odd x.gh →
    bracket₂ y x hy hx = (if Even y.gh then (-1 : ℂ) else 1) • bracket₂ x y hx hy := by
  intro x y hx hy hxG hyG hodd
  rw [← sub_eq_zero]
  refine eval_faithful _ fun K => ?_
  rw [map_sub, sub_eq_zero, map_smul]
  by_cases hy2 : Even y.gh
  · have h1 := evalUnivIn_bracket₂_swap (R := DualNumber ℂ) x y hx hy hxG hyG hodd K 1
      DualNumber.eps (by rw [pow_add, y.neg_one_pow_par, ite_eq_left hy2]; norm_num)
      (by rw [DualNumber.eps_mul_eps, smul_zero])
    rw [ite_eq_left hy2]
    rw [pow_one, ← TensorProduct.smul_tmul] at h1
    have h2 := tmul_left_cancel_of_ne_zero (w := (DualNumber.eps : DualNumber ℂ)) ?_ h1
    · rw [← h2, smul_smul]
      norm_num
    · intro h0
      have := congrArg TrivSqZeroExt.snd h0
      simp at this
  · have h1 := evalUnivIn_bracket₂_swap (R := DualNumber ℂ) x y hx hy hxG hyG hodd K 0
      1 (by rw [pow_add, y.neg_one_pow_par, ite_eq_right hy2]; norm_num) (by simp)
    rw [ite_eq_right hy2, one_smul]
    rw [pow_zero, one_smul] at h1
    exact tmul_left_cancel_of_ne_zero one_ne_zero h1

end BCOV
end

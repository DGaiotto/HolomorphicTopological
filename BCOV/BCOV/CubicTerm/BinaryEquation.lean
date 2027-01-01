module

public import HTProof.Universal.GraphFewLoops
public import BCOV.UniversalDefect

/-!
# Coefficients of the master equation without loops

Let `F` be a coupling with the defect `O`. In a coefficient of `ε^a u^b` to which graphs with loops
cannot contribute, the master equation contains only binary brackets (`defect_binary`).
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Combinations of words -/

section Words

variable (A : TracedSuperAlg)

/-- Formal combinations of words in the fields. -/
abbrev CombOf := JetWord (BCOVField A) 3 →₀ ℂ

/-- The local functional of a combination of words. -/
def wordSumOf : CombOf A →ₗ[ℂ] In (bcovOdd A) 3 :=
  Finsupp.linearCombination ℂ fun y => (trivialPairing (bcovOdd A) 3 0).wordClass y

/-- The words of a combination are odd. -/
def IsOddComb (c : CombOf A) : Prop := ∀ y ∈ c.support, (-1 : ℂ) ^ degree (bcovOdd A) y = -1

variable {A}

/-- All words of a family are odd. -/
def IsOddFamily {β : Type} (X : β → JetWord (BCOVField A) 3) : Prop :=
  ∀ i, (-1 : ℂ) ^ degree (bcovOdd A) (X i) = -1

/-- An odd local functional is a combination of odd words. -/
theorem exists_oddWords {x : In (bcovOdd A) 3} (hx : reflectIn (bcovOdd A) 3 x = -x) :
    ∃ c : CombOf A, IsOddComb A c ∧ wordSumOf A c = x := by
  have h1 : ∀ x : In (bcovOdd A) 3, ∃ c, wordSumOf A c = x := fun x =>
    (trivialPairing (bcovOdd A) 3 0).wordClass_induction (fun x => ∃ c, wordSumOf A c = x)
      ⟨0, map_zero _⟩ (fun y => ⟨Finsupp.single y 1, by simp [wordSumOf]⟩)
      (fun _ _ ⟨c, hc⟩ ⟨c', hc'⟩ => ⟨c + c', by rw [map_add, hc, hc']⟩)
      (fun z _ ⟨c, hc⟩ => ⟨z • c, by rw [map_smul, hc]⟩) x
  have h2 : ∀ c : CombOf A,
      wordSumOf A (c.filter fun y => (-1 : ℂ) ^ degree (bcovOdd A) y = -1) =
        (2 : ℂ)⁻¹ • (wordSumOf A c - reflectIn (bcovOdd A) 3 (wordSumOf A c)) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => rw [Finsupp.filter_zero, map_zero, map_zero, sub_zero, smul_zero]
    | add c c' hc hc' =>
      rw [Finsupp.filter_add, map_add, hc, hc', map_add, map_add]
      module
    | single y z =>
      have hy : reflectIn (bcovOdd A) 3 ((trivialPairing (bcovOdd A) 3 0).wordClass y) =
          (-1 : ℂ) ^ degree (bcovOdd A) y • (trivialPairing (bcovOdd A) 3 0).wordClass y :=
        (trivialPairing (bcovOdd A) 3 0).reflect_class _ _
      rcases neg_one_pow_eq_or ℂ (degree (bcovOdd A) y) with h | h
      · rw [Finsupp.filter_single_of_neg _ (by rw [h]; norm_num)]
        simp [wordSumOf, hy, h]
      · rw [Finsupp.filter_single_of_pos (fun y => (-1 : ℂ) ^ degree (bcovOdd A) y = -1) h]
        simp only [wordSumOf, Finsupp.linearCombination_single, map_smul, hy, h]
        module
  obtain ⟨c, hc⟩ := h1 x
  refine ⟨c.filter fun y => (-1 : ℂ) ^ degree (bcovOdd A) y = -1, fun y hy => ?_, ?_⟩
  · rw [Finsupp.support_filter] at hy
    exact (Finset.mem_filter.mp hy).2
  · rw [h2, hc, hx]
    module

variable (A)

/-- The binary bracket of two combinations of words. -/
def bracketOf : CombOf A →ₗ[ℂ] CombOf A →ₗ[ℂ] In (bcovOdd A) 3 :=
  Finsupp.linearCombination ℂ fun y => Finsupp.linearCombination ℂ fun y' =>
    (bcovEmb A).effBinaryContraction (doubledPairing A) y y'

theorem bracketOf_eq (c c' : CombOf A) : bracketOf A c c' = ∑ y : c.support, ∑ y' : c'.support,
    (c y * c' y') • (bcovEmb A).effBinaryContraction (doubledPairing A) y.val y'.val := by
  let f (y y' : JetWord (BCOVField A) 3) : In (bcovOdd A) 3 :=
    (bcovEmb A).effBinaryContraction (doubledPairing A) y y'
  have h1 : bracketOf A c c' = ∑ y ∈ c.support, ∑ y' ∈ c'.support, (c y * c' y') • f y y' := by
    change (Finsupp.linearCombination ℂ (fun y => Finsupp.linearCombination ℂ (f y)) c) c' = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun y' _ => smul_smul _ _ _
  rw [h1, ← Finset.sum_coe_sort c.support fun y => ∑ y' ∈ c'.support, (c y * c' y') • f y y']
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (Finset.sum_coe_sort c'.support fun y' => (c y * c' y') • f y y').symm

/-- The binary contraction of two odd words is symmetric. -/
theorem contraction_symm (y₀ y₁ : JetWord (BCOVField A) 3)
    (h₀ : (-1 : ℂ) ^ degree (bcovOdd A) y₀ = -1) (h₁ : (-1 : ℂ) ^ degree (bcovOdd A) y₁ = -1) :
    (bcovEmb A).effBinaryContraction (doubledPairing A) y₁ y₀ =
      (bcovEmb A).effBinaryContraction (doubledPairing A) y₀ y₁ := by
  have hc : ∀ f : Fin 2 → ℕ, collect f (fun _ => 0) (fun _ => (1 : ℂ)) Finset.univ = 1 := by
    intro f
    rw [Koszul.collect_two_signed]
    simp [interchange]
  have hp : TotalParity (degree (bcovOdd A) ∘ ![y₀, y₁]) (fun _ => 0) (3 + 0) :=
    Fin.forall_fin_two.mpr ⟨h₀.trans (by norm_num), h₁.trans (by norm_num)⟩
  have h := effWordBracket_permute A (n := 1) ![y₀, y₁] (fun _ => 0) (fun _ => (1 : ℂ)) 0
    (Equiv.swap 0 1) hp (fun i j => by simp [interchange])
  rw [(bcovEmb A).effWordBracket_binary_classical (doubledPairing A) bcov_dim_pos,
    (bcovEmb A).effWordBracket_binary_classical (doubledPairing A) bcov_dim_pos] at h
  exact (TensorProduct.rid ℂ _).symm.injective (by simpa [hc, Function.comp_def] using h)

/-- **The bracket of odd functionals is symmetric.** -/
theorem bracketOf_symm {c c' : CombOf A} (hc : IsOddComb A c) (hc' : IsOddComb A c') :
    bracketOf A c' c = bracketOf A c c' := by
  rw [bracketOf_eq, bracketOf_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [mul_comm, contraction_symm A _ _ (hc _ y.prop) (hc' _ y'.prop)]

end Words

/-! ### Loops -/

section Loops

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J) {π : S →ₗ[ℂ] ℂ}

/-- **Graphs with loops** do not contribute to a coefficient if the powers of the parameters are not
the right ones. A graph with `L` loops has `2 + 2L` vertices. -/
theorem projCoeff_noLoops (A : TracedSuperAlg) {n : ℕ} (x : Fin (n + 2) → JetWord (BCOVField A) 3)
    (t : Fin (n + 2) → ℕ) (z : Fin (n + 2) → ℂ) (a b : Fin (n + 2) → ℕ) (j : Fin (n + 2) → J)
    (hπ : ∀ L i, 0 < L → n = 2 * L → π (ρ.ρ (∑ v, a v) (∑ v, b v + 2 * L) i) = 0) :
    projCoeff π ((bcovEmb A).effWordBracket (doubledPairing A) x t
      (fun v => z v • ρ.ρ (a v) (b v) (j v)) P.hbar) =
    projCoeff π ((bcovEmb A).effWordBracket (doubledPairing A) x t
      (fun v => z v • ρ.ρ (a v) (b v) (j v)) 0) := by
  unfold JetEmbedding.effWordBracket
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [projCoeff_tmul, projCoeff_tmul]
  by_cases hok : p.val.Nonempty ∧ (graph p).Laman 3 0 ∧ (unused p).Nonempty
  · have hconn : (graph p).Connected := hok.2.1.connected bcov_dim_pos (Finset.card_pos.mpr hok.1)
    have hvert := (graph p).laman_vertex_eq_of_connected bcov_dim_pos hconn hok.2.1.1
    change n + 1 = 1 + (3 + 0 - 1) * loops (n + 2) p.val.card at hvert
    rcases Nat.eq_zero_or_pos (loops (n + 2) p.val.card) with h | h
    · rw [h, pow_zero, pow_zero]
    · obtain ⟨c, i, h1, -⟩ := ρ.exists_collect (degree (bcovOdd A) ∘ x) t z a b j
        (loops (n + 2) p.val.card)
      rw [h1, map_smul, hπ _ _ h (by omega), smul_zero, zero_pow h.ne', zero_mul, map_zero]
  · unfold JetEmbedding.effOutputPoly
    rw [ite_eq_right hok, map_zero, map_zero, smul_zero, smul_zero]

/-- **Only binary brackets** contribute to the selected coefficient of `eta` if the graphs with loops
do not. -/
theorem projCoeff_eta_binary (A : TracedSuperAlg) (hP : 2 < P.bound)
    (g : (doubledPairing A).SpaceAt P (3 + 0)) {β : Type} [Fintype β]
    (X : β → JetWord (BCOVField A) 3) (z : β → ℂ) (a b : β → ℕ) (j : β → J)
    (hπ : ∀ n (e : Fin (n + 2) → β) L i, 0 < L → n = 2 * L →
      π (ρ.ρ (∑ v, a (e v)) (∑ v, b (e v) + 2 * L) i) = 0)
    (hX : IsOddFamily X) (hc : ∀ i, z i • ρ.ρ (a i) (b i) (j i) ∈ P.ideal)
    (ht : ∀ i, P.parity (z i • ρ.ρ (a i) (b i) (j i)) = z i • ρ.ρ (a i) (b i) (j i))
    (he : (bcovEmb A).inMap.rTensor S ((trivialPairing (bcovOdd A) 3 0).present X
      fun i => z i • ρ.ρ (a i) (b i) (j i)) = g.val) :
    ∃ Ξ : In (bcovOdd A) 3 ⊗[ℂ] S,
      ((doubledPairing A).eta bcov_dim_pos (doubledPairing_compatible A) P g).val =
        (bcovEmb A).inMap.rTensor S Ξ ∧
      projCoeff π Ξ = (2 : ℂ)⁻¹ • ∑ i, ∑ i',
        π ((z i • ρ.ρ (a i) (b i) (j i)) * (z i' • ρ.ρ (a i') (b i') (j i'))) •
        (bcovEmb A).effBinaryContraction (doubledPairing A) (X i) (X i') := by
  let c : β → S := fun i => z i • ρ.ρ (a i) (b i) (j i)
  refine ⟨(bcovEmb A).effFiniteEta (doubledPairing A) X (fun _ => 0) c P.hbar P.bound,
    (bcovEmb A).eta_embedded_eq (doubledPairing A) bcov_dim_pos (doubledPairing_compatible A) P g X
      (fun _ => 0) c (fun i => by rw [add_zero, hX]; norm_num) hc
      (fun i => by rw [pow_zero, one_smul]; exact ht i) he, ?_⟩
  have h1 : projCoeff π ((bcovEmb A).effFiniteEta (doubledPairing A) X (fun _ => 0) c P.hbar P.bound) =
      projCoeff π ((bcovEmb A).effFiniteEta (doubledPairing A) X (fun _ => 0) c 0 P.bound) := by
    unfold JetEmbedding.effFiniteEta JetEmbedding.effEtaOrder
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    exact projCoeff_noLoops ρ A (X ∘ e) (fun _ => 0) (z ∘ e) (a ∘ e) (b ∘ e) (j ∘ e) (hπ _ e)
  rw [h1, (bcovEmb A).effFiniteEta_classical (doubledPairing A) bcov_dim_pos, ite_eq_left hP,
    JetEmbedding.effEtaOrder, map_smul, map_sum]
  have hfac : (Nat.factorial 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
  rw [hfac, ← Fintype.sum_prod_type']
  refine congrArg _ (Fintype.sum_equiv (finTwoArrowEquiv β) _ _ fun e => ?_)
  rw [(bcovEmb A).effWordBracket_binary_classical (doubledPairing A) bcov_dim_pos, projCoeff_tmul,
    Koszul.collect_two_signed, map_smul]
  have h2 : interchange 0 (degree (bcovOdd A) (X (e 1))) = 1 := by simp [interchange]
  change (interchange 0 (degree (bcovOdd A) (X (e 1))) • π (c (e 0) * c (e 1))) • _ = _
  rw [h2, one_smul]
  rfl

end Loops

/-! ### The equation -/

section Equation

variable {K : ℕ} {F : USeries} {c : ℕ → ℕ → CombOf (glSuper K)}

/-- Odd words for the coefficients at rank `K` of a series of ghost number 3. -/
structure WordsAt (K : ℕ) (F : USeries) (c : ℕ → ℕ → CombOf (glSuper K)) : Prop where
  odd : ∀ a b, IsOddComb (glSuper K) (c a b)
  sum : ∀ a b, wordSumOf (glSuper K) (c a b) = evalUnivIn K (F a b)
  zero : c 0 0 = 0

/-- Graphs with loops cannot contribute to the coefficient of `ε^{a₀} u^{b₀}`, if all vertices come
from the coefficients `c a b ≠ 0`. -/
def NoLoops (c : ℕ → ℕ → CombOf (glSuper K)) (a₀ b₀ : ℕ) : Prop :=
  ∀ L (a b : Fin (2 * L + 2) → ℕ), 0 < L → (∀ v, c (a v) (b v) ≠ 0) →
    ¬(∑ v, a v = a₀ ∧ ∑ v, b v + 2 * L = b₀)

theorem projCoeff_trunc' {A : TracedSuperAlg} {B k a b : ℕ} (ha : a < B) (hb : b < k) (X : USeries)
    (T : UnivIn →ₗ[ℂ] In (bcovOdd A) 3) :
    projCoeff (epsuCoeff ha hb) (T.rTensor _ (X.trunc B k)) = T (X a b) := by
  unfold USeries.trunc
  simp only [map_sum, LinearMap.rTensor_tmul, projCoeff_tmul, epsuCoeff_epsu]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · rw [ite_eq_left ⟨rfl, rfl⟩, one_smul]
  · intro b' _ hb'
    rw [ite_eq_right fun h => hb' h.2, zero_smul]
  · exact fun h => (h (Finset.mem_range.mpr hb)).elim
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun b' _ => by rw [ite_eq_right fun h => ha' h.1, zero_smul]
  · exact fun h => (h (Finset.mem_range.mpr ha)).elim

/-- **A coefficient of the master equation without loops.** -/
theorem defect_binary {O : USeries} (hF : F.Typed 3 0) (hF0 : F 0 0 = 0) (hO : F.Defect O)
    (hc : WordsAt K F c) {a₀ b₀ : ℕ} (hn : NoLoops c a₀ b₀) :
    evalUnivIn K (O a₀ b₀) = tDivIn (glSuper K) (evalUnivIn K (F a₀ b₀)) + (2 : ℂ)⁻¹ •
      ∑ q ∈ Finset.antidiagonal a₀ ×ˢ Finset.antidiagonal b₀,
        bracketOf (glSuper K) (c q.1.1 q.2.1) (c q.1.2 q.2.2) := by
  let B := a₀ + 2
  let k := b₀ + 2
  have hB : a₀ < B := by omega
  have hk : b₀ < k := by omega
  obtain ⟨g, hg⟩ := coupling_exists F hF hF0 K B k
  have hd := hO K B k g hg
  rw [USeries.Presents] at hd
  change (bcovMCSystem (glSuper K)).DR _ g.val + ((doubledPairing (glSuper K)).eta bcov_dim_pos
    (doubledPairing_compatible (glSuper K)) (openClosedParameters B k) g).val = _ at hd
  let β := Σ s : Fin B × Fin k, (c s.1 s.2).support
  have hne (i : β) : c i.1.1 i.1.2 ≠ 0 := fun h =>
    Finsupp.mem_support_iff.mp i.2.prop (DFunLike.congr_fun h _)
  let ρ := epsuSystem B k
  have hpres : (bcovEmb (glSuper K)).inMap.rTensor _
      ((trivialPairing (bcovOdd (glSuper K)) 3 0).present (fun i : β => i.2.val)
        fun i => c i.1.1 i.1.2 i.2.val • ρ.ρ i.1.1 i.1.2 ()) = g.val := by
    rw [hg, phys, LinearMap.rTensor_comp_apply]
    refine congrArg _ ?_
    unfold PairingData.present USeries.trunc
    simp only [map_sum, LinearMap.rTensor_tmul]
    rw [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    let f (y : JetWord (BCOVField (glSuper K)) 3) :
        In (bcovOdd (glSuper K)) 3 ⊗[ℂ] OpenClosedRing B k :=
      (c a b y • (trivialPairing (bcovOdd (glSuper K)) 3 0).wordClass y) ⊗ₜ[ℂ] epsu B k a b
    have h1 : evalUnivIn K (F a b) ⊗ₜ[ℂ] epsu B k a b = ∑ y ∈ (c a b).support, f y := by
      rw [← hc.sum a b, wordSumOf, Finsupp.linearCombination_apply, Finsupp.sum,
        TensorProduct.sum_tmul]
    rw [h1, ← Finset.sum_coe_sort (c a b).support f]
    exact Finset.sum_congr rfl fun y _ => (TensorProduct.smul_tmul _ _ _).symm
  have hcoef (a b : ℕ) (i : Unit) : epsuCoeff hB hk (ρ.ρ a b i) =
      if a = a₀ ∧ b = b₀ then 1 else 0 := epsuCoeff_epsu hB hk a b
  obtain ⟨Ξ, h1, h2⟩ := projCoeff_eta_binary ρ (π := epsuCoeff hB hk) (glSuper K)
    (show 2 < B + k by omega) g (fun i : β => i.2.val) (fun i => c i.1.1 i.1.2 i.2.val)
    (fun i => i.1.1) (fun i => i.1.2) (fun _ => ())
    (fun n e L i hL hnL => by
      subst hnL
      rw [hcoef]
      exact ite_eq_right (hn L _ _ hL fun v => hne (e v)))
    (fun i => hc.odd _ _ _ i.2.prop)
    (fun i => Submodule.smul_of_tower_mem _ _ (ρ.mem _ _ _ (by
      by_contra h
      push Not at h
      have h1 := hne i
      rw [h.1, h.2, hc.zero] at h1
      exact h1 rfl)))
    (fun i => by
      rw [map_smul, ρ.parity, show ρ.sh () = 0 from rfl, ite_eq_left (Even.zero (α := ℤ)), one_smul])
    hpres
  rw [hg, DR_phys, phys, LinearMap.rTensor_comp_apply, h1, ← map_add,
    LinearMap.rTensor_comp_apply] at hd
  have h3 := congrArg (projCoeff (epsuCoeff hB hk)) (inMap_rTensor_injective (glSuper K) _ hd)
  rw [map_add, h2, projCoeff_trunc' hB hk O (evalUnivIn K), ← LinearMap.rTensor_comp_apply,
    projCoeff_trunc' hB hk F ((evalUnivIn K).comp univTDivIn), LinearMap.comp_apply,
    evalUnivIn_univTDivIn] at h3
  rw [← h3]
  refine congrArg₂ (· + ·) rfl (congrArg ((2 : ℂ)⁻¹ • ·) ?_)
  -- the sum over the words
  have h4 : (∑ i : β, ∑ i' : β, epsuCoeff hB hk ((c i.1.1 i.1.2 i.2.val • ρ.ρ i.1.1 i.1.2 ()) *
      (c i'.1.1 i'.1.2 i'.2.val • ρ.ρ i'.1.1 i'.1.2 ())) •
        (bcovEmb (glSuper K)).effBinaryContraction (doubledPairing (glSuper K)) i.2.val i'.2.val) =
      ∑ s : Fin B × Fin k, ∑ s' : Fin B × Fin k,
        if (s.1 : ℕ) + s'.1 = a₀ ∧ (s.2 : ℕ) + s'.2 = b₀ then
          bracketOf (glSuper K) (c s.1 s.2) (c s'.1 s'.2) else 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun s' _ => ?_)
    rw [Finset.sum_comm]
    have h5 (y : (c s.1 s.2).support) (y' : (c s'.1 s'.2).support) :
        epsuCoeff hB hk ((c s.1 s.2 y.val • ρ.ρ s.1 s.2 ()) * (c s'.1 s'.2 y'.val • ρ.ρ s'.1 s'.2 ()))
          = if (s.1 : ℕ) + s'.1 = a₀ ∧ (s.2 : ℕ) + s'.2 = b₀ then c s.1 s.2 y.val * c s'.1 s'.2 y'.val
            else 0 := by
      rw [smul_mul_smul_comm, ρ.mul_one, map_smul, hcoef, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [h5]
    split_ifs
    · rw [bracketOf_eq]
    · simp only [zero_smul, Finset.sum_const_zero]
  rw [h4]
  -- the pairs of powers
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun q hq => ((⟨q.1.1, ?_⟩, ⟨q.2.1, ?_⟩), (⟨q.1.2, ?_⟩, ⟨q.2.2, ?_⟩)))
    ?_ ?_ ?_ ?_
  · have := Finset.mem_antidiagonal.mp (Finset.mem_product.mp hq).1; omega
  · have := Finset.mem_antidiagonal.mp (Finset.mem_product.mp hq).2; omega
  · have := Finset.mem_antidiagonal.mp (Finset.mem_product.mp hq).1; omega
  · have := Finset.mem_antidiagonal.mp (Finset.mem_product.mp hq).2; omega
  · intro q hq
    have h5 := Finset.mem_antidiagonal.mp (Finset.mem_product.mp hq).1
    have h6 := Finset.mem_antidiagonal.mp (Finset.mem_product.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5, h6⟩
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ _ ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ _ he
    simp only [Prod.mk.injEq, Fin.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    rfl
  · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ hs
    obtain ⟨-, h5, h6⟩ := Finset.mem_filter.mp hs
    exact ⟨((a, a'), (b, b')), Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr h5,
      Finset.mem_antidiagonal.mpr h6⟩, rfl⟩
  · intro q _
    rfl

end Equation

end BCOV.CubicTerm
end

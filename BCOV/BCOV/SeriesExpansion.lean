module

public import BCOV.UniversalEta
public import BCOV.LeadingBracket
public import BCOV.OddDerivations

/-!
# Expansion of `eta` over a graded coefficient ring

A coupling with coefficients `ε^a u^b θ_j` is presented by a finite family of multi-trace monomials,
each with a power of `ε` and `u` fixed by its numbers of letters and traces. The expansion of `eta`
in universal brackets has terms of the same kind (`bracketAt_mem_TL`), so `eta` of a typed family of
series is a typed family of series (`eta_family`).

Next, a family `X` of level at least `M` is added to a coupling that extends the classical action.
The level of a bracket with an entry from `X` is at least `M + 1`, except for the binary brackets
with the Chern-Simons action and the closed contractions with a disk. These add up to the linear
operator `dSeries₀` (`eta_family_step`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Typed combinations of coefficients -/

section Trunc

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J)

/-- The tensors `x ⊗ ε^a u^b θ_j` with `x` of ghost number `g + sh j` and level at least `M`, and
their linear combinations. -/
def CoeffSystem.typed (g : ℤ) (M : ℕ) : Submodule ℂ (UnivIn ⊗[ℂ] S) :=
  Submodule.span ℂ {y | ∃ (a b : ℕ) (j : J) (x : UnivIn), x ∈ TL (g + ρ.sh j) M a b ∧
    y = x ⊗ₜ[ℂ] ρ.ρ a b j}

theorem CoeffSystem.tmul_mem_typed {g : ℤ} {M a b : ℕ} {j : J} {x : UnivIn}
    (h : x ∈ TL (g + ρ.sh j) M a b) : x ⊗ₜ[ℂ] ρ.ρ a b j ∈ ρ.typed g M :=
  Submodule.subset_span ⟨a, b, j, x, h, rfl⟩

private theorem trunc_ite (j : J) (p : Prop) [Decidable p] (F : USeries) :
    ρ.trunc j (if p then F else 0) = if p then ρ.trunc j F else 0 := by
  split_ifs
  · rfl
  · exact ρ.trunc_zero j

/-- The series whose only coefficient is `x`, at `ε^a u^b`. -/
private def single (a b : ℕ) (x : UnivIn) : USeries := fun a' b' =>
  if a' = a ∧ b' = b then x else 0

private theorem single_same (a b : ℕ) (x : UnivIn) : single a b x a b = x :=
  ite_eq_left ⟨rfl, rfl⟩

private theorem single_ne {a b a' b' : ℕ} (x : UnivIn) (h : ¬(a' = a ∧ b' = b)) :
    single a b x a' b' = 0 := ite_eq_right h

private theorem single_typed {g : ℤ} {M a b : ℕ} {x : UnivIn} (hx : x ∈ TL g M a b) :
    (single a b x).Typed g M := by
  intro a' b'
  by_cases h : a' = a ∧ b' = b
  · obtain ⟨rfl, rfl⟩ := h
    rwa [single_same]
  · rw [single_ne x h]
    exact (TL g M a' b').zero_mem

private theorem trunc_single {a b : ℕ} (j : J) (x : UnivIn) (ha : a < B) (hb : b < k) :
    ρ.trunc j (single a b x) = x ⊗ₜ[ℂ] ρ.ρ a b j := by
  unfold CoeffSystem.trunc
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · rw [single_same]
  · intro b' _ hb
    rw [single_ne x fun h => hb h.2, TensorProduct.zero_tmul]
  · exact fun h => absurd (Finset.mem_range.mpr hb) h
  · intro a' _ ha
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [single_ne x fun h => ha h.1, TensorProduct.zero_tmul]
  · exact fun h => absurd (Finset.mem_range.mpr ha) h

/-- The elements of `ρ.typed g M` are the sums of truncated typed series. -/
theorem CoeffSystem.exists_trunc {g : ℤ} {M : ℕ} {y : UnivIn ⊗[ℂ] S} (hy : y ∈ ρ.typed g M) :
    ∃ (s : Finset J) (F : J → USeries), (∀ j ∈ s, (F j).Typed (g + ρ.sh j) M) ∧
      y = ∑ j ∈ s, ρ.trunc j (F j) := by
  unfold CoeffSystem.typed at hy
  induction hy using Submodule.span_induction with
  | zero => exact ⟨∅, 0, by simp, by simp⟩
  | smul z x _ ih =>
    obtain ⟨s, F, hF, rfl⟩ := ih
    refine ⟨s, fun j => z • F j, fun j hj a b => (TL _ M a b).smul_mem z (hF j hj a b), ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => (ρ.trunc_smul j z (F j)).symm
  | add x x' _ _ ih ih' =>
    obtain ⟨s, F, hF, rfl⟩ := ih
    obtain ⟨s', F', hF', rfl⟩ := ih'
    refine ⟨s ∪ s', fun j => (if j ∈ s then F j else 0) + if j ∈ s' then F' j else 0, ?_, ?_⟩
    · intro j _ a b
      refine (TL _ M a b).add_mem ?_ ?_
      · split_ifs with h
        · exact hF j h a b
        · exact (TL _ M a b).zero_mem
      · split_ifs with h
        · exact hF' j h a b
        · exact (TL _ M a b).zero_mem
    · simp only [ρ.trunc_add, trunc_ite, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
  | mem y h =>
    obtain ⟨a, b, j, x, hx, rfl⟩ := h
    by_cases hab : a < B ∧ b < k
    · refine ⟨{j}, fun _ => single a b x, fun j' hj' => ?_, ?_⟩
      · obtain rfl := Finset.mem_singleton.mp hj'
        exact single_typed hx
      · rw [Finset.sum_singleton, trunc_single ρ j x hab.1 hab.2]
    · refine ⟨∅, 0, by simp, ?_⟩
      rw [Finset.sum_empty]
      rcases not_and_or.mp hab with h | h
      · rw [ρ.eps_zero a b j (not_lt.mp h), TensorProduct.tmul_zero]
      · rw [ρ.u_zero a b j (not_lt.mp h), TensorProduct.tmul_zero]

end Trunc

/-! ### Products of coefficients -/

section Products

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J)

/-- A nonempty product of multiples of coefficients is a multiple of a coefficient. -/
theorem CoeffSystem.exists_list_prod {α : Type} (z : α → ℂ) (a b : α → ℕ) (j : α → J) :
    ∀ l : List α, l ≠ [] → ∃ (c : ℂ) (i : J),
      (l.map fun x => z x • ρ.ρ (a x) (b x) (j x)).prod = c • ρ.ρ (l.map a).sum (l.map b).sum i ∧
        (c ≠ 0 → ρ.sh i = (l.map fun x => ρ.sh (j x)).sum)
  | [], h => absurd rfl h
  | [x], _ => ⟨z x, j x, by simp, by simp⟩
  | x :: y :: l, _ => by
    obtain ⟨c, i, h, hi⟩ := CoeffSystem.exists_list_prod z a b j (y :: l) (by simp)
    rw [List.map_cons, List.prod_cons, h]
    rcases ρ.mul (j x) i with h0 | ⟨c', i', hs, h1⟩
    · refine ⟨0, i, ?_, fun h => absurd rfl h⟩
      rw [smul_mul_assoc, mul_smul_comm, h0, smul_zero, smul_zero, zero_smul]
    · refine ⟨z x * (c * c'), i', ?_, fun hc => ?_⟩
      · rw [smul_mul_assoc, mul_smul_comm, h1, smul_smul, smul_smul]
        simp only [List.map_cons, List.sum_cons, _root_.mul_assoc]
      · have hc0 : c ≠ 0 := fun h0 => hc (by rw [h0, zero_mul, mul_zero])
        rw [List.map_cons, List.sum_cons, hs, hi hc0]

/-- Powers of `ħ = u²` raise the power of `u`. -/
theorem CoeffSystem.hbar_pow (m a b : ℕ) (j : J) :
    P.hbar ^ m * ρ.ρ a b j = ρ.ρ a (b + 2 * m) j := by
  induction m with
  | zero => rw [pow_zero, _root_.one_mul, Nat.mul_zero, Nat.add_zero]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, ρ.hbar, Nat.mul_succ, Nat.add_assoc]

private theorem sum_indices {n : ℕ} {A : Type} [AddCommMonoid A] (f : Fin n → A) :
    ((indices Finset.univ).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (indices_nodup Finset.univ)]
  exact Finset.sum_congr (Finset.ext fun i => by simp [mem_indices]) fun _ _ => rfl

/-- The collected coefficient of a term of `eta`, when all inputs are multiples of coefficients. -/
theorem CoeffSystem.exists_collect {n : ℕ} (f t : Fin (n + 1) → ℕ) (z : Fin (n + 1) → ℂ)
    (a b : Fin (n + 1) → ℕ) (j : Fin (n + 1) → J) (m : ℕ) : ∃ (c : ℂ) (i : J),
      P.hbar ^ m * collect f t (fun v => z v • ρ.ρ (a v) (b v) (j v)) Finset.univ =
        c • ρ.ρ (∑ v, a v) (∑ v, b v + 2 * m) i ∧ (c ≠ 0 → ρ.sh i = ∑ v, ρ.sh (j v)) := by
  have hne : indices (Finset.univ : Finset (Fin (n + 1))) ≠ [] :=
    List.ne_nil_of_mem ((mem_indices _ (0 : Fin (n + 1))).mpr (Finset.mem_univ _))
  obtain ⟨c, i, h, hi⟩ := ρ.exists_list_prod z a b j _ hne
  refine ⟨koszulPairs (fun i j => interchange (t i) (f j)) (indices Finset.univ) * c, i, ?_,
    fun hc => ?_⟩
  · rw [collect, h, smul_smul, mul_smul_comm, ρ.hbar_pow, sum_indices, sum_indices]
  · rw [hi fun h0 => hc (by rw [h0, mul_zero]), sum_indices]

end Products

/-! ### Finite families of terms -/

/-- The local functional of a monomial without letters is zero. -/
private theorem monoIn_eq_zero {L : Mono DIdx} (hL : L.Good) (h : L.letters.length = 0) :
    monoIn L = 0 := by
  cases L with
  | nil => exact monoIn_nil
  | cons f L =>
    exfalso
    have h1 : f.letters = [] := by
      have h2 := List.length_eq_zero_iff.mp h
      exact (List.append_eq_nil_iff.mp h2).1
    cases f with
    | closed I k x => exact List.cons_ne_nil _ _ h1
    | trace w => exact hL _ List.mem_cons_self (List.map_eq_nil_iff.mp h1)

/-- The conditions on a monomial that occurs with `ε^a u^b` in ghost number `g`, at level at least
`M`. It has at least one letter. -/
structure TypedMono (g : ℤ) (M a b : ℕ) (L : Mono DIdx) : Prop where
  good : L.Good
  pos : 0 < L.letters.length
  total : L.nO + L.nC + b = a + 2
  genus : ∃ γ : ℕ, b + 2 = 4 * γ + 2 * L.nH + L.nC
  ghost : L.gh = g
  level : M ≤ b + L.nC

theorem TypedMono.mono {g : ℤ} {M N a b : ℕ} {L : Mono DIdx} (h : TypedMono g M a b L)
    (hN : N ≤ M) : TypedMono g N a b L :=
  ⟨h.good, h.pos, h.total, h.genus, h.ghost, hN.trans h.level⟩

/-- A typed functional is a finite combination of monomials with letters. -/
theorem exists_sum_of_mem_TL {g : ℤ} {M a b : ℕ} {x : UnivIn} (hx : x ∈ TL g M a b) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Mono DIdx) (z : ι → ℂ),
      (∀ i, TypedMono g M a b (L i)) ∧ x = ∑ i, z i • monoIn (L i) := by
  unfold TL at hx
  induction hx using Submodule.span_induction with
  | zero => exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, by simp⟩
  | smul c x _ ih =>
    obtain ⟨ι, _, L, z, h, rfl⟩ := ih
    exact ⟨ι, inferInstance, L, fun i => c * z i, h, by simp only [Finset.smul_sum, smul_smul]⟩
  | add x x' _ _ ih ih' =>
    obtain ⟨ι, _, L, z, h, rfl⟩ := ih
    obtain ⟨ι', _, L', z', h', rfl⟩ := ih'
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim L L', Sum.elim z z', Sum.rec h h',
      by simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]⟩
  | mem x h =>
    obtain ⟨L, h1, h2, h3, h4, h5, rfl⟩ := h
    by_cases hL : 0 < L.letters.length
    · exact ⟨Unit, inferInstance, fun _ => L, fun _ => 1, fun _ => ⟨h1, hL, h2, h3, h4, h5⟩,
        by simp⟩
    · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, ?_⟩
      rw [monoIn_eq_zero h1 (by omega)]
      simp

/-- One term `z • L ⊗ ε^a u^b θ_j` of a formal series. -/
private structure Slot (J : Type) where
  L : Mono DIdx
  a : ℕ
  b : ℕ
  j : J
  z : ℂ

section Family

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J)

/-- The conditions on a term of ghost number `g + sh j` and level at least `M`. -/
private structure Slot.Ok (g : ℤ) (M : ℕ) (x : Slot J) : Prop where
  term : TypedMono (g + ρ.sh x.j) M x.a x.b x.L
  ne : x.a ≠ 0 ∨ x.b ≠ 0

/-- A family of typed series without constant terms is presented by a finite family of terms. The
presentation computes all sums of linear functions of the coefficients. -/
private theorem exists_family {g : ℤ} {M : ℕ} (s : Finset J) (X : J → USeries)
    (hX : ∀ j ∈ s, (X j).Typed (g + ρ.sh j) M) (h0 : ∀ j ∈ s, X j 0 0 = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Slot J), (∀ i, (x i).Ok ρ g M) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (Φ : ℕ → ℕ → J → UnivIn →ₗ[ℂ] V),
        ∑ j ∈ s, ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range k, Φ a b j (X j a b) =
          ∑ i, (x i).z • Φ (x i).a (x i).b (x i).j (monoIn (x i).L) := by
  let T : Finset (J × ℕ × ℕ) := (s ×ˢ (Finset.range B ×ˢ Finset.range k)).filter
    fun t => t.2.1 ≠ 0 ∨ t.2.2 ≠ 0
  have hT : ∀ t : ↥T, t.val.1 ∈ s := fun t =>
    (Finset.mem_product.mp (Finset.mem_filter.mp t.prop).1).1
  have hc : ∀ t : ↥T, _ := fun t => exists_sum_of_mem_TL (hX t.val.1 (hT t) t.val.2.1 t.val.2.2)
  choose ι inst L z hL hz using hc
  refine ⟨Σ t, ι t, inferInstance, fun i => ⟨L i.1 i.2, i.1.val.2.1, i.1.val.2.2, i.1.val.1,
    z i.1 i.2⟩, fun i => ⟨hL i.1 i.2, (Finset.mem_filter.mp i.1.prop).2⟩, ?_⟩
  intro V _ _ Φ
  rw [Fintype.sum_sigma]
  have h1 : ∀ t : ↥T, ∑ i, z t i • Φ t.val.2.1 t.val.2.2 t.val.1 (monoIn (L t i)) =
      Φ t.val.2.1 t.val.2.2 t.val.1 (X t.val.1 t.val.2.1 t.val.2.2) := by
    intro t
    conv_rhs => rw [hz t]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  rw [Finset.sum_congr rfl fun t _ => h1 t,
    Finset.sum_coe_sort T fun t => Φ t.2.1 t.2.2 t.1 (X t.1 t.2.1 t.2.2), Finset.sum_filter_of_ne]
  · rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_product' (Finset.range B) (Finset.range k)
      fun a b => Φ a b j (X j a b)).symm
  · rintro ⟨j, a, b⟩ ht hne
    by_contra hab
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by
      push Not at hab
      exact hab
    exact hne (by rw [h0 j (Finset.mem_product.mp ht).1, map_zero])

end Family

/-! ### The type of a bracket -/

/-- The closed letters at a vertex are those of the monomial at that vertex. -/
theorem closedAt_kindWords {n : ℕ} (M : Fin (n + 1) → Mono DIdx)
    (h : ∀ v, 0 < (M v).letters.length) (v : Fin (n + 1)) :
    closedAt (owner (kindWords M h)) (labels (kindWords M h)) v = (M v).nC := by
  have h1 : (Finset.univ.filter fun j : Fin (M v).letters.length =>
      ((M v).letters.get j).1 ≠ none).card = (M v).nC := by
    rw [Finset.card_filter, Mono.nC_eq_sum]
    simp only [ne_eq, ite_not]
    exact Fin.sum_univ_fun_getElem (M v).letters fun x => if x.1 = none then 0 else 1
  have h0 : ∀ j : Fin (M v).letters.length,
      labels (kindWords M h) (place (kindWords M h) v j) = ((M v).letters.get j).1 :=
    fun j => labels_place (kindWords M h) v j
  rw [← h1]
  symm
  refine Finset.card_bij (fun j _ => place (kindWords M h) v j) ?_ ?_ ?_
  · exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, owner_place _ _ _,
      fun h2 => (Finset.mem_filter.mp hj).2 ((h0 j).symm.trans h2)⟩
  · exact fun _ _ _ _ h' => (place_strict (kindWords M h) v).injective h'
  · intro i hi
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp hi
    obtain ⟨j, rfl⟩ := place_surj (kindWords M h) h2
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 => h3 ((h0 j).trans h2)⟩, rfl⟩

/-- The contribution of a matching to a bracket of terms is zero, or a functional of the type
prescribed by the powers of `ε` and `u`. The number of entries is then even, and the output has
`c` closed letters, where `c` is the number of closed letters that are not contracted. -/
theorem bracketAt_mem_TL {n : ℕ} (M : Fin (n + 1) → Mono DIdx)
    (h : ∀ v, 0 < (M v).letters.length) (a b : Fin (n + 1) → ℕ) (g : Fin (n + 1) → ℤ)
    (hM : ∀ v, TypedMono (3 + g v) 0 (a v) (b v) (M v))
    (p : Matching (owner (kindWords M h))) :
    bracketAt M h p = 0 ∨ ((graph p).Laman 3 0 ∧ Unmixed (labels (kindWords M h)) p ∧
      ∃ m c : ℕ, n = 2 * m + 1 ∧
        c + 2 * (closedEdges (labels (kindWords M h)) p).card = ∑ v, (M v).nC ∧
        ∀ N, N ≤ ∑ v, b v + 2 * m + c →
          bracketAt M h p ∈ TL (4 + ∑ v, g v) N (∑ v, a v) (∑ v, b v + 2 * m)) := by
  rcases (bracketAt_spec M h (fun v => (hM v).good) p).2 with
    h0 | ⟨hp, hu, o, c, t, ho, hc, ht, ⟨s, hs⟩, hZ⟩
  · exact Or.inl h0
  refine Or.inr ⟨hp, hu, ?_⟩
  have hE := (matching_laman _ p hp).1
  have hoc := card_openEdges_add_card_closedEdges (labels (kindWords M h)) p
  have h1 : ∑ v, (M v).nO + ∑ v, (M v).nC + ∑ v, b v = ∑ v, a v + 2 * (n + 1) := by
    have : ∑ v, ((M v).nO + (M v).nC + b v) = ∑ v, (a v + 2) :=
      Finset.sum_congr rfl fun v _ => (hM v).total
    simpa [Finset.sum_add_distrib, mul_comm] using this
  obtain ⟨Γ, h2⟩ : ∃ Γ : ℕ, ∑ v, b v + 2 * (n + 1) =
      4 * Γ + 2 * ∑ v, (M v).nH + ∑ v, (M v).nC := by
    choose γ hγ using fun v => (hM v).genus
    refine ⟨∑ v, γ v, ?_⟩
    have : ∑ v, (b v + 2) = ∑ v, (4 * γ v + 2 * (M v).nH + (M v).nC) :=
      Finset.sum_congr rfl fun v _ => hγ v
    simpa [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_comm] using this
  have h3 : ∑ v, (M v).gh = 3 * (n + 1) + ∑ v, g v := by
    have : ∑ v, (M v).gh = ∑ v, (3 + g v) := Finset.sum_congr rfl fun v _ => (hM v).ghost
    simpa [Finset.sum_add_distrib, mul_comm] using this
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  refine ⟨m, c, hm, hc, fun N hN => ?_⟩
  refine Submodule.span_mono ?_ hZ
  rintro x ⟨L, h4, h5, h6, h7, h8, rfl⟩
  refine ⟨L, h4, ?_, ?_, ?_, ?_, rfl⟩
  · omega
  · exact ⟨Γ + s + (closedEdges (labels (kindWords M h)) p).card - t - 2 * m - 1, by omega⟩
  · rw [h8, h3]
    have : (p.val.card : ℤ) * 2 + 4 = 3 * (n + 1) := by exact_mod_cast (by omega)
    omega
  · omega

/-! ### The expansion of `eta` -/

section Eta

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J)

/-- The coefficient of a term. -/
private def Slot.coeff (x : Slot J) : S := x.z • ρ.ρ x.a x.b x.j

/-- The parity of the coefficient of a term. -/
private def Slot.deg (x : Slot J) : ℕ := if Even (ρ.sh x.j) then 0 else 1

/-- The contribution of a tuple of terms to `eta`, up to a factorial. -/
private def bracketTerm {n : ℕ} (x : Fin (n + 2) → Slot J) (h : ∀ i, 0 < (x i).L.letters.length) :
    UnivIn ⊗[ℂ] S :=
  ubracket (fun i => (x i).L) h ⊗ₜ[ℂ] (P.hbar ^ (n / 2) *
    collect (fun i => (x i).L.par) (fun i => (x i).deg ρ) (fun i => (x i).coeff ρ) Finset.univ)

/-- The expansion of `eta` for a finite family of terms. -/
private def etaSum {ι : Type} [Fintype ι] (x : ι → Slot J) (h : ∀ i, 0 < (x i).L.letters.length) :
    UnivIn ⊗[ℂ] S :=
  ∑ n ∈ Finset.range (P.bound - 2), ((n + 2).factorial : ℂ)⁻¹ •
    ∑ e : Fin (n + 2) → ι, bracketTerm ρ (fun i => x (e i)) fun i => h (e i)

private theorem parity_ok {g : ℤ} {L : Mono DIdx} (h : L.gh = 3 + g) :
    Even (L.par + (if Even g then 0 else 1) + 1) := by
  unfold Mono.par
  by_cases hg : Even g
  · have h1 : ¬Even L.gh := by
      rw [h, Int.even_add]
      exact fun h2 => absurd (h2.mpr hg) (by decide)
    rw [ite_eq_right h1, ite_eq_left hg]
    decide
  · have h1 : Even L.gh := by
      rw [h, Int.even_add]
      exact ⟨fun h2 => absurd h2 (by decide), fun h2 => absurd h2 hg⟩
    rw [ite_eq_left h1, ite_eq_right hg]
    decide

/-- `eta` of a coupling presented by a finite family of terms. -/
private theorem eta_eq_etaSum {ι : Type} [Fintype ι] (x : ι → Slot J)
    (hx : ∀ i, (x i).Ok ρ 3 0) (K : ℕ) (g : (doubledPairing (glSuper K)).SpaceAt P (3 + 0))
    (hg : g.val = phys K S (∑ i, monoIn (x i).L ⊗ₜ[ℂ] (x i).coeff ρ)) :
    ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
      P g).val = phys K S (etaSum ρ x fun i => (hx i).term.pos) := by
  refine universal_eta P (fun i => (x i).L) (fun i => (hx i).term.pos) (fun i => (hx i).term.good)
    (fun i => (x i).deg ρ) (fun i => (x i).coeff ρ) (fun i => parity_ok (hx i).term.ghost)
    (fun i => ?_) (fun i => ?_) K g hg
  · exact P.ideal.smul_of_tower_mem _ (ρ.mem _ _ _ (hx i).ne)
  · unfold Slot.coeff Slot.deg
    rw [map_smul, ρ.parity, smul_comm]
    congr 1
    split_ifs
    · rw [pow_zero]
    · rw [pow_one]

/-- The contribution of one matching to a term of `eta` is typed, of ghost number 4. -/
private theorem bracketAt_tmul_mem {n : ℕ}
    (x : Fin (n + 2) → Slot J) (hx : ∀ i, (x i).Ok ρ 3 0) (h : ∀ i, 0 < (x i).L.letters.length)
    (p : Matching (owner (kindWords (fun i => (x i).L) h))) (N : ℕ)
    (hN : N = 0 ∨ ((graph p).Laman 3 0 →
      Unmixed (labels (kindWords (fun i => (x i).L) h)) p →
        N + 2 * (closedEdges (labels (kindWords (fun i => (x i).L) h)) p).card ≤
          ∑ i, ((x i).b + (x i).L.nC) + n)) (f t : Fin (n + 2) → ℕ) :
    bracketAt (fun i => (x i).L) h p ⊗ₜ[ℂ] (P.hbar ^ (n / 2) *
      collect f t (fun i => (x i).coeff ρ) Finset.univ) ∈ ρ.typed 4 N := by
  rcases bracketAt_mem_TL (fun i => (x i).L) h (fun i => (x i).a) (fun i => (x i).b)
    (fun i => ρ.sh (x i).j) (fun i => (hx i).term) p with h0 | ⟨hp, hu, m, c, hm, hc, hT⟩
  · rw [h0, TensorProduct.zero_tmul]
    exact Submodule.zero_mem _
  · obtain ⟨z, i, hz, hi⟩ := ρ.exists_collect f t (fun i => (x i).z) (fun i => (x i).a)
      (fun i => (x i).b) (fun i => (x i).j) m
    have hm' : n / 2 = m := by omega
    rw [hm']
    change _ ⊗ₜ[ℂ] (P.hbar ^ m * collect f t (fun v => (x v).z • ρ.ρ (x v).a (x v).b (x v).j)
      Finset.univ) ∈ _
    rw [hz, TensorProduct.tmul_smul]
    by_cases hz0 : z = 0
    · rw [hz0, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (ρ.tmul_mem_typed ?_)
      rw [hi hz0]
      refine hT N ?_
      rcases hN with hN | hN
      · omega
      · have h1 := hN hp hu
        rw [Finset.sum_add_distrib] at h1
        change _ = ∑ i : Fin (n + 2), (x i).L.nC at hc
        change N ≤ ∑ i : Fin (n + 2), (x i).b + 2 * m + c
        omega

/-- The sum over matchings in a term of `eta`. -/
private theorem bracketTerm_eq_sum {n : ℕ} (x : Fin (n + 2) → Slot J)
    (h : ∀ i, 0 < (x i).L.letters.length) :
    bracketTerm ρ x h = ∑ p, bracketAt (fun i => (x i).L) h p ⊗ₜ[ℂ] (P.hbar ^ (n / 2) *
      collect (fun i => (x i).L.par) (fun i => (x i).deg ρ) (fun i => (x i).coeff ρ)
        Finset.univ) := by
  unfold bracketTerm ubracket
  exact TensorProduct.sum_tmul _ _ _

/-- The expansion of `eta` for a typed family is typed. -/
private theorem etaSum_mem {ι : Type} [Fintype ι] (x : ι → Slot J)
    (hx : ∀ i, (x i).Ok ρ 3 0) : etaSum ρ x (fun i => (hx i).term.pos) ∈ ρ.typed 4 0 := by
  refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)
  rw [bracketTerm_eq_sum]
  exact Submodule.sum_mem _ fun p _ => bracketAt_tmul_mem ρ _ (fun i => hx (e i)) _ p 0
    (Or.inl rfl) _ _

/-- The coupling presented by a finite family of terms. -/
private theorem sum_trunc_eq_of_family {ι : Type} [Fintype ι] {x : ι → Slot J} {s : Finset J}
    {X : J → USeries}
    (h : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (Φ : ℕ → ℕ → J → UnivIn →ₗ[ℂ] V),
      ∑ j ∈ s, ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range k, Φ a b j (X j a b) =
        ∑ i, (x i).z • Φ (x i).a (x i).b (x i).j (monoIn (x i).L)) :
    ∑ j ∈ s, ρ.trunc j (X j) = ∑ i, monoIn (x i).L ⊗ₜ[ℂ] (x i).coeff ρ := by
  refine (h fun a b j => (TensorProduct.mk ℂ UnivIn S).flip (ρ.ρ a b j)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  exact (TensorProduct.tmul_smul _ _ _).symm

end Eta

/-- `eta` of a typed family of series is a typed family of series. -/
theorem eta_family :
  ∀ {S : Type} [Ring S] [Algebra ℂ S] (P : Parameters S) (B k : ℕ) (J : Type)
    (ρ : CoeffSystem P B k J) (s : Finset J) (F : J → USeries),
    (∀ j ∈ s, (F j).Typed (3 + ρ.sh j) 0) → (∀ j ∈ s, F j 0 0 = 0) →
    ∃ (s' : Finset J) (O : J → USeries), (∀ j ∈ s', (O j).Typed (4 + ρ.sh j) 0) ∧
      ∀ (K : ℕ) (g : (doubledPairing (glSuper K)).SpaceAt P (3 + 0)),
        g.val = phys K S (∑ j ∈ s, ρ.trunc j (F j)) →
        ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
          P g).val = phys K S (∑ j ∈ s', ρ.trunc j (O j)) := by
  intro S _ _ P B k J ρ s F hF h0
  obtain ⟨ι, _, x, hx, hΦ⟩ := exists_family ρ s F hF h0
  obtain ⟨s', O, hO, hy⟩ := ρ.exists_trunc (etaSum_mem ρ x hx)
  refine ⟨s', O, hO, fun K g hg => ?_⟩
  rw [eta_eq_etaSum ρ x hx K g (hg.trans (congrArg _ (sum_trunc_eq_of_family ρ hΦ))), hy]

/-! ### Brackets with an entry of high level -/

section Step

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J)

private theorem Slot.Ok.mono {g : ℤ} {M N : ℕ} {x : Slot J} (h : x.Ok ρ g M) (hN : N ≤ M) :
    x.Ok ρ g N := ⟨h.term.mono hN, h.ne⟩

/-- The terms of a coupling that extends the classical action: no `u` and no closed letter as in the
Chern-Simons action, one `u` and one closed letter as in the disks, or level at least 3. -/
private def Slot.LevelCond (x : Slot J) : Prop :=
  (x.b = 0 ∧ x.L.nC = 0) ∨ (x.b = 1 ∧ x.L.nC = 1) ∨ 3 ≤ x.b + x.L.nC

/-- A matching with an entry of level at least `M` contributes in level at least `M + 1`, with the
exceptions listed in `level_bound`. -/
private theorem bracketAt_tmul_mem_step {n : ℕ}
    (x : Fin (n + 2) → Slot J) (hx : ∀ i, (x i).Ok ρ 3 0) (h : ∀ i, 0 < (x i).L.letters.length)
    (p : Matching (owner (kindWords (fun i => (x i).L) h))) {M : ℕ} (v₀ : Fin (n + 2))
    (h₀ : M ≤ (x v₀).b + (x v₀).L.nC) (hv : ∀ v, v ≠ v₀ → (x v).LevelCond)
    (hex : ¬(n = 0 ∧ ∀ v, v ≠ v₀ → ((x v).b = 0 ∧ (x v).L.nC = 0) ∨ ((x v).b = 1 ∧
      (x v).L.nC = 1 ∧ (openEdges (labels (kindWords (fun i => (x i).L) h)) p).card = 0)))
    (f t : Fin (n + 2) → ℕ) :
    bracketAt (fun i => (x i).L) h p ⊗ₜ[ℂ] (P.hbar ^ (n / 2) *
      collect f t (fun i => (x i).coeff ρ) Finset.univ) ∈ ρ.typed 4 (M + 1) := by
  refine bracketAt_tmul_mem ρ x hx h p (M + 1) (Or.inr fun hp hu => ?_) f t
  have hc := closedAt_kindWords (fun i => (x i).L) h
  rcases level_bound (owner (kindWords (fun i => (x i).L) h)) p
    (labels (kindWords (fun i => (x i).L) h)) (fun v => (x v).b) hp hu v₀
    (fun v hv' => by rw [hc]; exact hv v hv') with ⟨hn, h1⟩ | h1
  · exact absurd ⟨by omega, fun v hv' => by simpa only [hc] using h1 v hv'⟩ hex
  · simp only [hc] at h1
    change _ ≤ ∑ v : Fin (n + 2), ((x v).b + (x v).L.nC) + (n + 1 - 1) at h1
    omega

/-- A bracket with an entry of level at least `M` has level at least `M + 1` if it has more than two
entries, or if another entry has level at least 3. -/
private theorem bracketTerm_mem_step {n : ℕ}
    (x : Fin (n + 2) → Slot J) (hx : ∀ i, (x i).Ok ρ 3 0) (h : ∀ i, 0 < (x i).L.letters.length)
    {M : ℕ} (v₀ : Fin (n + 2)) (h₀ : M ≤ (x v₀).b + (x v₀).L.nC)
    (hv : ∀ v, v ≠ v₀ → (x v).LevelCond)
    (h₁ : n ≠ 0 ∨ ∃ v₁, v₁ ≠ v₀ ∧ 3 ≤ (x v₁).b + (x v₁).L.nC) :
    bracketTerm ρ x h ∈ ρ.typed 4 (M + 1) := by
  rw [bracketTerm_eq_sum]
  refine Submodule.sum_mem _ fun p _ =>
    bracketAt_tmul_mem_step ρ x hx h p v₀ h₀ hv (fun hex => ?_) _ _
  rcases h₁ with h₁ | ⟨v₁, h₁, h₂⟩
  · exact h₁ hex.1
  · have := hex.2 v₁ h₁
    omega

/-! ### Binary brackets -/

/-- The pair of two terms. -/
private def pairSlot (x y : Slot J) : Fin 2 → Slot J := fun i =>
  ⟨(![x.L, y.L] : Fin 2 → Mono DIdx) i, (![x.a, y.a] : Fin 2 → ℕ) i, (![x.b, y.b] : Fin 2 → ℕ) i,
    (![x.j, y.j] : Fin 2 → J) i, (![x.z, y.z] : Fin 2 → ℂ) i⟩

private theorem forall_pairSlot {p : Slot J → Prop} {x y : Slot J} (hx : p x) (hy : p y) :
    ∀ i, p (pairSlot x y i) := Fin.forall_fin_two.mpr ⟨hx, hy⟩

private theorem eq_pairSlot (x : Fin 2 → Slot J) : x = pairSlot (x 0) (x 1) :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

/-- The contribution of a pair of terms to `eta`. -/
private theorem bracketTerm_pairSlot (x y : Slot J) (hx : 0 < x.L.letters.length)
    (hy : 0 < y.L.letters.length) :
    bracketTerm ρ (n := 0) (pairSlot x y) (pair_pos hx hy) =
      interchange (x.deg ρ) y.L.par •
        (bracket₂ x.L y.L hx hy ⊗ₜ[ℂ] (x.coeff ρ * y.coeff ρ)) := by
  unfold bracketTerm
  rw [Koszul.collect_two_signed, Nat.zero_div, pow_zero, one_mul, TensorProduct.tmul_smul]
  rfl

private theorem interchange_zero_left (m : ℕ) : interchange 0 m = 1 := by
  rw [interchange, Nat.zero_mul, pow_zero]

/-- The two orders of a pair of terms contribute the same, if the first term is one of the coupling
without additional parameters. -/
private theorem bracketTerm_symm (x y : Slot J) (hx : x.Ok ρ 3 0) (hy : y.Ok ρ 3 0)
    (hj : x.j = ρ.one) :
    bracketTerm ρ (n := 0) (pairSlot x y) (pair_pos hx.term.pos hy.term.pos) =
        bracket₂ x.L y.L hx.term.pos hy.term.pos ⊗ₜ[ℂ] (x.coeff ρ * y.coeff ρ) ∧
      bracketTerm ρ (n := 0) (pairSlot y x) (pair_pos hy.term.pos hx.term.pos) =
        bracket₂ x.L y.L hx.term.pos hy.term.pos ⊗ₜ[ℂ] (x.coeff ρ * y.coeff ρ) := by
  have hd : x.deg ρ = 0 := by
    unfold Slot.deg
    rw [hj, ρ.sh_one]
    exact ite_eq_left Even.zero
  have hgh : x.L.gh = 3 := by rw [hx.term.ghost, hj, ρ.sh_one, add_zero]
  have hodd : Odd x.L.gh := by rw [hgh]; decide
  have hpar : x.L.par = 1 := by
    unfold Mono.par
    exact ite_eq_right (Int.not_even_iff_odd.mpr hodd)
  have hcomm : y.coeff ρ * x.coeff ρ = x.coeff ρ * y.coeff ρ := by
    unfold Slot.coeff
    rw [hj, smul_mul_smul_comm, smul_mul_smul_comm, ρ.one_mul, ρ.mul_one, mul_comm y.z,
      Nat.add_comm y.a, Nat.add_comm y.b]
  have hsign : interchange (y.deg ρ) 1 * (if Even y.L.gh then (-1 : ℂ) else 1) = 1 := by
    unfold interchange Slot.deg
    by_cases h2 : Even (ρ.sh y.j)
    · have h3 : ¬Even y.L.gh := by
        rw [hy.term.ghost, Int.even_add]
        exact fun h => absurd (h.mpr h2) (by decide)
      rw [ite_eq_left h2, ite_eq_right h3, Nat.zero_mul, pow_zero, _root_.one_mul]
    · have h3 : Even y.L.gh := by
        rw [hy.term.ghost, Int.even_add]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩
      rw [ite_eq_right h2, ite_eq_left h3, Nat.one_mul, pow_one, neg_mul_neg, _root_.one_mul]
  constructor
  · rw [bracketTerm_pairSlot ρ x y hx.term.pos hy.term.pos, hd, interchange_zero_left, one_smul]
  · rw [bracketTerm_pairSlot ρ y x hy.term.pos hx.term.pos,
      bracket_symm x.L y.L hx.term.pos hy.term.pos hx.term.good hy.term.good hodd,
      hcomm, TensorProduct.smul_tmul', smul_smul, hpar, hsign, one_smul]

end Step

/-! ### The change of `eta` when terms of high level are added -/

section Change

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J)

private theorem sum_sub_inl {n : ℕ} {α β V : Type} [Fintype α] [Fintype β] [AddCommGroup V]
    (f : (Fin n → α ⊕ β) → V) :
    ∑ e, f e - ∑ e : Fin n → α, f (fun i => Sum.inl (e i)) =
      ∑ e ∈ (Finset.univ.image fun (e : Fin n → α) i => (Sum.inl (e i) : α ⊕ β))ᶜ, f e := by
  have hinj : Function.Injective fun (e : Fin n → α) i => (Sum.inl (e i) : α ⊕ β) :=
    fun e e' h => funext fun i => Sum.inl_injective (congrFun h i)
  rw [← Finset.sum_add_sum_compl (Finset.univ.image fun (e : Fin n → α) i =>
    (Sum.inl (e i) : α ⊕ β)) f, Finset.sum_image fun _ _ _ _ h => hinj h, add_sub_cancel_left]

private theorem exists_inr {n : ℕ} {α β : Type} [Fintype α] [Fintype β] {e : Fin n → α ⊕ β}
    (he : e ∈ (Finset.univ.image fun (e : Fin n → α) i => (Sum.inl (e i) : α ⊕ β))ᶜ) :
    ∃ v l, e v = Sum.inr l := by
  by_contra h
  push Not at h
  have h1 : ∀ v, ∃ i, Sum.inl i = e v := by
    intro v
    cases hv : e v with
    | inl i => exact ⟨i, rfl⟩
    | inr l => exact absurd hv (h v l)
  choose e' he' using h1
  exact Finset.mem_compl.mp he (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, funext he'⟩)

private theorem sum_fin_two {ι V : Type} [Fintype ι] [AddCommMonoid V] (f : (Fin 2 → ι) → V) :
    ∑ e, f e = ∑ a, ∑ b, f ![a, b] := by
  rw [← Fintype.sum_prod_type' fun a b => f ![a, b]]
  refine Fintype.sum_equiv (finTwoArrowEquiv ι) _ _ fun e => congrArg f ?_
  exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

private theorem bracketTerm_congr {n : ℕ} {x x' : Fin (n + 2) → Slot J} (h : x = x')
    (hx : ∀ i, 0 < (x i).L.letters.length) (hx' : ∀ i, 0 < (x' i).L.letters.length) :
    bracketTerm ρ x hx = bracketTerm ρ x' hx' := by
  subst h
  rfl

/-- A binary term vanishes if the square of the ideal of the parameters does. -/
private theorem bracketTerm_pair_eq_zero (hP : P.bound ≤ 2) (x : Fin 2 → Slot J)
    (hx : ∀ i, (x i).Ok ρ 3 0) (h : ∀ i, 0 < (x i).L.letters.length) :
    bracketTerm ρ (n := 0) x h = 0 := by
  have hr : ∀ i, (x i).coeff ρ ∈ P.ideal := fun i =>
    P.ideal.smul_of_tower_mem _ (ρ.mem _ _ _ (hx i).ne)
  unfold bracketTerm
  rw [collect_cutoff _ _ (fun i => (x i).coeff ρ) P.nil hr hP, mul_zero, TensorProduct.tmul_zero]

variable {ιF ιX : Type} [Fintype ιF] [Fintype ιX]

/-- The binary terms of a term of the coupling and an added term, in both orders. -/
private def crossTerm (x y : Slot J) (hx : 0 < x.L.letters.length) (hy : 0 < y.L.letters.length) :
    UnivIn ⊗[ℂ] S :=
  bracketTerm ρ (n := 0) (pairSlot x y) (pair_pos hx hy) +
    bracketTerm ρ (n := 0) (pairSlot y x) (pair_pos hy hx)

/-- When terms of level at least `M` are added to a coupling, `eta` changes by the binary terms with
one entry of each kind, up to level `M + 1`. -/
private theorem etaSum_add {M : ℕ} (hM : 3 ≤ M)
    (x : ιF → Slot J) (y : ιX → Slot J) (hx : ∀ i, (x i).Ok ρ 3 0) (hx' : ∀ i, (x i).LevelCond)
    (hy : ∀ i, (y i).Ok ρ 3 M) (h : ∀ i, 0 < (Sum.elim x y i).L.letters.length) :
    etaSum ρ (Sum.elim x y) h - etaSum ρ x (fun i => (hx i).term.pos) -
      (2 : ℂ)⁻¹ • ∑ i, ∑ l, crossTerm ρ (x i) (y l) (hx i).term.pos (hy l).term.pos ∈
        ρ.typed 4 (M + 1) := by
  have hy' : ∀ l, (y l).LevelCond := fun l => Or.inr (Or.inr (hM.trans (hy l).term.level))
  have hok : ∀ i, (Sum.elim x y i).Ok ρ 3 0 := Sum.rec hx fun l => (hy l).mono ρ (Nat.zero_le M)
  have htri : ∀ i, (Sum.elim x y i).LevelCond := Sum.rec hx' hy'
  -- the terms with a given number of entries
  let f : ∀ n, (Fin (n + 2) → ιF ⊕ ιX) → UnivIn ⊗[ℂ] S := fun n e =>
    bracketTerm ρ (fun i => Sum.elim x y (e i)) fun i => h (e i)
  let D : ℕ → UnivIn ⊗[ℂ] S := fun n =>
    ∑ e, f n e - ∑ e : Fin (n + 2) → ιF, f n (fun i => Sum.inl (e i))
  have hsub : etaSum ρ (Sum.elim x y) h - etaSum ρ x (fun i => (hx i).term.pos) =
      ∑ n ∈ Finset.range (P.bound - 2), ((n + 2).factorial : ℂ)⁻¹ • D n := by
    unfold etaSum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => (smul_sub _ _ _).symm
  have hD : ∀ n, n ≠ 0 → D n ∈ ρ.typed 4 (M + 1) := by
    intro n hn
    change ∑ e, f n e - ∑ e : Fin (n + 2) → ιF, f n (fun i => Sum.inl (e i)) ∈ _
    rw [sum_sub_inl]
    refine Submodule.sum_mem _ fun e he => ?_
    obtain ⟨v, l, hv⟩ := exists_inr he
    refine bracketTerm_mem_step ρ _ (fun i => hok (e i)) _ v ?_ (fun i _ => htri (e i))
      (Or.inl hn)
    rw [hv]
    exact (hy l).term.level
  have hD0 : D 0 - ∑ i, ∑ l, crossTerm ρ (x i) (y l) (hx i).term.pos (hy l).term.pos ∈
      ρ.typed 4 (M + 1) := by
    have h1 : ∀ a b, f 0 ![a, b] = bracketTerm ρ (n := 0)
        (pairSlot (Sum.elim x y a) (Sum.elim x y b)) (pair_pos (h a) (h b)) := fun a b =>
      bracketTerm_congr ρ (eq_pairSlot _) _ _
    have h2 : ∀ a b, f 0 (fun i => Sum.inl ((![a, b] : Fin 2 → ιF) i)) = bracketTerm ρ (n := 0)
        (pairSlot (x a) (x b)) (pair_pos (hx a).term.pos (hx b).term.pos) := fun a b =>
      bracketTerm_congr ρ (eq_pairSlot _) _ _
    have h3 : D 0 - ∑ i, ∑ l, crossTerm ρ (x i) (y l) (hx i).term.pos (hy l).term.pos =
        ∑ l, ∑ l', bracketTerm ρ (n := 0) (pairSlot (y l) (y l'))
          (pair_pos (hy l).term.pos (hy l').term.pos) := by
      change ∑ e : Fin 2 → _, f 0 e - ∑ e : Fin 2 → ιF, f 0 (fun i => Sum.inl (e i)) - _ = _
      rw [sum_fin_two, sum_fin_two]
      simp only [h1, h2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, crossTerm,
        Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ (α := ιX)) (t := Finset.univ (α := ιF))]
      abel
    rw [h3]
    refine Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun l' _ => ?_
    refine bracketTerm_mem_step ρ _
      (forall_pairSlot ((hy l).mono ρ (Nat.zero_le M)) ((hy l').mono ρ (Nat.zero_le M))) _ 0
      (hy l).term.level (fun i _ => forall_pairSlot (p := Slot.LevelCond) (hy' l) (hy' l') i)
      (Or.inr ⟨1, by decide, hM.trans (hy l').term.level⟩)
  rw [hsub]
  rcases Nat.eq_zero_or_pos (P.bound - 2) with h0 | h0
  · have h1 : ∀ i l, crossTerm ρ (x i) (y l) (hx i).term.pos (hy l).term.pos = 0 := by
      intro i l
      have hP : P.bound ≤ 2 := by omega
      have h2 := (hy l).mono ρ (Nat.zero_le M)
      exact (congrArg₂ (· + ·)
        (bracketTerm_pair_eq_zero ρ hP _ (forall_pairSlot (hx i) h2) _)
        (bracketTerm_pair_eq_zero ρ hP _ (forall_pairSlot h2 (hx i)) _)).trans (add_zero _)
    simp only [h0, h1, Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero, smul_zero,
      sub_zero]
    exact Submodule.zero_mem _
  · obtain ⟨N, hN⟩ : ∃ N, P.bound - 2 = N + 1 := ⟨P.bound - 2 - 1, by omega⟩
    rw [hN, Finset.sum_range_succ', add_sub_assoc]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (hD (n + 1) (Nat.succ_ne_zero n))) ?_
    have h1 : (((0 + 2).factorial : ℕ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num [Nat.factorial]
    rw [h1]
    exact (congrArg (· ∈ ρ.typed 4 (M + 1)) (smul_sub (2 : ℂ)⁻¹ (D 0) _)).mp
      (Submodule.smul_mem _ _ hD0)

end Change

/-! ### The classical action as a family of terms -/

section Base

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J) (lam : ℂ)

/-- The index set of the terms of the classical action with its disk coupling: the Chern-Simons
action, and the monomials of the disk couplings to `μ_{I,m}` with `|I| = r`. -/
private abbrev ClassicalIdx (B : ℕ) : Type :=
  Option (Σ r : Fin 4, Σ m : Fin (B + 1), ↥(diskMono r m.val).support)

/-- The terms of the classical action with its disk coupling. -/
private def classicalSlot : ClassicalIdx B → Slot J
  | none => ⟨hcsMono, 1, 0, ρ.one, (3 : ℂ)⁻¹⟩
  | some i => ⟨i.2.2.val, 2 * i.2.1.val + i.1.val + 1, 1, ρ.one,
      lam * diskMono i.1 i.2.1.val i.2.2.val⟩

private theorem classicalSlot_ok (i : ClassicalIdx B) :
    (classicalSlot ρ lam i).Ok ρ 3 0 := by
  cases i with
  | none =>
    refine ⟨⟨?_, hcsMono_pos, rfl, ⟨0, rfl⟩, ?_, Nat.zero_le _⟩, Or.inl one_ne_zero⟩
    · intro f hf
      obtain rfl := List.mem_singleton.mp hf
      exact List.cons_ne_nil _ _
    · change hcsMono.gh = 3 + ρ.sh ρ.one
      rw [ρ.sh_one]
      rfl
  | some i =>
    obtain ⟨r, m, L, hL⟩ := i
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := disk_type r m.val L hL
    refine ⟨⟨h1, h2, ?_, ?_, ?_, Nat.zero_le _⟩, Or.inr one_ne_zero⟩
    · change L.nO + L.nC + 1 = 2 * m.val + r.val + 1 + 2
      omega
    · refine ⟨0, ?_⟩
      change 1 + 2 = 4 * 0 + 2 * L.nH + L.nC
      omega
    · change L.gh = 3 + ρ.sh ρ.one
      rw [ρ.sh_one, h6]
      rfl

private theorem classicalSlot_levelCond (i : ClassicalIdx B) :
    (classicalSlot ρ lam i).LevelCond := by
  cases i with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some i => exact Or.inr (Or.inl ⟨rfl, (disk_type i.1 i.2.1.val i.2.2.val i.2.2.prop).2.2.2.1⟩)

private theorem classicalSlot_j (i : ClassicalIdx B) : (classicalSlot ρ lam i).j = ρ.one := by
  cases i <;> rfl

private theorem sum_support_tmul (c : Mono DIdx →₀ ℂ) (R : S) :
    ∑ L : ↥c.support, monoIn L.val ⊗ₜ[ℂ] ((lam * c L.val) • R) = (lam • combIn c) ⊗ₜ[ℂ] R := by
  rw [Finset.sum_coe_sort c.support fun L => monoIn L ⊗ₜ[ℂ] ((lam * c L) • R), combIn,
    Finsupp.sum, Finset.smul_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [smul_smul, TensorProduct.smul_tmul]

/-- These slots present the classical action. -/
private theorem trunc_baseSeries : ρ.trunc ρ.one (baseSeries lam) =
    ∑ i : ClassicalIdx B,
      monoIn (classicalSlot ρ lam i).L ⊗ₜ[ℂ] (classicalSlot ρ lam i).coeff ρ := by
  have h0 : ∀ a b, baseSeries lam a (b + 1 + 1) = 0 := fun a b => by
    unfold baseSeries
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega)]
  have h1 : ∀ a ∈ Finset.range (2 * B + 10), baseSeries lam a 1 ⊗ₜ[ℂ] ρ.ρ a 1 ρ.one =
      ∑ r : Fin 4, ∑ m ∈ Finset.range (B + 1), if 2 * m + r.val + 1 = a then
        (lam • combIn (diskMono r m)) ⊗ₜ[ℂ] ρ.ρ a 1 ρ.one else 0 := by
    intro a _
    by_cases ha : a < B
    · change (lam • ∑ r : Fin 4, ∑ m ∈ Finset.range a, (if 2 * m + r.val + 1 = a then
        combIn (diskMono r m) else 0)) ⊗ₜ[ℂ] ρ.ρ a 1 ρ.one = _
      simp only [Finset.smul_sum, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine (Finset.sum_congr rfl fun m _ => ?_).trans (Finset.sum_subset
        (Finset.range_mono (by omega : a ≤ B + 1)) fun m _ hm => ite_eq_right ?_)
      · split_ifs
        · rfl
        · rw [smul_zero, TensorProduct.zero_tmul]
      · rw [Finset.mem_range] at hm
        omega
    · rw [ρ.eps_zero a 1 ρ.one (not_lt.mp ha)]
      simp only [TensorProduct.tmul_zero, ite_self, Finset.sum_const_zero]
  have h2 : ∑ a ∈ Finset.range (2 * B + 10), baseSeries lam a 0 ⊗ₜ[ℂ] ρ.ρ a 0 ρ.one =
      monoIn hcsMono ⊗ₜ[ℂ] ((3 : ℂ)⁻¹ • ρ.ρ 1 0 ρ.one) := by
    rw [Finset.sum_eq_single 1]
    · change combIn (Finsupp.single hcsMono (3 : ℂ)⁻¹) ⊗ₜ[ℂ] _ = _
      rw [combIn, Finsupp.sum_single_index (h := fun L z => z • monoIn L) (zero_smul ℂ _),
        TensorProduct.smul_tmul]
    · intro a _ ha
      have h3 : baseSeries lam a 0 = 0 := by
        unfold baseSeries
        rw [ite_eq_left rfl, ite_eq_right ha]
      rw [h3, TensorProduct.zero_tmul]
    · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
  have h3 : ∀ a, ∑ b ∈ Finset.range (k + 2), baseSeries lam a b ⊗ₜ[ℂ] ρ.ρ a b ρ.one =
      baseSeries lam a 1 ⊗ₜ[ℂ] ρ.ρ a 1 ρ.one + baseSeries lam a 0 ⊗ₜ[ℂ] ρ.ρ a 0 ρ.one := by
    intro a
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
    exact fun b _ => by rw [h0, TensorProduct.zero_tmul]
  rw [ρ.trunc_eq_sum ρ.one (baseSeries lam) (by omega : B ≤ 2 * B + 10) (Nat.le_add_right k 2),
    Finset.sum_congr rfl fun a _ => h3 a, Finset.sum_add_distrib, h2, Finset.sum_congr rfl h1,
    Finset.sum_comm, Fintype.sum_option, Fintype.sum_sigma, add_comm]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r _ => ?_)
  rw [Finset.sum_comm, Fintype.sum_sigma, Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
  exact (sum_support_tmul lam (diskMono r m.val) (ρ.ρ (2 * m.val + r.val + 1) 1 ρ.one)).symm

end Base

/-! ### The linear operator `dSeries₀` on terms -/

section Linear

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J) (lam : ℂ)

/-- The contribution of the coefficient of `ε^a u^b θ_j` to `dSeries₀`. -/
private def stepMap (a b : ℕ) (j : J) : UnivIn →ₗ[ℂ] UnivIn ⊗[ℂ] S :=
  ((TensorProduct.mk ℂ UnivIn S).flip (ρ.ρ (a + 1) b j)).comp univHcsDerivIn +
    lam • ∑ A ∈ Finset.range B, if a < A then
      ((TensorProduct.mk ℂ UnivIn S).flip (ρ.ρ A (b + 1) j)).comp
        ((totProjIn (A + 2 - (b + 1))).comp univDisk1ClosedDerivIn) else 0

private theorem stepMap_apply (a b : ℕ) (j : J) (x : UnivIn) : stepMap ρ lam a b j x =
    univHcsDerivIn x ⊗ₜ[ℂ] ρ.ρ (a + 1) b j + lam • ∑ A ∈ Finset.range B, if a < A then
      totProjIn (A + 2 - (b + 1)) (univDisk1ClosedDerivIn x) ⊗ₜ[ℂ] ρ.ρ A (b + 1) j else 0 := by
  unfold stepMap
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  refine congrArg₂ (· + ·) rfl (congrArg (lam • ·) (Finset.sum_congr rfl fun A _ => ?_))
  split_ifs
  · rfl
  · rfl

private theorem sum_range_shift {V : Type} [AddCommGroup V] (f : ℕ → V) (n : ℕ) (h0 : f 0 = 0)
    (hn : f n = 0) : ∑ a ∈ Finset.range n, f a = ∑ a ∈ Finset.range n, f (a + 1) := by
  have h1 := Finset.sum_range_succ f n
  rw [Finset.sum_range_succ', h0, hn, add_zero, add_zero] at h1
  exact h1.symm

/-- The truncation of `dSeries₀ lam X` in terms of the coefficients of `X`. -/
private theorem trunc_dSeries₀ (j : J) (X : USeries) : ρ.trunc j (dSeries₀ lam X) =
    ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range k, stepMap ρ lam a b j (X a b) := by
  let p : ℕ → ℕ → UnivIn ⊗[ℂ] S := fun a b =>
    (if 1 ≤ a then univHcsDerivIn (X (a - 1) b) else 0) ⊗ₜ[ℂ] ρ.ρ a b j
  let q : ℕ → ℕ → UnivIn ⊗[ℂ] S := fun a b =>
    (if 1 ≤ b then lam • ∑ a' ∈ Finset.range a,
      totProjIn (a + 2 - b) (univDisk1ClosedDerivIn (X a' (b - 1))) else 0) ⊗ₜ[ℂ] ρ.ρ a b j
  let G : ℕ → ℕ → ℕ → UnivIn ⊗[ℂ] S := fun a' b a =>
    if a' < a then totProjIn (a + 2 - (b + 1)) (univDisk1ClosedDerivIn (X a' b)) ⊗ₜ[ℂ]
      ρ.ρ a (b + 1) j else 0
  have hp : ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range k, p a b =
      ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range k,
        univHcsDerivIn (X a b) ⊗ₜ[ℂ] ρ.ρ (a + 1) b j := by
    refine sum_range_shift (fun a => ∑ b ∈ Finset.range k, p a b) B ?_ ?_
    · exact Finset.sum_eq_zero fun b _ => TensorProduct.zero_tmul _ _
    · refine Finset.sum_eq_zero fun b _ => ?_
      change _ ⊗ₜ[ℂ] ρ.ρ B b j = 0
      rw [ρ.eps_zero B b j le_rfl, TensorProduct.tmul_zero]
  have hq : ∀ a ∈ Finset.range B, ∑ b ∈ Finset.range k, q a b =
      ∑ b ∈ Finset.range k, ∑ a' ∈ Finset.range B, lam • G a' b a := by
    intro a ha
    refine (sum_range_shift (q a) k (TensorProduct.zero_tmul _ _) ?_).trans
      (Finset.sum_congr rfl fun b _ => ?_)
    · change _ ⊗ₜ[ℂ] ρ.ρ a k j = 0
      rw [ρ.u_zero a k j le_rfl, TensorProduct.tmul_zero]
    · change (lam • ∑ a' ∈ Finset.range a,
        totProjIn (a + 2 - (b + 1)) (univDisk1ClosedDerivIn (X a' b))) ⊗ₜ[ℂ] ρ.ρ a (b + 1) j = _
      rw [Finset.smul_sum, TensorProduct.sum_tmul]
      refine (Finset.sum_congr rfl fun a' ha' => ?_).trans (Finset.sum_subset
        (Finset.range_mono (Finset.mem_range.mp ha).le) fun a' _ ha' => ?_)
      · rw [show G a' b a = _ from ite_eq_left (Finset.mem_range.mp ha')]
        exact (TensorProduct.smul_tmul' _ _ _).symm
      · rw [show G a' b a = 0 from ite_eq_right fun h => ha' (Finset.mem_range.mpr h), smul_zero]
  have hl : ρ.trunc j (dSeries₀ lam X) =
      ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range k, p a b +
        ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range k, q a b := by
    unfold CoeffSystem.trunc
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => TensorProduct.add_tmul _ _ _
  rw [hl, hp, Finset.sum_congr rfl hq, Finset.sum_comm (s := Finset.range B) (t := Finset.range k)
    (f := fun a b => ∑ a' ∈ Finset.range B, lam • G a' b a),
    Finset.sum_congr rfl fun b _ => Finset.sum_comm (s := Finset.range B) (t := Finset.range B)
      (f := fun a a' => lam • G a' b a),
    Finset.sum_comm (s := Finset.range k) (t := Finset.range B), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [stepMap_apply, Finset.smul_sum]

private theorem sum_range_ite {V : Type} [AddCommGroup V] (g : ℕ → V) (a : ℕ)
    (h0 : ∀ A, B ≤ A → g A = 0) (h1 : ∀ r, 3 ≤ r → g (a + (r + 1)) = 0) :
    (∑ A ∈ Finset.range B, if a < A then g A else 0) = ∑ r : Fin 4, g (a + (r.val + 1)) := by
  have h2 : (∑ A ∈ Finset.range B, if a < A then g A else 0) =
      ∑ A ∈ Finset.range (a + 1 + (4 + B)), if a < A then g A else 0 := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun A _ hA => ?_
    rw [h0 A (not_lt.mp fun h => hA (Finset.mem_range.mpr h)), ite_self]
  rw [h2, Finset.sum_range_add _ (a + 1) (4 + B), Finset.sum_range_add _ 4 B,
    Finset.sum_eq_zero (s := Finset.range (a + 1)), Finset.sum_eq_zero (s := Finset.range B),
    zero_add, add_zero, Finset.sum_range]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [ite_eq_left (by omega), Nat.add_right_comm, Nat.add_assoc]
  · intro r _
    rw [ite_eq_left (by omega), Nat.add_right_comm, Nat.add_assoc]
    exact h1 (4 + r) (by omega)
  · intro A hA
    exact ite_eq_right (by have := Finset.mem_range.mp hA; omega)

/-- The operator `dSeries₀` on a single term. -/
private theorem stepMap_monoIn {M : ℕ} {y : Slot J} (hy : y.Ok ρ 3 M) :
    stepMap ρ lam y.a y.b y.j (monoIn y.L) =
      univHcsDerivIn (monoIn y.L) ⊗ₜ[ℂ] ρ.ρ (y.a + 1) y.b y.j + lam • ∑ r : Fin 4,
        univOpenDegProjIn (y.L.nO + r.val + 1) (univDisk1ClosedDerivIn (monoIn y.L)) ⊗ₜ[ℂ]
          ρ.ρ (y.a + (r.val + 1)) (y.b + 1) y.j := by
  rw [stepMap_apply, sum_range_ite (B := B) (fun A => totProjIn (A + 2 - (y.b + 1))
    (univDisk1ClosedDerivIn (monoIn y.L)) ⊗ₜ[ℂ] ρ.ρ A (y.b + 1) y.j) y.a]
  · refine congrArg₂ (· + ·) rfl (congrArg (lam • ·) (Finset.sum_congr rfl fun r _ => ?_))
    rw [totProjIn_univDisk1ClosedDerivIn hy.term.good hy.term.total]
  · intro A hA
    rw [ρ.eps_zero A _ _ hA, TensorProduct.tmul_zero]
  · intro r hr
    rw [totProjIn_univDisk1ClosedDerivIn hy.term.good hy.term.total,
      univOpenDegProjIn_univDisk1ClosedDerivIn hy.term.good hr, TensorProduct.zero_tmul]

end Linear

/-! ### Binary brackets with the classical action -/

section Low

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J) (lam : ℂ)

/-- In a bracket with a disk, the matchings with an open contraction have higher level. -/
private theorem bracket₂_sub_closedBracket {M : ℕ}
    (x y : Slot J) (hx : x.Ok ρ 3 0) (hx' : x.b = 1 ∧ x.L.nC = 1) (hy : y.Ok ρ 3 M) :
    bracket₂ x.L y.L hx.term.pos hy.term.pos ⊗ₜ[ℂ] (x.coeff ρ * y.coeff ρ) -
      closedBracket x.L y.L ⊗ₜ[ℂ] (x.coeff ρ * y.coeff ρ) ∈ ρ.typed 4 (M + 1) := by
  have hpos := pair_pos hx.term.pos hy.term.pos
  have h1 : closedBracket x.L y.L = ∑ p ∈ Finset.univ.filter (fun p =>
      (openEdges (labels (kindWords (n := 1) ![x.L, y.L] hpos)) p).card = 0),
        bracketAt (n := 1) ![x.L, y.L] hpos p := dite_eq_left ⟨hx.term.pos, hy.term.pos⟩
  have h2 : bracket₂ x.L y.L hx.term.pos hy.term.pos =
      ∑ p, bracketAt (n := 1) ![x.L, y.L] hpos p := rfl
  rw [← TensorProduct.sub_tmul, h1, h2, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p => (openEdges (labels (kindWords (n := 1) ![x.L, y.L] hpos)) p).card = 0),
    add_sub_cancel_left, TensorProduct.sum_tmul]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hp' := (Finset.mem_filter.mp hp).2
  have h3 := bracketAt_tmul_mem_step ρ (n := 0) (pairSlot x y)
    (forall_pairSlot hx (hy.mono ρ (Nat.zero_le M))) hpos p 1 hy.term.level
    (Fin.forall_fin_two.mpr ⟨fun _ => Or.inr (Or.inl hx'), fun h => absurd rfl h⟩)
    (fun hex => ?_) (fun _ => 0) (fun _ => 0)
  · rw [Koszul.collect_two_signed, interchange_zero_left, one_smul, Nat.zero_div, pow_zero,
      _root_.one_mul] at h3
    exact h3
  · rcases hex.2 0 (by decide) with h4 | h4
    · exact absurd (h4.1.symm.trans hx'.1) (by decide)
    · exact hp' h4.2.2

/-- The binary brackets of the classical action with a term of level at least `M` add up to
`dSeries₀`, up to level `M + 1`. -/
private theorem sum_classicalSlot {M : ℕ} {y : Slot J} (hy : y.Ok ρ 3 M) :
    ∑ i : ClassicalIdx B, bracket₂ (classicalSlot ρ lam i).L y.L
        (classicalSlot_ok ρ lam i).term.pos hy.term.pos
          ⊗ₜ[ℂ] ((classicalSlot ρ lam i).coeff ρ * y.coeff ρ) -
      y.z • stepMap ρ lam y.a y.b y.j (monoIn y.L) ∈ ρ.typed 4 (M + 1) := by
  -- the bracket with the Chern-Simons action
  have h1 : bracket₂ (classicalSlot ρ lam none).L y.L
      (classicalSlot_ok ρ lam none).term.pos hy.term.pos
        ⊗ₜ[ℂ] ((classicalSlot ρ lam none).coeff ρ * y.coeff ρ) =
        y.z • univHcsDerivIn (monoIn y.L) ⊗ₜ[ℂ] ρ.ρ (y.a + 1) y.b y.j := by
    change bracket₂ hcsMono y.L _ _ ⊗ₜ[ℂ] (((3 : ℂ)⁻¹ • ρ.ρ 1 0 ρ.one) *
      (y.z • ρ.ρ y.a y.b y.j)) = _
    rw [lead_hcs y.L hy.term.pos hy.term.good, smul_mul_smul_comm, ρ.one_mul,
      TensorProduct.smul_tmul, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), _root_.one_mul,
      TensorProduct.tmul_smul, Nat.add_comm 1, Nat.zero_add]
  -- the closed contractions with the disks
  have h2 : ∑ i : Σ r : Fin 4, Σ m : Fin (B + 1), ↥(diskMono r m.val).support,
      closedBracket (classicalSlot ρ lam (some i)).L y.L ⊗ₜ[ℂ]
        ((classicalSlot ρ lam (some i)).coeff ρ * y.coeff ρ) =
      y.z • lam • ∑ r : Fin 4,
        univOpenDegProjIn (y.L.nO + r.val + 1) (univDisk1ClosedDerivIn (monoIn y.L)) ⊗ₜ[ℂ]
          ρ.ρ (y.a + (r.val + 1)) (y.b + 1) y.j := by
    rw [Fintype.sum_sigma, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_sigma]
    have h3 : ∀ m : Fin (B + 1), ∑ L : ↥(diskMono r m.val).support,
        closedBracket (classicalSlot ρ lam (some ⟨r, m, L⟩)).L y.L ⊗ₜ[ℂ]
          ((classicalSlot ρ lam (some ⟨r, m, L⟩)).coeff ρ * y.coeff ρ) =
        (if m.val = 0 then univOpenDegProjIn (y.L.nO + r.val + 1)
          (univDisk1ClosedDerivIn (monoIn y.L)) else 0) ⊗ₜ[ℂ]
            ((lam * y.z) • ρ.ρ (2 * m.val + r.val + 1 + y.a) (1 + y.b) y.j) := by
      intro m
      rw [← lead_disk r m.val y.L hy.term.pos hy.term.good, Finsupp.sum, TensorProduct.sum_tmul,
        ← Finset.sum_coe_sort (diskMono r m.val).support]
      refine Finset.sum_congr rfl fun L _ => ?_
      change closedBracket L.val y.L ⊗ₜ[ℂ] (((lam * diskMono r m.val L.val) •
        ρ.ρ (2 * m.val + r.val + 1) 1 ρ.one) * (y.z • ρ.ρ y.a y.b y.j)) = _
      rw [smul_mul_smul_comm, ρ.one_mul, TensorProduct.smul_tmul, smul_smul]
      congr 2
      ring
    rw [Finset.sum_congr rfl fun m _ => h3 m, Finset.sum_eq_single 0]
    · have h4 : ((0 : Fin (B + 1)) : ℕ) = 0 := rfl
      rw [h4, ite_eq_left rfl, TensorProduct.tmul_smul, ← smul_smul, smul_comm lam,
        Nat.mul_zero, Nat.zero_add, Nat.add_comm (r.val + 1), Nat.add_comm 1]
    · intro m _ hm
      have h4 : m.val ≠ 0 := fun h => hm (Fin.ext h)
      rw [ite_eq_right h4, TensorProduct.zero_tmul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Fintype.sum_option, h1, stepMap_monoIn ρ lam hy, smul_add, add_sub_add_left_eq_sub, ← h2,
    ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => bracket₂_sub_closedBracket ρ
    (classicalSlot ρ lam (some i)) y (classicalSlot_ok ρ lam (some i))
    ⟨rfl, (disk_type i.1 i.2.1.val i.2.2.val i.2.2.prop).2.2.2.1⟩ hy

end Low

/-! ### One step of the induction -/

section

variable {S : Type} [Ring S] [Algebra ℂ S] {P : Parameters S} {B k : ℕ} {J : Type}
  (ρ : CoeffSystem P B k J) (lam : ℂ)

/-- When a family of terms of level at least `M` is added to a coupling that extends the classical
action, the binary terms of `eta` add up to `dSeries₀`, up to level `M + 1`. -/
private theorem sum_crossTerm {M : ℕ} {ι₁ ιX : Type}
    [Fintype ι₁] [Fintype ιX] (x₁ : ι₁ → Slot J) (y : ιX → Slot J) (h₁ : ∀ i, (x₁ i).Ok ρ 3 3)
    (hy : ∀ l, (y l).Ok ρ 3 M)
    (hx : ∀ i, 0 < (Sum.elim (classicalSlot ρ lam) x₁ i).L.letters.length) :
    (2 : ℂ)⁻¹ • ∑ i, ∑ l, crossTerm ρ (Sum.elim (classicalSlot ρ lam) x₁ i) (y l) (hx i)
        (hy l).term.pos -
      ∑ l, (y l).z • stepMap ρ lam (y l).a (y l).b (y l).j (monoIn (y l).L) ∈
        ρ.typed 4 (M + 1) := by
  have hy0 : ∀ l, (y l).Ok ρ 3 0 := fun l => (hy l).mono ρ (Nat.zero_le M)
  have hlow : ∀ (i : ClassicalIdx B) l, crossTerm ρ (classicalSlot ρ lam i) (y l)
      (classicalSlot_ok ρ lam i).term.pos (hy l).term.pos =
        (2 : ℂ) • bracket₂ (classicalSlot ρ lam i).L (y l).L (classicalSlot_ok ρ lam i).term.pos
          (hy l).term.pos ⊗ₜ[ℂ] ((classicalSlot ρ lam i).coeff ρ * (y l).coeff ρ) := by
    intro i l
    obtain ⟨h2, h3⟩ := bracketTerm_symm ρ (classicalSlot ρ lam i) (y l)
      (classicalSlot_ok ρ lam i) (hy0 l) (classicalSlot_j ρ lam i)
    rw [two_smul]
    exact congrArg₂ (· + ·) h2 h3
  have hhigh : ∀ i l, crossTerm ρ (x₁ i) (y l) (h₁ i).term.pos (hy l).term.pos ∈
      ρ.typed 4 (M + 1) := by
    intro i l
    have h2 : (x₁ i).Ok ρ 3 0 := (h₁ i).mono ρ (Nat.zero_le 3)
    refine Submodule.add_mem _ ?_ ?_
    · exact bracketTerm_mem_step ρ _ (forall_pairSlot h2 (hy0 l)) _ 1 (hy l).term.level
        (Fin.forall_fin_two.mpr ⟨fun _ => Or.inr (Or.inr (h₁ i).term.level),
          fun h => absurd rfl h⟩) (Or.inr ⟨0, by decide, (h₁ i).term.level⟩)
    · exact bracketTerm_mem_step ρ _ (forall_pairSlot (hy0 l) h2) _ 0 (hy l).term.level
        (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h,
          fun _ => Or.inr (Or.inr (h₁ i).term.level)⟩) (Or.inr ⟨1, by decide, (h₁ i).term.level⟩)
  have hsum : (2 : ℂ)⁻¹ • ∑ i, ∑ l, crossTerm ρ (Sum.elim (classicalSlot ρ lam) x₁ i) (y l) (hx i)
        (hy l).term.pos =
      ∑ l, ∑ i : ClassicalIdx B, bracket₂ (classicalSlot ρ lam i).L (y l).L
          (classicalSlot_ok ρ lam i).term.pos (hy l).term.pos
            ⊗ₜ[ℂ] ((classicalSlot ρ lam i).coeff ρ * (y l).coeff ρ) +
        (2 : ℂ)⁻¹ • ∑ i, ∑ l, crossTerm ρ (x₁ i) (y l) (h₁ i).term.pos (hy l).term.pos := by
    rw [Fintype.sum_sum_type, smul_add]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (congrArg ((2 : ℂ)⁻¹ • ·) (hlow i l)).trans ?_
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  rw [hsum, add_sub_right_comm, ← Finset.sum_sub_distrib]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun l _ =>
      sum_classicalSlot ρ lam (hy l))
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun l _ =>
      hhigh i l))

end

/-- Changing a coupling that extends the classical action by a family of level at least `M` changes
`eta` by the linear operator `dSeries₀`, up to level `M + 1`. -/
theorem eta_family_step :
  ∀ {S : Type} [Ring S] [Algebra ℂ S] (P : Parameters S) (B k : ℕ) (J : Type)
    (ρ : CoeffSystem P B k J) (lam : ℂ) (M : ℕ), 3 ≤ M →
    ∀ (s : Finset J) (F X : J → USeries), ρ.one ∈ s → (F ρ.one - baseSeries lam).Typed 3 3 →
    (∀ j ∈ s, j ≠ ρ.one → (F j).Typed (3 + ρ.sh j) 3) →
    (∀ j ∈ s, (X j).Typed (3 + ρ.sh j) M) →
    ∃ (s' : Finset J) (Z : J → USeries), (∀ j ∈ s', (Z j).Typed (4 + ρ.sh j) (M + 1)) ∧
      ∀ (K : ℕ) (g g' : (doubledPairing (glSuper K)).SpaceAt P (3 + 0)),
        g.val = phys K S (∑ j ∈ s, ρ.trunc j (F j)) →
        g'.val = phys K S (∑ j ∈ s, ρ.trunc j (F j + X j)) →
        ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
          P g').val =
        ((doubledPairing (glSuper K)).eta bcov_dim_pos (doubledPairing_compatible (glSuper K))
          P g).val +
          phys K S (∑ j ∈ s, ρ.trunc j (dSeries₀ lam (X j)) + ∑ j ∈ s', ρ.trunc j (Z j)) := by
  intro S _ _ P B k J ρ lam M hM s F X h1 hF hF' hX
  -- the part of the coupling beyond the classical action
  let F' : J → USeries := fun j => if j = ρ.one then F ρ.one - baseSeries lam else F j
  have hF3 : ∀ j ∈ s, (F' j).Typed (3 + ρ.sh j) 3 := by
    intro j hj
    by_cases h : j = ρ.one
    · subst h
      rw [show F' ρ.one = F ρ.one - baseSeries lam from ite_eq_left rfl, ρ.sh_one, add_zero]
      exact hF
    · rw [show F' j = F j from ite_eq_right h]
      exact hF' j hj h
  obtain ⟨ι₁, _, x₁, hx₁, hΦ₁⟩ := exists_family ρ s F' hF3 fun j hj =>
    (hF3 j hj).eq_zero (by norm_num)
  obtain ⟨ιX, _, y, hy, hΦ₂⟩ := exists_family ρ s X hX fun j hj => (hX j hj).eq_zero (by omega)
  let x : ClassicalIdx B ⊕ ι₁ → Slot J := Sum.elim (classicalSlot ρ lam) x₁
  have hx : ∀ i, (x i).Ok ρ 3 0 :=
    Sum.rec (classicalSlot_ok ρ lam) fun i => (hx₁ i).mono ρ (Nat.zero_le 3)
  have hx' : ∀ i, (x i).LevelCond :=
    Sum.rec (classicalSlot_levelCond ρ lam) fun i => Or.inr (Or.inr (hx₁ i).term.level)
  have hxy : ∀ i, (Sum.elim x y i).Ok ρ 3 0 := Sum.rec hx fun l => (hy l).mono ρ (Nat.zero_le M)
  have hFsum : ∑ j ∈ s, ρ.trunc j (F j) = ∑ i, monoIn (x i).L ⊗ₜ[ℂ] (x i).coeff ρ := by
    have h2 : ∀ j ∈ s, ρ.trunc j (F j) =
        (if j = ρ.one then ρ.trunc ρ.one (baseSeries lam) else 0) + ρ.trunc j (F' j) := by
      intro j _
      by_cases h : j = ρ.one
      · subst h
        rw [ite_eq_left rfl, show F' ρ.one = F ρ.one - baseSeries lam from ite_eq_left rfl,
          ρ.trunc_sub, add_sub_cancel]
      · rw [ite_eq_right h, zero_add, show F' j = F j from ite_eq_right h]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' s ρ.one,
      ite_eq_left h1, trunc_baseSeries, sum_trunc_eq_of_family ρ hΦ₁, Fintype.sum_sum_type]
    rfl
  have hXsum : ∑ j ∈ s, ρ.trunc j (F j + X j) =
      ∑ i, monoIn (Sum.elim x y i).L ⊗ₜ[ℂ] (Sum.elim x y i).coeff ρ := by
    rw [Finset.sum_congr rfl fun j _ => ρ.trunc_add j (F j) (X j), Finset.sum_add_distrib, hFsum,
      sum_trunc_eq_of_family ρ hΦ₂]
    exact (Fintype.sum_sum_type fun i =>
      monoIn (Sum.elim x y i).L ⊗ₜ[ℂ] (Sum.elim x y i).coeff ρ).symm
  have hdX : ∑ j ∈ s, ρ.trunc j (dSeries₀ lam (X j)) =
      ∑ l, (y l).z • stepMap ρ lam (y l).a (y l).b (y l).j (monoIn (y l).L) :=
    (Finset.sum_congr rfl fun j _ => trunc_dSeries₀ ρ lam j (X j)).trans
      (hΦ₂ (stepMap ρ lam))
  have hstep : etaSum ρ (Sum.elim x y) (fun i => (hxy i).term.pos) -
      etaSum ρ x (fun i => (hx i).term.pos) - ∑ j ∈ s, ρ.trunc j (dSeries₀ lam (X j)) ∈
        ρ.typed 4 (M + 1) := by
    rw [hdX]
    have h2 := Submodule.add_mem _
      (etaSum_add ρ hM x y hx hx' hy fun i => (hxy i).term.pos)
      (sum_crossTerm ρ lam x₁ y hx₁ hy fun i => (hx i).term.pos)
    rwa [sub_add_sub_cancel] at h2
  obtain ⟨s', Z, hZ, hz⟩ := ρ.exists_trunc hstep
  refine ⟨s', Z, hZ, fun K g g' hg hg' => ?_⟩
  rw [eta_eq_etaSum ρ x hx K g (hg.trans (congrArg _ hFsum)),
    eta_eq_etaSum ρ (Sum.elim x y) hxy K g' (hg'.trans (congrArg _ hXsum)), ← map_add, ← hz]
  congr 1
  abel

end BCOV
end

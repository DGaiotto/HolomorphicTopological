module

public import HTProof.Fields.LetterWeights
public import BCOV.SuperDerivations
public import BCOV.TraceWords

/-!
# Test fields for products of traces

Let `σ` be a permutation of `p ≤ K` elements. The matrix units `E_{r, σ r}` in the first block of `gl(K|K)` are the test fields of `σ`
(`testTuple`). Products of traces are distinguished by their derivatives in these components of `A`.

* `extractTensor` is the `p`-fold derivative of a functional in components of `A`, at `A = 0`.
* `cyclesOf σ` is the list of the cycles of `σ`, and `permTraceAlg K p σ q` is the product of the traces along these cycles.
* `evenTestProj` sets to zero all components of `A` other than the test fields.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing hiding blockSign
open HTProof.Pairing.Operator TracedSuperAlg
open scoped Classical

/-! ### Closed fields, and derivatives in the open field -/

section OpenClosedPolarization

/-- The polynomials in the closed fields. -/
abbrev ClosedAlg := Alg (bcovOdd (glSuper 0)) 3

/-- The polynomials in the closed fields as functionals for `gl(K|K)`. -/
def closedEmbed (K : ℕ) : ClosedAlg →ₐ[ℂ] Alg (bcovOdd (glSuper K)) 3 :=
  Operator.lift (bcovOdd (glSuper 0))
    (fun i p =>
      match i with
      | .closed I k => jet (bcovOdd (glSuper K)) (.closed I k) p
      | .openF a => (glSuper_zero_index_empty a).elim)
    (by
      intro i j p q
      cases i with
      | openF a => exact (glSuper_zero_index_empty a).elim
      | closed I k =>
        cases j with
        | openF b => exact (glSuper_zero_index_empty b).elim
        | closed J l => exact commute (bcovOdd (glSuper K)) (.closed I k) (.closed J l) p q)

/-- The homomorphism which sets the open field to zero. -/
def evalOpenZero (K : ℕ) : Alg (bcovOdd (glSuper K)) 3 →ₐ[ℂ] ClosedAlg :=
  Operator.lift (bcovOdd (glSuper K))
    (fun i p =>
      match i with
      | .closed I k => jet (bcovOdd (glSuper 0)) (.closed I k) p
      | .openF _ => 0)
    (by
      intro i j p q
      cases i with
      | closed I k =>
        cases j with
        | closed J l => exact commute (bcovOdd (glSuper 0)) (.closed I k) (.closed J l) p q
        | openF _ => simp
      | openF _ => cases j <;> simp)

theorem evalOpenZero_closedJet (K : ℕ) (I : Finset (Fin 3)) (k : ℕ) (p : Fin 3 → ℕ) :
    evalOpenZero K (jet (bcovOdd (glSuper K)) (.closed I k) p) =
      jet (bcovOdd (glSuper 0)) (.closed I k) p :=
  Operator.lift_jet _ _ _ _ _

theorem evalOpenZero_openJet (K : ℕ) (a : (glSuper K).Index) (p : Fin 3 → ℕ) :
    evalOpenZero K (jet (bcovOdd (glSuper K)) (.openF a) p) = 0 :=
  Operator.lift_jet _ _ _ _ _

/-- The number of open fields: `1` for an open field and `0` for a closed one. -/
def openCount (K : ℕ) : BCOVField (glSuper K) → ℕ
  | .closed _ _ => 0
  | .openF _ => 1

/-- The projection to the terms with a given number of open fields. -/
def openDegProj (K p : ℕ) : Alg (bcovOdd (glSuper K)) 3 →ₗ[ℂ] Alg (bcovOdd (glSuper K)) 3 :=
  gradeProjAlg (bcovOdd (glSuper K)) 3 (fun j => openCount K j.1) p

/-- The derivatives in `p` components of the open field, one after the other. The one with the index `0` acts first. -/
def diffOpenTuple (K : ℕ) : ∀ (p : ℕ),
    (Fin p → (glSuper K).Index) → (Fin p → (Fin 3 → ℕ)) →
    Alg (bcovOdd (glSuper K)) 3 →ₗ[ℂ] Alg (bcovOdd (glSuper K)) 3
  | 0, _, _ => LinearMap.id
  | p + 1, a, q =>
    (diffOpenTuple K p (fun r => a r.succ) (fun r => q r.succ)).comp
      (diffJet (bcovOdd (glSuper K)) 3 (.openF (a 0)) (q 0))

/-- **The** `p`**-fold derivative in the open field at** `A = 0`. -/
def extractTensor (K p : ℕ) (q : Fin p → (Fin 3 → ℕ))
    (x : Alg (bcovOdd (glSuper K)) 3) (a : Fin p → (glSuper K).Index) : ClosedAlg :=
  evalOpenZero K (diffOpenTuple K p a q x)

/-- The multi-indices of the open letters in an element. -/
def openDerivSupport (K : ℕ) (x : Alg (bcovOdd (glSuper K)) 3) : Finset (Fin 3 → ℕ) :=
  ((algToSuperSym (bcovOdd (glSuper K)) 3 x).toFinsupp.support).biUnion fun m =>
    (m.1.support.biUnion fun j =>
      match j.1.1 with | .openF _ => {j.1.2} | .closed _ _ => ∅) ∪
    (m.2.biUnion fun j =>
      match j.1.1 with | .openF _ => {j.1.2} | .closed _ _ => ∅)

theorem diffJet_eq_zero_of_notMem_openDerivSupport (K : ℕ) (x : Alg (bcovOdd (glSuper K)) 3)
    (a : (glSuper K).Index) (q : Fin 3 → ℕ) (hq : q ∉ openDerivSupport K x) :
    diffJet (bcovOdd (glSuper K)) 3 (.openF a) q x = 0 := by
  have hmono : ∀ m ∈ (algToSuperSym (bcovOdd (glSuper K)) 3 x).toFinsupp.support,
      diffJet (bcovOdd (glSuper K)) 3 (.openF a) q (monoToAlg (bcovOdd (glSuper K)) 3 m) = 0 := by
    intro ⟨e, s⟩ hm
    have he_not : ∀ j ∈ e.support, ¬(j.1.1 = .openF a ∧ j.1.2 = q) := by
      rintro j hj ⟨h1, h2⟩
      apply hq
      unfold openDerivSupport
      rw [Finset.mem_biUnion]
      refine ⟨(e, s), hm, Finset.mem_union_left _ ?_⟩
      rw [Finset.mem_biUnion]
      exact ⟨j, hj, by rw [h1, h2]; simp⟩
    have hs_not : ∀ j ∈ s, ¬(j.1.1 = .openF a ∧ j.1.2 = q) := by
      rintro j hj ⟨h1, h2⟩
      apply hq
      unfold openDerivSupport
      rw [Finset.mem_biUnion]
      refine ⟨(e, s), hm, Finset.mem_union_right _ ?_⟩
      rw [Finset.mem_biUnion]
      exact ⟨j, hj, by rw [h1, h2]; simp⟩
    let _ := evenJetLinearOrder (bcovOdd (glSuper K)) 3
    let _ := oddJetLinearOrder (bcovOdd (glSuper K)) 3
    have hpow0 : ∀ (j : EvenJet (bcovOdd (glSuper K)) 3) (n : ℕ),
        ¬(j.1.1 = .openF a ∧ j.1.2 = q) →
        diffJet (bcovOdd (glSuper K)) 3 (.openF a) q (jet (bcovOdd (glSuper K)) j.1.1 j.1.2 ^ n) = 0 := by
      intro j n hne
      induction n with
      | zero => rw [pow_zero]; exact diffJet_one _ _
      | succ n ih =>
        rw [pow_succ, diffJet_mul, ih, diffJet_jet]
        simp [hne]
    have hev0 : ∀ L : List (EvenJet (bcovOdd (glSuper K)) 3),
        (∀ j ∈ L, ¬(j.1.1 = .openF a ∧ j.1.2 = q)) →
        diffJet (bcovOdd (glSuper K)) 3 (.openF a) q
          ((L.map fun j => jet (bcovOdd (glSuper K)) j.1.1 j.1.2 ^ e j).prod) = 0 := by
      intro L hL
      induction L with
      | nil => exact diffJet_one _ _
      | cons b l ih =>
        rw [List.map_cons, List.prod_cons, diffJet_mul,
          hpow0 b (e b) (hL b List.mem_cons_self),
          ih (fun j hj => hL j (List.mem_cons_of_mem _ hj))]
        simp
    have hodd0 : ∀ L : List (OddJet (bcovOdd (glSuper K)) 3),
        (∀ j ∈ L, ¬(j.1.1 = .openF a ∧ j.1.2 = q)) →
        diffJet (bcovOdd (glSuper K)) 3 (.openF a) q
          ((L.map fun j => jet (bcovOdd (glSuper K)) j.1.1 j.1.2).prod) = 0 := by
      intro L hL
      induction L with
      | nil => exact diffJet_one _ _
      | cons b l ih =>
        have hne := hL b List.mem_cons_self
        rw [List.map_cons, List.prod_cons, diffJet_mul, diffJet_jet,
          ih (fun j hj => hL j (List.mem_cons_of_mem _ hj))]
        simp [hne]
    unfold monoToAlg evenAlgProd
    rw [diffJet_mul,
      hev0 _ (fun j hj => he_not j ((Finset.mem_sort _).mp hj)),
      hodd0 _ (fun j hj => hs_not j ((Finset.mem_sort _).mp hj))]
    simp
  have hx_sum : x = ∑ m ∈ (algToSuperSym (bcovOdd (glSuper K)) 3 x).toFinsupp.support,
      ((algToSuperSym (bcovOdd (glSuper K)) 3 x).toFinsupp m) •
        monoToAlg (bcovOdd (glSuper K)) 3 m := by
    have hinv := (superSymToAlg_algToSuperSym (bcovOdd (glSuper K)) 3 x).symm
    simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
  conv_lhs => rw [hx_sum]
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm => by rw [map_smul, hmono m hm, smul_zero]

end OpenClosedPolarization

section PermutationTraces

/-! ### Cycles of a permutation -/

theorem orbitLen_exists {p : ℕ} (σ : Equiv.Perm (Fin p)) (x : Fin p) :
    ∃ k : ℕ, 0 < k ∧ (σ ^ k) x = x := by
  refine ⟨Fintype.card (Equiv.Perm (Fin p)), Fintype.card_pos, ?_⟩
  rw [pow_card_eq_one]; rfl

/-- The length of the cycle of `x` under `σ`. -/
def orbitLen {p : ℕ} (σ : Equiv.Perm (Fin p)) (x : Fin p) : ℕ :=
  Nat.find (orbitLen_exists σ x)

theorem orbitLen_pos {p : ℕ} (σ : Equiv.Perm (Fin p)) (x : Fin p) : 0 < orbitLen σ x :=
  (Nat.find_spec (orbitLen_exists σ x)).1

theorem orbitLen_pow_apply {p : ℕ} (σ : Equiv.Perm (Fin p)) (x : Fin p) :
    (σ ^ orbitLen σ x) x = x :=
  (Nat.find_spec (orbitLen_exists σ x)).2

theorem orbitLen_min {p : ℕ} (σ : Equiv.Perm (Fin p)) (x : Fin p) {k : ℕ}
    (hk0 : 0 < k) (hk : k < orbitLen σ x) : (σ ^ k) x ≠ x := by
  intro h
  exact Nat.find_min (orbitLen_exists σ x) hk ⟨hk0, h⟩

/-- The cycle `[x, σ x, …]` of `x`. -/
def orbitCycle {p : ℕ} (σ : Equiv.Perm (Fin p)) (x : Fin p) : List (Fin p) :=
  (List.range (orbitLen σ x)).map fun t => (σ ^ t) x

theorem orbitCycle_length {p : ℕ} (σ : Equiv.Perm (Fin p)) (x : Fin p) :
    (orbitCycle σ x).length = orbitLen σ x := by
  simp [orbitCycle]

theorem orbitCycle_ne_nil {p : ℕ} (σ : Equiv.Perm (Fin p)) (x : Fin p) :
    orbitCycle σ x ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [orbitCycle_length, List.length_nil] at hlen
  have hpos := orbitLen_pos σ x
  omega

theorem mem_orbitCycle_self {p : ℕ} (σ : Equiv.Perm (Fin p)) (x : Fin p) :
    x ∈ orbitCycle σ x := by
  unfold orbitCycle
  rw [List.mem_map]
  exact ⟨0, List.mem_range.mpr (orbitLen_pos σ x), by simp⟩

theorem orbitCycle_nodup {p : ℕ} (σ : Equiv.Perm (Fin p)) (x : Fin p) :
    (orbitCycle σ x).Nodup := by
  unfold orbitCycle
  rw [List.nodup_map_iff_inj_on (List.nodup_range)]
  intro t₁ ht₁ t₂ ht₂ h
  rw [List.mem_range] at ht₁ ht₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (σ ^ (t₂ - t₁)) x = x := by
      have h1 : (σ ^ t₁) ((σ ^ (t₂ - t₁)) x) = (σ ^ t₁) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact h.symm
      exact (σ ^ t₁).injective h1
    exact orbitLen_min σ x (by omega) (by omega) hpow
  · have hpow : (σ ^ (t₁ - t₂)) x = x := by
      have h1 : (σ ^ t₂) ((σ ^ (t₁ - t₂)) x) = (σ ^ t₂) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        exact h
      exact (σ ^ t₂).injective h1
    exact orbitLen_min σ x (by omega) (by omega) hpow

theorem orbitCycle_mem_iff_apply {p : ℕ} (σ : Equiv.Perm (Fin p)) (x y : Fin p) :
    y ∈ orbitCycle σ x ↔ σ y ∈ orbitCycle σ x := by
  constructor
  · intro hy
    unfold orbitCycle at hy ⊢
    rw [List.mem_map] at hy ⊢
    rcases hy with ⟨t, ht, rfl⟩
    rw [List.mem_range] at ht
    by_cases hlast : t + 1 = orbitLen σ x
    · refine ⟨0, List.mem_range.mpr (orbitLen_pos σ x), ?_⟩
      change x = (σ * σ ^ t) x
      rw [← pow_succ', hlast, orbitLen_pow_apply]
    · refine ⟨t + 1, List.mem_range.mpr (by omega), ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply]
  · intro hsy
    unfold orbitCycle at hsy ⊢
    rw [List.mem_map] at hsy ⊢
    rcases hsy with ⟨t, ht, heq⟩
    rw [List.mem_range] at ht
    cases t with
    | zero =>
      refine ⟨orbitLen σ x - 1, List.mem_range.mpr (by have := orbitLen_pos σ x; omega), ?_⟩
      apply σ.injective
      change (σ * σ ^ (orbitLen σ x - 1)) x = σ y
      rw [← pow_succ', Nat.sub_add_cancel (orbitLen_pos σ x), orbitLen_pow_apply]
      simpa using heq
    | succ t =>
      refine ⟨t, List.mem_range.mpr (by omega), ?_⟩
      apply σ.injective
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      exact heq

theorem orbitCycle_getElem {p : ℕ} (σ : Equiv.Perm (Fin p)) (x : Fin p)
    (t : ℕ) (ht : t < (orbitCycle σ x).length) :
    (orbitCycle σ x)[t] = (σ ^ t) x := by
  simp [orbitCycle]

/-- The list of the cycles in an invariant subset, by recursion. -/
def cyclesOfAux {p : ℕ} (σ : Equiv.Perm (Fin p)) (s : Finset (Fin p)) : List (List (Fin p)) :=
  if h : s.Nonempty then
    let x := s.min' h
    let c := orbitCycle σ x
    c :: cyclesOfAux σ (s \ c.toFinset)
  else []
termination_by s.card
decreasing_by
  have hx : s.min' h ∈ s := Finset.min'_mem s h
  have hxc : s.min' h ∈ (orbitCycle σ (s.min' h)).toFinset :=
    List.mem_toFinset.mpr (mem_orbitCycle_self σ _)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset, fun heq => by
      have hmem : s.min' h ∈ s \ (orbitCycle σ (s.min' h)).toFinset := by rw [heq]; exact hx
      exact (Finset.mem_sdiff.mp hmem).2 hxc⟩)

/-- The list of the cycles of a permutation. -/
def cyclesOf {p : ℕ} (σ : Equiv.Perm (Fin p)) : List (List (Fin p)) :=
  cyclesOfAux σ Finset.univ

theorem cyclesOfAux_props {p : ℕ} (σ : Equiv.Perm (Fin p)) (s : Finset (Fin p))
    (hinv : ∀ y : Fin p, y ∈ s ↔ σ y ∈ s) :
    (∀ c ∈ cyclesOfAux σ s, ∃ x ∈ s, c = orbitCycle σ x) ∧
    (cyclesOfAux σ s).flatten.Nodup ∧
    (∀ y : Fin p, y ∈ (cyclesOfAux σ s).flatten ↔ y ∈ s) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    unfold cyclesOfAux
    split_ifs with hs
    · let x := s.min' hs
      let c := orbitCycle σ x
      have hx : x ∈ s := Finset.min'_mem s hs
      have hc_sub : ∀ y ∈ c, y ∈ s := by
        intro y hy
        unfold c orbitCycle at hy
        rw [List.mem_map] at hy
        rcases hy with ⟨t, _, rfl⟩
        have hpow_mem : ∀ m : ℕ, (σ ^ m) x ∈ s := fun m => by
          induction m with
          | zero => simpa using hx
          | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hinv _).mp ihm
        exact hpow_mem t
      have hinv' : ∀ y : Fin p, y ∈ s \ c.toFinset ↔ σ y ∈ s \ c.toFinset := by
        intro y
        simp only [Finset.mem_sdiff, List.mem_toFinset]
        rw [hinv y, orbitCycle_mem_iff_apply σ x y]
      have hlt : (s \ c.toFinset).card < k := by
        rw [← hn]
        have hxc : x ∈ c.toFinset := List.mem_toFinset.mpr (mem_orbitCycle_self σ x)
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq => by
            have hmem : x ∈ s \ c.toFinset := by rw [heq]; exact hx
            exact (Finset.mem_sdiff.mp hmem).2 hxc⟩)
      rcases ih _ hlt (s \ c.toFinset) hinv' rfl with ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc''
        · exact ⟨x, hx, rfl⟩
        · rcases h1 c' hc'' with ⟨x', hx', rfl⟩
          exact ⟨x', (Finset.mem_sdiff.mp hx').1, rfl⟩
      · rw [List.flatten_cons, List.nodup_append]
        refine ⟨orbitCycle_nodup σ x, h2, fun y hy1 z hy2 => ?_⟩
        intro heq; subst heq
        have hmem := (h3 y).mp hy2
        exact (Finset.mem_sdiff.mp hmem).2 (List.mem_toFinset.mpr hy1)
      · intro y
        rw [List.flatten_cons, List.mem_append, h3 y, Finset.mem_sdiff, List.mem_toFinset]
        constructor
        · rintro (hyc | ⟨hys, _⟩)
          · exact hc_sub y hyc
          · exact hys
        · intro hys
          by_cases hyc : y ∈ c
          · exact Or.inl hyc
          · exact Or.inr ⟨hys, hyc⟩
    · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hemp
      simp

theorem cyclesOf_spec {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    (∀ c ∈ cyclesOf σ, ∃ x : Fin p, c = orbitCycle σ x) ∧
    (cyclesOf σ).flatten.Nodup ∧
    (∀ y : Fin p, y ∈ (cyclesOf σ).flatten) := by
  rcases cyclesOfAux_props σ Finset.univ (fun _ => by simp) with ⟨h1, h2, h3⟩
  refine ⟨fun c hc => ?_, h2, fun y => (h3 y).mpr (Finset.mem_univ y)⟩
  rcases h1 c hc with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-! ### Products of traces -/

/-- Multi-indices which are different for different elements. -/
def qDist (p : ℕ) (r : Fin p) : Fin 3 → ℕ :=
  Pi.single 0 r.val

theorem qDist_injective (p : ℕ) : Function.Injective (qDist p) := by
  intro r₁ r₂ h
  have h0 := congrFun h 0
  simp only [qDist, Pi.single_eq_same] at h0
  exact Fin.ext h0

/-- **The product of the traces along the cycles of** `σ`, in which the letter `r` is `∂^{q_r} A`. -/
def permTraceAlg (K p : ℕ) (σ : Equiv.Perm (Fin p)) (q : Fin p → (Fin 3 → ℕ)) :
    Alg (bcovOdd (glSuper K)) 3 :=
  ((cyclesOf σ).map fun c => evalTraceAlgFun (glSuper K) (c.map q)).prod

/-- The `p`-fold derivative of such a product, for multi-indices which are all different. -/
def permTensor (K p : ℕ) (σ : Equiv.Perm (Fin p)) (a : Fin p → (glSuper K).Index) : ℂ :=
  constant (bcovOdd (glSuper 0)) 3
    (extractTensor K p (qDist p) (permTraceAlg K p σ (qDist p)) a)

/-! ### The test fields -/

/-- **The test fields** of a permutation `τ`: the matrix units `E_{r, τ r}` in the first block, which are even elements of `gl(K|K)`. -/
def testTuple (K p : ℕ) (hKp : p ≤ K) (τ : Equiv.Perm (Fin p)) (r : Fin p) : (glSuper K).Index :=
  (Sum.inl ⟨r.val, lt_of_lt_of_le r.isLt hKp⟩, Sum.inl ⟨(τ r).val, lt_of_lt_of_le (τ r).isLt hKp⟩)

theorem testTuple_injective (K p : ℕ) (hKp : p ≤ K) (τ : Equiv.Perm (Fin p)) :
    Function.Injective (testTuple K p hKp τ) := by
  intro r₁ r₂ h
  have h1 := congrArg Prod.fst h
  have h2 := Sum.inl.inj h1
  exact Fin.ext (Fin.mk.inj h2)

theorem bcovOdd_testTuple (K p : ℕ) (hKp : p ≤ K) (τ : Equiv.Perm (Fin p)) (r : Fin p) :
    bcovOdd (glSuper K) (.openF (testTuple K p hKp τ r)) = true := by
  simp [bcovOdd, glSuper, glIsOdd, testTuple]

/-- The homomorphism which sets to zero all components of the open field other than the test fields. -/
def evenTestProj (K p : ℕ) (hKp : p ≤ K) (τ : Equiv.Perm (Fin p)) :
    Alg (bcovOdd (glSuper K)) 3 →ₐ[ℂ] Alg (bcovOdd (glSuper K)) 3 :=
  Operator.lift (bcovOdd (glSuper K))
    (fun i q =>
      match i with
      | .closed I k => jet (bcovOdd (glSuper K)) (.closed I k) q
      | .openF a => if ∃ r : Fin p, a = testTuple K p hKp τ r then jet (bcovOdd (glSuper K)) (.openF a) q else 0)
    (by
      intro i j q₁ q₂
      cases i with
      | closed I k =>
        cases j with
        | closed J l => exact commute (bcovOdd (glSuper K)) (.closed I k) (.closed J l) q₁ q₂
        | openF b =>
          dsimp only; split_ifs
          · exact commute (bcovOdd (glSuper K)) (.closed I k) (.openF b) q₁ q₂
          · simp
      | openF a =>
        cases j with
        | closed J l =>
          dsimp only; split_ifs
          · exact commute (bcovOdd (glSuper K)) (.openF a) (.closed J l) q₁ q₂
          · simp
        | openF b =>
          dsimp only; split_ifs
          · exact commute (bcovOdd (glSuper K)) (.openF a) (.openF b) q₁ q₂
          · simp
          · simp
          · simp)

theorem evenTestProj_reflect (K p : ℕ) (hKp : p ≤ K) (τ : Equiv.Perm (Fin p))
    (x : Alg (bcovOdd (glSuper K)) 3) :
    evenTestProj K p hKp τ (reflectFields (bcovOdd (glSuper K)) 3 x) =
      reflectFields (bcovOdd (glSuper K)) 3 (evenTestProj K p hKp τ x) := by
  induction x using Operator.induction (bcovOdd (glSuper K)) with
  | c z => simp only [AlgHom.commutes]
  | j i q =>
    rw [reflect_jet, map_smul]
    cases i with
    | closed I k => simp [evenTestProj, Operator.lift_jet, reflect_jet]
    | openF a =>
      simp only [evenTestProj, Operator.lift_jet]
      split_ifs <;> simp [reflect_jet]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

theorem evenTestProj_diffJet (K p : ℕ) (hKp : p ≤ K) (τ : Equiv.Perm (Fin p))
    (r : Fin p) (q : Fin 3 → ℕ) (x : Alg (bcovOdd (glSuper K)) 3) :
    diffJet (bcovOdd (glSuper K)) 3 (.openF (testTuple K p hKp τ r)) q (evenTestProj K p hKp τ x) =
      evenTestProj K p hKp τ (diffJet (bcovOdd (glSuper K)) 3 (.openF (testTuple K p hKp τ r)) q x) := by
  induction x using Operator.induction (bcovOdd (glSuper K)) with
  | c z => simp only [AlgHom.commutes, diffJet_scalar, map_zero]
  | j i q' =>
    cases i with
    | closed I k => simp [evenTestProj, Operator.lift_jet, diffJet_jet]
    | openF a =>
      simp only [evenTestProj, Operator.lift_jet]
      split_ifs with ha
      · rw [diffJet_jet]; split_ifs <;> simp
      · rw [map_zero, diffJet_jet]
        have hne : ¬((BCOVField.openF a : BCOVField (glSuper K)) =
            BCOVField.openF (testTuple K p hKp τ r) ∧ q' = q) := by
          rintro ⟨h1, _⟩; exact ha ⟨r, BCOVField.openF.inj h1⟩
        simp only [hne, ↓reduceIte, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul a b ha hb =>
    have htw : parityTwist (bcovOdd (glSuper K) (.openF (testTuple K p hKp τ r)))
        (evenTestProj K p hKp τ a) =
        evenTestProj K p hKp τ
          (parityTwist (bcovOdd (glSuper K) (.openF (testTuple K p hKp τ r))) a) := by
      unfold parityTwist; split_ifs
      · exact (evenTestProj_reflect K p hKp τ a).symm
      · rfl
    rw [map_mul, diffJet_mul, diffJet_mul, map_add, map_mul, map_mul, ha, hb, htw]

theorem evalOpenZero_evenTestProj (K p : ℕ) (hKp : p ≤ K) (τ : Equiv.Perm (Fin p))
    (x : Alg (bcovOdd (glSuper K)) 3) :
    evalOpenZero K (evenTestProj K p hKp τ x) = evalOpenZero K x := by
  induction x using Operator.induction (bcovOdd (glSuper K)) with
  | c z => simp only [AlgHom.commutes]
  | j i q =>
    cases i with
    | closed I k => simp [evenTestProj, evalOpenZero, Operator.lift_jet]
    | openF a =>
      simp only [evenTestProj, Operator.lift_jet, evalOpenZero_openJet]
      split_ifs <;> simp [evalOpenZero_openJet]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem evenTestProj_evalMatWordFun (K p : ℕ) (hKp : p ≤ K) (τ : Equiv.Perm (Fin p))
    (L : List (Fin 3 → ℕ)) (hL : L ≠ []) (i j : GlIdx K) :
    evenTestProj K p hKp τ (evalMatWordFun (glSuper K) L (i, j)) =
      if hi : ∃ x : Fin p, i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩ then
        let x := hi.choose
        if j = Sum.inl ⟨((τ ^ L.length) x).val, lt_of_lt_of_le ((τ ^ L.length) x).isLt hKp⟩ then
          ((List.finRange L.length).map fun t =>
            jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp τ ((τ ^ t.val) x))) (L[t])).prod
        else 0
      else 0 := by
  induction L generalizing i j with
  | nil => exact (hL rfl).elim
  | cons q rest ih =>
    cases rest with
    | nil =>
      simp only [evalMatWordFun, evenTestProj, Operator.lift_jet, List.length_singleton, pow_one]
      by_cases hi : ∃ x : Fin p, i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩
      · simp only [hi, ↓reduceDIte]
        let x := hi.choose
        have hx : i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩ := hi.choose_spec
        by_cases hj : j = Sum.inl ⟨(τ x).val, lt_of_lt_of_le (τ x).isLt hKp⟩
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
          simp only [List.finRange_succ, List.finRange_zero,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq]
          have hp_eq : ((i, j) : (glSuper K).Index) = testTuple K p hKp τ x := Prod.ext hx hj
          split_ifs with hex
          · exact congrArg (fun a : (glSuper K).Index => jet (bcovOdd (glSuper K)) (.openF a) q) hp_eq
          · exact (hex ⟨x, hp_eq⟩).elim
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
          split_ifs with hex
          · exfalso
            rcases hex with ⟨r, hr⟩
            have h1 := congrArg Prod.fst hr
            dsimp only [testTuple] at h1
            rw [hx] at h1
            have hrx : x = r := Fin.ext (Fin.mk.inj (Sum.inl.inj h1))
            subst hrx
            exact hj (congrArg Prod.snd hr)
          · rfl
      · simp only [hi, ↓reduceDIte]
        split_ifs with hex
        · exfalso; rcases hex with ⟨r, hr⟩; exact hi ⟨r, congrArg Prod.fst hr⟩
        · rfl
    | cons q' tail =>
      simp only [evalMatWordFun, matMul_glSuper_apply, map_sum]
      have hterm : ∀ k : GlIdx K,
          evenTestProj K p hKp τ
            (matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q) *
              evalMatWordFun (glSuper K) (q' :: tail) (k, j)) =
          if hi : ∃ x : Fin p, i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩ then
            if k = Sum.inl ⟨(τ hi.choose).val, lt_of_lt_of_le (τ hi.choose).isLt hKp⟩ then
              if j = Sum.inl ⟨((τ ^ (q :: q' :: tail).length) hi.choose).val,
                  lt_of_lt_of_le ((τ ^ (q :: q' :: tail).length) hi.choose).isLt hKp⟩ then
                ((List.finRange (q :: q' :: tail).length).map fun t =>
                  jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp τ ((τ ^ t.val) hi.choose)))
                    ((q :: q' :: tail)[t])).prod
              else 0
            else 0
          else 0 := by
        intro k
        rw [map_mul]
        have hact_proj : evenTestProj K p hKp τ
            (matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q)) =
            if hi : ∃ x : Fin p, i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩ then
              if k = Sum.inl ⟨(τ hi.choose).val, lt_of_lt_of_le (τ hi.choose).isLt hKp⟩ then
                matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q)
              else 0
            else 0 := by
          have hraw : evenTestProj K p hKp τ (jet (bcovOdd (glSuper K)) (.openF (i, k)) q) =
              if hi : ∃ x : Fin p, i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩ then
                if k = Sum.inl ⟨(τ hi.choose).val, lt_of_lt_of_le (τ hi.choose).isLt hKp⟩ then
                  jet (bcovOdd (glSuper K)) (.openF (i, k)) q
                else 0
              else 0 := by
            simp only [evenTestProj, Operator.lift_jet]
            by_cases hi : ∃ x : Fin p, i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩
            · simp only [hi, ↓reduceDIte]
              have hx := hi.choose_spec
              by_cases hk : k = Sum.inl ⟨(τ hi.choose).val, lt_of_lt_of_le (τ hi.choose).isLt hKp⟩
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
                split_ifs with hex
                · rfl
                · exact (hex ⟨hi.choose, Prod.ext hx hk⟩).elim
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
                split_ifs with hex
                · exfalso
                  rcases hex with ⟨r, hr⟩
                  have h1 := congrArg Prod.fst hr
                  dsimp only [testTuple] at h1
                  rw [hx] at h1
                  have hrx : hi.choose = r := Fin.ext (Fin.mk.inj (Sum.inl.inj h1))
                  subst hrx
                  exact hk (congrArg Prod.snd hr)
                · rfl
            · simp only [hi, ↓reduceDIte]
              split_ifs with hex
              · exfalso; rcases hex with ⟨r, hr⟩; exact hi ⟨r, congrArg Prod.fst hr⟩
              · rfl
          unfold matAct
          by_cases hodd : (glSuper K).isOdd ((k, j) : (glSuper K).Index) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hodd), evenTestProj_reflect, hraw]
            split_ifs <;> simp
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hodd)]
            exact hraw
        rw [hact_proj]
        by_cases hi : ∃ x : Fin p, i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩
        · simp only [hi, ↓reduceDIte]
          let x := hi.choose
          have hx : i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩ := hi.choose_spec
          by_cases hk : k = Sum.inl ⟨(τ x).val, lt_of_lt_of_le (τ x).isLt hKp⟩
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), ite_eq_left_of_eq_true _ _ (eq_true hk)]
            have hk_ex : ∃ y : Fin p, k = Sum.inl ⟨y.val, lt_of_lt_of_le y.isLt hKp⟩ := ⟨τ x, hk⟩
            have hy : hk_ex.choose = τ x :=
              Fin.ext (Fin.mk.inj (Sum.inl.inj (hk.symm.trans hk_ex.choose_spec))).symm
            have hpow_eq : (τ ^ (q' :: tail).length) hk_ex.choose =
                (τ ^ (q :: q' :: tail).length) x := by
              rw [hy]
              conv_rhs => rw [List.length_cons, pow_succ, Equiv.Perm.mul_apply]
            have h_ih := ih (List.cons_ne_nil _ _) k j
            simp only [hk_ex, ↓reduceDIte] at h_ih
            rw [hpow_eq] at h_ih
            rw [h_ih]
            by_cases hj : j = Sum.inl ⟨((τ ^ (q :: q' :: tail).length) x).val,
                lt_of_lt_of_le ((τ ^ (q :: q' :: tail).length) x).isLt hKp⟩
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), ite_eq_left_of_eq_true _ _ (eq_true hj)]
              -- Both `k` and `j` are `Sum.inl _`, so `glIsOdd (k, j) = false` and `matAct = id`.
              have hact_id : matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q) =
                  jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp τ x)) q := by
                have hkj_even : (glSuper K).isOdd ((k, j) : (glSuper K).Index) = false := by
                  rw [hk, hj]; rfl
                unfold matAct
                simp only [hkj_even, Bool.false_eq_true, ↓reduceIte]
                exact congrArg (fun a : (glSuper K).Index => jet (bcovOdd (glSuper K)) (.openF a) q)
                  (Prod.ext hx hk)
              rw [hact_id, ← List.prod_cons]
              congr 1
              apply List.ext_getElem
              · simp
              · intro t ht1 ht2
                cases t with
                | zero => simp [x]
                | succ t' =>
                  simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange,
                    Fin.val_cast, hy, x, pow_succ, Equiv.Perm.mul_apply]
                  rfl
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ite_eq_right_of_eq_false _ _ (eq_false hj), mul_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), ite_eq_right_of_eq_false _ _ (eq_false hk), zero_mul]
        · simp only [hi, ↓reduceDIte, zero_mul]
      simp_rw [hterm]
      by_cases hi : ∃ x : Fin p, i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      · simp only [hi, ↓reduceDIte, Finset.sum_const_zero]

theorem diffOpenTuple_eq_zero_of_exists_diffJet_zero (K : ℕ) : ∀ (n : ℕ)
    (a : Fin n → (glSuper K).Index) (q : Fin n → (Fin 3 → ℕ))
    (x : Alg (bcovOdd (glSuper K)) 3) (r : Fin n),
    diffJet (bcovOdd (glSuper K)) 3 (.openF (a r)) (q r) x = 0 →
    diffOpenTuple K n a q x = 0
  | 0, _, _, _, r, _ => Fin.elim0 r
  | n + 1, a, q, x, r, hr => by
    cases r using Fin.cases with
    | zero =>
      simp only [diffOpenTuple, LinearMap.comp_apply, hr, map_zero]
    | succ r' =>
      simp only [diffOpenTuple, LinearMap.comp_apply]
      apply diffOpenTuple_eq_zero_of_exists_diffJet_zero K n (fun s => a s.succ) (fun s => q s.succ) _ r'
      rw [diffJet_comm_super, hr, map_zero, smul_zero]

end PermutationTraces

end BCOV
end

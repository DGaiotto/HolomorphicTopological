module

public import BCOV.MultiTrace

/-!
# Coefficients of a multi-trace monomial

At rank `K` a multi-trace monomial is a linear combination of ordered products of its letters, with
one term for each labelling of the letters, and its coefficients do not depend on the derivative
indices. To prove this, a monomial is written as a nested sum over the labels of its letters, one
letter at a time. The product of two such sums is a sum of the same kind for the concatenated list
of letters. An entry of a matrix word is a signed sum over the paths from its row to its column
index, and a supertrace is a signed sum over closed paths.

The parity of fields acts on a monomial by the parity of its ghost number, so its coefficients can
be taken to vanish on the labellings of the other parity (`exists_isCoeff`). When the derivative
indices are distinct, the ordered products of different labellings are linearly independent, so
coefficients are unique (`orderedProduct_coeff_unique`).

`monoCoeff` are coefficients of a monomial in its own order of letters, chosen once and for all.
They write its local functional at rank `K` as a combination of words
(`IsMonoCoeff.evalUnivIn_monoIn`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Nested sums over labels -/

section Expand

variable {K : ℕ}

/-- The sum of the ordered products of a list of letters over all labels of the given kinds, with
coefficients `C`. -/
private def expand (K : ℕ) : List (Kind × DIdx) → (List (BCOVField (glSuper K)) → ℂ) →
    Alg (bcovOdd (glSuper K)) 3
  | [], C => C [] • 1
  | x :: w, C => ∑ a ∈ labelSet K x.1,
      jet (bcovOdd (glSuper K)) a x.2 * expand K w fun s => C (a :: s)

private theorem expand_smul (w : List (Kind × DIdx)) (c : ℂ)
    (C : List (BCOVField (glSuper K)) → ℂ) :
    expand K w (fun s => c * C s) = c • expand K w C := by
  induction w generalizing C with
  | nil => simp only [expand, mul_smul]
  | cons x w ih =>
    simp only [expand, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [ih, mul_smul_comm]

private theorem expand_zero (w : List (Kind × DIdx)) :
    expand K w (fun _ => 0) = 0 := by
  simpa using expand_smul (K := K) w 0 fun _ => 0

private theorem expand_sum (w : List (Kind × DIdx)) {β : Type} (S : Finset β)
    (C : β → List (BCOVField (glSuper K)) → ℂ) :
    expand K w (fun s => ∑ i ∈ S, C i s) = ∑ i ∈ S, expand K w (C i) := by
  induction w generalizing C with
  | nil => simp only [expand, Finset.sum_smul]
  | cons x w ih =>
    simp only [expand]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by rw [ih, Finset.mul_sum]

/-- The product of two nested sums is the nested sum for the concatenated list of letters. -/
private theorem expand_mul (v w : List (Kind × DIdx)) (C D : List (BCOVField (glSuper K)) → ℂ) :
    expand K v C * expand K w D =
      expand K (v ++ w) fun s => C (s.take v.length) * D (s.drop v.length) := by
  induction v generalizing C with
  | nil => simp [expand, expand_smul]
  | cons x v ih =>
    simp only [expand, List.cons_append, List.length_cons, List.take_succ_cons,
      List.drop_succ_cons, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc, ih]

/-- A nested sum over labels is a sum over labellings. -/
private theorem expand_ofFn {l : ℕ} (κ : Fin l → Kind) (q : Fin l → DIdx)
    (C : List (BCOVField (glSuper K)) → ℂ) :
    expand K (List.ofFn fun i => (κ i, q i)) C =
      ∑ a ∈ labellings K κ, C (List.ofFn a) •
        orderedProduct fun i => jet (bcovOdd (glSuper K)) (a i) (q i) := by
  induction l generalizing C with
  | zero =>
    have h : labellings K κ = {Fin.elim0} := by
      ext f
      simp only [labellings, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
    rw [h, Finset.sum_singleton]
    simp [expand, orderedProduct]
  | succ l ih =>
    rw [List.ofFn_succ, expand]
    simp only [ih, Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p => Fin.cons p.1 p.2) (fun a => (a 0, fun i => a i.succ))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_product, labellings, Fintype.mem_piFinset] at h ⊢
      exact Fin.cases h.1 h.2
    · intro a h
      simp only [Finset.mem_product, labellings, Fintype.mem_piFinset] at h ⊢
      exact ⟨h 0, fun i => h i.succ⟩
    · intro p _
      rfl
    · intro a _
      exact Fin.cons_self_tail a
    · rintro ⟨a, b⟩ _
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, orderedProduct, mul_smul_comm]

/-! ### Matrix words and supertraces -/

/-- The coefficient of a sequence of open letters in the entry `(i, j)` of a matrix word. It is a
sign if the labels form a path from `i` to `j`, and zero otherwise. -/
private def pathCoeff (K : ℕ) : GlIdx K → GlIdx K → List (BCOVField (glSuper K)) → ℂ
  | i, j, [] => if i = j then 1 else 0
  | i, j, .openF a :: s => if a.1 = i then
      (if glIsOdd K (a.2, j) = true then fieldSign (bcovOdd (glSuper K)) (.openF a) else 1) *
        pathCoeff K a.2 j s else 0
  | _, _, .closed _ _ :: _ => 0

private theorem sum_labelSet_none {M : Type} [AddCommMonoid M]
    (f : BCOVField (glSuper K) → M) :
    ∑ a ∈ labelSet K none, f a = ∑ x : GlIdx K, ∑ y : GlIdx K, f (.openF (x, y)) := by
  rw [labelSet, Finset.sum_image fun a _ b _ h => BCOVField.openF.inj h]
  exact Fintype.sum_prod_type _

/-- Splitting off the first letter of a path. -/
private theorem expand_pathCoeff_cons (p : DIdx) (w : List (Kind × DIdx)) (i j : GlIdx K) :
    expand K ((none, p) :: w) (pathCoeff K i j) =
      ∑ y : GlIdx K, matAct (glSuper K) (y, j) (jet (bcovOdd (glSuper K)) (.openF (i, y)) p) *
        expand K w (pathCoeff K y j) := by
  rw [expand, sum_labelSet_none, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun y _ => ?_
    have h : (fun s => pathCoeff K i j (.openF (i, y) :: s)) = fun s =>
        (if glIsOdd K (y, j) = true then fieldSign (bcovOdd (glSuper K)) (.openF (i, y)) else 1) *
          pathCoeff K y j s := by
      funext s
      simp [pathCoeff]
    rw [h, expand_smul, mul_smul_comm, ← smul_mul_assoc]
    congr 1
    unfold matAct
    change _ = if glIsOdd K (y, j) = true then _ else _
    split_ifs
    · rw [reflect_jet]
    · rw [one_smul]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    have h : (fun s => pathCoeff K i j (.openF (x, y) :: s)) = fun _ => 0 := by
      funext s
      simp [pathCoeff, hx]
    rw [h, expand_zero, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The entries of a nonempty matrix word are signed sums over paths. -/
private theorem evalMatWordFun_expand (p : DIdx) (w : List DIdx) (i j : GlIdx K) :
    evalMatWordFun (glSuper K) (p :: w) (i, j) =
      expand K ((p :: w).map fun q => (none, q)) (pathCoeff K i j) := by
  induction w generalizing p i with
  | nil =>
    rw [List.map_cons, List.map_nil, expand_pathCoeff_cons, Finset.sum_eq_single j]
    · have h : matAct (glSuper K) (j, j) (jet (bcovOdd (glSuper K)) (.openF (i, j)) p) =
          jet (bcovOdd (glSuper K)) (.openF (i, j)) p := by
        unfold matAct
        change (if glIsOdd K (j, j) = true then _ else _) = _
        simp [glIsOdd]
      rw [h]
      simp [expand, pathCoeff, evalMatWordFun]
    · intro y _ hy
      simp [expand, pathCoeff, hy]
    · exact fun h => (h (Finset.mem_univ _)).elim
  | cons r w ih =>
    rw [List.map_cons, expand_pathCoeff_cons]
    change matMul (glSuper K) (fun a => jet (bcovOdd (glSuper K)) (.openF a) p)
      (evalMatWordFun (glSuper K) (r :: w)) (i, j) = _
    rw [matMul_glSuper_apply]
    exact Finset.sum_congr rfl fun y _ => by rw [ih r y]

/-- The supertrace of a nonempty matrix word is a signed sum over closed paths. -/
private theorem evalTraceAlgFun_expand (w : List DIdx) (hw : w ≠ []) :
    evalTraceAlgFun (glSuper K) w = expand K (w.map fun q => (none, q))
      fun s => ∑ i : GlIdx K, blockSign K i * pathCoeff K i i s := by
  obtain ⟨p, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [expand_sum, evalTraceAlgFun, matStr_glSuper_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [expand_smul, evalMatWordFun_expand]

/-! ### Monomials -/

private theorem evalFac_expand {α : Type} (f : Fac α) (hf : f.Good) :
    ∃ C : List (BCOVField (glSuper K)) → ℂ, ∀ q : α → DIdx,
      evalFac K q f = expand K (f.letters.map fun x => (x.1, q x.2)) C := by
  cases f with
  | closed I k x =>
    refine ⟨fun _ => 1, fun q => ?_⟩
    simp [evalFac, Fac.letters, expand, labelSet]
  | trace w =>
    refine ⟨fun s => ∑ i : GlIdx K, blockSign K i * pathCoeff K i i s, fun q => ?_⟩
    have h : (Fac.trace w).letters.map (fun x => (x.1, q x.2)) =
        (w.map q).map fun p => (none, p) := by
      simp [Fac.letters, Function.comp_def]
    rw [h]
    exact evalTraceAlgFun_expand (w.map q) fun h => hf (List.map_eq_nil_iff.mp h)

/-- A monomial is a nested sum over the labels of its letters, with coefficients that do not depend
on the derivative indices. -/
private theorem evalMono_expand {α : Type} (L : Mono α) (hL : L.Good) :
    ∃ C : List (BCOVField (glSuper K)) → ℂ, ∀ q : α → DIdx,
      evalMono K q L = expand K (L.letters.map fun x => (x.1, q x.2)) C := by
  induction L with
  | nil => exact ⟨fun _ => 1, fun q => by simp [evalMono, Mono.letters, expand]⟩
  | cons f L ih =>
    obtain ⟨C, hC⟩ := evalFac_expand (K := K) f (hL f List.mem_cons_self)
    obtain ⟨D, hD⟩ := ih fun g hg => hL g (List.mem_cons_of_mem _ hg)
    refine ⟨fun s => C (s.take f.letters.length) * D (s.drop f.letters.length), fun q => ?_⟩
    rw [evalMono_cons, hC, hD, expand_mul]
    simp [Mono.letters]

end Expand

/-! ### Parity -/

private theorem neg_one_pow_eq_neg {ε : ℂ} (hε : ε * ε = 1) {n : ℕ} (h : (-1 : ℂ) ^ n ≠ ε) :
    (-1 : ℂ) ^ n = -ε := by
  rcases mul_self_eq_one_iff.mp hε with rfl | rfl <;>
    rcases neg_one_pow_eq_or ℂ n with e | e
  · exact (h e).elim
  · exact e
  · rw [e, neg_neg]
  · exact (h e).elim

/-- The parity of fields acts on an ordered product of letters by the number of odd letters. -/
theorem orderedProduct_jet_reflect {ι : Type} (odd : ι → Bool) {H l : ℕ} (a : Fin l → ι)
    (q : Fin l → Fin H → ℕ) :
    reflectFields odd H (orderedProduct fun i => jet odd (a i) (q i)) =
      (-1 : ℂ) ^ (oddPlaces odd a).card • orderedProduct fun i => jet odd (a i) (q i) := by
  rw [reflect_product odd (fun i => jet odd (a i) (q i)) (fun i => fieldSign odd (a i))
    fun i => reflect_jet odd _ _]
  simp only [fieldSign, ← Finset.prod_filter, Finset.prod_const, oddPlaces]

/-! ### Existence -/

/-- A monomial whose letters are marked in order has coefficients that vanish on the labellings of
the wrong parity. -/
theorem exists_isCoeff (K : ℕ) {l : ℕ} (L : Mono (Fin l)) (κ : Fin l → Kind)
    (hm : L.marks = List.finRange l) (hκ : ∀ x ∈ L.letters, κ x.2 = x.1) (hL : L.Good) :
    ∃ C : (Fin l → BCOVField (glSuper K)) → ℂ, IsCoeff K L κ C ∧ ∀ a, C a ≠ 0 →
      (-1 : ℂ) ^ (oddPlaces (bcovOdd (glSuper K)) a).card = if Even L.gh then 1 else -1 := by
  obtain ⟨C, hC⟩ := evalMono_expand (K := K) L hL
  set ε : ℂ := if Even L.gh then 1 else -1 with hε
  have hsq : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hcoeff : ∀ q : Fin l → DIdx, evalMono K q L = ∑ a ∈ labellings K κ, C (List.ofFn a) •
      orderedProduct fun i => jet (bcovOdd (glSuper K)) (a i) (q i) := by
    intro q
    have h : L.letters.map (fun x => (x.1, q x.2)) = List.ofFn fun i => (κ i, q i) := by
      rw [List.ofFn_eq_map, ← hm, Mono.marks, List.map_map]
      exact List.map_congr_left fun x hx => by simp [hκ x hx]
    rw [hC, h, expand_ofFn]
  refine ⟨fun a => if (-1 : ℂ) ^ (oddPlaces (bcovOdd (glSuper K)) a).card = ε then
    C (List.ofFn a) else 0, fun q => ?_, fun a ha => ?_⟩
  · have h₁ := hcoeff q
    have h₂ : evalMono K q L = ∑ a ∈ labellings K κ,
        (ε * (-1 : ℂ) ^ (oddPlaces (bcovOdd (glSuper K)) a).card * C (List.ofFn a)) •
          orderedProduct fun i => jet (bcovOdd (glSuper K)) (a i) (q i) := by
      have h := congrArg (ε • ·) (evalMono_reflect K q L)
      simp only [← hε, smul_smul, hsq, one_smul] at h
      rw [← h, h₁, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, orderedProduct_jet_reflect, smul_smul, smul_smul]
      congr 1
      ring
    have h₃ : evalMono K q L = (2 : ℂ)⁻¹ • (evalMono K q L + evalMono K q L) := by
      rw [← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [h₃]
    nth_rewrite 1 [h₁]
    rw [h₂, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_smul, smul_smul]
    congr 1
    dsimp only
    split_ifs with h
    · rw [h, hsq]
      ring
    · rw [neg_one_pow_eq_neg hsq h, mul_neg, hsq]
      ring
  · by_contra h
    exact ha (ite_eq_right h)

/-! ### Uniqueness -/

section Uniqueness

variable {ι : Type} {odd : ι → Bool} {H : ℕ}

/-- The derivatives along the letters `(a i, q i)`, applied in the order of `i`. -/
def diffTuple (odd : ι → Bool) (H : ℕ) : ∀ {l : ℕ}, (Fin l → ι) → (Fin l → Fin H → ℕ) →
    Alg odd H →ₗ[ℂ] Alg odd H
  | 0, _, _ => LinearMap.id
  | _ + 1, a, q => (diffTuple odd H (fun i => a i.succ) fun i => q i.succ).comp
      (diffJet odd H (a 0) (q 0))

/-- The derivative along a letter annihilates the products in which its derivative index does not
occur. -/
theorem diffJet_orderedProduct_eq_zero {l : ℕ} (b : ι) (p : Fin H → ℕ) (a : Fin l → ι)
    (q : Fin l → Fin H → ℕ) (h : ∀ i, q i ≠ p) :
    diffJet odd H b p (orderedProduct fun i => jet odd (a i) (q i)) = 0 := by
  induction l with
  | zero => exact diffJet_one b p
  | succ l ih =>
    rw [orderedProduct, diffJet_mul, diffJet_jet,
      ih (fun i => a i.succ) (fun i => q i.succ) fun i => h i.succ]
    simp [h 0]

/-- At distinct derivative indices the iterated derivatives are dual to the ordered products. -/
theorem diffTuple_orderedProduct {l : ℕ} (a b : Fin l → ι) (q : Fin l → Fin H → ℕ)
    (hq : Function.Injective q) :
    diffTuple odd H b q (orderedProduct fun i => jet odd (a i) (q i)) = if a = b then 1 else 0 := by
  induction l with
  | zero => simp [diffTuple, orderedProduct, Subsingleton.elim a b]
  | succ l ih =>
    have h₀ : diffJet odd H (b 0) (q 0) (orderedProduct fun i => jet odd (a i) (q i)) =
        if a 0 = b 0 then orderedProduct (fun i : Fin l => jet odd (a i.succ) (q i.succ))
        else 0 := by
      rw [orderedProduct, diffJet_mul, diffJet_jet, diffJet_orderedProduct_eq_zero (b 0) (q 0)
        (fun i => a i.succ) (fun i => q i.succ) fun i h => Fin.succ_ne_zero i (hq h)]
      by_cases h : a 0 = b 0 <;> simp [h]
    rw [diffTuple, LinearMap.comp_apply, h₀]
    by_cases h : a 0 = b 0
    · rw [ite_eq_left h, ih _ _ _ fun i j h => Fin.succ_injective l (hq h)]
      have h' : (fun i : Fin l => a i.succ) = (fun i => b i.succ) ↔ a = b :=
        ⟨fun e => funext fun i => Fin.cases h (congrFun e) i, fun e => by rw [e]⟩
      simp only [h']
    · have h' : a ≠ b := fun e => h (congrFun e 0)
      rw [ite_eq_right h, map_zero, ite_eq_right h']

/-- At distinct derivative indices the ordered products of different labellings are linearly
independent. -/
theorem orderedProduct_coeff_unique {l : ℕ} (q : Fin l → Fin H → ℕ) (hq : Function.Injective q)
    (s : Finset (Fin l → ι)) (C C' : (Fin l → ι) → ℂ)
    (h : ∑ a ∈ s, C a • orderedProduct (fun i => jet odd (a i) (q i)) =
      ∑ a ∈ s, C' a • orderedProduct (fun i => jet odd (a i) (q i))) :
    ∀ a ∈ s, C a = C' a := by
  intro b hb
  have key : ∀ D : (Fin l → ι) → ℂ, constant odd H (diffTuple odd H b q
      (∑ a ∈ s, D a • orderedProduct (fun i => jet odd (a i) (q i)))) = D b := by
    intro D
    simp only [map_sum, map_smul, diffTuple_orderedProduct _ _ q hq]
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ha
      simp [ha]
    · exact fun h => (h hb).elim
  rw [← key C, h, key C']

end Uniqueness

/-! ### Marking the letters by their positions -/

/-- The letters of a monomial can be marked by any list of the right length. -/
theorem exists_marks {α β : Type} (L : Mono α) : ∀ w : List β, w.length = L.letters.length →
    ∃ L₀ : Mono β, L₀.marks = w ∧ L₀.letters.map Prod.fst = L.letters.map Prod.fst ∧
      ∀ f : β → α, w.map f = L.marks → L₀.map f = L := by
  induction L with
  | nil =>
    intro w hw
    have h : w = [] := List.eq_nil_of_length_eq_zero (by simpa [Mono.letters] using hw)
    exact ⟨[], by simp [Mono.marks, Mono.letters, h], rfl, fun f _ => rfl⟩
  | cons g L ih =>
    intro w hw
    have hl : (Mono.letters (g :: L)) = g.letters ++ Mono.letters L := by simp [Mono.letters]
    rw [hl, List.length_append] at hw
    obtain ⟨L₀, h₁, h₂, h₃⟩ := ih (w.drop g.letters.length) (by rw [List.length_drop]; omega)
    have key : ∀ g₀ : Fac β, g₀.letters.map Prod.snd = w.take g.letters.length →
        g₀.letters.map Prod.fst = g.letters.map Prod.fst →
        (∀ f : β → α, (w.take g.letters.length).map f = g.letters.map Prod.snd → g₀.map f = g) →
        ∃ L₀ : Mono β, L₀.marks = w ∧
          L₀.letters.map Prod.fst = (Mono.letters (g :: L)).map Prod.fst ∧
          ∀ f : β → α, w.map f = Mono.marks (g :: L) → L₀.map f = g :: L := by
      intro g₀ e₁ e₂ e₃
      have hl₀ : (Mono.letters (g₀ :: L₀)) = g₀.letters ++ Mono.letters L₀ := by
        simp [Mono.letters]
      refine ⟨g₀ :: L₀, ?_, ?_, fun f hf => ?_⟩
      · rw [Mono.marks, hl₀, List.map_append, e₁, ← Mono.marks, h₁, List.take_append_drop]
      · rw [hl₀, hl, List.map_append, List.map_append, e₂, h₂]
      · rw [← List.take_append_drop g.letters.length w, List.map_append, Mono.marks, hl,
          List.map_append] at hf
        obtain ⟨f₁, f₂⟩ := List.append_inj hf (by simp; omega)
        change g₀.map f :: L₀.map f = _
        rw [e₃ f f₁, h₃ f f₂]
    cases g with
    | closed I k x =>
      obtain ⟨y, w, rfl⟩ : ∃ y v, w = y :: v := by
        cases w with
        | nil => simp [Fac.letters] at hw; omega
        | cons y v => exact ⟨y, v, rfl⟩
      exact key (.closed I k y) (by simp [Fac.letters]) (by simp [Fac.letters])
        fun f hf => by simpa [Fac.letters, Fac.map] using hf
    | trace v =>
      refine key (.trace (w.take v.length)) (by simp [Fac.letters]) ?_ fun f hf => ?_
      · simp only [Fac.letters, List.length_map] at hw
        simp [Fac.letters, Function.comp_def]
        omega
      · simpa [Fac.letters, Fac.map, Function.comp_def] using hf

/-- The letters of a monomial can be marked by their positions. -/
theorem mono_index :
  ∀ (L : Mono DIdx), ∃ L₀ : Mono (Fin L.letters.length), L₀.marks = List.finRange _ ∧
    L₀.map (fun i => (L.letters.get i).2) = L ∧ ∀ x ∈ L₀.letters, (L.letters.get x.2).1 = x.1 := by
  intro L
  obtain ⟨L₀, h₁, h₂, h₃⟩ := exists_marks L (List.finRange L.letters.length) (by simp)
  refine ⟨L₀, h₁, h₃ _ ?_, fun x hx => ?_⟩
  · have h := congrArg (List.map Prod.snd) (List.map_get_finRange L.letters)
    rwa [List.map_map] at h
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have e₁ : (L₀.letters[i]).2 = L₀.marks[i]'(by simpa [Mono.marks] using hi) := by
      simp [Mono.marks]
    have e₂ : (L₀.letters[i]).1 = (L₀.letters.map Prod.fst)[i]'(by simpa using hi) := by simp
    simp only [h₁] at e₁
    simp only [h₂] at e₂
    rw [e₁, e₂]
    simp

/-! ### The chosen coefficients -/

/-- A monomial has coefficients in its own order of letters. -/
theorem exists_isMonoCoeff (K : ℕ) (L : Mono DIdx) (hL : L.Good) : ∃ C, IsMonoCoeff K L C := by
  obtain ⟨L₀, h₁, h₂, h₃⟩ := mono_index L
  have hgh : L₀.gh = L.gh := (Mono.gh_map _ L₀).symm.trans (congrArg Mono.gh h₂)
  obtain ⟨C, hC, hp⟩ := exists_isCoeff K L₀ (fun i => (L.letters.get i).1) h₁ h₃
    ((Mono.good_map _ L₀).mp (by rw [h₂]; exact hL))
  exact ⟨C, L₀, h₁, h₂, h₃, hC, by rwa [hgh] at hp⟩

/-- The chosen coefficients of a monomial are coefficients. -/
theorem monoCoeff_spec :
  ∀ (K : ℕ) (L : Mono DIdx), L.Good → IsMonoCoeff K L (monoCoeff K L) := by
  intro K L hL
  have h := exists_isMonoCoeff K L hL
  rw [monoCoeff, dite_eq_left h]
  exact Classical.choose_spec h

/-- The labellings of the letters of a monomial at rank `K`. -/
def monoLabellings (K : ℕ) (L : Mono DIdx) :
    Finset (Fin L.letters.length → BCOVField (glSuper K)) :=
  labellings K fun i => (L.letters.get i).1

/-- The local functional of a monomial at rank `K` is the sum of its words over all labellings. -/
theorem IsMonoCoeff.evalUnivIn_monoIn {K : ℕ} {L : Mono DIdx}
    {C : (Fin L.letters.length → BCOVField (glSuper K)) → ℂ} (hC : IsMonoCoeff K L C)
    (h : 0 < L.letters.length) :
    evalUnivIn K (monoIn L) = ∑ a ∈ monoLabellings K L,
      C a • (trivialPairing (bcovOdd (glSuper K)) 3 0).wordClass (monoWord K L h a) := by
  obtain ⟨L₀, _, hL, _, hC, _⟩ := hC
  have h1 : evalMono K id L = evalMono K (fun i => (L.letters.get i).2) L₀ :=
    (congrArg (evalMono K id) hL).symm.trans (evalMono_map K _ id L₀)
  rw [BCOV.evalUnivIn_monoIn, h1, hC, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, wordClass_eq_algToIn]
  congr 3
  funext r
  exact ((polyDeriv_orders_jet _ _ _ _).trans (congrArg _ (zero_add _))).symm

end BCOV
end

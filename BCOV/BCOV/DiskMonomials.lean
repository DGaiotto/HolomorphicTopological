module

public import BCOV.UniversalSeries
public import BCOV.UniversalBracket

/-!
# The classical action and its disk coupling as multi-trace monomials

The Chern-Simons action and the disk couplings to the closed fields `μ_{I,k}` are combinations of
multi-trace monomials, `hcsMono` and `diskMono`. This file proves three statements about them.

* `disk_eval`: at every rank they evaluate to `hcsIn` and `disk1Term`. A word in the letters `A` and
  `∂_a A` is a product of powers of the matrix `A` with first derivatives of `A`.
* `disk_type`: every monomial of the disk coupling to `μ_{I,k}` with `|I| = r` has `2k + r + 1` open
  letters, one closed letter, one trace and ghost number 3.
* `base_type`: the series `baseSeries` has ghost number 3, is invariant under `SL(3)`, and its
  coefficient of `u^b` has scaling weight `-3b`.

Scaling multiplies a monomial by a power of the parameter (`univScaleIn_monoIn`). For `SL(3)` the
invariance is checked at every rank (`sl3PhysIn_hcsIn`, `sl3PhysIn_disk1Term`), which is enough
because a universal local functional is determined by its values at all ranks: a matrix `N` with
`det N = 1` acts on `∂_a` by its entries and on `μ_{I,k}` by the minors of its transposed adjugate
matrix, and the coefficients of the disk couplings are invariant tensors for this pair of actions.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Words in the letters `A` and `∂_a A` -/

section Words

variable (A : TracedSuperAlg)

private theorem evalMatWordFun_zero : evalMatWordFun A [0] = fieldA A := rfl

private theorem evalMatWordFun_single (a : Fin 3) :
    evalMatWordFun A [Pi.single a 1] = derivA A a := by
  funext b
  change jet (bcovOdd A) (.openF b) (Pi.single a 1) =
    (derivatives (bcovOdd A) 3).D a (jet (bcovOdd A) (.openF b) 0)
  rw [step, zero_add]

private theorem evalMatWordFun_zeros_append (n : ℕ) {w : List DIdx} (hw : w ≠ []) :
    evalMatWordFun A (zeros n ++ w) = matPowMul A n (evalMatWordFun A w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hne : zeros n ++ w ≠ [] := by simp [hw]
    rw [matPowMul_succ, ← ih, ← evalMatWordFun_zero]
    exact evalMatWordFun_append A [0] _ (List.cons_ne_nil _ _) hne

private theorem evalMatWordFun_single_append (a : Fin 3) {w : List DIdx} (hw : w ≠ []) :
    evalMatWordFun A ([Pi.single a 1] ++ w) = matMul A (derivA A a) (evalMatWordFun A w) := by
  rw [evalMatWordFun_append A _ _ (List.cons_ne_nil _ _) hw, evalMatWordFun_single]

private theorem evalTraceAlgFun_zeros (n : ℕ) :
    evalTraceAlgFun A (zeros (n + 1)) = matStr A (matPow A n) := by
  have h : zeros (n + 1) = zeros n ++ [0] := by
    simp [zeros, List.replicate_succ']
  rw [evalTraceAlgFun, h, evalMatWordFun_zeros_append A n (List.cons_ne_nil _ _),
    evalMatWordFun_zero, matPow]

private theorem evalTraceAlgFun_one (n : ℕ) (a : Fin 3) :
    evalTraceAlgFun A (zeros n ++ [Pi.single a 1]) = matStr A (matPowMul A n (derivA A a)) := by
  rw [evalTraceAlgFun, evalMatWordFun_zeros_append A n (List.cons_ne_nil _ _),
    evalMatWordFun_single]

private theorem evalTraceAlgFun_two (n m : ℕ) (a b : Fin 3) :
    evalTraceAlgFun A (zeros n ++ [Pi.single a 1] ++ zeros m ++ [Pi.single b 1]) =
      matStr A (matPowMul A n (matMul A (derivA A a) (matPowMul A m (derivA A b)))) := by
  rw [evalTraceAlgFun, List.append_assoc, List.append_assoc,
    evalMatWordFun_zeros_append A n (by simp), evalMatWordFun_single_append A a (by simp),
    evalMatWordFun_zeros_append A m (by simp), evalMatWordFun_single]

private theorem evalTraceAlgFun_three (n m l : ℕ) (a b c : Fin 3) :
    evalTraceAlgFun A (zeros n ++ [Pi.single a 1] ++ zeros m ++ [Pi.single b 1] ++ zeros l ++
        [Pi.single c 1]) =
      matStr A (matPowMul A n (matMul A (derivA A a) (matPowMul A m
        (matMul A (derivA A b) (matPowMul A l (derivA A c)))))) := by
  rw [evalTraceAlgFun]
  simp only [List.append_assoc]
  rw [evalMatWordFun_zeros_append A n (by simp), evalMatWordFun_single_append A a (by simp),
    evalMatWordFun_zeros_append A m (by simp), evalMatWordFun_single_append A b (by simp),
    evalMatWordFun_zeros_append A l (by simp), evalMatWordFun_single]

end Words

/-! ### Evaluation of the classical action -/

theorem combIn_single (L : Mono DIdx) (z : ℂ) :
    combIn (Finsupp.single L z) = z • monoIn L :=
  Finsupp.sum_single_index (zero_smul ℂ _)

theorem combIn_sum {ι : Type} (s : Finset ι) (x : ι → Mono DIdx →₀ ℂ) :
    combIn (∑ i ∈ s, x i) = ∑ i ∈ s, combIn (x i) :=
  (Finsupp.sum_finsetSum_index (fun L => zero_smul ℂ (monoIn L))
    fun L y z => add_smul y z (monoIn L)).symm

/-- The value at rank `K` of a multiple of a monomial with one closed letter and one trace. -/
private theorem evalUnivIn_combIn_disk (K : ℕ) (I : Finset (Fin 3)) (k : ℕ) (w : List DIdx)
    (z : ℂ) :
    evalUnivIn K (combIn (Finsupp.single [.closed I k 0, .trace w] z)) =
      z • algToIn (bcovOdd (glSuper K)) 3
        (closedJet (glSuper K) I k * evalTraceAlgFun (glSuper K) w) := by
  have h : evalMono K id [.closed I k 0, .trace w] =
      closedJet (glSuper K) I k * evalTraceAlgFun (glSuper K) w := by
    simp [evalMono, evalFac, closedJet]
  rw [combIn_single, map_smul, evalUnivIn_monoIn, h]

private theorem evalUnivIn_combIn_hcs (K : ℕ) :
    evalUnivIn K (combIn (Finsupp.single hcsMono (3 : ℂ)⁻¹)) = hcsIn (glSuper K) := by
  have h : evalMono K id hcsMono = evalTraceAlgFun (glSuper K) [0, 0, 0] := by
    simp [evalMono, evalFac, hcsMono]
  rw [combIn_single, map_smul, evalUnivIn_monoIn, h, hcsIn, matMul_assoc]
  rfl

private theorem evalUnivIn_combIn_diskMono (K : ℕ) (r : Fin 4) (k : ℕ) :
    evalUnivIn K (combIn (diskMono r k)) = disk1Term (glSuper K) r k := by
  fin_cases r
  · change evalUnivIn K (combIn (Finsupp.single _ _)) = disk1R0 (glSuper K) k
    rw [evalUnivIn_combIn_disk, evalTraceAlgFun_zeros, disk1R0]
  · change evalUnivIn K (combIn (∑ a : Fin 3, Finsupp.single _ _)) = disk1R1 (glSuper K) k
    rw [combIn_sum, map_sum, disk1R1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [evalUnivIn_combIn_disk, evalTraceAlgFun_one]
  · change evalUnivIn K (combIn (∑ s : Fin (k + 1), ∑ a : Fin 3, ∑ b : Fin 3,
      Finsupp.single _ _)) = disk1R2 (glSuper K) k
    rw [combIn_sum, map_sum, disk1R2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [combIn_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [combIn_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [evalUnivIn_combIn_disk, evalTraceAlgFun_two, smul_smul, smul_smul]
  · change evalUnivIn K (combIn (∑ p : {q : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) //
      q.1.val + q.2.1.val + q.2.2.val = k}, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Finsupp.single _ _)) = disk1R3 (glSuper K) k
    rw [combIn_sum, map_sum, disk1R3, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [combIn_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [combIn_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [combIn_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [evalUnivIn_combIn_disk, evalTraceAlgFun_three, smul_smul, smul_smul]

/-- At every rank the monomials of the classical action evaluate to the Chern-Simons action and to
the disk couplings. -/
theorem disk_eval :
  (∀ K, evalUnivIn K (combIn (Finsupp.single hcsMono (3 : ℂ)⁻¹)) = hcsIn (glSuper K)) ∧
  ∀ K r k, evalUnivIn K (combIn (diskMono r k)) = disk1Term (glSuper K) r k :=
  ⟨evalUnivIn_combIn_hcs, evalUnivIn_combIn_diskMono⟩

/-! ### Types of the monomials -/

private theorem zeros_length (n : ℕ) : (zeros n).length = n := List.length_replicate

private theorem zeros_order (n : ℕ) : ((zeros n).map jetOrder).sum = 0 := by
  simp [zeros, jetOrder_zero]

/-- A monomial of the disk coupling to `μ_{I,k}` with `|I| = r` consists of the letter `μ_{I,k}`
without derivatives and one trace of `2k + r + 1` open letters. These carry `r` derivatives in
all. -/
theorem exists_of_mem_diskMono_support {r : Fin 4} {k : ℕ} {L : Mono DIdx}
    (hL : L ∈ (diskMono r k).support) :
    ∃ (I : Finset (Fin 3)) (w : List DIdx), L = [.closed I k 0, .trace w] ∧ I.card = r.val ∧
      w.length = 2 * k + r.val + 1 ∧ (w.map jetOrder).sum = r.val := by
  fin_cases r
  · change L ∈ (Finsupp.single _ _).support at hL
    obtain ⟨rfl, -⟩ := (Finsupp.mem_support_single _ _ _).mp hL
    exact ⟨_, _, rfl, Finset.card_empty, zeros_length _, zeros_order _⟩
  · change L ∈ (∑ a : Fin 3, Finsupp.single _ _).support at hL
    obtain ⟨a, -, hL⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hL)
    obtain ⟨rfl, -⟩ := (Finsupp.mem_support_single _ _ _).mp hL
    refine ⟨_, _, rfl, Finset.card_singleton a, ?_, ?_⟩
    · simp [zeros_length]
    · simp [zeros_order, jetOrder_single]
  · change L ∈ (∑ s : Fin (k + 1), ∑ a : Fin 3, ∑ b : Fin 3, Finsupp.single _ _).support at hL
    obtain ⟨s, -, hL⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hL)
    obtain ⟨a, -, hL⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hL)
    obtain ⟨b, -, hL⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hL)
    obtain ⟨rfl, hz⟩ := (Finsupp.mem_support_single _ _ _).mp hL
    refine ⟨_, _, rfl, card_pair_of_pairSign_ne_zero (right_ne_zero_of_mul hz), ?_, ?_⟩
    · have hs := s.isLt
      simp only [List.length_append, zeros_length, List.length_singleton]
      change _ = 2 * k + 2 + 1
      omega
    · simp [zeros_order, jetOrder_single]
  · change L ∈ (∑ p : {q : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) //
      q.1.val + q.2.1.val + q.2.2.val = k}, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Finsupp.single _ _).support at hL
    obtain ⟨p, -, hL⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hL)
    obtain ⟨a, -, hL⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hL)
    obtain ⟨b, -, hL⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hL)
    obtain ⟨c, -, hL⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hL)
    obtain ⟨rfl, -⟩ := (Finsupp.mem_support_single _ _ _).mp hL
    refine ⟨_, _, rfl, Finset.card_fin 3, ?_, ?_⟩
    · have hp := p.prop
      simp only [List.length_append, zeros_length, List.length_singleton]
      change _ = 2 * k + 3 + 1
      omega
    · simp [zeros_order, jetOrder_single]

/-- The monomials of the disk coupling to `μ_{I,k}` with `|I| = r` have `2k + r + 1` open letters,
one closed letter, one trace and ghost number 3. -/
theorem disk_type :
  ∀ (r : Fin 4) (k : ℕ), ∀ L ∈ (diskMono r k).support, L.Good ∧ 0 < L.letters.length ∧
    L.nO = 2 * k + r.val + 1 ∧ L.nC = 1 ∧ L.nH = 1 ∧ L.gh = 3 := by
  intro r k L hL
  obtain ⟨I, w, rfl, hI, hw, -⟩ := exists_of_mem_diskMono_support hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · trivial
    · rw [List.mem_singleton.mp hf]
      rintro rfl
      simp at hw
  · simp [Mono.letters, Fac.letters]
  · simp [Mono.nO, Fac.nO, hw]
  · simp [Mono.nC, Fac.nC]
  · simp [Mono.nH, Fac.nH]
  · simp only [Mono.gh, Fac.gh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hI, hw]
    push_cast
    ring

/-- The monomial of the Chern-Simons action has three open letters, no closed letter, one trace and
ghost number 3. -/
theorem hcsMono_type : hcsMono.Good ∧ hcsMono.nO = 3 ∧ hcsMono.nC = 0 ∧ hcsMono.nH = 1 ∧
    hcsMono.gh = 3 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro f hf
  rw [List.mem_singleton.mp hf]
  exact List.cons_ne_nil _ _

private theorem combIn_mem_TL {c : Mono DIdx →₀ ℂ} {g : ℤ} {M a b : ℕ}
    (h : ∀ L ∈ c.support, L.Good ∧ L.nO + L.nC + b = a + 2 ∧
      (∃ γ : ℕ, b + 2 = 4 * γ + 2 * L.nH + L.nC) ∧ L.gh = g ∧ M ≤ b + L.nC) :
    combIn c ∈ TL g M a b := by
  refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h L hL
  exact ⟨L, h1, h2, h3, h4, h5, rfl⟩

private theorem baseSeries_typed (lam : ℂ) : (baseSeries lam).Typed 3 0 := by
  intro a b
  unfold baseSeries
  split_ifs with hb ha hb1
  · subst hb ha
    refine combIn_mem_TL fun L hL => ?_
    obtain ⟨rfl, -⟩ := (Finsupp.mem_support_single _ _ _).mp hL
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcsMono_type
    exact ⟨h1, by omega, ⟨0, by omega⟩, h5, by omega⟩
  · exact Submodule.zero_mem _
  · subst hb1
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun k _ => ?_)
    split_ifs with ha
    · refine combIn_mem_TL fun L hL => ?_
      obtain ⟨h1, -, h2, h3, h4, h5⟩ := disk_type r k L hL
      exact ⟨h1, by omega, ⟨0, by omega⟩, h5, by omega⟩
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

/-! ### Scaling -/

/-- The scaling weight of a factor: `2|I| - 3 - 2|p|` for `∂^p μ_{I,k}`, and `-2|p|` for each letter
`∂^p A`. -/
def Fac.scaleWt : Fac DIdx → ℤ
  | .closed I _ x => 2 * (I.card : ℤ) - 3 - 2 * (jetOrder x : ℤ)
  | .trace w => -2 * ((w.map jetOrder).sum : ℤ)

/-- The scaling weight of a monomial. -/
def Mono.scaleWt (L : Mono DIdx) : ℤ := (List.map Fac.scaleWt L).sum

private theorem univScaleAlg_univTrace (s : ℂˣ) (w : List DIdx) :
    univScaleAlg s (univTrace w) =
      ((s ^ (-2 * ((w.map jetOrder).sum : ℤ)) : ℂˣ) : ℂ) • univTrace w := by
  unfold univTrace
  cases h : wordToNecklace w with
  | none => simp
  | some cn =>
    rw [map_smul, univScaleAlg_gen, smul_comm]
    obtain ⟨k, hrot, -⟩ := (wordToNecklace_eq_some_iff w cn.1 cn.2).mp h
    have hsum : (cn.2.word.map jetOrder).sum = (w.map jetOrder).sum := by
      rw [← hrot]
      exact ((List.rotate_perm w k).map jetOrder).sum_eq
    simp [univScaleExp, hsum]

private theorem univScaleAlg_univFac (s : ℂˣ) (f : Fac DIdx) :
    univScaleAlg s (univFac id f) = ((s ^ f.scaleWt : ℂˣ) : ℂ) • univFac id f := by
  cases f with
  | closed I k x => exact univScaleAlg_gen s (.closed I k x)
  | trace w =>
    change univScaleAlg s (univTrace (w.map id)) = _ • univTrace (w.map id)
    rw [List.map_id]
    exact univScaleAlg_univTrace s w

private theorem univScaleAlg_univMono (s : ℂˣ) (L : Mono DIdx) :
    univScaleAlg s (univMono id L) = ((s ^ L.scaleWt : ℂˣ) : ℂ) • univMono id L := by
  induction L with
  | nil => simp [univMono, Mono.scaleWt]
  | cons f L ih =>
    have h1 : univMono id (f :: L) = univFac id f * univMono id L := by
      simp [univMono]
    have h2 : Mono.scaleWt (f :: L) = Fac.scaleWt f + Mono.scaleWt L := by
      simp [Mono.scaleWt]
    rw [h1, h2, map_mul, ih, univScaleAlg_univFac, smul_mul_smul_comm, zpow_add, Units.val_mul]

/-- Scaling multiplies a monomial by the power of the parameter given by its weight. -/
theorem univScaleIn_monoIn (s : ℂˣ) (L : Mono DIdx) :
    univScaleIn s (monoIn L) = ((s ^ L.scaleWt : ℂˣ) : ℂ) • monoIn L := by
  have h : univScaleIn s (monoIn L) = algToUnivIn (univScaleAlg s (univMono id L)) := by
    change totalsUniv.mkQ (univScaleOp s (remove univOdd 0 (univMono id L))) =
      totalsUniv.mkQ (remove univOdd 0 (univScaleAlg s (univMono id L)))
    congr 1
    apply Subtype.ext
    change univScaleAlg s (remove univOdd 0 (univMono id L)).val =
      (remove univOdd 0 (univScaleAlg s (univMono id L))).val
    rw [remove_val, remove_val, map_sub, AlgHom.commutes, constant_univScaleAlg]
  rw [h, univScaleAlg_univMono, map_smul, monoIn]

private theorem univScaleIn_combIn (s : ℂˣ) {c : Mono DIdx →₀ ℂ} {m : ℤ}
    (h : ∀ L ∈ c.support, L.scaleWt = m) :
    univScaleIn s (combIn c) = ((s ^ m : ℂˣ) : ℂ) • combIn c := by
  rw [combIn, Finsupp.sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [map_smul, univScaleIn_monoIn, h L hL, smul_comm]

/-- The monomials of the disk couplings have scaling weight `-3`. -/
theorem diskMono_scaleWt {r : Fin 4} {k : ℕ} {L : Mono DIdx} (hL : L ∈ (diskMono r k).support) :
    L.scaleWt = -3 := by
  obtain ⟨I, w, rfl, hI, -, hw⟩ := exists_of_mem_diskMono_support hL
  simp only [Mono.scaleWt, Fac.scaleWt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hI, hw, jetOrder_zero]
  push_cast
  ring

/-! ### Minors of a matrix of determinant one -/

section Minors

variable {N : Matrix (Fin 3) (Fin 3) ℂ}

private theorem sum_sl3PolyMat_one (hN : N.det = 1) (b : Fin 3) (J : Finset (Fin 3)) :
    ∑ a : Fin 3, N a b * sl3PolyMat N {a} J = if {b} = J then 1 else 0 := by
  have h := sl3PolyMat_div_intertwine N hN ∅ J b
  have hs : ∀ a : Fin 3, insertSign a ∅ = 1 := fun a => by simp [insertSign]
  simp only [hs, one_mul, insert_empty_eq, sl3PolyMat_empty] at h
  rw [h, Finset.sum_eq_single ∅ (fun K _ hK => by rw [ite_eq_right hK, zero_mul, zero_mul])
    (fun h => (h (Finset.mem_univ _)).elim)]
  simp [hs]

private theorem sum_sl3PolyMat_two (hN : N.det = 1) (a' b' : Fin 3) (J : Finset (Fin 3)) :
    ∑ a : Fin 3, ∑ b : Fin 3, pairSign a b * (N a a' * N b b') * sl3PolyMat N {a, b} J =
      if {a', b'} = J then pairSign a' b' else 0 := by
  have h1 : ∀ a : Fin 3, ∑ b : Fin 3, pairSign a b * (N a a' * N b b') * sl3PolyMat N {a, b} J =
      -(N a a' * ∑ K : Finset (Fin 3),
        sl3PolyMat N {a} K * insertSign b' K * (if insert b' K = J then 1 else 0)) := by
    intro a
    rw [← sl3PolyMat_div_intertwine N hN {a} J b', Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [insertSign_singleton, Finset.pair_comm a b]
    ring
  simp_rw [h1, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ K : Finset (Fin 3), ∑ a : Fin 3, N a a' *
        (sl3PolyMat N {a} K * insertSign b' K * (if insert b' K = J then 1 else 0)) =
      (if {a'} = K then 1 else 0) * insertSign b' K * (if insert b' K = J then 1 else 0) := by
    intro K
    rw [← sum_sl3PolyMat_one hN a' K, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [h2]
  rw [Finset.sum_eq_single {a'}
      (fun K _ hK => by rw [ite_eq_right (Ne.symm hK), zero_mul, zero_mul])
      (fun h => (h (Finset.mem_univ _)).elim),
    insertSign_singleton, Finset.pair_comm a' b', ite_eq_left rfl, one_mul]
  split_ifs <;> simp

private theorem sum_leviCivita_mul (hN : N.det = 1) (a' b' c' : Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c * (N a a' * (N b b' * N c c')) =
      leviCivita a' b' c' := by
  have h : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      leviCivita a b c * (N a a' * (N b b' * N c c')) = leviCivita a' b' c' * N.det := by
    fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
      simp [Fin.sum_univ_three, leviCivita, Matrix.det_fin_three] <;> ring
  rw [h, hN, mul_one]

end Minors

/-! ### The action of `SL(3)` at finite rank -/

section Sl3

variable (A : TracedSuperAlg) (N : Matrix (Fin 3) (Fin 3) ℂ)

/-- The product of matrices of fields as a bilinear map. -/
private def mulBilin : MatAlg A →ₗ[ℂ] MatAlg A →ₗ[ℂ] MatAlg A :=
  LinearMap.mk₂ ℂ (matMul A)
    (fun f f' g => by
      funext c
      simp only [matMul, Pi.add_apply, matAct_add, add_mul, smul_add, Finset.sum_add_distrib])
    (fun z f g => by
      funext c
      simp only [matMul, Pi.smul_apply, matAct_smul, smul_mul_assoc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _)
    (fun f g g' => by
      funext c
      simp only [matMul, Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib])
    (fun z f g => by
      funext c
      simp only [matMul, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _)

/-- Multiplication by a power of the open field as a linear map. -/
private def powLin (n : ℕ) : MatAlg A →ₗ[ℂ] MatAlg A where
  toFun := matPowMul A n
  map_add' := matPowMul_add_right A n
  map_smul' := matPowMul_smul_right A n

/-- The supertrace as a linear map. -/
private def strLin : MatAlg A →ₗ[ℂ] Alg (bcovOdd A) 3 where
  toFun := matStr A
  map_add' f g := by simp [matStr, Finset.sum_add_distrib]
  map_smul' z f := by
    simp only [matStr, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

/-- The action of `N` on the entries of a matrix of fields. -/
private def actMat (f : MatAlg A) : MatAlg A := fun a => sl3PhysAlg A N (f a)

private theorem actMat_matMul (f g : MatAlg A) :
    actMat A N (matMul A f g) = matMul A (actMat A N f) (actMat A N g) :=
  funext (algHom_matMul (fun x => (sl3PhysAlg_reflect A N x).symm) f g)

private theorem sl3PhysAlg_matStr (f : MatAlg A) :
    sl3PhysAlg A N (matStr A f) = matStr A (actMat A N f) := algHom_matStr f

/-- The action of a matrix fixes the open fields without derivatives. -/
theorem sl3PhysAlg_openJet (a : A.Index) :
    sl3PhysAlg A N (openJet A a) = openJet A a := by
  have h : (sl3PhysLabelEmb A N).algMap (jet (bcovOdd A) (.openF a) 0) =
      jet (bcovOdd A) (.openF a) 0 := by
    rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
      one_apply_eq_self, JetEmbedding.genImg]
    change ((sl3PhysLabelMap A N (.openF a)).mapRange MvPolynomial.C (map_zero _)).sum
      (fun k P => polyDeriv (bcovOdd A) P (jet (bcovOdd A) k 0)) = _
    rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
    simp [sl3PhysLabelMap, Finsupp.sum_single_index]
  unfold openJet
  rw [sl3PhysAlg, AlgHom.comp_apply, h, glAlg_jet_zero]

/-- The action of a matrix on the closed fields without derivatives is given by `sl3PolyMat`. -/
theorem sl3PhysAlg_closedJet (I : Finset (Fin 3)) (k : ℕ) :
    sl3PhysAlg A N (closedJet A I k) =
      ∑ J : Finset (Fin 3), sl3PolyMat N I J • closedJet A J k := by
  have h : (sl3PhysLabelEmb A N).algMap (jet (bcovOdd A) (.closed I k) 0) =
      ∑ J : Finset (Fin 3), sl3PolyMat N I J • jet (bcovOdd A) (.closed J k) 0 := by
    rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, orders_zero, map_one,
      one_apply_eq_self, JetEmbedding.genImg]
    change ((sl3PhysLabelMap A N (.closed I k)).mapRange MvPolynomial.C (map_zero _)).sum
      (fun k P => polyDeriv (bcovOdd A) P (jet (bcovOdd A) k 0)) = _
    rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
    dsimp only [sl3PhysLabelMap]
    rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by simp [map_add])]
    exact Finset.sum_congr rfl fun J _ => by
      rw [Finsupp.sum_single_index (by simp), polyDeriv_C]
  unfold closedJet
  rw [sl3PhysAlg, AlgHom.comp_apply, h, map_sum]
  exact Finset.sum_congr rfl fun J _ => by rw [map_smul, glAlg_jet_zero]

private theorem actMat_fieldA : actMat A N (fieldA A) = fieldA A :=
  funext fun a => sl3PhysAlg_openJet A N a

private theorem actMat_derivA (a : Fin 3) :
    actMat A N (derivA A a) = ∑ a' : Fin 3, N a a' • derivA A a' := by
  funext b
  rw [Finset.sum_apply]
  change sl3PhysAlg A N ((derivatives (bcovOdd A) 3).D a (openJet A b)) =
    ∑ a' : Fin 3, N a a' • (derivatives (bcovOdd A) 3).D a' (openJet A b)
  rw [sl3PhysAlg_deriv, sl3PhysAlg_openJet]

private theorem actMat_matPowMul (n : ℕ) (f : MatAlg A) :
    actMat A N (matPowMul A n f) = matPowMul A n (actMat A N f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [matPowMul_succ, matPowMul_succ, actMat_matMul, actMat_fieldA, ih]

private theorem sl3PhysAlg_trace_one (n : ℕ) (a : Fin 3) :
    sl3PhysAlg A N (matStr A (matPowMul A n (derivA A a))) =
      ∑ a' : Fin 3, N a a' • matStr A (matPowMul A n (derivA A a')) := by
  rw [sl3PhysAlg_matStr, actMat_matPowMul, actMat_derivA]
  change strLin A (powLin A n (∑ a' : Fin 3, N a a' • derivA A a')) =
    ∑ a' : Fin 3, N a a' • strLin A (powLin A n (derivA A a'))
  simp only [map_sum, map_smul]

private theorem sl3PhysAlg_trace_two (n m : ℕ) (a b : Fin 3) :
    sl3PhysAlg A N (matStr A (matPowMul A n (matMul A (derivA A a)
        (matPowMul A m (derivA A b))))) =
      ∑ q : Fin 3 × Fin 3, (N a q.1 * N b q.2) •
        matStr A (matPowMul A n (matMul A (derivA A q.1) (matPowMul A m (derivA A q.2)))) := by
  rw [sl3PhysAlg_matStr, actMat_matPowMul, actMat_matMul, actMat_matPowMul, actMat_derivA,
    actMat_derivA, Fintype.sum_prod_type]
  change strLin A (powLin A n (mulBilin A (∑ a' : Fin 3, N a a' • derivA A a')
      (powLin A m (∑ b' : Fin 3, N b b' • derivA A b')))) =
    ∑ a' : Fin 3, ∑ b' : Fin 3, (N a a' * N b b') •
      strLin A (powLin A n (mulBilin A (derivA A a') (powLin A m (derivA A b'))))
  rw [map_sum (mulBilin A), LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_smul]
  exact Finset.sum_congr rfl fun b' _ => by rw [mul_comm]

private theorem sl3PhysAlg_trace_three (n m l : ℕ) (a b c : Fin 3) :
    sl3PhysAlg A N (matStr A (matPowMul A n (matMul A (derivA A a) (matPowMul A m
        (matMul A (derivA A b) (matPowMul A l (derivA A c))))))) =
      ∑ q : Fin 3 × Fin 3 × Fin 3, (N a q.1 * (N b q.2.1 * N c q.2.2)) •
        matStr A (matPowMul A n (matMul A (derivA A q.1) (matPowMul A m
          (matMul A (derivA A q.2.1) (matPowMul A l (derivA A q.2.2)))))) := by
  rw [sl3PhysAlg_matStr, actMat_matPowMul, actMat_matMul, actMat_matPowMul, actMat_matMul,
    actMat_matPowMul, actMat_derivA, actMat_derivA, actMat_derivA]
  simp only [Fintype.sum_prod_type]
  change strLin A (powLin A n (mulBilin A (∑ a' : Fin 3, N a a' • derivA A a')
      (powLin A m (mulBilin A (∑ b' : Fin 3, N b b' • derivA A b')
        (powLin A l (∑ c' : Fin 3, N c c' • derivA A c')))))) =
    ∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3, (N a a' * (N b b' * N c c')) •
      strLin A (powLin A n (mulBilin A (derivA A a') (powLin A m
        (mulBilin A (derivA A b') (powLin A l (derivA A c'))))))
  rw [map_sum (mulBilin A), LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [map_sum (mulBilin A), LinearMap.sum_apply, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_smul]
  exact Finset.sum_congr rfl fun c' _ => by
    congr 1
    ring

/-- A sum over tensor indices is invariant if its coefficients intertwine the action on the closed
fields with the action on the traces. -/
private theorem sum_invariant {ι X : Type} [Fintype ι] [Ring X] [Algebra ℂ X] (ω : ι → ℂ)
    (I : ι → Finset (Fin 3)) (R : ι → ι → ℂ) (m : Finset (Fin 3) → Finset (Fin 3) → ℂ)
    (h : ∀ q J, ∑ p, ω p * R p q * m (I p) J = if I q = J then ω q else 0)
    (c : Finset (Fin 3) → X) (T : ι → X) :
    ∑ p, ω p • ((∑ J, m (I p) J • c J) * ∑ q, R p q • T q) = ∑ q, ω q • (c (I q) * T q) := by
  have h1 : ∀ p, ω p • ((∑ J, m (I p) J • c J) * ∑ q, R p q • T q) =
      ∑ q, ∑ J, (ω p * R p q * m (I p) J) • (c J * T q) := by
    intro p
    rw [Finset.sum_mul_sum, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [smul_mul_smul_comm, smul_smul]
    congr 1
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h]
  rw [Finset.sum_eq_single (I q) (fun J _ hJ => by rw [ite_eq_right (Ne.symm hJ), zero_smul])
    (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl]

/-- The action of a matrix on the local functional of `x` is the local functional of its action on
`x`. -/
theorem sl3PhysIn_algToIn (x : Alg (bcovOdd A) 3) :
    sl3PhysIn A N (algToIn (bcovOdd A) 3 x) = algToIn (bcovOdd A) 3 (sl3PhysAlg A N x) := by
  change (totalsOp (bcovOdd A) 3).mkQ
      (glOp (bcovOdd A) N ((sl3PhysLabelEmb A N).opMap (remove (bcovOdd A) 3 x))) =
    (totalsOp (bcovOdd A) 3).mkQ (remove (bcovOdd A) 3 (sl3PhysAlg A N x))
  congr 1
  apply Subtype.ext
  change sl3PhysAlg A N (remove (bcovOdd A) 3 x).val =
    (remove (bcovOdd A) 3 (sl3PhysAlg A N x)).val
  have hc : constant (bcovOdd A) 3 (sl3PhysAlg A N x) = constant (bcovOdd A) 3 x := by
    rw [sl3PhysAlg, AlgHom.comp_apply, glAlg_constant, JetEmbedding.algMap_constant]
  rw [remove_val, remove_val, map_sub, AlgHom.commutes, hc]

/-- The Chern-Simons action contains no derivatives, so it is fixed by the action of a matrix. -/
theorem sl3PhysIn_hcsIn : sl3PhysIn A N (hcsIn A) = hcsIn A := by
  rw [hcsIn, map_smul, sl3PhysIn_algToIn, sl3PhysAlg_matStr, actMat_matMul, actMat_matMul,
    actMat_fieldA]

variable {N}

/-- The disk couplings are invariant under `SL(3)`. -/
theorem sl3PhysIn_disk1Term (hN : N.det = 1) (r : Fin 4) (k : ℕ) :
    sl3PhysIn A N (disk1Term A r k) = disk1Term A r k := by
  fin_cases r
  · change sl3PhysIn A N (disk1R0 A k) = disk1R0 A k
    rw [disk1R0, map_smul, sl3PhysIn_algToIn, map_mul, sl3PhysAlg_closedJet, sl3PhysAlg_matStr,
      matPow, actMat_matPowMul, actMat_fieldA]
    congr 3
    simp only [sl3PolyMat_empty, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  · change sl3PhysIn A N (disk1R1 A k) = disk1R1 A k
    rw [disk1R1, map_smul, ← map_sum, sl3PhysIn_algToIn, map_sum]
    congr 2
    have h := sum_invariant (fun _ : Fin 3 => 1) (fun a => {a}) (fun a a' => N a a')
      (sl3PolyMat N) (fun q J => by simpa using sum_sl3PolyMat_one hN q J)
      (fun J => closedJet A J k) (fun a => matStr A (matPowMul A (2 * k + 1) (derivA A a)))
    simp only [one_smul] at h
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_mul, sl3PhysAlg_closedJet, sl3PhysAlg_trace_one]
  · change sl3PhysIn A N (disk1R2 A k) = disk1R2 A k
    rw [disk1R2, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]
    congr 1
    simp only [← map_smul, ← map_sum]
    rw [sl3PhysIn_algToIn]
    congr 1
    have h := sum_invariant (fun q : Fin 3 × Fin 3 => pairSign q.1 q.2) (fun q => {q.1, q.2})
      (fun p q => N p.1 q.1 * N p.2 q.2) (sl3PolyMat N)
      (fun q J => by
        rw [Fintype.sum_prod_type]
        exact sum_sl3PolyMat_two hN q.1 q.2 J)
      (fun J => closedJet A J k) (fun q => matStr A (matPowMul A (2 * (k - s.val) + 1)
        (matMul A (derivA A q.1) (matPowMul A (2 * s.val) (derivA A q.2)))))
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    refine Eq.trans ?_ h
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [map_mul, sl3PhysAlg_closedJet, sl3PhysAlg_trace_two]
  · change sl3PhysIn A N (disk1R3 A k) = disk1R3 A k
    rw [disk1R3, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul]
    congr 1
    simp only [← map_smul, ← map_sum]
    rw [sl3PhysIn_algToIn]
    congr 1
    have h := sum_invariant (fun q : Fin 3 × Fin 3 × Fin 3 => leviCivita q.1 q.2.1 q.2.2)
      (fun _ => Finset.univ) (fun p q => N p.1 q.1 * (N p.2.1 q.2.1 * N p.2.2 q.2.2))
      (sl3PolyMat N)
      (fun q J => by
        simp only [Fintype.sum_prod_type, ← Finset.sum_mul, sum_leviCivita_mul hN,
          sl3PolyMat_univ]
        by_cases hJ : J = Finset.univ
        · simp [hJ]
        · simp [hJ, Ne.symm hJ])
      (fun J => closedJet A J k) (fun q => matStr A (matPowMul A (2 * p.val.1.val)
        (matMul A (derivA A q.1) (matPowMul A (2 * p.val.2.1.val)
          (matMul A (derivA A q.2.1) (matPowMul A (2 * p.val.2.2.val + 1) (derivA A q.2.2)))))))
    simp only [Fintype.sum_prod_type] at h
    refine Eq.trans ?_ h
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by
        rw [map_mul, sl3PhysAlg_closedJet, sl3PhysAlg_trace_three, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]

end Sl3

/-! ### The series of the classical action -/

/-- The classical action with its disk coupling has ghost number 3, is invariant under `SL(3)`, and
its coefficient of `u^b` has scaling weight `-3b`. -/
theorem base_type :
  ∀ lam : ℂ, (baseSeries lam).Typed 3 0 ∧ (baseSeries lam).Inv ∧ baseSeries lam 0 0 = 0 := by
  intro lam
  refine ⟨baseSeries_typed lam, ⟨fun a b N hN => ?_, fun a b s => ?_⟩, by simp [baseSeries]⟩
  · have hcs : univSl3In N (combIn (Finsupp.single hcsMono (3 : ℂ)⁻¹)) =
        combIn (Finsupp.single hcsMono (3 : ℂ)⁻¹) := by
      refine sub_eq_zero.mp (eval_faithful _ fun K => ?_)
      rw [map_sub, evalUnivIn_univSl3In, disk_eval.1, sl3PhysIn_hcsIn, sub_self]
    have disk : ∀ r k, univSl3In N (combIn (diskMono r k)) = combIn (diskMono r k) := by
      intro r k
      refine sub_eq_zero.mp (eval_faithful _ fun K => ?_)
      rw [map_sub, evalUnivIn_univSl3In, disk_eval.2, sl3PhysIn_disk1Term _ hN, sub_self]
    unfold baseSeries
    split_ifs
    · exact hcs
    · rw [map_zero]
    · rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · exact disk r k
      · rw [map_zero]
    · rw [map_zero]
  · unfold baseSeries
    split_ifs with hb ha hb1
    · rw [hb]
      refine univScaleIn_combIn s fun L hL => ?_
      obtain ⟨rfl, -⟩ := (Finsupp.mem_support_single _ _ _).mp hL
      simp [Mono.scaleWt, Fac.scaleWt, hcsMono, jetOrder_zero]
    · rw [map_zero, smul_zero]
    · rw [hb1, map_smul, map_sum, smul_comm _ lam]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · exact univScaleIn_combIn s fun L hL => (diskMono_scaleWt hL).trans (by norm_num)
      · rw [map_zero, smul_zero]
    · rw [map_zero, smul_zero]

end BCOV
end

module

public import BCOV.CubicTerm.BinaryEquation
public import BCOV.CubicTerm.NormalForm
public import BCOV.CubicTerm.TestWaves
public import BCOV.Quantization

/-!
# The first coefficients of a quantization

The coefficients of `u⁰` and `u` in a quantization `F` are those of the classical action, except for
a cubic interaction of the closed fields with `ε² u` (`exists_cubic`). The master equation at rank 1
for `ε^a u²` is evaluated on plane waves of two closed fields and `a - 2` open fields in one diagonal
entry. Only the coefficients of `u` contribute (`TestWaves.sum_brackets`).
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

/-! ## The first coefficients of a quantization -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### The coefficients -/

theorem nH_le_nO' {L : Mono DIdx} (hL : L.Good) : L.nH ≤ L.nO := by
  unfold Mono.nH Mono.nO
  refine List.sum_le_sum fun f hf => ?_
  cases f with
  | closed I k x => exact le_rfl
  | trace w => exact List.length_pos_iff.mpr (hL _ hf)

theorem nO_zero_of_nH {L : Mono DIdx} (h : L.nH = 0) : L.nO = 0 := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    cases f with
    | closed I k x => simpa [Mono.nO, Fac.nO] using ih (by simpa [Mono.nH, Fac.nH] using h)
    | trace w => simp [Mono.nH, Fac.nH] at h

theorem TL_zero_of {g : ℤ} {M a b : ℕ} {x : UnivIn} (hx : x ∈ TL g M a b)
    (h : ∀ L : Mono DIdx, L.Good → L.nO + L.nC + b = a + 2 →
      (∃ γ : ℕ, b + 2 = 4 * γ + 2 * L.nH + L.nC) → M ≤ b + L.nC → False) : x = 0 :=
  (Submodule.mem_bot ℂ).mp (TL_map_mem (f := LinearMap.id) (S := ⊥)
    (fun L h1 h2 h3 _ h5 => (h L h1 h2 h3 h5).elim) hx)

section Coefficients

variable {lam : ℂ} {F : USeries} (h : (F - baseSeries lam).Typed 3 3)
include h

omit h in
theorem coeff_eq_base {a b : ℕ} (h0 : (F - baseSeries lam) a b = 0) : F a b = baseSeries lam a b :=
  sub_eq_zero.mp h0

/-- The coefficients of `u⁰` are those of the Chern–Simons action. -/
theorem coeff_u_zero (a : ℕ) : F a 0 = baseSeries lam a 0 :=
  coeff_eq_base (TL_zero_of (h a 0) fun L _ _ ⟨γ, h2⟩ h3 => by omega)

/-- The coefficients of `u` are those of the discs, except for `ε² u`. -/
theorem coeff_u_one {a : ℕ} (ha : a ≠ 2) : F a 1 = baseSeries lam a 1 :=
  coeff_eq_base (TL_zero_of (h a 1) fun L _ h1 ⟨γ, h2⟩ h3 => by
    have h4 : L.nH = 0 := by omega
    have h5 := nO_zero_of_nH h4
    omega)

/-- All terms contain `ε`. -/
theorem coeff_eps_zero (b : ℕ) : F 0 b = 0 := by
  rw [coeff_eq_base (TL_zero_of (h 0 b) fun L hL h1 ⟨γ, h2⟩ h3 => by
    have := nH_le_nO' hL
    omega)]
  simp [baseSeries]

theorem coeff_u_zero' {a : ℕ} (ha : a ≠ 1) : F a 0 = 0 := by
  rw [coeff_u_zero h a]
  simp [baseSeries, ha]

variable (K : ℕ)

theorem eval_cs : evalUnivIn K (F 1 0) = hcsIn (glSuper K) := by
  rw [coeff_u_zero h 1, ← disk_eval.1 K]
  simp [baseSeries]

theorem eval_disc_one : evalUnivIn K (F 1 1) = lam • disk0In (glSuper K) := by
  have h1 : baseSeries lam 1 1 = lam • combIn (diskMono 0 0) := by simp [baseSeries]
  rw [coeff_u_one h (by norm_num), h1, map_smul, disk_eval.2]
  exact congrArg _ (disk1R0_zero _)

omit h in
theorem eval_disc_two : evalUnivIn K (F 2 1) =
    lam • (-(2 : ℂ)⁻¹ • disk10In (glSuper K)) + evalUnivIn K ((F - baseSeries lam) 2 1) := by
  have h1 : baseSeries lam 2 1 = lam • combIn (diskMono 1 0) := by
    simp [baseSeries, Fin.sum_univ_four, Finset.sum_range_succ]
  have h2 : F 2 1 = baseSeries lam 2 1 + (F - baseSeries lam) 2 1 := by
    rw [Pi.sub_apply, Pi.sub_apply, add_sub_cancel]
  rw [h2, map_add, h1, map_smul, disk_eval.2]
  exact congrArg (fun x => lam • x + _) (disk1R1_zero _)

theorem eval_disc_three : evalUnivIn K (F 3 1) =
    lam • (disk1R2 (glSuper K) 0 + disk1R0 (glSuper K) 1) := by
  have h1 : baseSeries lam 3 1 = lam • (combIn (diskMono 2 0) + combIn (diskMono 0 1)) := by
    simp [baseSeries, Fin.sum_univ_four, Finset.sum_range_succ]
    abel
  rw [coeff_u_one h (by norm_num), h1, map_smul, map_add, disk_eval.2, disk_eval.2]
  rfl

theorem eval_disc_four : evalUnivIn K (F 4 1) =
    lam • (disk1R3 (glSuper K) 0 + disk1R1 (glSuper K) 1) := by
  have h1 : baseSeries lam 4 1 = lam • (combIn (diskMono 3 0) + combIn (diskMono 1 1)) := by
    simp [baseSeries, Fin.sum_univ_four, Finset.sum_range_succ]
    abel
  rw [coeff_u_one h (by norm_num), h1, map_smul, map_add, disk_eval.2, disk_eval.2]
  rfl

end Coefficients

/-- The cubic interaction of the closed fields has the normal form. -/
theorem exists_cubic {lam : ℂ} {F : USeries} (h : IsQuantization lam F) :
    ∃ c, (F - baseSeries lam) 2 1 = algToUnivIn (cubicAlg c) := by
  refine exists_cubicAlg (h.ext 2 1) fun s => ?_
  have h1 := h.inv.2 2 1 s
  have h2 := (base_type lam).2.1.2 2 1 s
  rw [Pi.sub_apply, Pi.sub_apply, map_sub, h1, h2, ← smul_sub]
  rfl

/-! ### Words -/

section Words

variable (A : TracedSuperAlg)

/-- The words of the Chern–Simons action. -/
def csWords : CombOf A := ∑ p : A.Index × A.Index × A.Index,
  Finsupp.single (hcsWord A p) ((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2)

/-- The words of the first disc. -/
def discWords : CombOf A := ∑ a : A.Index, Finsupp.single (disk0Word A a) (A.str (A.basis a))

theorem mem_support_sum {α ι : Type} [Fintype ι] {w : ι → α} {z : ι → ℂ} {P : α → Prop}
    (h : ∀ i, z i ≠ 0 → P (w i)) : ∀ y ∈ (∑ i, Finsupp.single (w i) (z i)).support, P y := by
  intro y hy
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hy)
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hi)
  refine h i fun h0 => ?_
  rw [h0, Finsupp.single_zero] at hi
  exact Finset.notMem_empty _ hi

theorem csWords_odd : IsOddComb A (csWords A) :=
  mem_support_sum fun p hp => hcsWord_degree_odd A fun h0 => hp (by rw [superCubic, h0]; ring)

theorem discWords_odd : IsOddComb A (discWords A) :=
  mem_support_sum fun _ ha => disk0Word_sign A (isOdd_eq_false_of_str A ha)

theorem csWords_sum : wordSumOf A (csWords A) = hcsIn A := by
  rw [csWords, map_sum, hcsIn, matStr_fieldA_cube, map_sum, Finset.smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [wordSumOf, Finsupp.linearCombination_single, hcsWord_wordClass, map_smul, smul_smul]

theorem discWords_sum : wordSumOf A (discWords A) = disk0In A := by
  rw [discWords, map_sum, disk0In, matStr, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [wordSumOf, Finsupp.linearCombination_single, disk0Word_wordClass, mul_smul_comm, map_smul]
  rfl

/-- **The bracket with the first disc.** -/
theorem bracketOf_disc (c : CombOf A) :
    bracketOf A (discWords A) c = (disk0Deriv A).toIn (wordSumOf A c) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add c c' hc hc' => rw [map_add, map_add, map_add, hc, hc']
  | single y z =>
    have h1 : wordSumOf A (Finsupp.single y z) = z • (trivialPairing (bcovOdd A) 3 0).wordClass y := by
      rw [wordSumOf, Finsupp.linearCombination_single]
    rw [h1, map_smul, ← disk0_binary, discWords, map_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [bracketOf, Finsupp.linearCombination_single, LinearMap.smul_apply,
      Finsupp.linearCombination_single, smul_comm]

/-- **The bracket with the Chern–Simons action.** -/
theorem bracketOf_cs (c : CombOf A) :
    bracketOf A (csWords A) c = hcsDerivIn A (wordSumOf A c) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add c c' hc hc' => rw [map_add, map_add, map_add, hc, hc']
  | single y z =>
    have h1 : wordSumOf A (Finsupp.single y z) = z • (trivialPairing (bcovOdd A) 3 0).wordClass y := by
      rw [wordSumOf, Finsupp.linearCombination_single]
    rw [h1, map_smul, ← hcs_binary_eq_hcsDerivIn, csWords, map_sum, LinearMap.sum_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [bracketOf, Finsupp.linearCombination_single, LinearMap.smul_apply,
      Finsupp.linearCombination_single, smul_comm]

end Words

end

/-! ## The equation for two closed fields -/

section

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Words for all coefficients -/

/-- The powers of the parameters which do not occur in a quantization. -/
def ZeroPower (a b : ℕ) : Prop := a = 0 ∨ (b = 0 ∧ a ≠ 1)

/-- **Words for the coefficients** of a quantization. Those of the Chern–Simons action and of the
first disc are fixed, and those of `ε² u` and `ε³ u` are given. -/
theorem exists_wordsAt {lam : ℂ} {F : USeries} (h : (F - baseSeries lam).Typed 3 3) (K : ℕ)
    {w₂ w₃ : CombOf (glSuper K)} (hw₂ : IsOddComb (glSuper K) w₂)
    (hs₂ : wordSumOf (glSuper K) w₂ = evalUnivIn K (F 2 1)) (hw₃ : IsOddComb (glSuper K) w₃)
    (hs₃ : wordSumOf (glSuper K) w₃ = evalUnivIn K (F 3 1)) :
    ∃ c, WordsAt K F c ∧ (∀ a b, ZeroPower a b → c a b = 0) ∧ c 1 0 = csWords (glSuper K) ∧
      c 1 1 = lam • discWords (glSuper K) ∧ c 2 1 = w₂ ∧ c 3 1 = w₃ := by
  have hF := typed_of_sub h
  have hex : ∀ a b, ∃ c : CombOf (glSuper K), IsOddComb (glSuper K) c ∧
      wordSumOf (glSuper K) c = evalUnivIn K (F a b) := fun a b => by
    refine exists_oddWords ?_
    have h3 := reflectIn_eval_of_mem_TL (hF.1 a b) K
    rwa [ite_eq_right (by decide), neg_one_smul] at h3
  have hex' : ∀ a b, ∃ c : CombOf (glSuper K), IsOddComb (glSuper K) c ∧
      wordSumOf (glSuper K) c = evalUnivIn K (F a b) ∧ (ZeroPower a b → c = 0) ∧
        (a = 1 ∧ b = 0 → c = csWords (glSuper K)) ∧
          (a = 1 ∧ b = 1 → c = lam • discWords (glSuper K)) ∧ (a = 2 ∧ b = 1 → c = w₂) ∧
            (a = 3 ∧ b = 1 → c = w₃) := fun a b => by
    by_cases h0 : ZeroPower a b
    · have h1 : F a b = 0 := by
        rcases h0 with rfl | ⟨rfl, h0⟩
        · exact coeff_eps_zero h b
        · exact coeff_u_zero' h h0
      refine ⟨0, fun y hy => by simp at hy, by rw [h1, map_zero, map_zero], fun _ => rfl, ?_, ?_, ?_, ?_⟩
      all_goals
        rintro ⟨rfl, rfl⟩
        simp [ZeroPower] at h0
    by_cases h10 : a = 1 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h10
      exact ⟨_, csWords_odd _, (csWords_sum _).trans (eval_cs h K).symm, fun h => (h0 h).elim,
        fun _ => rfl, by simp, by simp, by simp⟩
    by_cases h11 : a = 1 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h11
      refine ⟨_, fun y hy => discWords_odd _ y (Finsupp.support_smul hy), ?_, fun h => (h0 h).elim,
        by simp, fun _ => rfl, by simp, by simp⟩
      rw [map_smul, discWords_sum, eval_disc_one h K]
    by_cases h21 : a = 2 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h21
      exact ⟨w₂, hw₂, hs₂, fun h => (h0 h).elim, by simp, by simp, fun _ => rfl, by simp⟩
    by_cases h31 : a = 3 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h31
      exact ⟨w₃, hw₃, hs₃, fun h => (h0 h).elim, by simp, by simp, by simp, fun _ => rfl⟩
    · obtain ⟨c, h1, h2⟩ := hex a b
      exact ⟨c, h1, h2, fun h => (h0 h).elim, fun h => (h10 h).elim, fun h => (h11 h).elim,
        fun h => (h21 h).elim, fun h => (h31 h).elim⟩
  choose c h1 h2 h3 h4 h5 h6 h7 using hex'
  exact ⟨c, ⟨h1, h2, h3 0 0 (.inl rfl)⟩, h3, h4 1 0 ⟨rfl, rfl⟩, h5 1 1 ⟨rfl, rfl⟩, h6 2 1 ⟨rfl, rfl⟩,
    h7 3 1 ⟨rfl, rfl⟩⟩

/-- Graphs with loops do not contribute to `ε^a u²` for `a ≠ 4`. -/
theorem noLoops_two {K : ℕ} {c : ℕ → ℕ → CombOf (glSuper K)} (hc : ∀ a b, ZeroPower a b → c a b = 0)
    {a₀ : ℕ} (ha : a₀ ≠ 4) : NoLoops c a₀ 2 := by
  rintro L a b hL hne ⟨h1, h2⟩
  have h3 : ∀ v, b v = 0 := fun v => by
    have h4 := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  have h4 : ∀ v, a v = 1 := fun v => by
    by_contra h5
    exact hne v (hc _ _ (.inr ⟨h3 v, h5⟩))
  have h5 : L = 1 := by omega
  subst h5
  rw [Finset.sum_congr rfl fun v _ => h4 v] at h1
  simp at h1
  exact ha h1.symm

/-! ### The Chern–Simons action does not contribute -/

namespace TestWaves

variable {n : ℕ} {W : TestWaves (glSuper 1) n}

/-- The square of the open field vanishes, so the bracket with the Chern–Simons action does, too. -/
theorem form_hcs (hW : W.Abelian) (x : In (bcovOdd (glSuper 1)) 3) :
    W.form (hcsDerivIn (glSuper 1) x) = 0 := by
  refine W.toWaveModes.form_derivation W.amp W.compatible W.balanced (hcsOddDeriv (glSuper 1))
    (fun i => ?_) x
  cases i with
  | closed I k => exact map_zero _
  | openF d =>
    change W.eval (-(gradeSign ((glSuper 1).isOdd d)) •
      matMul (glSuper 1) (fieldA (glSuper 1)) (fieldA (glSuper 1)) d) = 0
    have h1 : W.comb (W.op entry) * W.comb (W.op entry) = 0 :=
      W.comb_mul_self fun r hr => (W.op_odd entry r hr).trans rfl
    rw [map_smul, (isEntry_fieldA hW).mul (isEntry_fieldA hW) d, h1, ite_self, smul_zero]

/-- **The equation for two closed fields**: only the coefficients of `u` contribute. -/
theorem sum_brackets (hW : W.Abelian) {F : USeries} {c : ℕ → ℕ → CombOf (glSuper 1)}
    (hF : F.Typed 3 0) (hF0 : F 0 0 = 0) (hd : F.Defect 0) (hc : WordsAt 1 F c)
    (hz : ∀ a b, ZeroPower a b → c a b = 0) (hcs : c 1 0 = csWords (glSuper 1)) {a₀ : ℕ}
    (ha : a₀ ≠ 4) : ∑ q ∈ Finset.antidiagonal a₀,
      W.form (bracketOf (glSuper 1) (c q.1 1) (c q.2 1)) = 0 := by
  have h1 := congrArg W.form (defect_binary hF hF0 hd hc (noLoops_two hz ha))
  rw [show (0 : USeries) a₀ 2 = 0 from rfl, map_zero, map_zero, map_add, W.form_tDivIn, zero_add,
    map_smul, map_sum, Finset.sum_product] at h1
  have h2 := (smul_eq_zero.mp h1.symm).resolve_left (by norm_num)
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h2
  have h3 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h4 : W.form (bracketOf (glSuper 1) (c q.1 0) (c q.2 2)) = 0 := by
    by_cases hq : q.1 = 1
    · rw [hq, hcs, bracketOf_cs, form_hcs hW]
    · rw [hz _ _ (.inr ⟨rfl, hq⟩), map_zero, LinearMap.zero_apply, map_zero]
  have h5 : W.form (bracketOf (glSuper 1) (c q.1 2) (c q.2 0)) = 0 := by
    by_cases hq : q.2 = 1
    · rw [hq, bracketOf_symm _ (hc.odd 1 0) (hc.odd q.1 2), hcs, bracketOf_cs, form_hcs hW]
    · rw [hz _ _ (.inr ⟨rfl, hq⟩), map_zero, map_zero]
  rw [h4, h5, zero_add, add_zero]

end TestWaves

end

end BCOV.CubicTerm
end

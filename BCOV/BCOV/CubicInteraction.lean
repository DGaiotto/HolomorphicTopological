module

public import BCOV.CubicTerm.ClosedWords
public import BCOV.CubicTerm.Volume

/-!
# The cubic interaction of the closed fields

**The cubic interaction of the closed fields** in a quantization with disk coupling `lam` is `lam`
times that of Kodaira–Spencer gravity (`IsQuantization.cubic_eq`): the coefficient of `ε² u` is `lam`
times the sum of the coupling `-½ ∑_a μ_a STr(A ∂_a A)` of the disc with two open letters and of

`Q_0 Q_1 Q_2 (μ_∅³/6) = ½ μ_∅ μ_∅ μ_{012} + ∑_a ± μ_∅ μ_a μ_{aᶜ} + μ_0 μ_1 μ_2`.

Here `μ_I = μ_{I,0}`, and `Q_a` is the odd derivation which inserts the index `a`, so this is the
integral of `μ³/6` over the odd variables of the superfield `μ` with the components `μ_I`. The
coupling of one closed field to the disc determines this interaction.
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Rank 0 -/

/-- The algebra `gl(0|0)` is zero. -/
instance : IsEmpty (glSuper 0).Index := ⟨fun b => (b.1.elim Fin.elim0 Fin.elim0 : False)⟩

theorem csWords_zero : csWords (glSuper 0) = 0 := by
  unfold csWords
  exact Finset.sum_eq_zero fun p _ => isEmptyElim p.1

theorem discWords_zero : discWords (glSuper 0) = 0 := by
  unfold discWords
  exact Finset.sum_eq_zero fun a _ => isEmptyElim a

theorem matStr_zero (f : MatAlg (glSuper 0)) : matStr (glSuper 0) f = 0 :=
  Finset.sum_eq_zero fun a _ => isEmptyElim a

/-- The words of the cubic interaction with the known coefficients. -/
theorem cubicWords_five (A : TracedSuperAlg) {c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ}
    (hc : ∀ a b, a ≠ b → c.2.1 a b = 0) : cubicWords A c = ∑ p : Fin 5,
      Finsupp.single (word3 A (fiveWords p))
        ((![c.1, c.2.1 0 0, c.2.1 1 1, c.2.1 2 2, c.2.2] : Fin 5 → ℂ) p) := by
  have h : ∑ a, ∑ b, Finsupp.single (closedWord A ∅ {a} {b}ᶜ) (c.2.1 a b) =
      ∑ a, Finsupp.single (closedWord A ∅ {a} {a}ᶜ) (c.2.1 a a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_eq_single a (fun b _ hb => ?_) fun h => (h (Finset.mem_univ _)).elim
    rw [hc a b (Ne.symm hb), Finsupp.single_zero]
  rw [cubicWords, h, Fin.sum_univ_three, Fin.sum_univ_five]
  simp only [add_assoc]
  rfl

theorem fiveWords_card : ∀ p : Fin 5, ((fiveWords p 0).card + (fiveWords p 1).card +
    (fiveWords p 2).card) % 2 = 1 := by decide

/-- The closed quartic equation on the four waves. -/
theorem form_cubic_cubic (e : Fin 5 → ℂ) : prodWaves.form (bracketOf (glSuper 0)
    (∑ p, Finsupp.single (word3 (glSuper 0) (fiveWords p)) (e p))
      (∑ p, Finsupp.single (word3 (glSuper 0) (fiveWords p)) (e p))) =
        2 * (e 1 * e 4 + e 1 * e 2) := by
  have h1 (p q : Fin 5) : prodWaves.form ((bcovEmb (glSuper 0)).effBinaryContraction
      (doubledPairing (glSuper 0)) (word3 (glSuper 0) (fiveWords p))
        (word3 (glSuper 0) (fiveWords q))) =
          (valZ prodModes prodCl (fiveWords p) (fiveWords q) : ℂ) :=
    prodWaves.form_closedWords (by norm_num) (fiveWords_card p) _
  have h2 : prodWaves.form (bracketOf (glSuper 0)
      (∑ p, Finsupp.single (word3 (glSuper 0) (fiveWords p)) (e p))
        (∑ p, Finsupp.single (word3 (glSuper 0) (fiveWords p)) (e p))) =
      ∑ q, ∑ p, e q * e p * (valZ prodModes prodCl (fiveWords p) (fiveWords q) : ℂ) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [form_bracket_single, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [h1, mul_assoc]
  rw [h2]
  simp only [five_values, five_values'.1, five_values'.2, Fin.sum_univ_five]
  simp
  ring

/-- **The coefficient of** `μ_0 μ_1 μ_2`. -/
theorem cubic_product {lam : ℂ} {F : USeries} (h : IsQuantization lam F)
    {c : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ} (hc : (F - baseSeries lam) 2 1 = algToUnivIn (cubicAlg c)) :
    c.2.2 = lam := by
  obtain ⟨hF, hF0⟩ := typed_of_sub h.ext
  have hs₂ : wordSumOf (glSuper 0) (cubicWords (glSuper 0) c) = evalUnivIn 0 (F 2 1) := by
    have h1 : disk10In (glSuper 0) = 0 := Finset.sum_eq_zero fun k _ => by
      rw [matStr_zero, mul_zero, map_zero]
    rw [eval_disc_two 0, hc, cubicWords_sum, h1, smul_zero, smul_zero, zero_add]
  obtain ⟨w₃, hw₃, hs₃⟩ := exists_oddWords_coeff h.ext 0 3 1
  obtain ⟨e, he, hz, hcs, h11, h21, -⟩ := exists_wordsAt h.ext 0 (cubicWords_odd _ c) hs₂ hw₃ hs₃
  have hz0 (a : ℕ) : e a 0 = 0 := by
    by_cases ha : a = 1
    · rw [ha, hcs, csWords_zero]
    · exact hz _ _ (.inr ⟨rfl, ha⟩)
  have hn : NoLoops e 4 2 := by
    rintro L a b hL hne ⟨-, h2⟩
    have h4 := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    refine hne 0 ?_
    rw [show b 0 = 0 by omega]
    exact hz0 _
  have h1 := congrArg prodWaves.form (defect_binary hF hF0 h.defect he hn)
  rw [show (0 : USeries) 4 2 = 0 from rfl, map_zero, map_zero, map_add, prodWaves.form_tDivIn,
    zero_add, map_smul, map_sum] at h1
  have h2 := (smul_eq_zero.mp h1.symm).resolve_left (by norm_num)
  rw [Finset.sum_eq_single ((2, 2), (1, 1))] at h2
  · -- the coefficients which are known
    have h3 (a b : Fin 3) (hab : a ≠ b) : c.2.1 a b = 0 := by
      rw [cubic_mixed h hc, ite_eq_right (Ne.symm hab)]
    dsimp only at h2
    rw [h21, cubicWords_five _ h3, form_cubic_cubic] at h2
    have h4 : c.2.1 0 0 = lam := by
      rw [cubic_mixed h hc, ite_eq_left rfl]
      norm_num [complSign]
    have h5 : c.2.1 1 1 = -lam := by
      rw [cubic_mixed h hc, ite_eq_left rfl]
      norm_num [complSign]
    change 2 * (c.2.1 0 0 * c.2.2 + c.2.1 0 0 * c.2.1 1 1) = 0 at h2
    rw [h4, h5] at h2
    have h6 : lam * (c.2.2 - lam) = 0 := by linear_combination (1 / 2 : ℂ) * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left h.lam_ne_zero)
  · rintro ⟨⟨a, a'⟩, b, b'⟩ hq hne
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp hq
    have h5 : a + a' = 4 := Finset.mem_antidiagonal.mp h3
    have h6 : b + b' = 2 := Finset.mem_antidiagonal.mp h4
    dsimp only
    have h7 : e 1 1 = 0 := by rw [h11, discWords_zero, smul_zero]
    have h0 (b : ℕ) : e 0 b = 0 := hz 0 b (.inl rfl)
    have h8 : e a b = 0 ∨ e a' b' = 0 := by
      have h9 : b = 0 ∨ b' = 0 ∨ (b = 1 ∧ b' = 1) := by omega
      rcases h9 with rfl | rfl | ⟨rfl, rfl⟩
      · exact .inl (hz0 a)
      · exact .inr (hz0 a')
      · have h10 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
        rcases h10 with rfl | rfl | rfl | rfl | rfl
        · exact .inl (h0 1)
        · exact .inl h7
        · obtain rfl : a' = 2 := by omega
          exact (hne rfl).elim
        · obtain rfl : a' = 1 := by omega
          exact .inr h7
        · obtain rfl : a' = 0 := by omega
          exact .inr (h0 1)
    rcases h8 with h8 | h8
    · rw [h8, map_zero, LinearMap.zero_apply, map_zero]
    · rw [h8, map_zero, map_zero]
  · intro hq
    exact (hq (by decide)).elim

/-! ### The cubic interaction -/

/-- The coefficients of the cubic interaction of Kodaira–Spencer gravity. -/
def gravityCubic : ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ :=
  (1 / 2, fun a b => if a = b then complSign a else 0, 1)

end BCOV.CubicTerm

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg CubicTerm
open scoped Classical

/-- **The cubic interaction of Kodaira–Spencer gravity**, `Q_0 Q_1 Q_2 (μ_∅³/6)`, where `Q_a` is the odd
derivation which inserts the index `a`, that is `Q_a μ_I = insertSign a I • μ_{I ∪ {a}}`. This is the
integral of `μ³/6` over the odd variables of the superfield `μ` with the components `μ_I = μ_{I,0}`.
The sign in the second term is the one of the permutation `(a, aᶜ)`. -/
def kodairaSpencerCubic : UnivAlg :=
  let μ (I : Finset (Fin 3)) : UnivAlg := univGen (.closed I 0 0)
  (1 / 2 : ℂ) • (μ ∅ * (μ ∅ * μ Finset.univ)) +
    ∑ a : Fin 3, shuffleSign {a} {a}ᶜ • (μ ∅ * (μ {a} * μ {a}ᶜ)) + μ {0} * (μ {1} * μ {2})

theorem shuffleSign_single (a : Fin 3) : shuffleSign {a} {a}ᶜ = (complSign a : ℂ) := by
  have h (a : Fin 3) : inversions {a} {a}ᶜ = a.val := by revert a; decide
  rw [shuffleSign, ite_eq_left ⟨disjoint_compl_right, Finset.union_compl _⟩, h]
  fin_cases a <;> norm_num [complSign]

theorem kodairaSpencerCubic_eq : kodairaSpencerCubic = cubicAlg gravityCubic := by
  have h (a : Fin 3) : ∑ b, (if a = b then (complSign a : ℂ) else 0) •
      (letterC ∅ * (letterC {a} * letterC {b}ᶜ)) =
        (complSign a : ℂ) • (letterC ∅ * (letterC {a} * letterC {a}ᶜ)) := by
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), zero_smul])
      fun h => (h (Finset.mem_univ _)).elim, ite_eq_left rfl]
  unfold kodairaSpencerCubic
  simp only [cubicAlg, gravityCubic, LinearMap.coe_mk, AddHom.coe_mk, h, shuffleSign_single, one_smul]
  rfl

/-- **The cubic interaction of the closed fields** in a quantization with disk coupling `lam` is `lam`
times that of Kodaira–Spencer gravity. -/
theorem IsQuantization.cubic_eq {lam : ℂ} {F : USeries} (h : IsQuantization lam F) :
    (F - baseSeries lam) 2 1 = lam • algToUnivIn kodairaSpencerCubic := by
  rw [kodairaSpencerCubic_eq]
  obtain ⟨c, hc⟩ := exists_cubic h
  have h1 : c = lam • gravityCubic := by
    refine Prod.ext ?_ (Prod.ext (funext fun a => funext fun b => ?_) ?_)
    · rw [cubic_top h hc]
      change _ = lam * (1 / 2)
      ring
    · rw [cubic_mixed h hc b a]
      change _ = lam * (if a = b then (complSign a : ℂ) else 0)
      by_cases hab : a = b
      · rw [ite_eq_left hab, ite_eq_left hab.symm, hab, mul_comm]
      · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab), mul_zero]
    · rw [cubic_product h hc]
      change _ = lam * 1
      ring
  rw [hc, h1, map_smul, map_smul]

/-- **The interaction of three closed fields without loops**, that is the coefficient of `ε² u` at
rank 0. -/
theorem IsQuantization.cubic_rank_zero {lam : ℂ} {F : USeries} (h : IsQuantization lam F) :
    evalUnivIn 0 (F 2 1) = lam • evalUnivIn 0 (algToUnivIn kodairaSpencerCubic) := by
  have h1 : disk10In (glSuper 0) = 0 := Finset.sum_eq_zero fun k _ => by
    rw [matStr_zero, mul_zero, map_zero]
  rw [eval_disc_two 0, h.cubic_eq, h1, smul_zero, smul_zero, zero_add, map_smul]

end BCOV
end

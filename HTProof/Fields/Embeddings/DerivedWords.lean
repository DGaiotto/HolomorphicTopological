module

public import HTProof.Fields.Embeddings.Brackets

/-!
# The action of an odd derivation on words

Layer F. An odd derivation which maps each field to a linear combination of derivatives of other fields maps a word to the sum over its letters,
in which one letter is replaced, with the sign of the odd letters in front of it. This holds in the algebra
(`OddJetDeriv.ofCoeff_toAlg_realize_tensorJets`) and for local functionals (`OddJetDeriv.ofCoeff_toIn_wordClass`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Koszul LoopPolynomial Graph MvPolynomial TensorProduct

open scoped Classical

section OddDerivOfCoeff

variable {ι₁ : Type} {odd₁ : ι₁ → Bool} {H T : ℕ}

/-- The odd derivation `D φ_i = ∑_k d_{ik}(∂) φ_k`, for polynomials `d_{ik}` in the derivatives which are not zero only between fields
of opposite parity. -/
def OddJetDeriv.ofCoeff (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i) : OddJetDeriv odd₁ H where
  gen i := (d i).sum fun k P => polyDeriv odd₁ P (jet odd₁ k 0)
  const_zero i := by
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun k _ => polyDeriv_constant odd₁ _ (constant_jet _ k 0)
  parity_flip i := by
    rw [Finsupp.sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [polyDeriv_reflect, reflect_jet, map_smul]
    have hf := hflip i k (Finsupp.mem_support_iff.mp hk)
    have hfs : fieldSign odd₁ k = -fieldSign odd₁ i := by
      simp only [fieldSign, hf]
      cases odd₁ i <;> simp
    rw [hfs]

/-- The word in which the letter at the position `pos` is replaced by the term with the field `k` in its derivative. -/
def derivWord (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ) (y : JetWord ι₁ H)
    (pos : Fin y.len) (k : (d (y.label pos)).support) : JetWord ι₁ H where
  len := y.len
  pos := y.pos
  label := Function.update y.label pos k.val
  jet := Function.update y.jet pos (d (y.label pos) k.val * y.jet pos)

theorem oddPlaces_update_flip (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    {l : ℕ} (a : Fin l → ι₁) (pos : Fin l) (k : (d (a pos)).support) :
    (∀ q, q ≠ pos → (q ∈ oddPlaces odd₁ (Function.update a pos k.val) ↔ q ∈ oddPlaces odd₁ a)) ∧
    (pos ∈ oddPlaces odd₁ (Function.update a pos k.val) ↔ pos ∉ oddPlaces odd₁ a) := by
  have hk := hflip (a pos) k.val (Finsupp.mem_support_iff.mp k.prop)
  constructor
  · intro q hne
    simp [oddPlaces, Function.update_of_ne hne]
  · simp only [oddPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self, hk]
    cases odd₁ (a pos) <;> simp

theorem card_pow_flip_one {l : ℕ} (s s' : Finset (Fin l)) (pos : Fin l)
    (hne : ∀ q, q ≠ pos → (q ∈ s' ↔ q ∈ s)) (hflip : pos ∈ s' ↔ pos ∉ s) :
    (-1 : ℂ) ^ s'.card = -(-1 : ℂ) ^ s.card := by
  by_cases hp : pos ∈ s
  · have hp' : pos ∉ s' := fun h => (hflip.mp h) hp
    have hs : s = insert pos s' := by
      ext q
      by_cases hq : q = pos
      · subst hq; simp [hp]
      · simp [hq, hne q hq]
    rw [hs, Finset.card_insert_of_notMem hp', pow_succ]
    ring
  · have hp' : pos ∈ s' := hflip.mpr hp
    have hs' : s' = insert pos s := by
      ext q
      by_cases hq : q = pos
      · subst hq; simp [hp']
      · simp [hq, hne q hq]
    rw [hs', Finset.card_insert_of_notMem hp, pow_succ]
    ring

theorem derivWord_degree_pow (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    (y : JetWord ι₁ H) (pos : Fin y.len) (k : (d (y.label pos)).support) :
    (-1 : ℂ) ^ degree odd₁ (derivWord d y pos k) = -(-1 : ℂ) ^ degree odd₁ y := by
  have h := oddPlaces_update_flip d hflip y.label pos k
  exact card_pow_flip_one (oddPlaces odd₁ y.label)
    (oddPlaces odd₁ (derivWord d y pos k).label) pos h.1 h.2

/-- The Leibniz rule for the product of the letters of a word. -/
theorem OddJetDeriv.ofCoeff_toAlg_realize_tensorJets
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    {l : ℕ} (a : Fin l → ι₁) (u : Fin l → MvPolynomial (Fin H) ℂ) :
    (OddJetDeriv.ofCoeff d hflip).toAlg
        (((trivialPairing odd₁ H T).fields.letters a).realize (tensorJets u)) =
      ∑ pos : Fin l, wordPrefixSign odd₁ a pos •
        ∑ k : (d (a pos)).support,
          ((trivialPairing odd₁ H T).fields.letters (Function.update a pos k.val)).realize
            (tensorJets (Function.update u pos (d (a pos) k.val * u pos))) := by
  let D := OddJetDeriv.ofCoeff d hflip
  have hpoly : ∀ (P : MvPolynomial (Fin H) ℂ) (x : Alg odd₁ H),
      D.toAlg (polyDeriv odd₁ P x) = polyDeriv odd₁ P (D.toAlg x) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => intro x; simp
    | add P Q hP hQ => intro x; simp [map_add, hP, hQ]
    | mul_X P b hP =>
      intro x
      simp only [map_mul, mul_apply_eq_comp, polyDeriv_X]
      rw [hP, D.toAlg_deriv]
  have hsingle : ∀ (i : ι₁) (P : MvPolynomial (Fin H) ℂ),
      D.toAlg (polyDeriv odd₁ P (jet odd₁ i 0)) =
        ∑ k : (d i).support, polyDeriv odd₁ (d i k.val * P) (jet odd₁ k.val 0) := by
    intro i P
    rw [hpoly, D.toAlg_jet_zero]
    change polyDeriv odd₁ P ((d i).sum fun k Q => polyDeriv odd₁ Q (jet odd₁ k 0)) = _
    rw [Finsupp.sum, map_sum, ← Finset.sum_coe_sort (d i).support]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (d i k.val) P, map_mul, mul_apply_eq_comp]
  -- Induction on `l` using `realize_tensorJets_eq_orderedProduct`.
  simp_rw [realize_tensorJets_eq_orderedProduct (trivialPairing odd₁ H T)]
  change D.toAlg (orderedProduct fun r => polyDeriv odd₁ (u r) (jet odd₁ (a r) 0)) =
    ∑ pos : Fin l, wordPrefixSign odd₁ a pos •
      ∑ k : (d (a pos)).support,
        orderedProduct fun r => polyDeriv odd₁
          (Function.update u pos (d (a pos) k.val * u pos) r)
          (jet odd₁ (Function.update a pos k.val r) 0)
  induction l with
  | zero =>
    simp only [orderedProduct, Finset.univ_eq_empty, Finset.sum_empty]
    rw [show (1 : Alg odd₁ H) = algebraMap ℂ (Alg odd₁ H) 1 from (map_one _).symm]
    exact D.toAlg_scalar 1
  | succ l ih =>
    rw [orderedProduct, D.toAlg_mul, hsingle (a 0) (u 0),
      polyDeriv_reflect, reflect_jet, map_smul,
      show (fun i : Fin l => polyDeriv odd₁ (u i.succ) (jet odd₁ (a i.succ) 0)) =
        (fun r => polyDeriv odd₁ ((u ∘ Fin.succ) r) (jet odd₁ ((a ∘ Fin.succ) r) 0)) from rfl,
      ih (a ∘ Fin.succ) (u ∘ Fin.succ), Fin.sum_univ_succ]
    congr 1
    · -- `pos = 0` term
      have hpref0 : wordPrefixSign odd₁ a 0 = 1 := by
        unfold wordPrefixSign
        have hemp : (oddPlaces odd₁ a).filter (· < (0 : Fin (l + 1))) = ∅ := by
          ext r; simp
        rw [hemp, Finset.card_empty, pow_zero]
      rw [hpref0, one_smul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [orderedProduct]
      simp [Fin.succ_ne_zero]
    · -- `pos = r.succ` terms
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun pos _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Finset.mul_sum]
      have hsign : fieldSign odd₁ (a 0) * wordPrefixSign odd₁ (a ∘ Fin.succ) pos =
          wordPrefixSign odd₁ a pos.succ := by
        unfold wordPrefixSign
        let s' := (oddPlaces odd₁ (a ∘ Fin.succ)).filter (· < pos)
        have hmap : (oddPlaces odd₁ a).filter (· < pos.succ) =
            (if odd₁ (a 0) = true then {0} else ∅) ∪ s'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext r
          refine Fin.cases ?_ (fun r' => ?_) r
          · split_ifs with h0 <;> simp [oddPlaces, h0]
          · split_ifs <;> simp [s', oddPlaces]
        have hdisj : Disjoint (if odd₁ (a 0) = true then ({0} : Finset (Fin (l + 1))) else ∅)
            (s'.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
          split_ifs <;> simp [Fin.succ_ne_zero]
        rw [hmap, Finset.card_union_of_disjoint hdisj, Finset.card_map, pow_add]
        unfold fieldSign
        split_ifs <;> simp [s']
      rw [hsign]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [orderedProduct]
      simp only [Function.update_of_ne (Fin.succ_ne_zero pos).symm]
      congr 1
      congr 1
      funext r
      by_cases hr : r = pos
      · subst hr; simp
      · have hne : r.succ ≠ pos.succ := fun h => hr (Fin.succ_injective _ h)
        simp [hr, hne]

/-- The Leibniz rule for local functionals. -/
theorem OddJetDeriv.ofCoeff_toIn_realizeClass
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    {l : ℕ} (hl : 0 < l) (a : Fin l → ι₁) (P : Jets (Fin l) H) :
    (OddJetDeriv.ofCoeff d hflip).toIn
        ((trivialPairing odd₁ H T).realizeClass a (jetClass l H P)) =
      ∑ pos : Fin l, wordPrefixSign odd₁ a pos •
        ∑ k : (d (a pos)).support,
          (trivialPairing odd₁ H T).realizeClass (Function.update a pos k.val)
            (jetClass l H (placeJet pos (d (a pos) k.val) * P)) := by
  let D := OddJetDeriv.ofCoeff d hflip
  have hlin : ∀ (q : Fin l × Fin H →₀ ℕ),
      D.toIn ((trivialPairing odd₁ H T).realizeClass a (jetClass l H (tensorJets (separate q)))) =
        ∑ pos : Fin l, wordPrefixSign odd₁ a pos •
          ∑ k : (d (a pos)).support,
            (trivialPairing odd₁ H T).realizeClass (Function.update a pos k.val)
              (jetClass l H (placeJet pos (d (a pos) k.val) * tensorJets (separate q))) := by
    intro q
    have hconst₁ : constant odd₁ H
        (((trivialPairing odd₁ H T).fields.letters a).realize (tensorJets (separate q))) = 0 := by
      cases l with
      | zero => omega
      | succ l =>
        rw [tensor_separate, Letters.realize_monomial, one_smul, Letters.word, orderedProduct,
          map_mul]
        change constant odd₁ H (jet odd₁ (a 0) _) * _ = 0
        rw [constant_jet, zero_mul]
    have hconst₂ : ∀ (pos : Fin l) (k : (d (a pos)).support),
        constant odd₁ H
          (((trivialPairing odd₁ H T).fields.letters (Function.update a pos k.val)).realize
            (tensorJets (Function.update (separate q) pos (d (a pos) k.val * separate q pos)))) = 0 := by
      intro pos k
      rw [realize_tensorJets_eq_orderedProduct (trivialPairing odd₁ H T)]
      cases l with
      | zero => omega
      | succ l =>
        rw [orderedProduct, map_mul, polyDeriv_constant odd₁ _ (constant_jet _ _ 0), zero_mul]
    have htens : ∀ (pos : Fin l) (k : (d (a pos)).support),
        placeJet pos (d (a pos) k.val) * tensorJets (separate q) =
          tensorJets (Function.update (separate q) pos (d (a pos) k.val * separate q pos)) := by
      intro pos k
      unfold tensorJets placeJet
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ pos),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ pos), ← mul_assoc, ← map_mul]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    simp_rw [htens]
    rw [PairingData.realizeClass_apply]
    change (totalsOp odd₁ H).mkQ (D.toOp (remove odd₁ H _)) = _
    have hrm : (remove odd₁ H (((trivialPairing odd₁ H T).fields.letters a).realize
        (tensorJets (separate q)))).val =
        ((trivialPairing odd₁ H T).fields.letters a).realize (tensorJets (separate q)) := by
      rw [remove_val, hconst₁, map_zero, sub_zero]
    have hop : D.toOp (remove odd₁ H (((trivialPairing odd₁ H T).fields.letters a).realize
        (tensorJets (separate q)))) =
        ∑ pos : Fin l, wordPrefixSign odd₁ a pos •
          ∑ k : (d (a pos)).support,
            remove odd₁ H (((trivialPairing odd₁ H T).fields.letters (Function.update a pos k.val)).realize
              (tensorJets (Function.update (separate q) pos (d (a pos) k.val * separate q pos)))) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      change D.toAlg (remove odd₁ H _).val = _
      rw [hrm, OddJetDeriv.ofCoeff_toAlg_realize_tensorJets (T := T) d hflip a (separate q)]
      refine Finset.sum_congr rfl fun pos _ => ?_
      rw [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [remove_val, hconst₂ pos k, map_zero, sub_zero]
    rw [hop, map_sum]
    refine Finset.sum_congr rfl fun pos _ => ?_
    rw [map_smul, map_sum]
    rfl
  clear hl
  rw [← separate_sum P]
  calc
    D.toIn ((trivialPairing odd₁ H T).realizeClass a (jetClass l H
        (∑ p : P.support, P.coeff p.val • tensorJets (separate p.val))))
      = ∑ p : P.support, P.coeff p.val •
          ∑ pos : Fin l, wordPrefixSign odd₁ a pos •
            ∑ k : (d (a pos)).support,
              (trivialPairing odd₁ H T).realizeClass (Function.update a pos k.val)
                (jetClass l H (placeJet pos (d (a pos) k.val) * tensorJets (separate p.val))) := by
        simp only [map_sum, map_smul]
        exact Finset.sum_congr rfl fun p _ => congrArg (P.coeff p.val • ·) (hlin p.val)
    _ = ∑ pos : Fin l, wordPrefixSign odd₁ a pos •
          ∑ p : P.support, ∑ k : (d (a pos)).support,
            P.coeff p.val •
              (trivialPairing odd₁ H T).realizeClass (Function.update a pos k.val)
                (jetClass l H (placeJet pos (d (a pos) k.val) * tensorJets (separate p.val))) := by
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun pos _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    _ = ∑ pos : Fin l, wordPrefixSign odd₁ a pos •
          ∑ k : (d (a pos)).support,
            (trivialPairing odd₁ H T).realizeClass (Function.update a pos k.val)
              (jetClass l H (placeJet pos (d (a pos) k.val) *
                ∑ p : P.support, P.coeff p.val • tensorJets (separate p.val))) := by
        refine Finset.sum_congr rfl fun pos _ => ?_
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul]

/-- The derivation of the local functional of a word: the sum over its letters. -/
theorem OddJetDeriv.ofCoeff_toIn_wordClass
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    (y : JetWord ι₁ H) :
    (OddJetDeriv.ofCoeff d hflip).toIn ((trivialPairing odd₁ H T).wordClass y) =
      ∑ s : (pos : Fin y.len) × (d (y.label pos)).support,
        wordPrefixSign odd₁ y.label s.1 •
          (trivialPairing odd₁ H T).wordClass (derivWord d y s.1 s.2) := by
  unfold PairingData.wordClass
  rw [OddJetDeriv.ofCoeff_toIn_realizeClass (T := T) d hflip y.pos y.label (tensorJets y.jet),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun pos _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have htens : placeJet pos (d (y.label pos) k.val) * tensorJets y.jet =
      tensorJets (derivWord d y pos k).jet := by
    unfold tensorJets placeJet derivWord
    dsimp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ pos),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ pos), ← mul_assoc, ← map_mul]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [htens]
  rfl

end OddDerivOfCoeff

end HTProof.Pairing
end

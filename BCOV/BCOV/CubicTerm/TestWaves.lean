module

public import BCOV.CubicTerm.FirstDisc
public import HTProof.Fields.OddPlaneWaves

/-!
# Plane waves in the fields of BCOV theory

`TestWaves`: plane waves for the fields `μ_{I,0}`, where `∂ μ = 0`, and for the open fields.
At rank 1 the open field is chosen in the first diagonal entry of `gl(1|1)`. Then a supertrace is a
product, up to the rule for the components (`IsEntry.mul`, `IsEntry.str`).
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-- **Plane waves** for the fields without descendants. -/
structure TestWaves (A : TracedSuperAlg) (n : ℕ) extends WaveModes n 3 where
  /-- The amplitudes of `μ_{I,0}`. -/
  cl : Finset (Fin 3) → Fin n → ℤ
  /-- The amplitudes of the open fields. -/
  op : A.Index → Fin n → ℤ
  cl_odd : ∀ I r, cl I r ≠ 0 → odd r = decide (I.card % 2 = 1)
  op_odd : ∀ b r, op b r ≠ 0 → odd r = !A.isOdd b
  balanced : toWaveModes.Balanced
  /-- The fields satisfy `∂ μ = 0`. -/
  shell : ∀ I r a, a ∈ I → cl I r ≠ 0 → mom r a = 0

namespace TestWaves

variable {A : TracedSuperAlg} {n : ℕ} (W : TestWaves A n)

/-- The amplitudes of all fields. -/
def amp : BCOVField A → Fin n → ℤ
  | .closed I 0 => W.cl I
  | .closed _ (_ + 1) => 0
  | .openF b => W.op b

theorem compatible : W.Compatible W.amp (bcovOdd A) := by
  intro i r hi
  cases i with
  | openF b => exact W.op_odd b r hi
  | closed I k =>
    cases k with
    | zero => exact W.cl_odd I r hi
    | succ k => exact (hi rfl).elim

/-- **The evaluation on the plane waves.** -/
def eval : Alg (bcovOdd A) 3 →ₐ[ℂ] Module.End ℂ (Occ n → ℂ) := W.wave W.amp W.compatible

/-- **The linear form on local functionals.** -/
def form : In (bcovOdd A) 3 →ₗ[ℂ] ℂ := W.toWaveModes.form W.amp W.compatible W.balanced

theorem form_algToIn (hn : n ≠ 0) (x : Alg (bcovOdd A) 3) :
    W.form (algToIn (bcovOdd A) 3 x) = WaveModes.top (W.eval x) :=
  W.toWaveModes.form_algToIn W.amp W.compatible W.balanced hn x

theorem eval_jet (i : BCOVField A) : W.eval (jet (bcovOdd A) i 0) = W.comb (W.amp i) := by
  refine (W.wave_jet W.amp W.compatible i 0).trans (W.comb_congr (funext fun r => ?_))
  simp [WaveModes.jetAmp]

theorem eval_closed (I : Finset (Fin 3)) : W.eval (closedJet A I 0) = W.comb (W.cl I) :=
  W.eval_jet (.closed I 0)

theorem eval_closed_succ (I : Finset (Fin 3)) (k : ℕ) : W.eval (closedJet A I (k + 1)) = 0 :=
  (W.eval_jet (.closed I (k + 1))).trans W.comb_zero

theorem eval_open (b : A.Index) : W.eval (openJet A b) = W.comb (W.op b) := W.eval_jet (.openF b)

theorem eval_deriv (a : Fin 3) (x : Alg (bcovOdd A) 3) : W.eval ((derivatives (bcovOdd A) 3).D a x) =
    W.momentum a * W.eval x - W.eval x * W.momentum a := W.wave_deriv W.amp W.compatible a x

theorem eval_reflect (x : Alg (bcovOdd A) 3) : W.eval (reflectFields (bcovOdd A) 3 x) =
    W.parityOp * W.eval x * W.parityOp := W.wave_reflect W.amp W.compatible x

/-- The derivative of a letter. -/
theorem eval_deriv_comb (a : Fin 3) {x : Alg (bcovOdd A) 3} {v : Fin n → ℤ} (h : W.eval x = W.comb v) :
    W.eval ((derivatives (bcovOdd A) 3).D a x) = W.comb fun r => v r * W.mom r a := by
  rw [eval_deriv, h, W.momentum_comb]

/-- The derivative of a product. -/
theorem eval_deriv_mul (a : Fin 3) (x y : Alg (bcovOdd A) 3) :
    W.eval ((derivatives (bcovOdd A) 3).D a (x * y)) =
      W.eval ((derivatives (bcovOdd A) 3).D a x) * W.eval y +
        W.eval x * W.eval ((derivatives (bcovOdd A) 3).D a y) := by
  rw [Derivatives.leibniz, map_add, map_mul, map_mul]

/-! ### The differentials -/

theorem eval_tDivGen (i : BCOVField A) : W.eval ((tDivDeriv A).gen i) = 0 := by
  have h : (tDivDeriv A).gen i = tDivAlg A (jet (bcovOdd A) i 0) :=
    ((tDivDeriv A).toAlg_jet_zero i).symm
  rw [h]
  cases i with
  | openF b => rw [tDivAlg_open, map_zero]
  | closed I k =>
    cases k with
    | zero => rw [tDivAlg_closed_zero, map_zero]
    | succ k =>
      rw [tDivAlg_closed_succ, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_smul]
      have h1 : W.eval ((derivatives (bcovOdd A) 3).D a (jet (bcovOdd A) (.closed (insert a I) k) 0)) =
          0 := by
        rw [W.eval_deriv_comb a (W.eval_jet _)]
        refine (W.comb_congr (funext fun r => ?_)).trans W.comb_zero
        change W.amp (.closed (insert a I) k) r * W.mom r a = 0
        cases k with
        | succ k => exact zero_mul _
        | zero =>
          by_cases h2 : W.cl (insert a I) r = 0
          · exact mul_eq_zero_of_left h2 _
          · exact mul_eq_zero_of_right _ (W.shell _ r a (Finset.mem_insert_self a I) h2)
      rw [h1, smul_zero]

/-- The linear form vanishes on the image of `D_{t∂}`. -/
theorem form_tDivIn (x : In (bcovOdd A) 3) : W.form (tDivIn A x) = 0 :=
  W.toWaveModes.form_derivation W.amp W.compatible W.balanced (tDivDeriv A) W.eval_tDivGen x

end TestWaves

/-! ### One entry of `gl(1|1)` -/

/-- The first diagonal entry. -/
def entry : (glSuper 1).Index := (.inl 0, .inl 0)

theorem entry_even : (glSuper 1).isOdd entry = false := rfl

namespace TestWaves

variable {n : ℕ} (W : TestWaves (glSuper 1) n)

/-- Only the first diagonal entry of the open field is not zero. -/
def Abelian : Prop := ∀ b, b ≠ entry → W.op b = 0

/-- A matrix whose values have only the first diagonal entry. -/
def IsEntry (f : MatAlg (glSuper 1)) (X : Module.End ℂ (Occ n → ℂ)) : Prop :=
  ∀ c, W.eval (f c) = if c = entry then X else 0

variable {W}

theorem isEntry_fieldA (h : W.Abelian) : W.IsEntry (fieldA (glSuper 1)) (W.comb (W.op entry)) :=
  fun c => by
    rw [fieldA, W.eval_open]
    split_ifs with hc
    · rw [hc]
    · rw [h c hc, W.comb_zero]

theorem isEntry_derivA (h : W.Abelian) (a : Fin 3) : W.IsEntry (derivA (glSuper 1) a)
    (W.comb fun r => W.op entry r * W.mom r a) := fun c => by
  rw [derivA, openDerivJet, W.eval_deriv_comb a (W.eval_open c)]
  split_ifs with hc
  · rw [hc]
  · refine (W.comb_congr (funext fun r => ?_)).trans W.comb_zero
    rw [h c hc]
    exact zero_mul _

/-- **Products of matrices.** -/
theorem IsEntry.mul {f g : MatAlg (glSuper 1)} {X Y : Module.End ℂ (Occ n → ℂ)} (hf : W.IsEntry f X)
    (hg : W.IsEntry g Y) : W.IsEntry (matMul (glSuper 1) f g) (X * Y) := by
  intro c
  rw [matMul, map_sum, Finset.sum_eq_single entry]
  · rw [map_sum, Finset.sum_eq_single entry]
    · have h1 : matAct (glSuper 1) entry (f entry) = f entry := by
        unfold matAct
        rw [entry_even]
        rfl
      rw [map_smul, h1, map_mul W.eval, hf, hg, ite_eq_left rfl, ite_eq_left rfl, glBasis_repr_mul]
      by_cases hc : c = entry
      · subst hc
        rw [ite_eq_left ⟨rfl, rfl, rfl⟩, one_smul, ite_eq_left rfl]
      · rw [ite_eq_right hc, ite_eq_right, zero_smul]
        rintro ⟨-, h2, h3⟩
        exact hc (Prod.ext h2.symm h3.symm)
    · intro b _ hb
      rw [map_smul, map_mul W.eval, hg b, ite_eq_right hb, mul_zero, smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro a _ ha
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    have h1 : W.eval (matAct (glSuper 1) b (f a)) = 0 := by
      have h2 : W.eval (f a) = 0 := (hf a).trans (ite_eq_right ha)
      unfold matAct
      split_ifs
      · rw [W.eval_reflect, h2, mul_zero, zero_mul]
      · exact h2
    rw [map_smul, map_mul W.eval, h1, zero_mul, smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- **Supertraces.** -/
theorem IsEntry.str {f : MatAlg (glSuper 1)} {X : Module.End ℂ (Occ n → ℂ)} (hf : W.IsEntry f X) :
    W.eval (matStr (glSuper 1) f) = X := by
  rw [matStr, map_sum, Finset.sum_eq_single entry]
  · have h1 : (glSuper 1).str ((glSuper 1).basis entry) = 1 := by
      change ∑ i : Fin 1 ⊕ Fin 1, TracedSuperAlg.blockSign 1 i * glBasis 1 entry i i = _
      simp [glBasis_apply, entry, TracedSuperAlg.blockSign]
    rw [map_smul, hf, ite_eq_left rfl, h1, one_smul]
  · intro b _ hb
    rw [map_smul, hf, ite_eq_right hb, smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end TestWaves

/-- The second diagonal entry. -/
def entry' : (glSuper 1).Index := (.inr 0, .inr 0)

theorem entry_ne : entry' ≠ entry := by
  intro h
  exact Sum.inr_ne_inl (congrArg Prod.fst h)

theorem unitCoeff_entry (b : (glSuper 1).Index) :
    unitCoeff (glSuper 1) b = if b = entry ∨ b = entry' then 1 else 0 := by
  have hs : ∀ a : (Fin 1 ⊕ Fin 1) × (Fin 1 ⊕ Fin 1), (glSuper 1).str ((glSuper 1).basis a) =
      if a.1 = a.2 then TracedSuperAlg.blockSign 1 a.1 else 0 := by
    intro a
    change ∑ i : Fin 1 ⊕ Fin 1, TracedSuperAlg.blockSign 1 i * glBasis 1 a i i = _
    rw [Finset.sum_eq_single a.1]
    · rw [glBasis_apply]
      simp [eq_comm]
    · intro i _ hi
      rw [glBasis_apply, ite_eq_right (fun h => hi h.1.symm), mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hi : ∀ a b : (Fin 1 ⊕ Fin 1) × (Fin 1 ⊕ Fin 1), (glSuper 1).invMetric a b =
      if a.2 = b.1 ∧ a.1 = b.2 then TracedSuperAlg.blockSign 1 a.2 else 0 := fun _ _ => rfl
  change (Fin 1 ⊕ Fin 1) × (Fin 1 ⊕ Fin 1) at b
  change ∑ a : (Fin 1 ⊕ Fin 1) × (Fin 1 ⊕ Fin 1), _ = _
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_one, hs, hi]
  rcases b with ⟨b1 | b1, b2 | b2⟩ <;> rw [Subsingleton.elim b1 0, Subsingleton.elim b2 0] <;>
    simp only [TracedSuperAlg.blockSign, reduceCtorEq, ↓reduceIte, and_self, and_true, and_false,
      mul_zero, mul_one, zero_mul, add_zero, zero_add, neg_mul]
  · exact (ite_eq_left (Or.inl rfl)).symm
  · exact (ite_eq_right fun h => h.elim (fun h => Sum.inr_ne_inl (congrArg Prod.snd h))
      fun h => Sum.inl_ne_inr (congrArg Prod.fst h)).symm
  · exact (ite_eq_right fun h => h.elim (fun h => Sum.inr_ne_inl (congrArg Prod.fst h))
      fun h => Sum.inl_ne_inr (congrArg Prod.snd h)).symm
  · refine Eq.trans (by norm_num) (ite_eq_left (Or.inr ?_)).symm
    rfl

namespace TestWaves

variable {n : ℕ} {W : TestWaves (glSuper 1) n} (D : OddJetDeriv (bcovOdd (glSuper 1)) 3)

/-- The variation of a matrix has only the two diagonal entries `Y` and `Y'`. -/
def IsVar (W : TestWaves (glSuper 1) n) (f : MatAlg (glSuper 1)) (Y Y' : Module.End ℂ (Occ n → ℂ)) :
    Prop := ∀ c, W.eval (D.toAlg (f c)) = if c = entry then Y else if c = entry' then Y' else 0

variable {D}

/-- **The variation of a product.** -/
theorem IsEntry.varMul {f g : MatAlg (glSuper 1)} {X Y Y' X₂ Y₂ Y₂' : Module.End ℂ (Occ n → ℂ)}
    (hf : W.IsEntry f X) (hf' : IsVar D W f Y Y')
    (href : reflectFields (bcovOdd (glSuper 1)) 3 (f entry) = -f entry) (hg : W.IsEntry g X₂)
    (hg' : IsVar D W g Y₂ Y₂') : IsVar D W (matMul (glSuper 1) f g) (Y * X₂ - X * Y₂) 0 := by
  have hact (x : Alg (bcovOdd (glSuper 1)) 3) : matAct (glSuper 1) entry x = x := by
    unfold matAct
    rw [entry_even]
    rfl
  -- the terms of the product
  have h1 (a b : (glSuper 1).Index) : W.eval (D.toAlg (matAct (glSuper 1) b (f a) * g b)) =
      if a = entry ∧ b = entry then Y * X₂ - X * Y₂ else
        if a = entry' ∧ b = entry then Y' * X₂ else
          if a = entry ∧ b = entry' then
            W.eval (reflectFields (bcovOdd (glSuper 1)) 3 (matAct (glSuper 1) b (f a))) * Y₂'
          else 0 := by
    rw [D.toAlg_mul, map_add, map_mul W.eval, map_mul W.eval, hg b, hg' b]
    by_cases hb : b = entry
    · subst hb
      rw [hact, hf' a]
      by_cases ha : a = entry
      · subst ha
        rw [href, map_neg, hf entry]
        simp only [↓reduceIte, and_self]
        exact congrArg (_ + ·) (neg_mul X Y₂)
      · have h2 : W.eval (reflectFields (bcovOdd (glSuper 1)) 3 (f a)) = 0 := by
          rw [W.eval_reflect, hf a, ite_eq_right ha, mul_zero, zero_mul]
        rw [h2]
        by_cases ha' : a = entry' <;> simp [ha, ha', entry_ne]
    · by_cases ha : a = entry
      · by_cases hb' : b = entry' <;> simp [ha, hb, hb', entry_ne, entry_ne.symm]
      · have h3 : W.eval (f a) = 0 := (hf a).trans (ite_eq_right ha)
        have h2 : W.eval (reflectFields (bcovOdd (glSuper 1)) 3 (matAct (glSuper 1) b (f a))) = 0 := by
          rw [W.eval_reflect]
          unfold matAct
          split_ifs
          · rw [W.eval_reflect, h3]
            simp
          · rw [h3]
            simp
        rw [h2]
        simp [ha, hb]
  intro c
  have h2 : W.eval (D.toAlg (matMul (glSuper 1) f g c)) = ∑ a, ∑ b,
      (glSuper 1).basis.repr ((glSuper 1).basis a * (glSuper 1).basis b) c •
        W.eval (D.toAlg (matAct (glSuper 1) b (f a) * g b)) := by
    rw [matMul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, map_smul]
  rw [h2]
  simp only [h1, glBasis_repr_mul]
  rw [Finset.sum_eq_single entry, Finset.sum_eq_single entry]
  · by_cases hc : c = entry
    · subst hc
      rw [ite_eq_left ⟨rfl, rfl, rfl⟩, one_smul, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
    · have h3 : ¬((entry : (glSuper 1).Index).2 = entry.1 ∧ entry.1 = c.1 ∧ entry.2 = c.2) :=
        fun h => hc (Prod.ext h.2.1.symm h.2.2.symm)
      rw [ite_eq_right h3, zero_smul, ite_eq_right hc, ite_self]
  · intro b _ hb
    by_cases hb' : b = entry'
    · subst hb'
      have h3 : ¬((entry : (glSuper 1).Index).2 = (entry' : (glSuper 1).Index).1 ∧
          (entry : (glSuper 1).Index).1 = c.1 ∧ (entry' : (glSuper 1).Index).2 = c.2) :=
        fun h => Sum.inl_ne_inr h.1
      rw [ite_eq_right h3, zero_smul]
    · simp [hb, hb', entry_ne.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a = entry' ∧ b = entry
    · obtain ⟨rfl, rfl⟩ := hab
      have h3 : ¬((entry' : (glSuper 1).Index).2 = (entry : (glSuper 1).Index).1 ∧
          (entry' : (glSuper 1).Index).1 = c.1 ∧ (entry : (glSuper 1).Index).2 = c.2) :=
        fun h => Sum.inr_ne_inl h.1
      rw [ite_eq_right h3, zero_smul]
    · simp [ha, hab]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- **The variation of a supertrace.** -/
theorem IsVar.str {f : MatAlg (glSuper 1)} {Y : Module.End ℂ (Occ n → ℂ)} (hf : IsVar D W f Y 0) :
    W.eval (D.toAlg (matStr (glSuper 1) f)) = Y := by
  rw [matStr, map_sum, map_sum, Finset.sum_eq_single entry]
  · have h1 : (glSuper 1).str ((glSuper 1).basis entry) = 1 := by
      change ∑ i : Fin 1 ⊕ Fin 1, TracedSuperAlg.blockSign 1 i * glBasis 1 entry i i = _
      simp [glBasis_apply, entry, TracedSuperAlg.blockSign]
    rw [map_smul, map_smul, hf, ite_eq_left rfl, h1, one_smul]
  · intro b _ hb
    rw [map_smul, map_smul, hf, ite_eq_right hb, ite_self, smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The variation of the open field under the bracket with the first disc. -/
theorem isVar_fieldA : IsVar (disk0Deriv (glSuper 1)) W (fieldA (glSuper 1)) (-W.comb (W.cl ∅))
    (-W.comb (W.cl ∅)) := fun c => by
  have h : (disk0Deriv (glSuper 1)).toAlg (fieldA (glSuper 1) c) =
      -unitCoeff (glSuper 1) c • closedJet (glSuper 1) ∅ 0 := (disk0Deriv (glSuper 1)).toAlg_jet_zero _
  rw [h, map_smul, W.eval_closed, unitCoeff_entry]
  by_cases h1 : c = entry
  · rw [ite_eq_left (.inl h1), ite_eq_left h1]
    exact neg_one_smul_end _
  · rw [ite_eq_right h1]
    by_cases h2 : c = entry'
    · rw [ite_eq_left (.inr h2), ite_eq_left h2]
      exact neg_one_smul_end _
    · rw [ite_eq_right fun h => h.elim h1 h2, ite_eq_right h2, neg_zero, zero_smul]

theorem isVar_derivA (a : Fin 3) : IsVar (disk0Deriv (glSuper 1)) W (derivA (glSuper 1) a)
    (-W.comb fun r => W.cl ∅ r * W.mom r a) (-W.comb fun r => W.cl ∅ r * W.mom r a) := fun c => by
  have h : (disk0Deriv (glSuper 1)).toAlg (derivA (glSuper 1) a c) =
      -unitCoeff (glSuper 1) c •
        (derivatives (bcovOdd (glSuper 1)) 3).D a (closedJet (glSuper 1) ∅ 0) := by
    rw [derivA, openDerivJet, OddJetDeriv.toAlg_deriv, ← map_smul]
    exact congrArg _ ((disk0Deriv (glSuper 1)).toAlg_jet_zero _)
  rw [h, map_smul, W.eval_deriv_comb a (W.eval_closed ∅), unitCoeff_entry]
  by_cases h1 : c = entry
  · rw [ite_eq_left (.inl h1), ite_eq_left h1]
    exact neg_one_smul_end _
  · rw [ite_eq_right h1]
    by_cases h2 : c = entry'
    · rw [ite_eq_left (.inr h2), ite_eq_left h2]
      exact neg_one_smul_end _
    · rw [ite_eq_right fun h => h.elim h1 h2, ite_eq_right h2, neg_zero, zero_smul]

end TestWaves

end BCOV.CubicTerm
end

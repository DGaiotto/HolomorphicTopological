module

public import BCOV.CubicTerm.VolumeWaves

/-!
# The coefficient of `μ_∅ μ_∅ μ_{012}`: the disc with four open letters

The value of the bracket of the first disc and the disc with four open letters on the plane waves
`topWaves` is one (`form_disc_four`).
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### The disc with four open letters -/

theorem disk1R3_zero' (A : TracedSuperAlg) : disk1R3 A 0 = (24 : ℂ)⁻¹ •
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c • algToIn (bcovOdd A) 3
      (closedJet A Finset.univ 0 * matStr A (matMul A (derivA A a) (matMul A (derivA A b)
        (matMul A (fieldA A) (derivA A c))))) := by
  unfold disk1R3
  rw [Fintype.sum_eq_single (⟨(0, 0, 0), rfl⟩ : {q : Fin (0 + 1) × Fin (0 + 1) × Fin (0 + 1) //
    q.1.val + q.2.1.val + q.2.2.val = 0}) fun q hq => (hq (Subtype.ext (Prod.ext
      (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))))).elim]
  have h1 : (Nat.factorial 0 : ℂ) / (Nat.factorial (2 * 0 + 4) : ℂ) = (24 : ℂ)⁻¹ := by
    norm_num [Nat.factorial]
  rw [h1]
  simp

namespace TestWaves

variable {n : ℕ} {W : TestWaves (glSuper 1) n}

/-- The variation of the open field, with a scalar. -/
theorem isVar_fieldA₁ : IsVar (disk0Deriv (glSuper 1)) W (fieldA (glSuper 1))
    ((-1 : ℂ) • W.comb (W.cl ∅)) ((-1 : ℂ) • W.comb (W.cl ∅)) := by
  rw [neg_one_smul_end]
  exact isVar_fieldA

theorem isVar_derivA₁ (a : Fin 3) : IsVar (disk0Deriv (glSuper 1)) W (derivA (glSuper 1) a)
    ((-1 : ℂ) • W.comb (W.clDeriv a)) ((-1 : ℂ) • W.comb (W.clDeriv a)) := by
  rw [neg_one_smul_end]
  exact isVar_derivA a

theorem isEntry_two (hW : W.Abelian) (c : Fin 3) : W.IsEntry
    (matMul (glSuper 1) (fieldA (glSuper 1)) (derivA (glSuper 1) c))
    (W.comb (W.op entry) * W.comb (W.opDeriv c)) := (isEntry_fieldA hW).mul (isEntry_derivA hW c)

theorem isVar_two (hW : W.Abelian) (c : Fin 3) : IsVar (disk0Deriv (glSuper 1)) W
    (matMul (glSuper 1) (fieldA (glSuper 1)) (derivA (glSuper 1) c))
    (((-1 : ℂ) • W.comb (W.cl ∅)) * W.comb (W.opDeriv c) -
      W.comb (W.op entry) * ((-1 : ℂ) • W.comb (W.clDeriv c))) 0 :=
  (isEntry_fieldA hW).varMul isVar_fieldA₁ reflect_fieldA_entry (isEntry_derivA hW c) (isVar_derivA₁ c)

theorem isEntry_three (hW : W.Abelian) (b c : Fin 3) : W.IsEntry (matMul (glSuper 1)
    (derivA (glSuper 1) b) (matMul (glSuper 1) (fieldA (glSuper 1)) (derivA (glSuper 1) c)))
    (W.comb (W.opDeriv b) * (W.comb (W.op entry) * W.comb (W.opDeriv c))) :=
  (isEntry_derivA hW b).mul (isEntry_two hW c)

/-- One more derivative of the open field in front. -/
theorem isVar_step (hW : W.Abelian) (b : Fin 3) {g : MatAlg (glSuper 1)}
    {X Y Y' : Module.End ℂ (Occ n → ℂ)} (hg : W.IsEntry g X)
    (hg' : IsVar (disk0Deriv (glSuper 1)) W g Y Y') : IsVar (disk0Deriv (glSuper 1)) W
      (matMul (glSuper 1) (derivA (glSuper 1) b) g)
      (((-1 : ℂ) • W.comb (W.clDeriv b)) * X - W.comb (W.opDeriv b) * Y) 0 :=
  (isEntry_derivA hW b).varMul (isVar_derivA₁ b) (reflect_derivA_entry b) hg hg'

/-- The variation of a disc with the closed field `μ_{012}`. -/
theorem var_univ {f : MatAlg (glSuper 1)} {Y : Module.End ℂ (Occ n → ℂ)}
    (hf : IsVar (disk0Deriv (glSuper 1)) W f Y 0) :
    W.var (closedJet (glSuper 1) Finset.univ 0 * matStr (glSuper 1) f) =
      (-1 : ℂ) • (W.comb (W.cl Finset.univ) * Y) := by
  have h0 : W.var (closedJet (glSuper 1) Finset.univ 0) = 0 := var_closed (by simp)
  have h1 : W.var (matStr (glSuper 1) f) = Y := hf.str
  rw [var_mul, h0, h1, reflect_closed, ite_eq_left (by simp), map_smul, W.eval_closed, zero_mul,
    zero_add, smul_mul_assoc]

theorem top_five (M : WaveModes n 3) (u v w x y : Fin n → ℤ) :
    WaveModes.top (M.comb u * (M.comb v * (M.comb w * (M.comb x * M.comb y)))) =
      (M.coeffs [u, v, w, x, y] fun _ => true : ℂ) := by
  rw [← M.top_prod]
  simp

/-- Terms with descendants do not contribute. -/
theorem var_descendant (I : Finset (Fin 3)) (k : ℕ) (x : Alg (bcovOdd (glSuper 1)) 3) :
    W.var (closedJet (glSuper 1) I (k + 1) * x) = 0 := by
  have h1 : W.var (closedJet (glSuper 1) I (k + 1)) = 0 := by
    change W.eval ((disk0Deriv (glSuper 1)).toAlg (jet _ (.closed I (k + 1)) 0)) = 0
    rw [OddJetDeriv.toAlg_jet_zero]
    exact map_zero _
  rw [var_mul, h1, W.eval_reflect, W.eval_closed_succ, mul_zero, zero_mul, zero_mul, zero_mul,
    add_zero]

end TestWaves

theorem top_opDeriv (a : Fin 3) : topWaves.opDeriv a = topD a :=
  funext fun r => congrArg (fun v : Fin 5 → ℤ => v r * topMom r a) topOp_entry

theorem top_disc_raw (a b c : Fin 3) : WaveModes.top (topWaves.var (closedJet (glSuper 1) Finset.univ 0 *
    matStr (glSuper 1) (matMul (glSuper 1) (derivA (glSuper 1) a) (matMul (glSuper 1)
      (derivA (glSuper 1) b) (matMul (glSuper 1) (fieldA (glSuper 1)) (derivA (glSuper 1) c)))))) =
    ((topC [topCl Finset.univ, topZ a, topD b, topOne, topD c] -
      topC [topCl Finset.univ, topD a, topZ b, topOne, topD c] +
        topC [topCl Finset.univ, topD a, topD b, topCl ∅, topD c] -
          topC [topCl Finset.univ, topD a, topD b, topOne, topZ c] : ℤ) : ℂ) := by
  have hW := topWaves_abelian
  have h3 := TestWaves.isVar_step hW a (TestWaves.isEntry_three hW b c) (TestWaves.isVar_step hW b (TestWaves.isEntry_two hW c)
      (TestWaves.isVar_two hW c))
  rw [TestWaves.var_univ h3]
  simp only [mul_sub, smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_eq_mul,
    TestWaves.top_five]
  have e1 : topWaves.coeffs [topWaves.cl Finset.univ, topWaves.clDeriv a, topWaves.opDeriv b,
      topWaves.op entry, topWaves.opDeriv c] (fun _ => true) =
        topC [topCl Finset.univ, topZ a, topD b, topOne, topD c] := by
    rw [top_opDeriv, top_opDeriv, show topWaves.op entry = topOne from topOp_entry]
    rfl
  have e2 : topWaves.coeffs [topWaves.cl Finset.univ, topWaves.opDeriv a, topWaves.clDeriv b,
      topWaves.op entry, topWaves.opDeriv c] (fun _ => true) =
        topC [topCl Finset.univ, topD a, topZ b, topOne, topD c] := by
    rw [top_opDeriv, top_opDeriv, show topWaves.op entry = topOne from topOp_entry]
    rfl
  have e3 : topWaves.coeffs [topWaves.cl Finset.univ, topWaves.opDeriv a, topWaves.opDeriv b,
      topWaves.cl ∅, topWaves.opDeriv c] (fun _ => true) =
        topC [topCl Finset.univ, topD a, topD b, topCl ∅, topD c] := by
    rw [top_opDeriv, top_opDeriv, top_opDeriv]
    rfl
  have e4 : topWaves.coeffs [topWaves.cl Finset.univ, topWaves.opDeriv a, topWaves.opDeriv b,
      topWaves.op entry, topWaves.clDeriv c] (fun _ => true) =
        topC [topCl Finset.univ, topD a, topD b, topOne, topZ c] := by
    rw [top_opDeriv, top_opDeriv, show topWaves.op entry = topOne from topOp_entry]
    rfl
  rw [e1, e2, e3, e4]
  push_cast
  ring

/-- **The bracket of the first disc and the one with four open letters.** -/
theorem form_disc_four : topWaves.form ((disk0Deriv (glSuper 1)).toIn
    (disk1R3 (glSuper 1) 0 + disk1R1 (glSuper 1) 1)) = 1 := by
  have h1 : topWaves.form ((disk0Deriv (glSuper 1)).toIn (disk1R1 (glSuper 1) 1)) = 0 := by
    rw [disk1R1, map_smul, map_smul, map_sum, map_sum, Finset.sum_eq_zero fun a _ => ?_, smul_zero]
    rw [TestWaves.form_var (by norm_num), TestWaves.var_descendant, map_zero]
  rw [map_add, map_add, h1, add_zero, disk1R3_zero', map_smul, map_smul]
  have h2 (a b c : Fin 3) : topWaves.form ((disk0Deriv (glSuper 1)).toIn (leviCivita a b c •
      algToIn (bcovOdd (glSuper 1)) 3 (closedJet (glSuper 1) Finset.univ 0 * matStr (glSuper 1)
        (matMul (glSuper 1) (derivA (glSuper 1) a) (matMul (glSuper 1) (derivA (glSuper 1) b)
          (matMul (glSuper 1) (fieldA (glSuper 1)) (derivA (glSuper 1) c))))))) =
      ((leviZ a b c * (topC [topCl Finset.univ, topZ a, topD b, topOne, topD c] -
        topC [topCl Finset.univ, topD a, topZ b, topOne, topD c] +
          topC [topCl Finset.univ, topD a, topD b, topCl ∅, topD c] -
            topC [topCl Finset.univ, topD a, topD b, topOne, topZ c]) : ℤ) : ℂ) := by
    rw [map_smul, map_smul, TestWaves.form_var (by norm_num), top_disc_raw, leviCivita_eq,
      smul_eq_mul, ← Int.cast_mul]
  have h3 := congrArg (Int.cast : ℤ → ℂ) top_disc_value
  simp only [Int.cast_sum, ← h2] at h3
  simp only [map_sum]
  rw [h3]
  norm_num

end BCOV.CubicTerm
end

module

public import HTProof.Universal.EdgeForms
public import HTProof.Universal.HeatIntegrand

/-!
# The degree of the form in an amplitude

Layer U. The amplitude `W_Γ[a]` of a graph with `n` vertices and `m` edges depends only on the component of the test form `a` of degree
`d n - (d-1) m`, where `d = H+T`: the propagators give the other differentials. So the grade involution of `a` gives the sign
`(-1)^(d n + (d+1) m)` (`Graph.WL_involute`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open Grassmann MeasureTheory
open scoped Classical

namespace Graph
variable {n m H T k : ℕ} (G : Graph n m)

/-- The integrand of the amplitude at fixed positions and times, for the grade involution of a
form. -/
theorem heatEval_involute (x : Fin n → Space H T) {t : Fin m → ℝ} (ht : ∀ e, 0 < t e)
    (X : Grassmann (PosDir n H T)) : G.heatEval x t (involute X) =
      (-1 : ℂ) ^ ((H+T)*n + (H+T+1)*m) * G.heatEval x t X := by
  have hp : dilate (-1) (G.lift.anchoredForm (T := T) 0 0 (x, t)) =
      (-1 : ℂ) ^ ((H+T)*m) • G.lift.anchoredForm 0 0 (x, t) := by
    rw [G.lift.anchoredForm_apply 0 0 (p := (x, t)) ht, map_smul, dilate_prod, smul_comm]
    congr 3
    simp [List.length_flatMap, vecsAlong_length, mul_comm]
  have h1 : posEmbed (involute X) * G.lift.anchoredForm 0 0 (x, t) =
      (-1 : ℂ) ^ ((H+T)*m) • dilate (-1) (posEmbed X * G.lift.anchoredForm 0 0 (x, t)) := by
    rw [map_mul, hp, ← involute_eq_dilate, posEmbed_involute, mul_smul_comm, smul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]
  rw [G.heatEval_apply, G.heatEval_apply, h1, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    fibreMap_dilate, map_smul, coeff_dilate, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2
  ring

/-- **The amplitude of the grade involution of a form.** The amplitude depends only on the component
of the form of degree `(H+T) n - (H+T-1) m`, which has the parity of the exponent. -/
theorem WL_involute (a : TestForm n H T) (q : Fin k → Fin m × Fin H) (L : ℝ) :
    G.WL (fun x => involute (a x)) q L = (-1 : ℂ) ^ ((H+T)*n + (H+T+1)*m) * G.WL a q L := by
  have h (b : TestForm n H T) : G.WL b q L =
      ∫ t in Set.pi Set.univ fun _ : Fin m => Set.Ioc (0 : ℝ) L, G.heatTop b q t := rfl
  rw [h, h, ← integral_const_mul]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun t ht => ?_
  simp only [G.heatTop_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [heatPosition, G.heatEval_involute x fun e => (ht e trivial).1, mul_left_comm]

end Graph
end HTProof
end

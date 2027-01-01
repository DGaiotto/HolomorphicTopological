module

public import HTProof.Fields.GradientDet
public import HTProof.Universal.GraphCycleWeight

/-!
# The contraction along a closed loop

Layer F of `SPEC.md`, section 4.2. Let `T = 0`, and let the graph of a pairing be a closed loop
through all `H+1` vertices (`Graph.ClosedLoop`). If the paired letters have no derivatives, the
contraction multiplies the free letters by the weight of the graph at zero shift, `± det / H!`,
where the determinant is that of the total momenta of the free letters at all vertices but the last
(`applyI_closedLoop`, `applyI_closedLoop_odd`, `vertexDet`). If one letter is free at each vertex, it
is the determinant of the momenta of these letters (`vertexDet_id`), as in the operator
`Operator.gradientDet`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open MvPolynomial
open scoped Classical

variable {H k : ℕ}

/-- The determinant of the total momenta of the free letters at all vertices but the last. -/
def vertexDet (r : Fin k → Fin (H + 1)) : Jets (Fin k) H :=
  (Matrix.of fun v a : Fin H =>
    ∑ i, if r i = v.castSucc then (X (i, a) : Jets (Fin k) H) else 0).det

theorem vertexDet_id (H : ℕ) : vertexDet (id : Fin (H + 1) → Fin (H + 1)) = momentumDet H := by
  rw [vertexDet, momentumDet]
  congr 1
  ext1 v a
  simp

/-- The contraction along a closed loop, if the order of the edges gives no sign. -/
private theorem applyI_closedLoop_aux {m : ℕ} {G : Graph (H + 1) m}
    {σ : Equiv.Perm (Fin (H + 1))} {J : Fin (H + 1) ≃ Fin m} (h : G.ClosedLoop σ J)
    (hs : ∀ e : m = H + 1,
      (((Equiv.Perm.sign (J.trans (finCongr e)) : ℤˣ) : ℤ) : ℂ) ^ (H + 1) = 1)
    (r : Fin k → Fin (H + 1)) : applyI G 0 r 1 =
      ((∏ v, if G.src (J v) = v then 1 else (-1 : ℂ) ^ H) * (H.factorial : ℂ)⁻¹) • vertexDet r := by
  obtain rfl : m = H + 1 := by simpa using (Fintype.card_congr J).symm
  rw [applyI_eq _ h.connected h.laman]
  refine MvPolynomial.funext fun x => ?_
  rw [eval_contract, amplitude, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
  refine (h.Iz_eq (sources r x)).trans ?_
  have hs' : (((Equiv.Perm.sign J : ℤˣ) : ℤ) : ℂ) ^ (H + 1) = 1 := hs rfl
  rw [hs', smul_eval, vertexDet, RingHom.map_det, div_eq_inv_mul, ← mul_assoc, one_mul]
  congr 2
  ext v a
  simp [sources, remainder, apply_ite (MvPolynomial.eval x)]

/-- The contraction along a closed loop through all vertices, if the edges `J 0, J 1, …` are in
increasing order. -/
theorem applyI_closedLoop {m : ℕ} {G : Graph (H + 1) m} {σ : Equiv.Perm (Fin (H + 1))}
    {J : Fin (H + 1) ≃ Fin m} (h : G.ClosedLoop σ J) (hJ : StrictMono J)
    (r : Fin k → Fin (H + 1)) : applyI G 0 r 1 =
      ((∏ v, if G.src (J v) = v then 1 else (-1 : ℂ) ^ H) * (H.factorial : ℂ)⁻¹) • vertexDet r := by
  refine applyI_closedLoop_aux h (fun e => ?_) r
  have hs : Equiv.Perm.sign (J.trans (finCongr e)) = 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    exact Finset.prod_eq_one fun v _ => Finset.prod_eq_one fun u hu =>
      ite_eq_left (hJ (Finset.mem_Ioi.mp hu))
  rw [hs, Units.val_one, Int.cast_one, one_pow]

/-- The contraction along a closed loop through all vertices, for an odd number of holomorphic
directions. Then the order of the edges does not matter. -/
theorem applyI_closedLoop_odd {m : ℕ} {G : Graph (H + 1) m} {σ : Equiv.Perm (Fin (H + 1))}
    {J : Fin (H + 1) ≃ Fin m} (h : G.ClosedLoop σ J) (hH : Odd H)
    (r : Fin k → Fin (H + 1)) : applyI G 0 r 1 =
      ((∏ v, if G.src (J v) = v then 1 else (-1 : ℂ)) * (H.factorial : ℂ)⁻¹) • vertexDet r := by
  refine (applyI_closedLoop_aux h (fun e => ?_) r).trans (by rw [hH.neg_one_pow])
  rcases Int.units_eq_one_or (Equiv.Perm.sign (J.trans (finCongr e))) with hs | hs <;> rw [hs]
  · simp
  · simpa using hH.add_one.neg_one_pow

end HTProof.Pairing
end

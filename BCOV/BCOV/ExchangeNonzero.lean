module

public import BCOV.AnnulusCancellation

/-!
# The annulus exchange is not zero

Up to a factor, the exchange of closed fields between two disks is the local functional

  `-4 ∑ ε_{ijk} STr(A) STr(∂_i A ∂_j A ∂_k A) + 3 ∑ ε_{ijk} STr(A ∂_i A) STr(∂_j A ∂_k A)`

modulo total derivatives (`closedTreeAnnulusExchange_eq`). This file shows that it is not zero for
`gl(K|K)` with `K ≥ 2`. The restriction from `gl(K|K)` to `gl(2|2)` maps the exchange to the
exchange, so it is enough to treat `gl(2|2)`.

The entries of `A` in the off-diagonal blocks are commuting fields, so they can be replaced by
functions. Take the plane waves `A₁₁' = z₀ exp(k₀ · x)`, `A₁'₁ = z₁ exp(k₁ · x)`,
`A₂₂' = z₂ exp(k₂ · x)` and `A₂'₂ = z₃ exp(k₃ · x)`, where a prime marks an index of the second
block, with momenta `k₀ + k₁ + k₂ + k₃ = 0`, and set all other fields to zero. A derivative
multiplies a monomial in the `z_r` by its total momentum. Hence the coefficient of `z₀ z₁ z₂ z₃`
vanishes on total derivatives, and it defines a linear form on local functionals (`waveIntegral`).

The first functional contributes nothing, because the diagonal entries of `A` are zero. On commuting
fields the second one is `∫ ω ∧ dω` for the 1-form `ω = STr(A dA)`, and it takes the value
`-8 det(k₀, k₁, k₂)` on the four plane waves. The momenta below have determinant 1, so the value of
the exchange is `3 · (-8) / 24 = -1`.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul HTProof.Graph MvPolynomial TensorProduct
open TracedSuperAlg (glSuper)
open scoped Classical

/-! ### Plane waves -/

/-- The four momenta `k_r`. Their sum is zero. -/
def waveMomentum : Fin 4 → Fin 3 → ℂ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]]

theorem sum_waveMomentum (b : Fin 3) : ∑ r : Fin 4, waveMomentum r b = 0 := by
  fin_cases b <;> simp [waveMomentum, Fin.sum_univ_four]

/-- The factor by which the derivative `∂^p` multiplies the plane wave `exp(k_r · x)`. -/
def waveFactor (r : Fin 4) (p : Fin 3 → ℕ) : ℂ := ∏ b, waveMomentum r b ^ p b

theorem waveFactor_zero (r : Fin 4) : waveFactor r 0 = 1 := by simp [waveFactor]

theorem waveFactor_add_single (r : Fin 4) (p : Fin 3 → ℕ) (b : Fin 3) :
    waveFactor r (p + Pi.single b 1) = waveMomentum r b * waveFactor r p := by
  unfold waveFactor
  simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [mul_comm, Finset.prod_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
  simp

theorem waveFactor_single (r : Fin 4) (b : Fin 3) :
    waveFactor r (Pi.single b 1) = waveMomentum r b := by
  have h := waveFactor_add_single r 0 b
  rwa [zero_add, waveFactor_zero, mul_one] at h

/-- The derivative `∂^p` of the plane wave `z_r exp(k_r · x)`, without the exponential. The label
`none` stands for the zero field. -/
def waveValue (s : Option (Fin 4)) (p : Fin 3 → ℕ) : MvPolynomial (Fin 4) ℂ :=
  s.elim 0 fun r => C (waveFactor r p) * X r

theorem coeff_waveValue_step (s : Option (Fin 4)) (p : Fin 3 → ℕ) (b : Fin 3) (m : Fin 4 →₀ ℕ) :
    (waveValue s (p + Pi.single b 1)).coeff m =
      (∑ r, (m r : ℂ) * waveMomentum r b) * (waveValue s p).coeff m := by
  cases s with
  | none => simp [waveValue]
  | some r =>
    simp only [waveValue, Option.elim, coeff_C_mul, coeff_X, waveFactor_add_single]
    by_cases hm : Finsupp.single r 1 = m
    · subst hm
      simp [Finsupp.single_apply]
    · simp [hm]

/-! ### Evaluation of the fields of `gl(2|2)` -/

/-- The four entries of `A` that are plane waves. The other entries are zero. -/
def waveSlot : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) → Option (Fin 4)
  | (.inl 0, .inr 0) => some 0
  | (.inr 0, .inl 0) => some 1
  | (.inl 1, .inr 1) => some 2
  | (.inr 1, .inl 1) => some 3
  | _ => none

/-- The values of the jets of the fields. The closed fields are zero. -/
def waveJet : BCOVField (glSuper 2) → (Fin 3 → ℕ) → MvPolynomial (Fin 4) ℂ
  | .closed _ _, _ => 0
  | .openF a, p => waveValue (waveSlot a) p

theorem waveJet_odd {i : BCOVField (glSuper 2)} (hi : bcovOdd (glSuper 2) i = true)
    (p : Fin 3 → ℕ) : waveJet i p = 0 := by
  cases i with
  | closed I k => rfl
  | openF a =>
    obtain ⟨x, y⟩ := a
    change (!(x.isLeft != y.isLeft)) = true at hi
    change waveValue (waveSlot (x, y)) p = 0
    rcases x with x | x <;> rcases y with y | y <;> simp [waveSlot, waveValue] at hi ⊢

/-- The evaluation of polynomials in the jets on the four plane waves. -/
def waveAlg : Alg (bcovOdd (glSuper 2)) 3 →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  lift (bcovOdd (glSuper 2)) waveJet (by
    intro i j p q
    by_cases hi : bcovOdd (glSuper 2) i = true
    · rw [waveJet_odd hi, zero_mul, mul_zero, smul_zero]
    · rw [exchange, ite_eq_right (fun h => hi h.1), one_smul, mul_comm])

theorem waveAlg_jet (i : BCOVField (glSuper 2)) (p : Fin 3 → ℕ) :
    waveAlg (jet (bcovOdd (glSuper 2)) i p) = waveJet i p :=
  lift_jet _ _ _ _ _

theorem waveAlg_reflect (x : Alg (bcovOdd (glSuper 2)) 3) :
    waveAlg (reflectFields (bcovOdd (glSuper 2)) 3 x) = waveAlg x := by
  induction x using Operator.induction (bcovOdd (glSuper 2)) with
  | c z => rw [AlgHom.commutes]
  | j i p =>
    rw [reflect_jet, map_smul, waveAlg_jet]
    by_cases hi : bcovOdd (glSuper 2) i = true
    · rw [waveJet_odd hi, smul_zero]
    · simp [fieldSign, hi]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- A derivative multiplies each coefficient by the total momentum of the monomial. -/
theorem coeff_waveAlg_deriv (b : Fin 3) (x : Alg (bcovOdd (glSuper 2)) 3) (m : Fin 4 →₀ ℕ) :
    (waveAlg ((derivatives (bcovOdd (glSuper 2)) 3).D b x)).coeff m =
      (∑ r, (m r : ℂ) * waveMomentum r b) * (waveAlg x).coeff m := by
  induction x using Operator.induction (bcovOdd (glSuper 2)) generalizing m with
  | c z =>
    rw [derivative_scalar, map_zero, AlgHom.commutes, algebraMap_eq, coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  | j i p =>
    rw [step, waveAlg_jet, waveAlg_jet]
    cases i with
    | closed I k => simp [waveJet]
    | openF a => exact coeff_waveValue_step _ p b m
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, map_mul, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_mul, coeff_mul, coeff_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hx, hy, ← Finset.mem_antidiagonal.mp hn]
    simp only [Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring
  | add x y hx hy =>
    rw [map_add, map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, mul_add]

/-! ### The linear form on local functionals -/

/-- The exponent of the monomial `z₀ z₁ z₂ z₃`. -/
def waveTop : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

theorem coeff_waveTop (c : ℂ) :
    (C c * (X 0 * X 1 * X 2 * X 3) : MvPolynomial (Fin 4) ℂ).coeff waveTop = c := by
  have h : (X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) ℂ) = monomial waveTop 1 := by
    rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
    simp [waveTop]
  rw [h, coeff_C_mul, coeff_monomial, ite_eq_left rfl, mul_one]

/-- The integral of a local functional over the four plane waves: the coefficient of `z₀ z₁ z₂ z₃`.
It vanishes on total derivatives because the momenta add up to zero. -/
def waveIntegral : In (bcovOdd (glSuper 2)) 3 →ₗ[ℂ] ℂ :=
  (totalsOp (bcovOdd (glSuper 2)) 3).liftQ
    ((lcoeff ℂ waveTop).comp
      (waveAlg.toLinearMap.comp (positive (bcovOdd (glSuper 2)) 3).subtype)) (by
      refine iSup_le fun b => ?_
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change (waveAlg ((derivatives (bcovOdd (glSuper 2)) 3).D b x.val)).coeff waveTop = 0
      rw [coeff_waveAlg_deriv]
      simp [waveTop, sum_waveMomentum])

theorem waveIntegral_algToIn (x : Alg (bcovOdd (glSuper 2)) 3) :
    waveIntegral (algToIn (bcovOdd (glSuper 2)) 3 x) = (waveAlg x).coeff waveTop := by
  change (waveAlg (remove (bcovOdd (glSuper 2)) 3 x).val).coeff waveTop = _
  have h0 : (0 : Fin 4 →₀ ℕ) ≠ waveTop := fun h => by
    simpa [waveTop] using DFunLike.congr_fun h 0
  rw [remove_val, map_sub, AlgHom.commutes, algebraMap_eq, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, coeff_C, ite_eq_right h0, sub_zero]

/-! ### The value of the exchange -/

theorem waveAlg_fieldA (a : (glSuper 2).Index) :
    waveAlg (fieldA (glSuper 2) a) = waveValue (waveSlot a) 0 :=
  waveAlg_jet _ _

theorem waveAlg_derivA (b : Fin 3) (a : (glSuper 2).Index) :
    waveAlg (derivA (glSuper 2) b a) = waveValue (waveSlot a) (Pi.single b 1) := by
  unfold derivA openDerivJet openJet
  rw [step, waveAlg_jet, zero_add]
  rfl

/-- The value of `STr(A)` is zero. -/
theorem waveAlg_matStr_fieldA : waveAlg (matStr (glSuper 2) (fieldA (glSuper 2))) = 0 := by
  rw [glMatStr_apply, map_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h : waveAlg (fieldA (glSuper 2) (x, x)) = waveValue (waveSlot (x, x)) 0 := waveAlg_fieldA _
  rw [map_smul, h]
  rcases x with x | x <;> simp [waveSlot, waveValue]

/-- The value of `STr(∂^p A ∂^q A)`. -/
theorem waveAlg_matStr_matMul {M N : MatAlg (glSuper 2)} {p q : Fin 3 → ℕ}
    (hM : ∀ a, waveAlg (M a) = waveValue (waveSlot a) p)
    (hN : ∀ a, waveAlg (N a) = waveValue (waveSlot a) q) :
    waveAlg (matStr (glSuper 2) (matMul (glSuper 2) M N)) =
      C (waveFactor 0 p * waveFactor 1 q - waveFactor 1 p * waveFactor 0 q) * (X 0 * X 1) +
        C (waveFactor 2 p * waveFactor 3 q - waveFactor 3 p * waveFactor 2 q) * (X 2 * X 3) := by
  have hact : ∀ (b : (glSuper 2).Index) (x : Alg (bcovOdd (glSuper 2)) 3),
      waveAlg (matAct (glSuper 2) b x) = waveAlg x := by
    intro b x
    unfold matAct
    split_ifs
    · exact waveAlg_reflect x
    · rfl
  have h : waveAlg (matStr (glSuper 2) (matMul (glSuper 2) M N)) =
      ∑ x : Fin 2 ⊕ Fin 2, ∑ y : Fin 2 ⊕ Fin 2, TracedSuperAlg.blockSign 2 x •
        (waveValue (waveSlot (x, y)) p * waveValue (waveSlot (y, x)) q) := by
    rw [glMatStr_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, glMatMul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul]
    exact congrArg₂ (fun u v => TracedSuperAlg.blockSign 2 x • (u * v))
      ((hact _ _).trans (hM _)) (hN _)
  rw [h]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [waveSlot, waveValue, TracedSuperAlg.blockSign]
  ring

theorem waveIntegral_annulus13In : waveIntegral (annulus13In (glSuper 2)) = 0 := by
  unfold annulus13In
  simp only [map_sum, map_smul, waveIntegral_algToIn, map_mul, waveAlg_matStr_fieldA, zero_mul]
  simp

theorem waveIntegral_annulus22In : waveIntegral (annulus22In (glSuper 2)) = -8 := by
  have h : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, leviCivita i j k •
      waveAlg (matStr (glSuper 2)
          (matMul (glSuper 2) (fieldA (glSuper 2)) (derivA (glSuper 2) i)) *
        matStr (glSuper 2) (matMul (glSuper 2) (derivA (glSuper 2) j) (derivA (glSuper 2) k))) =
      C (-8) * (X 0 * X 1 * X 2 * X 3) := by
    have h8 : (C (-8) : MvPolynomial (Fin 4) ℂ) = -8 := by rw [map_neg, map_ofNat]
    simp only [map_mul, waveAlg_matStr_matMul waveAlg_fieldA (waveAlg_derivA _),
      waveAlg_matStr_matMul (waveAlg_derivA _) (waveAlg_derivA _), waveFactor_zero,
      waveFactor_single, Fin.sum_univ_three, h8]
    simp [leviCivita, waveMomentum]
    ring
  rw [← coeff_waveTop (-8), ← h]
  unfold annulus22In
  simp only [map_sum, map_smul, waveIntegral_algToIn, coeff_sum, coeff_smul]

theorem waveIntegral_closedTreeAnnulusExchange :
    waveIntegral (closedTreeAnnulusExchange (glSuper 2)) = -1 := by
  rw [closedTreeAnnulusExchange_eq, map_smul, map_add, map_smul, map_smul,
    waveIntegral_annulus13In, waveIntegral_annulus22In]
  norm_num

/-- The annulus exchange is not zero for `gl(K|K)` with `K ≥ 2`. -/
theorem closedTreeAnnulusExchange_ne_zero_of_two_le {K : ℕ} (hK : 2 ≤ K) :
    closedTreeAnnulusExchange (TracedSuperAlg.glSuper K) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  intro h
  have h2 := waveIntegral_closedTreeAnnulusExchange
  rw [← glRestrictIn_closedTreeAnnulusExchange 2 m, h, map_zero, map_zero] at h2
  norm_num at h2

/-- The annulus exchange is not zero for some `gl(K|K)`. -/
theorem closedTreeAnnulusExchange_ne_zero :
    ∃ K : ℕ, closedTreeAnnulusExchange (TracedSuperAlg.glSuper K) ≠ 0 :=
  ⟨2, closedTreeAnnulusExchange_ne_zero_of_two_le le_rfl⟩

end BCOV
end

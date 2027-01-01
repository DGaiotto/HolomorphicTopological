module

public import BCOV.Recursion.Symmetries
public import HTProof.Contraction.Algebra.CovariantFamilies

/-!
# Invariant functionals are covariant

Let a local functional be invariant under `SL(3)`, and let the scaling automorphism `scaledUnivIn s` multiply it by `s ^ (-6 w)`. Then the
Lie derivative along the linear vector field `x_a ∂/∂x_b` multiplies it by `w` if `a = b`, and it is zero if `a ≠ b` (`isCovariant`).

*Proof.* For `a ≠ b` the matrix `1 + t E_ab` has the determinant one. Its action is a polynomial in `t`, and the coefficient of `t` is the
Lie derivative (`firstOrder_sl3`). For `a = b` the commutators show that the three Lie derivatives agree. Their sum is the Lie derivative
along the Euler field, which is the first order of the scaling (`firstOrder_scale`).
-/

@[expose] public section
noncomputable section

namespace BCOV.Recursion

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg
open HTProof.Graded (Cochain ChainLetter mom form PolyField vectorChange HasFirstOrder)
open MvPolynomial (X)
open scoped Classical

/-! ### First orders on the universal algebra -/

/-- **The first order of a path of endomorphisms** is an even derivation if it is so on the generators. -/
theorem firstOrder_of_gen {T : ℂ → UnivAlg →ₐ[ℂ] UnivAlg} {L : UnivAlg →ₗ[ℂ] UnivAlg} (h0 : ∀ z : ℂ, L (algebraMap ℂ UnivAlg z) = 0)
    (hL : ∀ x y, L (x * y) = L x * y + x * L y) (h : ∀ g, HasFirstOrder (fun t => T t (univGen g)) (univGen g) (L (univGen g)))
    (x : UnivAlg) : HasFirstOrder (fun t => T t x) x (L x) := by
  induction x using univ_induction with
  | scalar z =>
    rw [h0]
    simp only [AlgHom.commutes]
    exact HasFirstOrder.const _
  | gen g => exact h g
  | mul x y hx hy =>
    have h1 : HasFirstOrder (fun t => LinearMap.mulLeft ℂ (T t x) (T t y)) (LinearMap.mulLeft ℂ x y)
        (LinearMap.mulLeft ℂ (L x) y + LinearMap.mulLeft ℂ x (L y)) :=
      HasFirstOrder.comp (S := fun t => LinearMap.mulLeft ℂ (T t x)) (fun z => hx.linear (LinearMap.mulRight ℂ z)) hy
    rw [hL]
    simpa only [LinearMap.mulLeft_apply, map_mul] using h1
  | add x y hx hy =>
    rw [map_add]
    simpa only [map_add] using hx.add hy

/-- The determinant of a transvection. -/
theorem det_transvection {a b : Fin 3} (hab : a ≠ b) (t : ℂ) : (1 + t • Matrix.single a b 1 : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := by
  rw [Matrix.smul_single, smul_eq_mul, mul_one]
  exact Matrix.det_transvection_of_ne a b hab t

/-- **The first order of the transvections** is the Lie derivative along `x_a ∂/∂x_b`. -/
theorem firstOrder_sl3 {lam : ℂ} (hlam : lam ≠ 0) {a b : Fin 3} (hab : a ≠ b) (x : UnivAlg) :
    HasFirstOrder (fun t : ℂ => univSl3Alg (1 + t • Matrix.single a b 1) x) x (lie lam (.single b (X a)) x) := by
  refine firstOrder_of_gen (lie_scalar lam _) (lie_mul lam _) (fun g => ?_) x
  obtain ⟨γ, Z, hZ, h⟩ := exists_toUniv hlam g
  rw [← h, lie_toUniv hlam _ γ hZ, HTProof.Graded.fieldLie_linear a b γ hZ]
  have h1 (t : ℂ) : univSl3Alg (1 + t • Matrix.single a b 1) (toUniv lam γ Z) =
      toUniv lam γ (vectorChange (1 + t • Matrix.single b a 1) Z) := by
    rw [realizes_sl3 lam (det_transvection hab t) γ Z hZ, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_single]
  simp only [h1]
  exact (HTProof.Graded.vectorChange_firstOrder a b Z).linear (toUniv lam γ)

/-! ### The scaling as a polynomial path -/

/-- The degree of a generator: the number of derivatives, and for a closed field also the number of the complementary odd letters. -/
def genDegree : UnivGen → ℕ
  | .closed I _ p => symDegree I p
  | .trace m => (m.word.map jetOrder).sum

/-- **The endomorphism which multiplies the generators by powers of `c`**. -/
def scaleUniv (c : ℂ) : UnivAlg →ₐ[ℂ] UnivAlg :=
  Operator.lift univOdd (fun g _ => c ^ genDegree g • univGen g) (by
    intro g₁ g₂ _ _
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, univGen, univGen, commute univOdd, smul_smul,
      smul_smul]
    congr 1; ring)

theorem scaleUniv_gen (c : ℂ) (g : UnivGen) : scaleUniv c (univGen g) = c ^ genDegree g • univGen g := Operator.lift_jet _ _ _ g Fin.elim0

theorem realizes_scale (lam c : ℂ) : Realizes lam (scaleUniv c) (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := fun γ Z hZ => by
  cases γ with
  | form l =>
    rw [toUniv_form, toUniv_form, ofForm_scale]
    generalize ofForm Z = v
    refine LinearMap.congr_fun (f := (scaleUniv c).toLinearMap ∘ₗ toGen l) (g := toGen l ∘ₗ symScale c) (sym_ext fun I p => ?_) v
    change scaleUniv c (toGen l (sym I p)) = toGen l (symScale c (sym I p))
    rw [symScale_sym, map_smul, toGen_sym, map_smul, scaleUniv_gen, smul_comm]
    rfl
  | word n =>
    refine realizes_word (fun m n hm => ?_) lam n hZ
    rw [scaleUniv_gen, ofWord_scale _ hm, univTrace_necklace]
    rfl

/-- The scaling automorphisms are of this form. -/
theorem scaledUnivAlg_eq_scale (s : ℂˣ) (x : UnivAlg) : scaledUnivAlg s x = scaleUniv ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) x := by
  induction x using univ_induction with
  | scalar z => rw [AlgHom.commutes, AlgHom.commutes]
  | gen g =>
    rw [scaledUnivAlg_gen, scaleUniv_gen, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    congr 3
    cases g with
    | closed I k p =>
      have h2 := Finset.card_le_univ I
      rw [Fintype.card_fin] at h2
      rw [scaledUnivExp, genDegree, symDegree]
      push_cast [Nat.cast_sub h2]
      ring
    | trace n => rw [scaledUnivExp, genDegree]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **The first order of the multiples of the unit matrix** is the operator of the degree. -/
theorem vectorChange_scale_firstOrder (Z : Cochain 3) :
    HasFirstOrder (fun t : ℂ => vectorChange ((1 + t) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) Z) Z (HTProof.Graded.degreeW Z) := by
  rw [HTProof.Graded.degreeW, HTProof.Graded.weightOperator_eq, Int.cast_zero, zero_smul, add_zero]
  refine HTProof.Graded.hom_firstOrder (p := ChainLetter.parity (H := 3))
    (f := fun t : ℂ => vectorChange ((1 + t) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) _ (fun t x => ?_) Z
  rw [HTProof.Graded.wordDegree, Int.cast_one, one_smul]
  cases x with
  | mom j a => exact (vectorChange_smul_one_mom _ j a).trans (by rw [add_smul, one_smul]; rfl)
  | form a => exact (vectorChange_smul_one_form _ a).trans (by rw [add_smul, one_smul]; rfl)

/-- **The first order of the scaling** is the Lie derivative along the Euler field. -/
theorem firstOrder_scale {lam : ℂ} (hlam : lam ≠ 0) (x : UnivAlg) :
    HasFirstOrder (fun t : ℂ => scaleUniv (1 + t) x) x (lie lam .euler x) := by
  refine firstOrder_of_gen (lie_scalar lam _) (lie_mul lam _) (fun g => ?_) x
  obtain ⟨γ, Z, hZ, h⟩ := exists_toUniv hlam g
  rw [← h, lie_toUniv hlam _ γ hZ, HTProof.Graded.fieldLie_euler γ hZ]
  simp only [realizes_scale lam _ γ Z hZ]
  exact (vectorChange_scale_firstOrder Z).linear (toUniv lam γ)

/-! ### Local functionals -/

/-- Constants are zero as local functionals. -/
theorem algToUnivIn_scalar (z : ℂ) : algToUnivIn (algebraMap ℂ UnivAlg z) = 0 := by
  have h1 : remove univOdd 0 (algebraMap ℂ UnivAlg z) = 0 := by
    apply Subtype.ext
    rw [remove_val, AlgHom.commutes]
    exact sub_self _
  change totalsUniv.mkQ (remove univOdd 0 (algebraMap ℂ UnivAlg z)) = 0
  rw [h1, map_zero]

theorem sl3_functional' (M : Matrix (Fin 3) (Fin 3) ℂ) (x : UnivAlg) : univSl3In M (algToUnivIn x) = algToUnivIn (univSl3Alg M x) := by
  have h1 : constant univOdd 0 (x - algebraMap ℂ UnivAlg (constant univOdd 0 x)) = 0 := by
    rw [map_sub, AlgHom.commutes]
    exact sub_self _
  have h2 := univSl3In_algToUnivIn M _ h1
  rwa [map_sub, algToUnivIn_scalar, sub_zero, map_sub, AlgHom.commutes, map_sub, algToUnivIn_scalar, sub_zero] at h2

theorem scaled_functional' (s : ℂˣ) (x : UnivAlg) : scaledUnivIn s (algToUnivIn x) = algToUnivIn (scaledUnivAlg s x) := by
  have h1 : constant univOdd 0 (x - algebraMap ℂ UnivAlg (constant univOdd 0 x)) = 0 := by
    rw [map_sub, AlgHom.commutes]
    exact sub_self _
  have h2 := scaledUnivIn_algToUnivIn s _ h1
  rwa [map_sub, algToUnivIn_scalar, sub_zero, map_sub, AlgHom.commutes, map_sub, algToUnivIn_scalar, sub_zero] at h2

/-- The Lie derivatives of a fixed element, as a linear function of the vector field. -/
def lieAt {lam : ℂ} (hlam : lam ≠ 0) (x : UnivAlg) : PolyField 3 →ₗ[ℂ] UnivIn := algToUnivIn ∘ₗ LinearMap.applyₗ x ∘ₗ lieHom hlam

theorem lieAt_apply {lam : ℂ} (hlam : lam ≠ 0) (x : UnivAlg) (v : PolyField 3) : lieAt hlam x v = algToUnivIn (lie lam v x) := rfl

theorem map_linearImage {P : Type*} [AddCommGroup P] [Module ℂ P] (L : PolyField 3 →ₗ[ℂ] P) (A B : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3) :
    L (∑ d, A d b • ∑ c, B a c • .single d (X c)) = ∑ d, ∑ c, (A d b * B a c) • L (.single d (X c)) := by
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]

/-- **The linear vector fields and a matrix of determinant one.** -/
theorem linearIn_sl3 {lam : ℂ} (hlam : lam ≠ 0) {M B : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.det = 1) (h : B * M.transpose = 1) (a b : Fin 3)
    (u : UnivIn) : univSl3In M (linearIn hlam a b u) = ∑ d, ∑ c, (M b d * B a c) • linearIn hlam c d (univSl3In M u) := by
  obtain ⟨x, -, rfl⟩ := algToUnivIn_surjective u
  rw [linearIn_apply, sl3_functional', (realizes_sl3 lam hM).lie hlam (dCL_Alg_sl3 lam M hM) (isImage_linear h b a), sl3_functional',
    ← lieAt_apply hlam, map_linearImage]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  rw [lieAt_apply, linearIn_apply, Matrix.transpose_apply]

open scoped Topology in
/-- Off the diagonal: the Lie derivative is the first order of transvections. -/
theorem linearIn_of_ne {lam : ℂ} (hlam : lam ≠ 0) {u : UnivIn} (hu : ∀ N : Matrix (Fin 3) (Fin 3) ℂ, N.det = 1 → univSl3In N u = u)
    {a b : Fin 3} (hab : a ≠ b) : linearIn hlam a b u = 0 := by
  obtain ⟨x, -, rfl⟩ := algToUnivIn_surjective u
  rw [linearIn_apply]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => ?_
  refine (((firstOrder_sl3 hlam hab x).linear algToUnivIn).hasDerivAt ℓ).unique ?_
  have h (t : ℂ) : ℓ (algToUnivIn (univSl3Alg (1 + t • Matrix.single a b 1) x)) = ℓ (algToUnivIn x) := by
    rw [← sl3_functional', hu _ (det_transvection hab t)]
  simp only [h]
  exact hasDerivAt_const _ _

/-- On the diagonal the three Lie derivatives agree: a transvection maps `x_a ∂/∂x_b` to a combination of these fields. -/
theorem linearIn_diagonal {lam : ℂ} (hlam : lam ≠ 0) {u : UnivIn} (hu : ∀ N : Matrix (Fin 3) (Fin 3) ℂ, N.det = 1 → univSl3In N u = u)
    (a b : Fin 3) : linearIn hlam a a u = linearIn hlam b b u := by
  by_cases hab : a = b
  · rw [hab]
  let M : Matrix (Fin 3) (Fin 3) ℂ := 1 + Matrix.single b a 1
  let B : Matrix (Fin 3) (Fin 3) ℂ := 1 - Matrix.single a b 1
  have hM : M.det = 1 := Matrix.det_transvection_of_ne b a (Ne.symm hab) 1
  have hB : B * M.transpose = 1 := by
    have h : Matrix.single a b (1 : ℂ) * Matrix.single a b 1 = 0 := Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hab) _
    simp only [M, B, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single, sub_mul, mul_add, one_mul, mul_one, h]
    abel
  have h := linearIn_sl3 hlam hM hB a b u
  rw [linearIn_of_ne hlam hu hab, map_zero, hu M hM] at h
  have h1 : ∑ d, ∑ c, (M b d * B a c) • linearIn hlam c d u = linearIn hlam a a u - linearIn hlam b b u := by
    have h2 (d : Fin 3) : ∑ c, (M b d * B a c) • linearIn hlam c d u = (M b d * B a d) • linearIn hlam d d u :=
      Finset.sum_eq_single d (fun c _ hc => by rw [linearIn_of_ne hlam hu hc, smul_zero]) fun h => (h (Finset.mem_univ d)).elim
    simp only [h2]
    rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ a) (Finset.mem_univ b) hab fun c _ hc => ?_]
    · simp [M, B, hab, Ne.symm hab, sub_eq_add_neg]
    · simp [M, B, Ne.symm hc.1, Ne.symm hc.2]
  rw [h1] at h
  exact sub_eq_zero.mp h.symm

open scoped Topology in
/-- **The Euler field** acts on a functional of a given scaling weight by a number. -/
theorem lie_euler_functional {lam : ℂ} (hlam : lam ≠ 0) {m : ℕ} (x : UnivAlg)
    (hx : ∀ s : ℂˣ, scaledUnivIn s (algToUnivIn x) = ((s ^ (-3 * (m : ℤ)) : ℂˣ) : ℂ) • algToUnivIn x) :
    algToUnivIn (lie lam .euler x) = (3 * m / 2 : ℂ) • algToUnivIn x := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => ?_)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
  -- the path `(1 + t)²`, because the scaling with the number `s` multiplies the coordinates by `s⁻²`
  have h1 : HasDerivAt (fun t : ℂ => 2 * t + t ^ 2) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 2).fun_add (hasDerivAt_pow 2 (0 : ℂ))
  have h2 := ((firstOrder_scale hlam x).linear algToUnivIn).hasDerivAt ℓ
  have h3 : HasDerivAt (fun t : ℂ => ℓ (algToUnivIn (scaleUniv (1 + (2 * t + t ^ 2)) x))) (ℓ (algToUnivIn (lie lam .euler x)) * 2) 0 :=
    HasDerivAt.comp (h₂ := fun t : ℂ => ℓ (algToUnivIn (scaleUniv (1 + t) x))) (h := fun t : ℂ => 2 * t + t ^ 2) 0 (by simpa using h2) h1
  have h4 : ∀ᶠ t in 𝓝 (0 : ℂ), ℓ (algToUnivIn (scaleUniv (1 + (2 * t + t ^ 2)) x)) = (1 + t) ^ (3 * m) * ℓ (algToUnivIn x) := by
    have h5 : ContinuousAt (fun t : ℂ => 1 + t) 0 := by fun_prop
    refine (h5.eventually_ne (y := 0) (by simp)).mono fun t ht => ?_
    have h6 := scaled_functional' (Units.mk0 (1 + t) ht)⁻¹ x
    rw [scaledUnivAlg_eq_scale, hx] at h6
    have h7 : (((Units.mk0 (1 + t) ht)⁻¹ ^ (-2 : ℤ) : ℂˣ) : ℂ) = 1 + (2 * t + t ^ 2) := by
      rw [inv_zpow', neg_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
      ring
    have h8 : (((Units.mk0 (1 + t) ht)⁻¹ ^ (-3 * (m : ℤ)) : ℂˣ) : ℂ) = (1 + t) ^ (3 * m) := by
      rw [inv_zpow', show -(-3 * (m : ℤ)) = ((3 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [h7, h8] at h6
    rw [← h6, map_smul, smul_eq_mul]
  have h9 : HasDerivAt (fun t : ℂ => (1 + t) ^ (3 * m) * ℓ (algToUnivIn x)) ((3 * m : ℕ) * ℓ (algToUnivIn x)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_add 1).fun_pow (3 * m)).mul_const (ℓ (algToUnivIn x))
  have h10 := h3.unique (h9.congr_of_eventuallyEq h4)
  push_cast at h10
  linear_combination h10 / 2

/-- **Invariant functionals are covariant.** If a functional is invariant under `SL(3)` and its scaling weight is `-3 m`, then its weight
under the linear changes of the coordinates is `m / 2`. -/
theorem isCovariant {lam : ℂ} (hlam : lam ≠ 0) {m : ℕ} {u : UnivIn} (h1 : ∀ N : Matrix (Fin 3) (Fin 3) ℂ, N.det = 1 → univSl3In N u = u)
    (h2 : ∀ s : ℂˣ, scaledUnivIn s u = ((s ^ (-3 * (m : ℤ)) : ℂˣ) : ℂ) • u) : IsCovariant hlam (m / 2) u := fun a b => by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    obtain ⟨x, -, rfl⟩ := algToUnivIn_surjective u
    have h3 : ∑ c, linearIn hlam c c (algToUnivIn x) = (3 * m / 2 : ℂ) • algToUnivIn x := by
      rw [← lie_euler_functional hlam x h2, ← lieAt_apply hlam, PolyField.euler_eq_sum, map_sum]
      exact Finset.sum_congr rfl fun c _ => linearIn_apply hlam c c x
    rw [Finset.sum_congr rfl fun c _ => linearIn_diagonal hlam h1 c a, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ] at h3
    have h4 := congrArg ((3 : ℂ)⁻¹ • ·) h3
    simp only [smul_smul] at h4
    rw [show (3 : ℂ)⁻¹ * ((3 : ℕ) : ℂ) = 1 by norm_num, one_smul] at h4
    rw [h4]
    congr 1
    ring
  · rw [ite_eq_right hab, linearIn_of_ne hlam h1 hab]

end BCOV.Recursion
end

module

public import HTProof.Fields.Embeddings.Derivations

/-!
# Linear forms on interactions from plane waves with odd parameters

Layer F. This is a test which shows that a local functional is not zero, or that two of them are linearly independent, by a computation with
integers.

Take a finite set of modes, each with a parity and an integral momentum. A field is a sum of plane waves with integral amplitudes and with even or
odd parameters. The parameters are realized as creation operators on the functions of the occupation numbers (`WaveModes.op`). So there is a homomorphism
from the polynomials in the fields and their derivatives (`WaveModes.wave`), and the derivatives act as commutators with the momenta
(`WaveModes.wave_deriv`). If the momenta add up to zero, the coefficient of the product of all parameters is a linear form on local functionals
(`WaveModes.form`). On products of letters its values are integers which can be computed (`WaveModes.top_prod`). It vanishes on the image of an odd
derivation which annihilates the plane waves (`WaveModes.form_derivation`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator

/-- The occupation numbers of `n` modes. -/
abbrev Occ (n : ℕ) := Fin n → Bool

theorem neg_one_smul_end {n : ℕ} (X : Module.End ℂ (Occ n → ℂ)) : (-1 : ℂ) • X = -X :=
  LinearMap.ext fun f => funext fun t => by
    change (-1 : ℂ) * X f t = -(X f t)
    ring

theorem neg_smul_end {n : ℕ} (z : ℂ) (X : Module.End ℂ (Occ n → ℂ)) : (-z) • X = -(z • X) :=
  LinearMap.ext fun f => funext fun t => by
    change -z * X f t = -(z * X f t)
    ring

/-- WaveModes with parities and momenta. -/
structure WaveModes (n H : ℕ) where
  odd : Fin n → Bool
  mom : Fin n → Fin H → ℤ

namespace WaveModes

variable {n H : ℕ} (M : WaveModes n H)

/-- The sign of a creation operator. -/
def sgn (r : Fin n) (t : Occ n) : ℤ :=
  if M.odd r then ∏ j, (if j < r ∧ M.odd j ∧ t j then -1 else 1) else 1

/-- **The creation operator** of the mode `r`. -/
def op (r : Fin n) : Module.End ℂ (Occ n → ℂ) where
  toFun f t := if t r then (M.sgn r t : ℂ) * f (Function.update t r false) else 0
  map_add' f g := funext fun t => by
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' z f := funext fun t => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem op_apply (r : Fin n) (f : Occ n → ℂ) (t : Occ n) :
    M.op r f t = if t r then (M.sgn r t : ℂ) * f (Function.update t r false) else 0 := rfl

/-- The sign after the mode `r` has been removed. -/
theorem sgn_update (r s : Fin n) (t : Occ n) : M.sgn s t =
    (if M.odd s ∧ M.odd r ∧ r < s ∧ t r then -1 else 1) * M.sgn s (Function.update t r false) := by
  unfold sgn
  by_cases hs : M.odd s = true
  · rw [ite_eq_left hs, ite_eq_left hs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ (fun j => if j < s ∧ M.odd j ∧ Function.update t r false j
        then (-1 : ℤ) else 1) (Finset.mem_univ r), Function.update_self]
    simp only [Bool.false_eq_true, and_false, ↓reduceIte, one_mul, hs, true_and]
    refine congrArg₂ (· * ·) (ite_congr (propext ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩,
      fun h => ⟨h.2.1, h.1, h.2.2⟩⟩) (fun _ => rfl) fun _ => rfl) ?_
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right fun h => hs h.1, one_mul]

/-- **The creation operators commute up to the sign of their parities.** -/
theorem op_mul_op (r s : Fin n) : M.op r * M.op s =
    (if M.odd r ∧ M.odd s then (-1 : ℂ) else 1) • (M.op s * M.op r) := by
  refine LinearMap.ext fun f => funext fun t => ?_
  change M.op r (M.op s f) t = (if M.odd r ∧ M.odd s then (-1 : ℂ) else 1) • M.op s (M.op r f) t
  rw [op_apply, op_apply, op_apply, op_apply]
  by_cases hrs : r = s
  · subst hrs
    simp
  rw [Function.update_of_ne (Ne.symm hrs), Function.update_of_ne hrs]
  by_cases h1 : t r = true
  · by_cases h2 : t s = true
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h2, ite_eq_left h1,
        Function.update_comm hrs, M.sgn_update r s t, M.sgn_update s r t]
      have h3 : r < s ∨ s < r := lt_or_gt_of_ne hrs
      by_cases h4 : M.odd r = true <;> by_cases h5 : M.odd s = true <;> rcases h3 with h3 | h3 <;>
        simp [h1, h2, h4, h5, h3, not_lt.mpr h3.le] <;> ring
    · simp [h2]
  · simp [h1]

/-- The momentum of a state. -/
def weight (a : Fin H) (t : Occ n) : ℤ := ∑ r, if t r then M.mom r a else 0

/-- The momentum operator. -/
def momentum (a : Fin H) : Module.End ℂ (Occ n → ℂ) where
  toFun f t := (M.weight a t : ℂ) * f t
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem weight_update {r : Fin n} {t : Occ n} (h : t r = true) (a : Fin H) :
    M.weight a t = M.mom r a + M.weight a (Function.update t r false) := by
  unfold weight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase Finset.univ (fun j => if Function.update t r false j then M.mom j a else 0)
      (Finset.mem_univ r), Function.update_self]
  simp only [h, ↓reduceIte, Bool.false_eq_true, zero_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem momentum_op (a : Fin H) (r : Fin n) :
    M.momentum a * M.op r - M.op r * M.momentum a = (M.mom r a : ℂ) • M.op r := by
  refine LinearMap.ext fun f => funext fun t => ?_
  change (M.weight a t : ℂ) * M.op r f t - M.op r (M.momentum a f) t = (M.mom r a : ℂ) * M.op r f t
  rw [op_apply, op_apply]
  by_cases h : t r = true
  · rw [ite_eq_left h, ite_eq_left h, M.weight_update h]
    change _ - _ * ((M.weight a _ : ℂ) * _) = _
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

/-! ### Fields -/

section Fields

variable {ι : Type} {odd : ι → Bool} (amp : ι → Fin n → ℤ)

/-- A linear combination of the creation operators. -/
def comb (v : Fin n → ℤ) : Module.End ℂ (Occ n → ℂ) := ∑ r, (v r : ℂ) • M.op r

/-- The amplitudes of the jet `∂^p φ_i`. -/
def jetAmp (i : ι) (p : Fin H → ℕ) (r : Fin n) : ℤ := amp i r * ∏ a, M.mom r a ^ p a

/-- The amplitudes have the parities of the fields. -/
def Compatible (odd : ι → Bool) : Prop := ∀ i r, amp i r ≠ 0 → M.odd r = odd i

variable (h : M.Compatible amp odd)

/-- **The evaluation on plane waves.** -/
def wave : Alg odd H →ₐ[ℂ] Module.End ℂ (Occ n → ℂ) :=
  lift odd (fun i p => M.comb (M.jetAmp amp i p)) (by
    intro i j p q
    unfold comb
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, M.op_mul_op, smul_smul, smul_smul]
    by_cases hr : amp i r = 0
    · simp [jetAmp, hr]
    by_cases hs : amp j s = 0
    · simp [jetAmp, hs]
    rw [h i r hr, h j s hs, exchange]
    refine congrArg (· • _) ?_
    split_ifs <;> ring)

theorem wave_jet (i : ι) (p : Fin H → ℕ) :
    M.wave amp h (jet odd i p) = M.comb (M.jetAmp amp i p) := lift_jet _ _ _ _ _

theorem momentum_comb (a : Fin H) (v : Fin n → ℤ) :
    M.momentum a * M.comb v - M.comb v * M.momentum a = M.comb fun r => v r * M.mom r a := by
  unfold comb
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  refine (smul_sub (v r : ℂ) _ _).symm.trans ?_
  rw [M.momentum_op, smul_smul]
  push_cast
  rfl

/-- The derivatives act as commutators with the momenta. -/
theorem wave_deriv (a : Fin H) (x : Alg odd H) : M.wave amp h ((derivatives odd H).D a x) =
    M.momentum a * M.wave amp h x - M.wave amp h x * M.momentum a := by
  induction x using Operator.induction odd with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, Algebra.commutes, sub_self]
  | j i p =>
    rw [step, wave_jet, wave_jet, M.momentum_comb]
    refine congrArg M.comb (funext fun r => ?_)
    unfold jetAmp
    have h1 : ∏ b, M.mom r b ^ ((p + Pi.single a (1 : ℕ) : Fin H → ℕ) b) =
        (∏ b, M.mom r b ^ p b) * M.mom r a := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      refine congrArg (_ * ·) ?_
      rw [Finset.prod_eq_single a (fun c _ hc => by rw [Pi.single_eq_of_ne hc, pow_zero]) (by simp),
        Pi.single_eq_same, pow_one]
    rw [h1, mul_assoc]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, map_mul, hx, hy]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    simp only [add_mul, mul_add]
    abel

end Fields

/-! ### Parity -/

/-- The parity of a state. -/
def stateSign (t : Occ n) : ℤ := ∏ j, if M.odd j ∧ t j then -1 else 1

theorem stateSign_sq (t : Occ n) : (M.stateSign t : ℂ) * M.stateSign t = 1 := by
  have h : M.stateSign t * M.stateSign t = 1 := by
    unfold stateSign
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => by split_ifs <;> norm_num
  exact_mod_cast h

/-- The parity operator. -/
def parityOp : Module.End ℂ (Occ n → ℂ) where
  toFun f t := (M.stateSign t : ℂ) * f t
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem parityOp_mul_self : M.parityOp * M.parityOp = 1 :=
  LinearMap.ext fun f => funext fun t => by
    change (M.stateSign t : ℂ) * ((M.stateSign t : ℂ) * f t) = f t
    rw [← mul_assoc, M.stateSign_sq, one_mul]

theorem parityOp_op (r : Fin n) : M.parityOp * M.op r * M.parityOp =
    (if M.odd r then (-1 : ℂ) else 1) • M.op r := by
  refine LinearMap.ext fun f => funext fun t => ?_
  change (M.stateSign t : ℂ) * M.op r (M.parityOp f) t = (if M.odd r then (-1 : ℂ) else 1) * M.op r f t
  rw [op_apply, op_apply]
  by_cases h : t r = true
  · rw [ite_eq_left h, ite_eq_left h]
    change _ * (_ * ((M.stateSign _ : ℂ) * _)) = _
    have h1 : M.stateSign t = (if M.odd r then -1 else 1) * M.stateSign (Function.update t r false) := by
      unfold stateSign
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), ← Finset.mul_prod_erase Finset.univ
        (fun j => if M.odd j ∧ Function.update t r false j then (-1 : ℤ) else 1) (Finset.mem_univ r),
        Function.update_self]
      simp only [h, and_true, Bool.false_eq_true, and_false, ↓reduceIte, one_mul]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 := M.stateSign_sq (Function.update t r false)
    have h3 : (M.stateSign t : ℂ) = (if M.odd r then -1 else 1) *
        M.stateSign (Function.update t r false) := by
      rw [h1]
      push_cast
      split_ifs <;> simp
    rw [h3]
    linear_combination ((if M.odd r then (-1 : ℂ) else 1) * M.sgn r t *
      f (Function.update t r false)) * h2
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]

section Fields

variable {ι : Type} {odd : ι → Bool} (amp : ι → Fin n → ℤ) (h : M.Compatible amp odd)

/-- The parity of the fields is the parity of the states. -/
theorem wave_reflect (x : Alg odd H) : M.wave amp h (reflectFields odd H x) =
    M.parityOp * M.wave amp h x * M.parityOp := by
  induction x using Operator.induction odd with
  | c z =>
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, mul_assoc, parityOp_mul_self, mul_one]
  | j i p =>
    rw [reflect_jet, map_smul, wave_jet, comb, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, parityOp_op, smul_comm]
    by_cases hr : amp i r = 0
    · simp [jetAmp, hr]
    · rw [h i r hr, fieldSign]
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, hx, hy]
    have h1 := M.parityOp_mul_self
    calc M.parityOp * M.wave amp h x * M.parityOp * (M.parityOp * M.wave amp h y * M.parityOp) =
        M.parityOp * M.wave amp h x * (M.parityOp * M.parityOp) * M.wave amp h y * M.parityOp := by
          simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one, mul_assoc M.parityOp]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, mul_add, add_mul]

end Fields

/-! ### The coefficient of the product of all parameters -/

/-- The empty state. -/
def vac : Occ n → ℂ := fun t => if t = fun _ => false then 1 else 0

/-- The coefficient of the product of all parameters. -/
def top : Module.End ℂ (Occ n → ℂ) →ₗ[ℂ] ℂ where
  toFun X := X vac fun _ => true
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem momentum_vac (a : Fin H) : M.momentum a vac = 0 := funext fun t => by
  change (M.weight a t : ℂ) * vac t = 0
  unfold vac
  split_ifs with h
  · subst h
    simp [weight]
  · exact mul_zero _

/-- The momenta add up to zero. -/
def Balanced : Prop := ∀ a, ∑ r, M.mom r a = 0

theorem top_commutator (hM : M.Balanced) (a : Fin H) (X : Module.End ℂ (Occ n → ℂ)) :
    top (M.momentum a * X - X * M.momentum a) = 0 := by
  change (M.weight a fun _ => true : ℂ) * X vac (fun _ => true) - X (M.momentum a vac) _ = 0
  have h1 : M.weight a (fun _ => true) = 0 := by simpa [weight] using hM a
  rw [momentum_vac, map_zero, h1]
  simp

/-- The coefficients of a product of linear combinations, applied to the empty state. -/
def coeffs : List (Fin n → ℤ) → Occ n → ℤ
  | [], t => if t = fun _ => false then 1 else 0
  | v :: L, t => ∑ r, if t r then v r * M.sgn r t * coeffs L (Function.update t r false) else 0

theorem prod_comb (L : List (Fin n → ℤ)) (t : Occ n) :
    (L.map M.comb).prod vac t = (M.coeffs L t : ℂ) := by
  induction L generalizing t with
  | nil =>
    change vac t = _
    unfold vac coeffs
    split_ifs <;> simp
  | cons v L ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, comb, LinearMap.sum_apply,
      Finset.sum_apply, coeffs]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    change (v r : ℂ) * M.op r _ t = _
    rw [op_apply]
    split_ifs
    · rw [ih]
      ring
    · simp

theorem top_prod (L : List (Fin n → ℤ)) :
    top (L.map M.comb).prod = (M.coeffs L fun _ => true : ℂ) := M.prod_comb L _

theorem comb_congr {v w : Fin n → ℤ} (h : v = w) : M.comb v = M.comb w := congrArg M.comb h

theorem comb_zero : M.comb 0 = 0 := Finset.sum_eq_zero fun r _ => by
  change ((0 : ℤ) : ℂ) • _ = _
  rw [Int.cast_zero, zero_smul]

/-- The square of an odd combination vanishes. -/
theorem comb_mul_self {v : Fin n → ℤ} (hv : ∀ r, v r ≠ 0 → M.odd r = true) :
    M.comb v * M.comb v = 0 := by
  have h1 : M.comb v * M.comb v = -(M.comb v * M.comb v) := by
    unfold comb
    rw [Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, M.op_mul_op r s]
    by_cases hr : v r = 0
    · simp [hr]
    by_cases hs : v s = 0
    · simp [hs]
    rw [hv r hr, hv s hs, ite_eq_left ⟨rfl, rfl⟩, smul_smul, mul_neg_one, mul_comm]
    exact neg_smul _ _
  have h2 : (2 : ℂ) • (M.comb v * M.comb v) = 0 := by
    rw [two_smul]
    nth_rw 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### The linear form on local functionals -/

section Form

variable {ι : Type} {odd : ι → Bool} (amp : ι → Fin n → ℤ) (h : M.Compatible amp odd)
  (hM : M.Balanced)

/-- **The linear form on local functionals**: the coefficient of the product of all parameters. -/
def form : In odd H →ₗ[ℂ] ℂ :=
  (totalsOp odd H).liftQ (top.comp ((M.wave amp h).toLinearMap.comp (positive odd H).subtype)) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change top (M.wave amp h ((derivatives odd H).D a x.val)) = 0
    rw [wave_deriv, M.top_commutator hM])

theorem form_algToIn (hn : n ≠ 0) (x : Alg odd H) :
    M.form amp h hM (algToIn odd H x) = top (M.wave amp h x) := by
  change top (M.wave amp h (remove odd H x).val) = _
  rw [remove_val, map_sub, map_sub, AlgHom.commutes, sub_eq_self]
  have h1 : (fun _ : Fin n => true) ≠ fun _ => false := fun h1 => by
    simpa using congrFun h1 ⟨0, Nat.pos_of_ne_zero hn⟩
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  change _ * vac (fun _ => true) = 0
  rw [vac, ite_eq_right h1, mul_zero]

theorem wave_polyDeriv {x : Alg odd H} (hx : M.wave amp h x = 0) (P : MvPolynomial (Fin H) ℂ) :
    M.wave amp h (polyDeriv odd P x) = 0 := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C c => rw [polyDeriv_C, map_smul, hx, smul_zero]
  | add P Q hP hQ => rw [map_add, LinearMap.add_apply, map_add, hP hx, hQ hx, add_zero]
  | mul_X P b hP =>
    rw [map_mul, mul_apply_eq_comp, polyDeriv_X]
    exact hP (by rw [wave_deriv, hx, mul_zero, zero_mul, sub_zero])

/-- An odd derivation which vanishes on the plane waves of all fields vanishes on all waves. -/
theorem wave_derivation (D : OddJetDeriv odd H) (hD : ∀ i, M.wave amp h (D.gen i) = 0)
    (x : Alg odd H) : M.wave amp h (D.toAlg x) = 0 := by
  induction x using Operator.induction odd with
  | c z => rw [D.toAlg_scalar, map_zero]
  | j i p =>
    rw [D.toAlg_jet]
    exact M.wave_polyDeriv amp h (hD i) _
  | mul x y hx hy => rw [D.toAlg_mul, map_add, map_mul, map_mul, hx, hy, zero_mul, mul_zero, add_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The linear form vanishes on the image of such a derivation. -/
theorem form_derivation (D : OddJetDeriv odd H) (hD : ∀ i, M.wave amp h (D.gen i) = 0)
    (x : In odd H) : M.form amp h hM (D.toIn x) = 0 := by
  obtain ⟨y, rfl⟩ := (totalsOp odd H).mkQ_surjective x
  change top (M.wave amp h (D.toAlg y.val)) = 0
  rw [M.wave_derivation amp h D hD, map_zero]

end Form

/-! ### Degrees -/

/-- The number of the occupied modes in `S`. -/
def count (S : Fin n → Bool) (t : Occ n) : ℕ := ∑ r, if S r ∧ t r then 1 else 0

/-- The number operator of the modes in `S`. -/
def number (S : Fin n → Bool) : Module.End ℂ (Occ n → ℂ) where
  toFun f t := (count S t : ℂ) * f t
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The operator adds `k` particles to the modes in `S`. -/
def HasDeg (S : Fin n → Bool) (k : ℕ) (X : Module.End ℂ (Occ n → ℂ)) : Prop :=
  number S * X - X * number S = (k : ℂ) • X

theorem HasDeg.zero' {S : Fin n → Bool} {k : ℕ} : HasDeg S k 0 := by
  unfold HasDeg
  rw [mul_zero, zero_mul, sub_zero, smul_zero]

theorem HasDeg.add {S : Fin n → Bool} {k : ℕ} {X Y : Module.End ℂ (Occ n → ℂ)} (hX : HasDeg S k X)
    (hY : HasDeg S k Y) : HasDeg S k (X + Y) := by
  unfold HasDeg at hX hY ⊢
  rw [mul_add, add_mul, smul_add, ← hX, ← hY]
  abel

theorem HasDeg.smul {S : Fin n → Bool} {k : ℕ} {X : Module.End ℂ (Occ n → ℂ)} (hX : HasDeg S k X)
    (z : ℂ) : HasDeg S k (z • X) := by
  unfold HasDeg at hX ⊢
  rw [mul_smul_comm, smul_mul_assoc, smul_comm, ← hX]
  exact (smul_sub z _ _).symm

theorem HasDeg.mul {S : Fin n → Bool} {k k' : ℕ} {X Y : Module.End ℂ (Occ n → ℂ)}
    (hX : HasDeg S k X) (hY : HasDeg S k' Y) : HasDeg S (k + k') (X * Y) := by
  unfold HasDeg at hX hY ⊢
  have h : number S * (X * Y) - X * Y * number S =
      (number S * X - X * number S) * Y + X * (number S * Y - Y * number S) := by
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  rw [h, hX, hY, smul_mul_assoc, mul_smul_comm, Nat.cast_add]
  exact (add_smul (k : ℂ) k' _).symm

theorem HasDeg.one' {S : Fin n → Bool} : HasDeg S 0 (1 : Module.End ℂ (Occ n → ℂ)) := by
  unfold HasDeg
  rw [mul_one, one_mul, sub_self, Nat.cast_zero, zero_smul]

theorem count_update {S : Fin n → Bool} {r : Fin n} {t : Occ n} (h : t r = true) :
    count S t = (if S r then 1 else 0) + count S (Function.update t r false) := by
  unfold count
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase Finset.univ (fun j => if S j ∧ Function.update t r false j then 1 else 0)
      (Finset.mem_univ r), Function.update_self]
  simp only [h, and_true, Bool.false_eq_true, and_false, ↓reduceIte, zero_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem hasDeg_op (S : Fin n → Bool) (r : Fin n) : HasDeg S (if S r then 1 else 0) (M.op r) := by
  refine LinearMap.ext fun f => funext fun t => ?_
  change (count S t : ℂ) * M.op r f t - M.op r (number S f) t =
    ((if S r then 1 else 0 : ℕ) : ℂ) * M.op r f t
  rw [op_apply, op_apply]
  by_cases h : t r = true
  · rw [ite_eq_left h, ite_eq_left h, count_update h]
    change _ - _ * ((count S _ : ℂ) * _) = _
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

/-- Combinations of modes in `S`, or of modes outside of `S`. -/
theorem hasDeg_comb {S : Fin n → Bool} {d : ℕ} {v : Fin n → ℤ}
    (hv : ∀ r, v r ≠ 0 → (if S r then 1 else 0) = d) : HasDeg S d (M.comb v) := by
  unfold comb
  refine Finset.sum_induction _ (HasDeg S d) (fun _ _ h h' => h.add h') .zero' fun r _ => ?_
  by_cases h : v r = 0
  · rw [h, Int.cast_zero, zero_smul]
    exact .zero'
  · have h1 := M.hasDeg_op S r
    rw [hv r h] at h1
    exact h1.smul _

theorem number_momentum (S : Fin n → Bool) (a : Fin H) :
    number S * M.momentum a = M.momentum a * number S := LinearMap.ext fun f => funext fun t => by
  change (count S t : ℂ) * ((M.weight a t : ℂ) * f t) = (M.weight a t : ℂ) * ((count S t : ℂ) * f t)
  ring

theorem HasDeg.commutator {S : Fin n → Bool} {k : ℕ} {X : Module.End ℂ (Occ n → ℂ)}
    (hX : HasDeg S k X) (a : Fin H) : HasDeg S k (M.momentum a * X - X * M.momentum a) := by
  unfold HasDeg at hX ⊢
  have h1 := M.number_momentum S a
  have h : number S * (M.momentum a * X - X * M.momentum a) -
      (M.momentum a * X - X * M.momentum a) * number S =
        M.momentum a * (number S * X - X * number S) -
          (number S * X - X * number S) * M.momentum a := by
    calc _ = number S * M.momentum a * X - number S * X * M.momentum a - M.momentum a * X * number S +
          X * (M.momentum a * number S) := by
            simp only [mul_sub, sub_mul, mul_assoc]
            abel
      _ = _ := by
            rw [h1, ← h1]
            simp only [mul_sub, sub_mul, mul_assoc, h1]
            abel
  rw [h, hX, mul_smul_comm, smul_mul_assoc]
  exact (smul_sub _ _ _).symm

/-- **The coefficient of the product of all parameters** of an operator which does not add the right
number of particles vanishes. -/
theorem HasDeg.top_eq_zero {S : Fin n → Bool} {k : ℕ} {X : Module.End ℂ (Occ n → ℂ)}
    (hX : HasDeg S k X) (hk : k ≠ count S fun _ => true) : top X = 0 := by
  have h1 : number S vac = (0 : Occ n → ℂ) := funext fun t => by
    change (count S t : ℂ) * vac t = 0
    unfold vac
    split_ifs with h
    · subst h
      simp [count]
    · exact mul_zero _
  have h2 : (count S fun _ => true : ℂ) * top X - X (number S vac) (fun _ => true) = (k : ℂ) * top X :=
    congrFun (LinearMap.congr_fun hX vac) fun _ => true
  rw [h1, map_zero] at h2
  have h3 : ((count S fun _ => true : ℂ) - k) * top X = 0 := by
    change _ - (0 : ℂ) = _ at h2
    linear_combination h2
  refine (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr fun h => hk ?_)
  exact_mod_cast h.symm

end WaveModes

end HTProof.Pairing
end

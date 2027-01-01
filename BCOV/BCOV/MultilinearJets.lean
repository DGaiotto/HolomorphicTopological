module

public import BCOV.UniversalAlgebra

/-!
# Derivatives in the open field

Take `p` derivatives of a functional in components of the open field `A`, and then set `A = 0`. The result is written with `p` auxiliary
even fields: `AuxAlg p` is the algebra of the closed fields and of the fields `aux r` with `r < p`, and `tensorMapAlg K p x a` is the sum
over the multi-indices `q` of the monomial `∏_r ∂^{q_r} aux_r` times the derivative of `x` in the letters `∂^{q_r} A_{a_r}`.

This map commutes with the derivatives `∂_c` (`tensorMapAlg_deriv`), so it is also defined on local functionals (`tensorMapIn`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing hiding blockSign
open HTProof.Pairing.Operator TracedSuperAlg
open scoped Classical

/-- The closed fields and `p` auxiliary fields. -/
inductive AuxField (p : ℕ) where
  | closed (I : Finset (Fin 3)) (k : ℕ)
  | aux (r : Fin p)
  deriving DecidableEq

/-- The parity of these fields: the auxiliary fields are even. -/
def auxOdd (p : ℕ) : AuxField p → Bool
  | .closed I _ => decide (I.card % 2 = 1)
  | .aux _ => false

abbrev AuxAlg (p : ℕ) := Alg (auxOdd p) 3

abbrev AuxOp (p : ℕ) := Op (auxOdd p) 3

abbrev AuxIn (p : ℕ) := In (auxOdd p) 3

/-- The polynomials in the closed fields as elements of `AuxAlg p`. -/
def closedToAux (p : ℕ) : ClosedAlg →ₐ[ℂ] AuxAlg p :=
  Operator.lift (bcovOdd (glSuper 0))
    (fun i q =>
      match i with
      | .closed I k => jet (auxOdd p) (.closed I k) q
      | .openF a => (glSuper_zero_index_empty a).elim)
    (by
      intro i j q₁ q₂
      cases i with
      | openF a => exact (glSuper_zero_index_empty a).elim
      | closed I k =>
        cases j with
        | openF b => exact (glSuper_zero_index_empty b).elim
        | closed J l =>
          exact commute (auxOdd p) (.closed I k) (.closed J l) q₁ q₂)

theorem closedToAux_jet (p : ℕ) (I : Finset (Fin 3)) (k : ℕ) (q : Fin 3 → ℕ) :
    closedToAux p (jet (bcovOdd (glSuper 0)) (.closed I k) q) = jet (auxOdd p) (.closed I k) q := by
  unfold closedToAux; exact Operator.lift_jet _ _ _ (BCOVField.closed I k) q

theorem closedToAux_deriv (p : ℕ) (c : Fin 3) (x : ClosedAlg) :
    (derivatives (auxOdd p) 3).D c (closedToAux p x) =
      closedToAux p ((derivatives (bcovOdd (glSuper 0)) 3).D c x) := by
  induction x using Operator.induction (bcovOdd (glSuper 0)) with
  | c z => rw [AlgHom.commutes, derivative_scalar, derivative_scalar, map_zero]
  | j i q =>
    cases i with
    | openF a => exact (glSuper_zero_index_empty a).elim
    | closed I k => rw [closedToAux_jet, step, step, closedToAux_jet]
  | mul u v hu hv =>
    rw [map_mul, Derivatives.leibniz, Derivatives.leibniz, map_add, map_mul, map_mul, hu, hv]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

theorem constant_closedToAux (p : ℕ) (x : ClosedAlg) :
    constant (auxOdd p) 3 (closedToAux p x) = constant (bcovOdd (glSuper 0)) 3 x := by
  induction x using Operator.induction (bcovOdd (glSuper 0)) with
  | c z => simp [AlgHom.commutes]
  | j i q =>
    cases i with
    | openF a => exact (glSuper_zero_index_empty a).elim
    | closed I k => rw [closedToAux_jet, constant_jet, constant_jet]
  | mul u v hu hv => rw [map_mul, map_mul, map_mul, hu, hv]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

/-- The homomorphism which sets all derivatives of the auxiliary fields to `1`. -/
def evalAuxOne (p : ℕ) : AuxAlg p →ₐ[ℂ] ClosedAlg :=
  Operator.lift (auxOdd p)
    (fun i q =>
      match i with
      | .closed I k => jet (bcovOdd (glSuper 0)) (.closed I k) q
      | .aux _ => 1)
    (by
      intro i j q₁ q₂
      cases i with
      | aux r => simp [exchange, auxOdd]
      | closed I k =>
        cases j with
        | aux s => simp [exchange, auxOdd]
        | closed J l =>
          exact commute (bcovOdd (glSuper 0)) (.closed I k) (.closed J l) q₁ q₂)

theorem evalAuxOne_closed (p : ℕ) (I : Finset (Fin 3)) (k : ℕ) (q : Fin 3 → ℕ) :
    evalAuxOne p (jet (auxOdd p) (.closed I k) q) = jet (bcovOdd (glSuper 0)) (.closed I k) q := by
  unfold evalAuxOne; exact Operator.lift_jet _ _ _ (AuxField.closed I k) q

theorem evalAuxOne_aux (p : ℕ) (r : Fin p) (q : Fin 3 → ℕ) :
    evalAuxOne p (jet (auxOdd p) (.aux r) q) = 1 := by
  unfold evalAuxOne; exact Operator.lift_jet _ _ _ (AuxField.aux r) q

theorem evalAuxOne_closedToAux (p : ℕ) (c : ClosedAlg) :
    evalAuxOne p (closedToAux p c) = c := by
  induction c using Operator.induction (bcovOdd (glSuper 0)) with
  | c z => simp [AlgHom.commutes]
  | j i q =>
    cases i with
    | openF a => exact (glSuper_zero_index_empty a).elim
    | closed I k => rw [closedToAux_jet, evalAuxOne_closed]
  | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

/-- The product `∏_r ∂^{q_r} aux_r` of one letter for each auxiliary field. -/
def auxTupleProd (p : ℕ) (q : Fin p → (Fin 3 → ℕ)) : AuxAlg p :=
  ((List.finRange p).map fun r => jet (auxOdd p) (.aux r) (q r)).prod

theorem auxJet_comm_all (p : ℕ) (r : Fin p) (q : Fin 3 → ℕ) (x : AuxAlg p) :
    jet (auxOdd p) (.aux r) q * x = x * jet (auxOdd p) (.aux r) q := by
  induction x using Operator.induction (auxOdd p) with
  | c z => exact Algebra.commutes z _ |>.symm
  | j i s =>
    have h := commute (auxOdd p) (.aux r) i q s
    simpa [exchange, auxOdd] using h
  | mul u v hu hv => rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
  | add u v hu hv => rw [mul_add, add_mul, hu, hv]

theorem evalAuxOne_auxTupleProd (p : ℕ) (q : Fin p → (Fin 3 → ℕ)) :
    evalAuxOne p (auxTupleProd p q) = 1 := by
  unfold auxTupleProd
  rw [map_list_prod]
  have haux : ∀ L : List (Fin p),
      (L.map fun r => evalAuxOne p (jet (auxOdd p) (.aux r) (q r))).prod = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons r rest ih => rw [List.map_cons, List.prod_cons, evalAuxOne_aux, one_mul, ih]
  rw [List.map_map]; exact haux (List.finRange p)

theorem constant_auxTupleProd_of_pos {p : ℕ} (hp : 0 < p) (q : Fin p → (Fin 3 → ℕ)) :
    constant (auxOdd p) 3 (auxTupleProd p q) = 0 := by
  cases p with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ p =>
    unfold auxTupleProd
    rw [List.finRange_succ, List.map_cons, List.prod_cons, map_mul, constant_jet, zero_mul]

theorem auxTupleProd_deriv (p : ℕ) (c : Fin 3) (q : Fin p → (Fin 3 → ℕ)) :
    (derivatives (auxOdd p) 3).D c (auxTupleProd p q) =
      ∑ r : Fin p, auxTupleProd p (Function.update q r (q r + Pi.single c 1)) := by
  have hlist : ∀ (L : List (Fin p)) (_ : L.Nodup),
      (derivatives (auxOdd p) 3).D c ((L.map fun r => jet (auxOdd p) (.aux r) (q r)).prod) =
        ∑ r ∈ L.toFinset,
          (L.map fun s => jet (auxOdd p) (.aux s) (Function.update q r (q r + Pi.single c 1) s)).prod := by
    intro L hnd
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.toFinset_nil, Finset.sum_empty]
      rw [show (1 : AuxAlg p) = algebraMap ℂ (AuxAlg p) 1 from (map_one _).symm, derivative_scalar]
    | cons r rest ih =>
      rcases List.nodup_cons.mp hnd with ⟨hr, hrest⟩
      rw [List.map_cons, List.prod_cons, Derivatives.leibniz, step, ih hrest,
        List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hr)]
      congr 1
      · rw [List.map_cons, List.prod_cons, Function.update_self]
        congr 1
        refine congrArg List.prod (List.map_congr_left fun s hs => ?_)
        have hsr : s ≠ r := fun h => hr (h ▸ hs)
        rw [Function.update_of_ne hsr]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htr : t ≠ r := fun h => hr (h ▸ (List.mem_toFinset.mp ht))
        rw [List.map_cons, List.prod_cons, Function.update_of_ne htr.symm]
  unfold auxTupleProd
  rw [hlist (List.finRange p) (List.nodup_finRange p)]
  have hto : (List.finRange p).toFinset = Finset.univ := by ext r; simp
  rw [hto]

/-- The commutator of the partial derivative in a letter with the derivative `∂_c`. -/
theorem diffJet_deriv_comm {ι : Type} {odd : ι → Bool} {H : ℕ}
    (i : ι) (q : Fin H → ℕ) (c : Fin H) (x : Alg odd H) :
    diffJet odd H i q ((derivatives odd H).D c x) =
      (derivatives odd H).D c (diffJet odd H i q x) +
        if 0 < q c then diffJet odd H i (Function.update q c (q c - 1)) x else 0 := by
  have href_D : ∀ u : Alg odd H,
      reflectFields odd H ((derivatives odd H).D c u) =
        (derivatives odd H).D c (reflectFields odd H u) := by
    intro u
    induction u using Operator.induction odd with
    | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
    | j l r => rw [step, reflect_jet, reflect_jet, map_smul, step]
    | mul a b ha hb =>
      rw [Derivatives.leibniz, map_add, map_mul, map_mul, ha, hb, map_mul, Derivatives.leibniz]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  have htwist_D : ∀ (b : Bool) (u : Alg odd H),
      parityTwist b ((derivatives odd H).D c u) =
        (derivatives odd H).D c (parityTwist b u) := by
    intro b u; cases b
    · rfl
    · exact href_D u
  induction x using Operator.induction odd with
  | c z =>
    rw [derivative_scalar, diffJet_scalar, diffJet_scalar, map_zero, map_zero]
    split_ifs <;> simp
  | j i' q' =>
    rw [step, diffJet_jet, diffJet_jet]
    have hD1 : (derivatives odd H).D c (if i' = i ∧ q' = q then (1 : Alg odd H) else 0) = 0 := by
      split_ifs
      · rw [show (1 : Alg odd H) = algebraMap ℂ _ 1 from (map_one _).symm, derivative_scalar]
      · exact map_zero _
    rw [hD1, zero_add]
    by_cases hpos : 0 < q c
    · simp only [hpos, ↓reduceIte, diffJet_jet]
      have hiff : (i' = i ∧ q' + Pi.single c 1 = q) ↔
          (i' = i ∧ q' = Function.update q c (q c - 1)) := by
        refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
        · funext d
          by_cases hd : d = c
          · subst hd
            have hc := congrFun h d
            simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self] at hc ⊢
            omega
          · have hd' := congrFun h d
            simp only [Pi.add_apply, Pi.single_eq_of_ne hd, add_zero] at hd'
            rw [Function.update_of_ne hd, hd']
        · funext d
          rw [h]
          by_cases hd : d = c
          · subst hd
            simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]
            omega
          · simp only [Pi.add_apply, Function.update_of_ne hd, Pi.single_eq_of_ne hd, add_zero]
      by_cases hcond : i' = i ∧ q' + Pi.single c 1 = q
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
          ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hcond))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hcond (hiff.mpr h)))]
    · simp only [hpos, ↓reduceIte]
      have hne : ¬(i' = i ∧ q' + Pi.single c 1 = q) := by
        rintro ⟨_, hq⟩
        have hc := congrFun hq c
        simp only [Pi.add_apply, Pi.single_eq_same] at hc
        omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  | mul u v hu hv =>
    rw [Derivatives.leibniz, map_add, diffJet_mul, diffJet_mul, hu, hv, diffJet_mul,
      map_add, Derivatives.leibniz, Derivatives.leibniz, htwist_D]
    by_cases hpos : 0 < q c
    · simp only [hpos, ↓reduceIte, diffJet_mul, add_mul, mul_add]
      abel
    · simp only [hpos, ↓reduceIte, add_zero]
      abel
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv, map_add, map_add]
    split_ifs
    · simp only [map_add]; abel
    · simp only [add_zero]

theorem diffOpenTuple_deriv_comm (K : ℕ) : ∀ (p : ℕ)
    (a : Fin p → (glSuper K).Index) (q : Fin p → (Fin 3 → ℕ)) (c : Fin 3)
    (x : Alg (bcovOdd (glSuper K)) 3),
    diffOpenTuple K p a q ((derivatives (bcovOdd (glSuper K)) 3).D c x) =
      (derivatives (bcovOdd (glSuper K)) 3).D c (diffOpenTuple K p a q x) +
        ∑ r : Fin p,
          if 0 < q r c then
            diffOpenTuple K p a (Function.update q r (Function.update (q r) c (q r c - 1))) x
          else 0
  | 0, _, _, _, _ => by simp [diffOpenTuple]
  | p + 1, a, q, c, x => by
    change diffOpenTuple K p (fun r => a r.succ) (fun r => q r.succ)
        (diffJet (bcovOdd (glSuper K)) 3 (.openF (a 0)) (q 0)
          ((derivatives (bcovOdd (glSuper K)) 3).D c x)) = _
    rw [diffJet_deriv_comm, map_add, diffOpenTuple_deriv_comm K p, Fin.sum_univ_succ, add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    · by_cases h0 : 0 < q 0 c
      · simp only [h0, ↓reduceIte]
        have hq0 : Function.update q 0 (Function.update (q 0) c (q 0 c - 1)) 0 =
            Function.update (q 0) c (q 0 c - 1) := Function.update_self _ _ _
        have hqs : (fun r : Fin p =>
            Function.update q 0 (Function.update (q 0) c (q 0 c - 1)) r.succ) =
            (fun r => q r.succ) := by
          funext r; exact Function.update_of_ne (Fin.succ_ne_zero r) _ _
        change diffOpenTuple K p (fun r => a r.succ) (fun r => q r.succ)
            (diffJet (bcovOdd (glSuper K)) 3 (.openF (a 0)) (Function.update (q 0) c (q 0 c - 1)) x) =
          diffOpenTuple K p (fun r => a r.succ)
            (fun r => Function.update q 0 (Function.update (q 0) c (q 0 c - 1)) r.succ)
            (diffJet (bcovOdd (glSuper K)) 3 (.openF (a 0))
              (Function.update q 0 (Function.update (q 0) c (q 0 c - 1)) 0) x)
        rw [hq0, hqs]
      · simp only [h0, ↓reduceIte, map_zero]
    · refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : 0 < q r.succ c
      · simp only [hr, ↓reduceIte]
        have hq0 : Function.update q r.succ (Function.update (q r.succ) c (q r.succ c - 1)) 0 =
            q 0 := Function.update_of_ne (Fin.succ_ne_zero r).symm _ _
        have hqs : (fun s : Fin p =>
            Function.update q r.succ (Function.update (q r.succ) c (q r.succ c - 1)) s.succ) =
            Function.update (fun s : Fin p => q s.succ) r
              (Function.update (q r.succ) c (q r.succ c - 1)) := by
          funext s
          by_cases hsr : s = r
          · subst hsr
            rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne (fun h => hsr (Fin.succ_injective _ h)),
              Function.update_of_ne hsr]
        change diffOpenTuple K p (fun s => a s.succ)
            (Function.update (fun s : Fin p => q s.succ) r
              (Function.update (q r.succ) c (q r.succ c - 1)))
            (diffJet (bcovOdd (glSuper K)) 3 (.openF (a 0)) (q 0) x) =
          diffOpenTuple K p (fun s => a s.succ)
            (fun s => Function.update q r.succ
              (Function.update (q r.succ) c (q r.succ c - 1)) s.succ)
            (diffJet (bcovOdd (glSuper K)) 3 (.openF (a 0))
              (Function.update q r.succ
                (Function.update (q r.succ) c (q r.succ c - 1)) 0) x)
        rw [hq0, hqs]
      · simp only [hr, ↓reduceIte]

theorem evalOpenZero_deriv (K : ℕ) (c : Fin 3) (x : Alg (bcovOdd (glSuper K)) 3) :
    evalOpenZero K ((derivatives (bcovOdd (glSuper K)) 3).D c x) =
      (derivatives (bcovOdd (glSuper 0)) 3).D c (evalOpenZero K x) := by
  induction x using Operator.induction (bcovOdd (glSuper K)) with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i q =>
    cases i with
    | closed I k => rw [step, evalOpenZero_closedJet, evalOpenZero_closedJet, step]
    | openF a => rw [step, evalOpenZero_openJet, evalOpenZero_openJet, map_zero]
  | mul u v hu hv =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, hu, hv, map_mul, Derivatives.leibniz]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

theorem extractTensor_deriv_comm (K p : ℕ) (q : Fin p → (Fin 3 → ℕ)) (c : Fin 3)
    (x : Alg (bcovOdd (glSuper K)) 3) (a : Fin p → (glSuper K).Index) :
    extractTensor K p q ((derivatives (bcovOdd (glSuper K)) 3).D c x) a =
      (derivatives (bcovOdd (glSuper 0)) 3).D c (extractTensor K p q x a) +
        ∑ r : Fin p,
          if 0 < q r c then
            extractTensor K p (Function.update q r (Function.update (q r) c (q r c - 1))) x a
          else 0 := by
  unfold extractTensor
  rw [diffOpenTuple_deriv_comm, map_add, evalOpenZero_deriv, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp

theorem extractTensor_eq_zero_of_notMem_openDerivSupport (K p : ℕ)
    (q : Fin p → (Fin 3 → ℕ)) (x : Alg (bcovOdd (glSuper K)) 3)
    (a : Fin p → (glSuper K).Index)
    (h : ∃ r : Fin p, q r ∉ openDerivSupport K x) :
    extractTensor K p q x a = 0 := by
  rcases h with ⟨r, hr⟩
  unfold extractTensor
  rw [diffOpenTuple_eq_zero_of_exists_diffJet_zero K p a q x r
    (diffJet_eq_zero_of_notMem_openDerivSupport K x (a r) (q r) hr), map_zero]

/-- The sum over the multi-indices `q` in `Q^p` which defines `tensorMapAlg`. -/
def tensorMapAlgSum (K p : ℕ) (Q : Finset (Fin 3 → ℕ))
    (x : Alg (bcovOdd (glSuper K)) 3) (a : Fin p → (glSuper K).Index) : AuxAlg p :=
  ∑ q ∈ Fintype.piFinset (fun _ : Fin p => Q),
    auxTupleProd p q * closedToAux p (extractTensor K p q x a)

theorem tensorMapAlgSum_eq_of_subset (K p : ℕ) {Q₁ Q₂ : Finset (Fin 3 → ℕ)}
    (x : Alg (bcovOdd (glSuper K)) 3) (a : Fin p → (glSuper K).Index)
    (h1 : openDerivSupport K x ⊆ Q₁) (h12 : Q₁ ⊆ Q₂) :
    tensorMapAlgSum K p Q₁ x a = tensorMapAlgSum K p Q₂ x a := by
  unfold tensorMapAlgSum
  refine Finset.sum_subset
    (fun q hq => Fintype.mem_piFinset.mpr fun s => h12 (Fintype.mem_piFinset.mp hq s))
    fun q _ hnot => ?_
  rw [Fintype.mem_piFinset] at hnot
  push Not at hnot
  rcases hnot with ⟨r, hr⟩
  rw [extractTensor_eq_zero_of_notMem_openDerivSupport K p q x a ⟨r, fun h => hr (h1 h)⟩,
    map_zero, mul_zero]

theorem tensorMapAlgSum_eq_of_superset (K p : ℕ) {Q : Finset (Fin 3 → ℕ)}
    (x : Alg (bcovOdd (glSuper K)) 3) (a : Fin p → (glSuper K).Index)
    (hQ : openDerivSupport K x ⊆ Q) :
    tensorMapAlgSum K p (openDerivSupport K x) x a = tensorMapAlgSum K p Q x a :=
  tensorMapAlgSum_eq_of_subset K p x a (Finset.Subset.refl _) hQ

/-- **The** `p`**-fold derivative in the open field at** `A = 0`, with values in `AuxAlg p`. -/
def tensorMapAlg (K p : ℕ) :
    Alg (bcovOdd (glSuper K)) 3 →ₗ[ℂ] ((Fin p → (glSuper K).Index) → AuxAlg p) where
  toFun x a := tensorMapAlgSum K p (openDerivSupport K x) x a
  map_add' x y := by
    funext a
    let Q := openDerivSupport K x ∪ openDerivSupport K y ∪ openDerivSupport K (x + y)
    have hxy : openDerivSupport K (x + y) ⊆ Q := Finset.subset_union_right
    have hx : openDerivSupport K x ⊆ Q :=
      Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have hy : openDerivSupport K y ⊆ Q :=
      Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    change tensorMapAlgSum K p (openDerivSupport K (x + y)) (x + y) a =
      tensorMapAlgSum K p (openDerivSupport K x) x a +
        tensorMapAlgSum K p (openDerivSupport K y) y a
    rw [tensorMapAlgSum_eq_of_superset K p (x + y) a hxy,
      tensorMapAlgSum_eq_of_superset K p x a hx,
      tensorMapAlgSum_eq_of_superset K p y a hy]
    unfold tensorMapAlgSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [extractTensor, map_add, mul_add]
  map_smul' z x := by
    funext a
    let Q := openDerivSupport K x ∪ openDerivSupport K (z • x)
    have hx : openDerivSupport K x ⊆ Q := Finset.subset_union_left
    have hzx : openDerivSupport K (z • x) ⊆ Q := Finset.subset_union_right
    change tensorMapAlgSum K p (openDerivSupport K (z • x)) (z • x) a =
      z • tensorMapAlgSum K p (openDerivSupport K x) x a
    rw [tensorMapAlgSum_eq_of_superset K p (z • x) a hzx,
      tensorMapAlgSum_eq_of_superset K p x a hx]
    unfold tensorMapAlgSum
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [extractTensor, map_smul]

theorem tensorMapAlg_eq_sum (K p : ℕ) {Q : Finset (Fin 3 → ℕ)}
    (x : Alg (bcovOdd (glSuper K)) 3) (a : Fin p → (glSuper K).Index)
    (hQ : openDerivSupport K x ⊆ Q) :
    tensorMapAlg K p x a =
      ∑ q ∈ Fintype.piFinset (fun _ : Fin p => Q),
        auxTupleProd p q * closedToAux p (extractTensor K p q x a) :=
  tensorMapAlgSum_eq_of_superset K p x a hQ

/-- The map `tensorMapAlg K p` commutes with the derivatives. -/
theorem tensorMapAlg_deriv (K p : ℕ) (c : Fin 3) (x : Alg (bcovOdd (glSuper K)) 3)
    (a : Fin p → (glSuper K).Index) :
    tensorMapAlg K p ((derivatives (bcovOdd (glSuper K)) 3).D c x) a =
      (derivatives (auxOdd p) 3).D c (tensorMapAlg K p x a) := by
  let Q₀ := openDerivSupport K x
  let Q₁ := Q₀ ∪ Q₀.image (fun r => r + Pi.single c 1) ∪
    openDerivSupport K ((derivatives (bcovOdd (glSuper K)) 3).D c x)
  have hQ₀_sub : Q₀ ⊆ Q₁ :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hQimg_sub : Q₀.image (fun r => r + Pi.single c 1) ⊆ Q₁ :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hQD_sub : openDerivSupport K ((derivatives (bcovOdd (glSuper K)) 3).D c x) ⊆ Q₁ :=
    Finset.subset_union_right
  rw [tensorMapAlg_eq_sum K p _ a hQD_sub, tensorMapAlg_eq_sum K p x a (Finset.Subset.refl Q₀)]
  rw [map_sum]
  have hrhs : (∑ q ∈ Fintype.piFinset (fun _ : Fin p => Q₀),
        (derivatives (auxOdd p) 3).D c (auxTupleProd p q * closedToAux p (extractTensor K p q x a))) =
      (∑ q ∈ Fintype.piFinset (fun _ : Fin p => Q₀),
        auxTupleProd p q * closedToAux p
          ((derivatives (bcovOdd (glSuper 0)) 3).D c (extractTensor K p q x a))) +
      ∑ r : Fin p, ∑ q ∈ Fintype.piFinset (fun _ : Fin p => Q₀),
        auxTupleProd p (Function.update q r (q r + Pi.single c 1)) *
          closedToAux p (extractTensor K p q x a) := by
    have hstep : ∀ q ∈ Fintype.piFinset (fun _ : Fin p => Q₀),
        (derivatives (auxOdd p) 3).D c (auxTupleProd p q * closedToAux p (extractTensor K p q x a)) =
          auxTupleProd p q * closedToAux p
            ((derivatives (bcovOdd (glSuper 0)) 3).D c (extractTensor K p q x a)) +
          ∑ r : Fin p,
            auxTupleProd p (Function.update q r (q r + Pi.single c 1)) *
              closedToAux p (extractTensor K p q x a) := by
      intro q _
      rw [Derivatives.leibniz, auxTupleProd_deriv, closedToAux_deriv, Finset.sum_mul, add_comm]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_comm]
  rw [hrhs]
  have hlhs : (∑ q ∈ Fintype.piFinset (fun _ : Fin p => Q₁),
        auxTupleProd p q * closedToAux p
          (extractTensor K p q ((derivatives (bcovOdd (glSuper K)) 3).D c x) a)) =
      (∑ q ∈ Fintype.piFinset (fun _ : Fin p => Q₁),
        auxTupleProd p q * closedToAux p
          ((derivatives (bcovOdd (glSuper 0)) 3).D c (extractTensor K p q x a))) +
      ∑ r : Fin p, ∑ q ∈ Fintype.piFinset (fun _ : Fin p => Q₁),
        if 0 < q r c then
          auxTupleProd p q * closedToAux p
            (extractTensor K p (Function.update q r (Function.update (q r) c (q r c - 1))) x a)
        else 0 := by
    have hstep : ∀ q ∈ Fintype.piFinset (fun _ : Fin p => Q₁),
        auxTupleProd p q * closedToAux p
            (extractTensor K p q ((derivatives (bcovOdd (glSuper K)) 3).D c x) a) =
          auxTupleProd p q * closedToAux p
            ((derivatives (bcovOdd (glSuper 0)) 3).D c (extractTensor K p q x a)) +
          ∑ r : Fin p,
            if 0 < q r c then
              auxTupleProd p q * closedToAux p
                (extractTensor K p (Function.update q r (Function.update (q r) c (q r c - 1))) x a)
            else 0 := by
      intro q _
      rw [extractTensor_deriv_comm, map_add, map_sum, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_comm]
  rw [hlhs]
  congr 1
  · symm
    refine Finset.sum_subset
      (fun q hq => Fintype.mem_piFinset.mpr fun s => hQ₀_sub (Fintype.mem_piFinset.mp hq s))
      fun q _ hnot => ?_
    rw [Fintype.mem_piFinset] at hnot; push Not at hnot
    rcases hnot with ⟨r, hr⟩
    rw [extractTensor_eq_zero_of_notMem_openDerivSupport K p q x a ⟨r, hr⟩,
      map_zero, map_zero, mul_zero]
  · refine Finset.sum_congr rfl fun r _ => ?_
    let f : (Fin p → (Fin 3 → ℕ)) → (Fin p → (Fin 3 → ℕ)) :=
      fun q => Function.update q r (q r + Pi.single c 1)
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ h
      funext s
      by_cases hsr : s = r
      · subst hsr
        have hr := congrFun h s
        simp only [f, Function.update_self] at hr
        funext d
        have hd := congrFun hr d
        simp only [Pi.add_apply] at hd
        omega
      · have hs := congrFun h s
        simpa only [f, Function.update_of_ne hsr] using hs
    have hsub_img : (Fintype.piFinset (fun _ : Fin p => Q₀)).image f ⊆
        Fintype.piFinset (fun _ : Fin p => Q₁) := by
      intro q' hq'
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      rw [Fintype.mem_piFinset] at hq ⊢
      intro s
      by_cases hsr : s = r
      · subst hsr
        dsimp only [f]; rw [Function.update_self]
        exact hQimg_sub (Finset.mem_image.mpr ⟨q s, hq s, rfl⟩)
      · dsimp only [f]; rw [Function.update_of_ne hsr]
        exact hQ₀_sub (hq s)
    rw [← Finset.sum_subset hsub_img (by
      intro q' _ hnot
      by_cases hpos : 0 < q' r c
      · simp only [hpos, ↓reduceIte]
        let q : Fin p → (Fin 3 → ℕ) :=
          Function.update q' r (Function.update (q' r) c (q' r c - 1))
        have hfq : f q = q' := by
          funext s
          by_cases hsr : s = r
          · subst hsr
            simp only [f, q, Function.update_self]
            funext d
            by_cases hdc : d = c
            · subst hdc
              simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]
              omega
            · simp only [Pi.add_apply, Function.update_of_ne hdc, Pi.single_eq_of_ne hdc, add_zero]
          · simp only [f, q, Function.update_of_ne hsr]
        have hq_not : q ∉ Fintype.piFinset (fun _ : Fin p => Q₀) := fun hmem =>
          hnot (Finset.mem_image.mpr ⟨q, hmem, hfq⟩)
        rw [Fintype.mem_piFinset] at hq_not; push Not at hq_not
        rcases hq_not with ⟨s, hs⟩
        rw [extractTensor_eq_zero_of_notMem_openDerivSupport K p q x a ⟨s, hs⟩,
          map_zero, mul_zero]
      · simp [hpos])]
    rw [Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hpos : 0 < f q r c := by
      simp only [f, Function.update_self, Pi.add_apply, Pi.single_eq_same]; omega
    simp only [hpos, ↓reduceIte]
    have hback : Function.update (f q) r (Function.update (f q r) c (f q r c - 1)) = q := by
      funext s
      by_cases hsr : s = r
      · subst hsr
        simp only [f, Function.update_self]
        funext d
        by_cases hdc : d = c
        · subst hdc
          simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same]
          omega
        · simp only [Function.update_of_ne hdc, Pi.add_apply, Pi.single_eq_of_ne hdc, add_zero]
      · simp only [f, Function.update_of_ne hsr]
    rw [hback]

theorem constant_tensorMapAlg (K p : ℕ) (x : Alg (bcovOdd (glSuper K)) 3)
    (hx : constant (bcovOdd (glSuper K)) 3 x = 0) (a : Fin p → (glSuper K).Index) :
    constant (auxOdd p) 3 (tensorMapAlg K p x a) = 0 := by
  cases p with
  | zero =>
    rw [tensorMapAlg_eq_sum K 0 x a (Finset.Subset.refl _)]
    have hpi : Fintype.piFinset (fun _ : Fin 0 => openDerivSupport K x) = {Fin.elim0} := by
      ext f; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim f Fin.elim0, fun _ i => i.elim0⟩
    rw [hpi, Finset.sum_singleton]
    have ha : auxTupleProd 0 Fin.elim0 = 1 := rfl
    rw [ha, one_mul, constant_closedToAux]
    change constant (bcovOdd (glSuper 0)) 3 (evalOpenZero K x) = 0
    have hce : ∀ y : Alg (bcovOdd (glSuper K)) 3,
        constant (bcovOdd (glSuper 0)) 3 (evalOpenZero K y) =
          constant (bcovOdd (glSuper K)) 3 y := by
      intro y
      induction y using Operator.induction (bcovOdd (glSuper K)) with
      | c z => simp [AlgHom.commutes]
      | j i q =>
        cases i with
        | closed I k => rw [evalOpenZero_closedJet, constant_jet, constant_jet]
        | openF b => rw [evalOpenZero_openJet, map_zero, constant_jet]
      | mul u v hu hv => rw [map_mul, map_mul, map_mul, hu, hv]
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    rw [hce x, hx]
  | succ p =>
    rw [tensorMapAlg_eq_sum K (p + 1) x a (Finset.Subset.refl _), map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [map_mul, constant_auxTupleProd_of_pos (Nat.succ_pos p) q, zero_mul]

/-- The map `tensorMapAlg K p` for the elements without constant term. -/
def tensorMapOp (K p : ℕ) (a : Fin p → (glSuper K).Index) :
    Op (bcovOdd (glSuper K)) 3 →ₗ[ℂ] AuxOp p :=
  LinearMap.codRestrict (positive (auxOdd p) 3)
    (((LinearMap.proj a).comp (tensorMapAlg K p)).comp (positive (bcovOdd (glSuper K)) 3).subtype)
    (fun x => constant_tensorMapAlg K p x.val x.prop a)

/-- The map `tensorMapAlg K p` for local functionals. -/
def tensorMapIn (K p : ℕ) :
    In (bcovOdd (glSuper K)) 3 →ₗ[ℂ] ((Fin p → (glSuper K).Index) → AuxIn p) :=
  LinearMap.pi fun a =>
    (totalsOp (bcovOdd (glSuper K)) 3).mapQ (totalsOp (auxOdd p) 3) (tensorMapOp K p a) (by
      refine iSup_le fun c => ?_
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap]
      have h : tensorMapOp K p a (partialOp (bcovOdd (glSuper K)) c x) =
          partialOp (auxOdd p) c (tensorMapOp K p a x) := by
        apply Subtype.ext
        exact tensorMapAlg_deriv K p c x.val a
      rw [h]
      exact Submodule.mem_iSup_of_mem c ⟨tensorMapOp K p a x, rfl⟩)

theorem tensorMapIn_algToIn (K p : ℕ) (x : Alg (bcovOdd (glSuper K)) 3)
    (a : Fin p → (glSuper K).Index) :
    tensorMapIn K p (algToIn (bcovOdd (glSuper K)) 3 x) a =
      algToIn (auxOdd p) 3 (tensorMapAlg K p x a) := by
  change (totalsOp (auxOdd p) 3).mkQ (tensorMapOp K p a (remove (bcovOdd (glSuper K)) 3 x)) =
    (totalsOp (auxOdd p) 3).mkQ (remove (auxOdd p) 3 (tensorMapAlg K p x a))
  congr 1; apply Subtype.ext
  change tensorMapAlg K p (remove (bcovOdd (glSuper K)) 3 x).val a =
    (remove (auxOdd p) 3 (tensorMapAlg K p x a)).val
  have hrm := constant_tensorMapAlg K p (remove (bcovOdd (glSuper K)) 3 x).val
    (remove (bcovOdd (glSuper K)) 3 x).prop a
  rw [remove_val, map_sub] at hrm
  rw [remove_val, remove_val, map_sub]
  cases p with
  | zero =>
    have hsc : tensorMapAlg K 0 (algebraMap ℂ _ (constant (bcovOdd (glSuper K)) 3 x)) a =
        algebraMap ℂ (AuxAlg 0) (constant (bcovOdd (glSuper K)) 3 x) := by
      rw [tensorMapAlg_eq_sum K 0 _ a (Finset.Subset.refl _)]
      have hpi : Fintype.piFinset (fun _ : Fin 0 =>
          openDerivSupport K (algebraMap ℂ (Alg (bcovOdd (glSuper K)) 3)
            (constant (bcovOdd (glSuper K)) 3 x))) = {Fin.elim0} := by
        ext f; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim f Fin.elim0, fun _ i => i.elim0⟩
      rw [hpi, Finset.sum_singleton]
      have ha0 : auxTupleProd 0 Fin.elim0 = 1 := rfl
      rw [ha0, one_mul]
      simp [extractTensor, diffOpenTuple, AlgHom.commutes]
    change tensorMapAlg K 0 x a -
        tensorMapAlg K 0 (algebraMap ℂ _ (constant (bcovOdd (glSuper K)) 3 x)) a = _
    rw [hsc]
    change constant (auxOdd 0) 3 (tensorMapAlg K 0 x a -
        tensorMapAlg K 0 (algebraMap ℂ _ (constant (bcovOdd (glSuper K)) 3 x)) a) = 0 at hrm
    rw [hsc, map_sub, AlgHom.commutes] at hrm
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hrm
    rw [sub_eq_zero.mp hrm]
  | succ p =>
    have hsc : tensorMapAlg K (p + 1) (algebraMap ℂ _ (constant (bcovOdd (glSuper K)) 3 x)) a = 0 := by
      rw [tensorMapAlg_eq_sum K (p + 1) _ a (Finset.Subset.refl _)]
      refine Finset.sum_eq_zero fun q _ => ?_
      change auxTupleProd (p + 1) q * closedToAux (p + 1)
          (evalOpenZero K (diffOpenTuple K p (fun r => a r.succ) (fun r => q r.succ)
            (diffJet (bcovOdd (glSuper K)) 3 (.openF (a 0)) (q 0) (algebraMap ℂ _ _)))) = 0
      rw [diffJet_scalar, map_zero, map_zero, map_zero, mul_zero]
    change tensorMapAlg K (p + 1) x a -
        tensorMapAlg K (p + 1) (algebraMap ℂ _ (constant (bcovOdd (glSuper K)) 3 x)) a = _
    rw [hsc, sub_zero]
    change constant (auxOdd (p + 1)) 3 (tensorMapAlg K (p + 1) x a -
        tensorMapAlg K (p + 1) (algebraMap ℂ _ (constant (bcovOdd (glSuper K)) 3 x)) a) = 0 at hrm
    rw [hsc, sub_zero] at hrm
    rw [hrm, map_zero, sub_zero]

end BCOV
end

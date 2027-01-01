module

public import BCOV.BCOVSymmetry
public import BCOV.UniversalAlgebra

/-!
# The scaling, the differential `D_{t∂}` and linear changes of the coordinates on the universal algebra

This file defines three operations on the universal algebra and proves that they are compatible with the evaluation at every rank:

* the scaling automorphism `univScaleAlg s`,
* the differential `univTDivAlg` of BCOV theory, which maps `μ_{I,k+1}` to a divergence and `μ_{I,0}` to zero,
* the change `univSl3Alg M` of the coordinates by a matrix `M`.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing hiding blockSign
open HTProof.Pairing.Operator TracedSuperAlg
open scoped Classical

/-- The exponents of the scaling of the generators. -/
def univScaleExp : UnivGen → ℤ
  | .closed I _ p => 2 * (I.card : ℤ) - 3 - 2 * (jetOrder p : ℤ)
  | .trace n => -2 * ((n.word.map jetOrder).sum : ℤ)

/-- The scaling automorphism of the universal algebra. -/
def univScaleAlg (s : ℂˣ) : UnivAlg →ₐ[ℂ] UnivAlg :=
  Operator.lift univOdd
    (fun g _ => ((s ^ univScaleExp g : ℂˣ) : ℂ) • univGen g)
    (by
      intro g₁ g₂ _ _
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
        univGen, univGen, commute univOdd, smul_smul, smul_smul]
      congr 1; ring)

theorem univScaleAlg_gen (s : ℂˣ) (g : UnivGen) :
    univScaleAlg s (univGen g) = ((s ^ univScaleExp g : ℂˣ) : ℂ) • univGen g := by
  unfold univScaleAlg univGen; exact Operator.lift_jet _ _ _ g Fin.elim0

theorem evalUnivAlg_univScaleAlg (K : ℕ) (s : ℂˣ) (x : UnivAlg) :
    evalUnivAlg K (univScaleAlg s x) = physScaleAlg (glSuper K) s (evalUnivAlg K x) := by
  have htrace_scale : ∀ w : List (Fin 3 → ℕ),
      physScaleAlg (glSuper K) s (evalTraceAlgFun (glSuper K) w) =
        ((s ^ (-2 * ((w.map jetOrder).sum : ℤ)) : ℂˣ) : ℂ) • evalTraceAlgFun (glSuper K) w := by
    intro w
    have hword : ∀ (L : List (Fin 3 → ℕ)) (a : (glSuper K).Index),
        physScaleAlg (glSuper K) s (evalMatWordFun (glSuper K) L a) =
          ((s ^ (-2 * ((L.map jetOrder).sum : ℤ)) : ℂˣ) : ℂ) • evalMatWordFun (glSuper K) L a := by
      intro L
      induction L with
      | nil => intro a; simp [evalMatWordFun]
      | cons q rest ih =>
        cases rest with
        | nil =>
          intro a
          simp only [evalMatWordFun, physScaleAlg_jet, physScaleExp, zero_sub,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [neg_mul]
        | cons q' tail =>
          intro ⟨i, j⟩
          simp only [evalMatWordFun, matMul_glSuper_apply, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, ih (k, j)]
          have hact : physScaleAlg (glSuper K) s
              (matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q)) =
              ((s ^ (-2 * (jetOrder q : ℤ)) : ℂˣ) : ℂ) •
                matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q) := by
            unfold matAct; split_ifs
            · rw [← physScaleAlg_reflect, physScaleAlg_jet, map_smul]
              simp only [physScaleExp, zero_sub]
              rw [neg_mul]
            · rw [physScaleAlg_jet]
              simp only [physScaleExp, zero_sub]
              rw [neg_mul]
          rw [hact, smul_mul_assoc, mul_smul_comm, smul_smul]
          congr 1
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
          norm_cast
          rw [← zpow_add]
    unfold evalTraceAlgFun
    rw [matStr_glSuper_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, hword w (i, i), smul_comm]
  induction x using Operator.induction univOdd with
  | c z => simp [AlgHom.commutes]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    cases g with
    | closed I k p =>
      change evalUnivAlg K (univScaleAlg s (univGen (.closed I k p))) =
        physScaleAlg (glSuper K) s (evalUnivAlg K (univGen (.closed I k p)))
      rw [univScaleAlg_gen, map_smul, evalUnivAlg_closed, physScaleAlg_jet]
      rfl
    | trace n =>
      change evalUnivAlg K (univScaleAlg s (univGen (.trace n))) =
        physScaleAlg (glSuper K) s (evalUnivAlg K (univGen (.trace n)))
      rw [univScaleAlg_gen, map_smul, evalUnivAlg_trace, htrace_scale]
      rfl
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

theorem univScaleAlg_derivUniv (s : ℂˣ) (a : Fin 3) (x : UnivAlg) :
    univScaleAlg s (derivUniv a x) =
      ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • derivUniv a (univScaleAlg s x) := by
  induction x using Operator.induction univOdd with
  | c z => rw [derivUniv_scalar, map_zero, AlgHom.commutes, derivUniv_scalar, smul_zero]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    cases g with
    | closed I k p =>
      change univScaleAlg s (derivUniv a (univGen (.closed I k p))) =
        ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • derivUniv a (univScaleAlg s (univGen (.closed I k p)))
      rw [derivUniv_closed, univScaleAlg_gen, univScaleAlg_gen, map_smul, derivUniv_closed, smul_smul]
      congr 1
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      simp only [univScaleExp, jetOrder_add, jetOrder_single, Nat.cast_add, Nat.cast_one]
      ring
    | trace n =>
      change univScaleAlg s (derivUniv a (univGen (.trace n))) =
        ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • derivUniv a (univScaleAlg s (univGen (.trace n)))
      rw [derivUniv_trace, map_sum, univScaleAlg_gen, map_smul, derivUniv_trace, smul_smul,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold univTrace
      cases h : wordToNecklace (n.word.set t.val (n.word[t] + Pi.single a 1)) with
      | none => simp
      | some cn =>
        rcases cn with ⟨c, n'⟩
        rcases (wordToNecklace_eq_some_iff _ c n').mp h with ⟨r, hr, _⟩
        have hsum_ord : (n'.word.map jetOrder).sum = (n.word.map jetOrder).sum + 1 := by
          have hrot_sum : ∀ (L : List (Fin 3 → ℕ)) (k : ℕ),
              ((L.rotate k).map jetOrder).sum = (L.map jetOrder).sum := fun L k =>
            ((List.rotate_perm L k).map jetOrder).sum_eq
          rw [← hr, hrot_sum]
          have hset_sum : ∀ (L : List (Fin 3 → ℕ)) (i : ℕ) (hi : i < L.length),
              ((L.set i (L[i] + Pi.single a 1)).map jetOrder).sum = (L.map jetOrder).sum + 1 := by
            intro L
            induction L with
            | nil => intro i hi; simp at hi
            | cons q rest ih =>
              intro i hi
              cases i with
              | zero =>
                simp only [List.set_cons_zero, List.getElem_cons_zero, List.map_cons,
                  List.sum_cons, jetOrder_add, jetOrder_single]
                omega
              | succ i =>
                simp only [List.set_cons_succ, List.getElem_cons_succ, List.map_cons,
                  List.sum_cons]
                rw [ih i (Nat.lt_of_succ_lt_succ hi)]
                omega
          exact hset_sum n.word t.val t.isLt
        rw [map_smul, univScaleAlg_gen, smul_smul, smul_smul]
        congr 1
        rw [mul_comm _ c]; congr 1
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        simp only [univScaleExp, hsum_ord, Nat.cast_add, Nat.cast_one]
        ring
  | mul u v hu hv =>
    rw [derivUniv_mul, map_add, map_mul, map_mul, hu, hv, map_mul, derivUniv_mul,
      smul_add, smul_mul_assoc, mul_smul_comm]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv, smul_add]

theorem constant_univScaleAlg (s : ℂˣ) (x : UnivAlg) :
    constant univOdd 0 (univScaleAlg s x) = constant univOdd 0 x := by
  rw [← constant_evalUnivAlg 0, evalUnivAlg_univScaleAlg, physScaleAlg_constant, constant_evalUnivAlg]

def univScaleOp (s : ℂˣ) : UnivOp →ₗ[ℂ] UnivOp :=
  LinearMap.codRestrict (positive univOdd 0)
    ((univScaleAlg s).toLinearMap.comp (positive univOdd 0).subtype)
    (fun x => by
      change constant univOdd 0 (univScaleAlg s x.val) = 0
      rw [constant_univScaleAlg]; exact x.prop)

def univScaleIn (s : ℂˣ) : UnivIn →ₗ[ℂ] UnivIn :=
  totalsUniv.mapQ totalsUniv (univScaleOp s) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : univScaleOp s (derivUnivOp a x) =
        ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • derivUnivOp a (univScaleOp s x) := by
      apply Subtype.ext; exact univScaleAlg_derivUniv s a x.val
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem a ⟨univScaleOp s x, rfl⟩))

theorem evalUnivIn_univScaleIn (K : ℕ) (s : ℂˣ) (x : UnivIn) :
    evalUnivIn K (univScaleIn s x) = physScaleIn (glSuper K) s (evalUnivIn K x) := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change (totalsOp (bcovOdd (glSuper K)) 3).mkQ (evalUnivOp K (univScaleOp s y)) =
    (totalsOp (bcovOdd (glSuper K)) 3).mkQ (physScaleOp (glSuper K) s (evalUnivOp K y))
  congr 1; apply Subtype.ext
  exact evalUnivAlg_univScaleAlg K s y.val

/-- The differential `D_{t∂}` of BCOV theory on the universal algebra. -/
def univTDivAlg : UnivAlg →ₗ[ℂ] UnivAlg :=
  superDerivAlg (odd := univOdd) (H := 0) (isOdd := true)
    (fun g _ =>
      match g with
      | .closed _ 0 _ => 0
      | .closed I (k + 1) p =>
        ∑ a : Fin 3, insertSign a I • univGen (.closed (insert a I) k (p + Pi.single a 1))
      | .trace _ => 0)
    (by
      intro g _
      cases g with
      | trace n => simp
      | closed I k p =>
        cases k with
        | zero => simp
        | succ k =>
          simp only [↓reduceIte, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a ∈ I
          · simp [insertSign, ha]
          · rw [map_smul, univGen, reflect_jet, smul_comm]
            congr 1
            simp only [fieldSign, univOdd, Finset.card_insert_of_notMem ha]
            rcases Nat.mod_two_eq_zero_or_one I.card with h | h
            · have h1 : (I.card + 1) % 2 = 1 := by omega
              simp [h, h1]
            · have h1 : (I.card + 1) % 2 = 0 := by omega
              simp [h, h1])

theorem univTDivAlg_scalar (z : ℂ) : univTDivAlg (algebraMap ℂ UnivAlg z) = 0 := by
  unfold univTDivAlg; exact superDerivAlg_scalar true _ _ z

theorem univTDivAlg_mul (x y : UnivAlg) :
    univTDivAlg (x * y) = univTDivAlg x * y + reflectFields univOdd 0 x * univTDivAlg y := by
  unfold univTDivAlg
  simpa [parityTwist] using superDerivAlg_mul (odd := univOdd) (H := 0) true _ _ x y

theorem univTDivAlg_closed_zero (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    univTDivAlg (univGen (.closed I 0 p)) = 0 := by
  unfold univTDivAlg univGen; exact superDerivAlg_jet true _ _ (UnivGen.closed I 0 p) Fin.elim0

theorem univTDivAlg_closed_succ (I : Finset (Fin 3)) (k : ℕ) (p : Fin 3 → ℕ) :
    univTDivAlg (univGen (.closed I (k + 1) p)) =
      ∑ a : Fin 3, insertSign a I • univGen (.closed (insert a I) k (p + Pi.single a 1)) := by
  unfold univTDivAlg univGen
  exact superDerivAlg_jet true _ _ (UnivGen.closed I (k + 1) p) Fin.elim0

theorem univTDivAlg_trace (n : Necklace) : univTDivAlg (univGen (.trace n)) = 0 := by
  unfold univTDivAlg univGen; exact superDerivAlg_jet true _ _ (UnivGen.trace n) Fin.elim0

theorem evalUnivAlg_univTDivAlg (K : ℕ) (x : UnivAlg) :
    evalUnivAlg K (univTDivAlg x) = tDivAlg (glSuper K) (evalUnivAlg K x) := by
  have ht_jet : ∀ (i : BCOVField (glSuper K)) (p : Fin 3 → ℕ),
      tDivAlg (glSuper K) (jet (bcovOdd (glSuper K)) i p) =
        match i with
        | .closed _ 0 => 0
        | .closed I (k + 1) =>
          ∑ a : Fin 3, insertSign a I •
            jet (bcovOdd (glSuper K)) (.closed (insert a I) k) (p + Pi.single a 1)
        | .openF _ => 0 := by
    intro i p
    have hp : jet (bcovOdd (glSuper K)) i p =
        polyDeriv (bcovOdd (glSuper K)) (orders p) (jet (bcovOdd (glSuper K)) i 0) := by
      rw [polyDeriv_orders_jet, zero_add]
    rw [hp]
    change (tDivDeriv (glSuper K)).toAlg _ = _
    rw [(tDivDeriv (glSuper K)).toAlg_polyDeriv]
    cases i with
    | openF a =>
      rw [show (tDivDeriv (glSuper K)).toAlg (jet (bcovOdd (glSuper K)) (.openF a) 0) = 0
        from tDivAlg_open (glSuper K) a, map_zero]
    | closed I k =>
      cases k with
      | zero =>
        rw [show (tDivDeriv (glSuper K)).toAlg (jet (bcovOdd (glSuper K)) (.closed I 0) 0) = 0
          from tDivAlg_closed_zero (glSuper K) I, map_zero]
      | succ k =>
        rw [show (tDivDeriv (glSuper K)).toAlg (jet (bcovOdd (glSuper K)) (.closed I (k + 1)) 0) =
          ∑ a : Fin 3, insertSign a I •
            (derivatives (bcovOdd (glSuper K)) 3).D a (closedJet (glSuper K) (insert a I) k)
          from tDivAlg_closed_succ (glSuper K) I k, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, closedJet, step, polyDeriv_orders_jet, zero_add, add_comm]
  have ht_trace : ∀ w : List (Fin 3 → ℕ),
      tDivAlg (glSuper K) (evalTraceAlgFun (glSuper K) w) = 0 := by
    intro w
    have hword : ∀ (L : List (Fin 3 → ℕ)) (a : (glSuper K).Index),
        tDivAlg (glSuper K) (evalMatWordFun (glSuper K) L a) = 0 := by
      intro L
      induction L with
      | nil => intro a; simp [evalMatWordFun]
      | cons q rest ih =>
        cases rest with
        | nil => intro a; exact ht_jet (.openF a) q
        | cons q' tail =>
          intro ⟨i, j⟩
          simp only [evalMatWordFun, matMul_glSuper_apply, map_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          change (tDivDeriv (glSuper K)).toAlg (_ * _) = 0
          rw [(tDivDeriv (glSuper K)).toAlg_mul,
            show (tDivDeriv (glSuper K)).toAlg (evalMatWordFun (glSuper K) (q' :: tail) (k, j)) = 0
              from ih (k, j),
            mul_zero, add_zero]
          have hact : (tDivDeriv (glSuper K)).toAlg
              (matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q)) = 0 := by
            unfold matAct; split_ifs
            · rw [reflect_jet, map_smul,
                show (tDivDeriv (glSuper K)).toAlg (jet (bcovOdd (glSuper K)) (.openF (i, k)) q) = 0
                  from ht_jet (.openF (i, k)) q,
                smul_zero]
            · exact ht_jet (.openF (i, k)) q
          rw [hact, zero_mul]
    unfold evalTraceAlgFun
    rw [matStr_glSuper_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hword w (i, i), smul_zero]
  induction x using Operator.induction univOdd with
  | c z =>
    rw [univTDivAlg_scalar, map_zero, AlgHom.commutes]
    exact ((tDivDeriv (glSuper K)).toAlg_scalar z).symm
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    cases g with
    | closed I k p =>
      change evalUnivAlg K (univTDivAlg (univGen (.closed I k p))) =
        tDivAlg (glSuper K) (evalUnivAlg K (univGen (.closed I k p)))
      rw [evalUnivAlg_closed, ht_jet]
      cases k with
      | zero => rw [univTDivAlg_closed_zero, map_zero]
      | succ k =>
        rw [univTDivAlg_closed_succ, map_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [map_smul, evalUnivAlg_closed]
    | trace n =>
      change evalUnivAlg K (univTDivAlg (univGen (.trace n))) =
        tDivAlg (glSuper K) (evalUnivAlg K (univGen (.trace n)))
      rw [evalUnivAlg_trace, ht_trace, univTDivAlg_trace, map_zero]
  | mul u v hu hv =>
    have hleib2 := (tDivDeriv (glSuper K)).toAlg_mul (evalUnivAlg K u) (evalUnivAlg K v)
    rw [univTDivAlg_mul, map_add, map_mul, map_mul, hu, hv, evalUnivAlg_reflect, map_mul]
    exact hleib2.symm
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

theorem univTDivAlg_derivUniv (a : Fin 3) (x : UnivAlg) :
    univTDivAlg (derivUniv a x) = derivUniv a (univTDivAlg x) := by
  have href_d : ∀ u : UnivAlg,
      reflectFields univOdd 0 (derivUniv a u) = derivUniv a (reflectFields univOdd 0 u) := by
    intro u
    unfold derivUniv
    simpa using superDerivAlg_reflect (odd := univOdd) (H := 0) false _ _ u
  induction x using Operator.induction univOdd with
  | c z =>
    rw [derivUniv_scalar, map_zero, univTDivAlg_scalar, map_zero]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    cases g with
    | trace n =>
      change univTDivAlg (derivUniv a (univGen (.trace n))) =
        derivUniv a (univTDivAlg (univGen (.trace n)))
      rw [derivUniv_trace, map_sum, univTDivAlg_trace, map_zero]
      refine Finset.sum_eq_zero fun t _ => ?_
      unfold univTrace
      cases wordToNecklace _ with
      | none => simp
      | some cn => rw [map_smul, univTDivAlg_trace, smul_zero]
    | closed I k p =>
      change univTDivAlg (derivUniv a (univGen (.closed I k p))) =
        derivUniv a (univTDivAlg (univGen (.closed I k p)))
      rw [derivUniv_closed]
      cases k with
      | zero => rw [univTDivAlg_closed_zero, univTDivAlg_closed_zero, map_zero]
      | succ k =>
        rw [univTDivAlg_closed_succ, univTDivAlg_closed_succ, map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, derivUniv_closed]
        congr 1; congr 1; congr 1; funext c; simp only [Pi.add_apply]; omega
  | mul u v hu hv =>
    rw [derivUniv_mul, map_add, univTDivAlg_mul, univTDivAlg_mul, hu, hv, univTDivAlg_mul,
      map_add, derivUniv_mul, derivUniv_mul, href_d]
    abel
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

theorem constant_univTDivAlg (x : UnivAlg) : constant univOdd 0 (univTDivAlg x) = 0 := by
  rw [← constant_evalUnivAlg 0, evalUnivAlg_univTDivAlg]
  exact (tDivDeriv (glSuper 0)).toAlg_constant _

def univTDivOp : UnivOp →ₗ[ℂ] UnivOp :=
  LinearMap.codRestrict (positive univOdd 0)
    (univTDivAlg.comp (positive univOdd 0).subtype)
    (fun x => constant_univTDivAlg x.val)

def univTDivIn : UnivIn →ₗ[ℂ] UnivIn :=
  totalsUniv.mapQ totalsUniv univTDivOp (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : univTDivOp (derivUnivOp a x) = derivUnivOp a (univTDivOp x) := by
      apply Subtype.ext; exact univTDivAlg_derivUniv a x.val
    rw [h]
    exact Submodule.mem_iSup_of_mem a ⟨univTDivOp x, rfl⟩)

theorem evalUnivIn_univTDivIn (K : ℕ) (x : UnivIn) :
    evalUnivIn K (univTDivIn x) = tDivIn (glSuper K) (evalUnivIn K x) := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change (totalsOp (bcovOdd (glSuper K)) 3).mkQ (evalUnivOp K (univTDivOp y)) =
    (totalsOp (bcovOdd (glSuper K)) 3).mkQ ((tDivDeriv (glSuper K)).toOp (evalUnivOp K y))
  congr 1; apply Subtype.ext
  exact evalUnivAlg_univTDivAlg K y.val

/-- The coefficients of the polynomial which one obtains from the monomial `∂^q` by the linear change `M` of the coordinates. -/
def glPolyMultiCoeff (M : Matrix (Fin 3) (Fin 3) ℂ) (q : Fin 3 → ℕ) : (Fin 3 → ℕ) →₀ ℂ :=
  Finsupp.onFinset ((glPoly M (orders q)).support.image Finsupp.equivFunOnFinite)
    (fun r => (glPoly M (orders q)).coeff (Finsupp.equivFunOnFinite.symm r))
    (fun r hr => Finset.mem_image.mpr
      ⟨Finsupp.equivFunOnFinite.symm r, MvPolynomial.mem_support_iff.mpr hr,
        Finsupp.equivFunOnFinite.apply_symm_apply r⟩)

theorem glPolyMultiCoeff_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (q r : Fin 3 → ℕ) :
    glPolyMultiCoeff M q r = (glPoly M (orders q)).coeff (Finsupp.equivFunOnFinite.symm r) :=
  rfl

theorem polyDeriv_glPoly_orders {ι : Type} (odd : ι → Bool)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (i : ι) (q : Fin 3 → ℕ) :
    polyDeriv odd (glPoly M (orders q)) (jet odd i 0) =
      (glPolyMultiCoeff M q).sum fun r c => c • jet odd i r := by
  have hP := (glPoly M (orders q)).as_sum
  conv_lhs => rw [hP]
  rw [map_sum, LinearMap.sum_apply, Finsupp.sum]
  refine Finset.sum_bij (fun p _ => Finsupp.equivFunOnFinite p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finsupp.mem_support_iff, glPolyMultiCoeff_apply, Finsupp.equivFunOnFinite.symm_apply_apply]
    exact MvPolynomial.mem_support_iff.mp hp
  · intro p₁ _ p₂ _ h
    exact Finsupp.equivFunOnFinite.injective h
  · intro r hr
    refine ⟨Finsupp.equivFunOnFinite.symm r, ?_, Finsupp.equivFunOnFinite.apply_symm_apply r⟩
    rw [MvPolynomial.mem_support_iff]
    rw [Finsupp.mem_support_iff, glPolyMultiCoeff_apply] at hr
    exact hr
  · intro p _
    rw [glPolyMultiCoeff_apply, Finsupp.equivFunOnFinite.symm_apply_apply]
    have hmon : MvPolynomial.monomial p ((glPoly M (orders q)).coeff p) =
        MvPolynomial.C ((glPoly M (orders q)).coeff p) *
          orders (Finsupp.equivFunOnFinite p) := by
      unfold orders
      have hprod : (∏ a : Fin 3, (MvPolynomial.X a : MvPolynomial (Fin 3) ℂ) ^ p a) =
          MvPolynomial.monomial p (1 : ℂ) := by
        simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
      change MvPolynomial.monomial p _ =
        MvPolynomial.C _ * ∏ a : Fin 3, (MvPolynomial.X a : MvPolynomial (Fin 3) ℂ) ^ p a
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, map_mul, mul_apply_eq_comp, polyDeriv_C, polyDeriv_orders_jet, zero_add]

/-- The trace of a word after the linear change `M` of the coordinates. -/
def univGlTrace (M : Matrix (Fin 3) (Fin 3) ℂ) : List (Fin 3 → ℕ) → UnivAlg
  | [] => 0
  | w =>
    ∑ r ∈ Fintype.piFinset (fun t : Fin w.length => (glPolyMultiCoeff M (w[t])).support),
      (∏ t : Fin w.length, glPolyMultiCoeff M (w[t]) (r t)) •
        univTrace ((List.finRange w.length).map r)

theorem evalUnivAlg_univGlTrace (K : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) (w : List (Fin 3 → ℕ)) :
    evalUnivAlg K (univGlTrace M w) = glAlg (bcovOdd (glSuper K)) M (evalTraceAlgFun (glSuper K) w) := by
  cases w with
  | nil => simp [univGlTrace, evalTraceAlgFun, evalMatWordFun, matStr]
  | cons q rest =>
    have hword : ∀ (L : List (Fin 3 → ℕ)) (_ : L ≠ []) (a : (glSuper K).Index),
        glAlg (bcovOdd (glSuper K)) M (evalMatWordFun (glSuper K) L a) =
          ∑ r ∈ Fintype.piFinset (fun t : Fin L.length => (glPolyMultiCoeff M (L[t])).support),
            (∏ t : Fin L.length, glPolyMultiCoeff M (L[t]) (r t)) •
              evalMatWordFun (glSuper K) ((List.finRange L.length).map r) a := by
      intro L hL
      induction L with
      | nil => exact (hL rfl).elim
      | cons q₀ rest₀ ih =>
        cases rest₀ with
        | nil =>
          intro a
          simp only [evalMatWordFun, glAlg_jet, polyDeriv_glPoly_orders, Finsupp.sum]
          symm
          refine Finset.sum_bij (fun r _ => r 0) ?_ ?_ ?_ ?_
          · intro r hr
            rw [Fintype.mem_piFinset] at hr
            exact hr 0
          · intro r₁ _ r₂ _ h
            funext i; fin_cases i; exact h
          · intro x hx
            refine ⟨fun _ => x, ?_, rfl⟩
            rw [Fintype.mem_piFinset]; intro i; fin_cases i; exact hx
          · intro r _
            simp [List.finRange_succ, evalMatWordFun]
        | cons q₁ tail₁ =>
          intro ⟨i, j⟩
          simp only [evalMatWordFun, matMul_glSuper_apply, map_sum]
          have hfirst : ∀ k : GlIdx K,
              glAlg (bcovOdd (glSuper K)) M
                (matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q₀)) =
              ∑ x ∈ (glPolyMultiCoeff M q₀).support,
                glPolyMultiCoeff M q₀ x •
                  matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) x) := by
            intro k
            unfold matAct; split_ifs
            · rw [← glAlg_reflect, glAlg_jet, polyDeriv_glPoly_orders, Finsupp.sum, map_sum]
              refine Finset.sum_congr rfl fun x _ => by rw [map_smul]
            · rw [glAlg_jet, polyDeriv_glPoly_orders, Finsupp.sum]
          have hterm : ∀ k : GlIdx K,
              glAlg (bcovOdd (glSuper K)) M
                (matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) q₀) *
                  evalMatWordFun (glSuper K) (q₁ :: tail₁) (k, j)) =
              ∑ x ∈ (glPolyMultiCoeff M q₀).support,
                ∑ r' ∈ Fintype.piFinset
                    (fun t : Fin (q₁ :: tail₁).length => (glPolyMultiCoeff M ((q₁ :: tail₁)[t])).support),
                  (glPolyMultiCoeff M q₀ x * ∏ t : Fin (q₁ :: tail₁).length,
                    glPolyMultiCoeff M ((q₁ :: tail₁)[t]) (r' t)) •
                  (matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) x) *
                    evalMatWordFun (glSuper K) ((List.finRange (q₁ :: tail₁).length).map r') (k, j)) := by
            intro k
            rw [map_mul, hfirst k, ih (List.cons_ne_nil _ _) (k, j), Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r' _ => ?_
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
          simp_rw [hterm]
          rw [Finset.sum_comm]
          trans ∑ x ∈ (glPolyMultiCoeff M q₀).support,
              ∑ r' ∈ Fintype.piFinset
                  (fun t : Fin (q₁ :: tail₁).length => (glPolyMultiCoeff M ((q₁ :: tail₁)[t])).support),
                (glPolyMultiCoeff M q₀ x * ∏ t : Fin (q₁ :: tail₁).length,
                  glPolyMultiCoeff M ((q₁ :: tail₁)[t]) (r' t)) •
                ∑ k : GlIdx K,
                  matAct (glSuper K) (k, j) (jet (bcovOdd (glSuper K)) (.openF (i, k)) x) *
                    evalMatWordFun (glSuper K) ((List.finRange (q₁ :: tail₁).length).map r') (k, j)
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r' _ => by rw [Finset.smul_sum]
          · rw [← Finset.sum_product']
            symm
            refine Finset.sum_bij (fun r _ => (r 0, fun t => r t.succ)) ?_ ?_ ?_ ?_
            · intro r hr
              rw [Fintype.mem_piFinset] at hr
              rw [Finset.mem_product, Fintype.mem_piFinset]
              exact ⟨hr 0, fun t => hr t.succ⟩
            · intro r₁ _ r₂ _ h
              funext t
              cases t using Fin.cases with
              | zero => exact congrArg Prod.fst h
              | succ t' => exact congrFun (congrArg Prod.snd h) t'
            · intro xr hxr
              rw [Finset.mem_product, Fintype.mem_piFinset] at hxr
              refine ⟨Fin.cons xr.1 xr.2, ?_, ?_⟩
              · rw [Fintype.mem_piFinset]
                intro t; cases t using Fin.cases with
                | zero => simpa using hxr.1
                | succ t' => simpa using hxr.2 t'
              · exact Prod.ext (by simp) (by funext t; simp)
            · intro r _
              congr 1
              · change ∏ t : Fin ((q₁ :: tail₁).length + 1),
                    glPolyMultiCoeff M ((q₀ :: q₁ :: tail₁)[t]) (r t) = _
                rw [Fin.prod_univ_succ]; rfl
              · have hmap : (List.finRange (q₀ :: q₁ :: tail₁).length).map r =
                    r 0 :: ((List.finRange (q₁ :: tail₁).length).map fun t => r t.succ) := by
                  apply List.ext_getElem
                  · simp
                  · intro t ht1 ht2
                    cases t with
                    | zero => simp
                    | succ t' => simp
                rw [hmap]
                have hne_m : ((List.finRange (q₁ :: tail₁).length).map fun t => r t.succ) ≠ [] := by
                  simp
                cases hm : ((List.finRange (q₁ :: tail₁).length).map fun t => r t.succ) with
                | nil => exact (hne_m hm).elim
                | cons x' tl' =>
                  simp only [evalMatWordFun, matMul_glSuper_apply]
    unfold univGlTrace evalTraceAlgFun
    rw [matStr_glSuper_apply, map_sum, map_sum]
    have hrhs : (∑ i : GlIdx K,
        glAlg (bcovOdd (glSuper K)) M (blockSign K i • evalMatWordFun (glSuper K) (q :: rest) (i, i))) =
        ∑ i : GlIdx K,
          ∑ r ∈ Fintype.piFinset
              (fun t : Fin (q :: rest).length => (glPolyMultiCoeff M ((q :: rest)[t])).support),
            blockSign K i •
              ((∏ t : Fin (q :: rest).length, glPolyMultiCoeff M ((q :: rest)[t]) (r t)) •
                evalMatWordFun (glSuper K) ((List.finRange (q :: rest).length).map r) (i, i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hword (q :: rest) (List.cons_ne_nil _ _) (i, i), Finset.smul_sum]
    rw [hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, evalUnivAlg_univTrace, evalTraceAlgFun, matStr_glSuper_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_comm]

theorem univGlTrace_reflect (M : Matrix (Fin 3) (Fin 3) ℂ) (w : List (Fin 3 → ℕ)) :
    reflectFields univOdd 0 (univGlTrace M w) =
      (if w.length % 2 = 1 then (-1 : ℂ) else 1) • univGlTrace M w := by
  cases w with
  | nil => simp [univGlTrace]
  | cons q rest =>
    unfold univGlTrace
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, univTrace_reflect, List.length_map, List.length_finRange, smul_comm]

/-- **The linear change** `M` **of the coordinates** on the universal algebra. -/
def univSl3Alg (M : Matrix (Fin 3) (Fin 3) ℂ) : UnivAlg →ₐ[ℂ] UnivAlg :=
  Operator.lift univOdd
    (fun g _ =>
      match g with
      | .closed I k p =>
        ∑ J : Finset (Fin 3), sl3PolyMat M I J •
          (glPolyMultiCoeff M p).sum fun r c => c • univGen (.closed J k r)
      | .trace n => univGlTrace M n.word)
    (by
      intro g₁ g₂ _ _
      have hpar : ∀ g : UnivGen,
          reflectFields univOdd 0
            (match g with
              | .closed I k p =>
                ∑ J : Finset (Fin 3), sl3PolyMat M I J •
                  (glPolyMultiCoeff M p).sum fun r c => c • univGen (.closed J k r)
              | .trace n => univGlTrace M n.word) =
          (if univOdd g = true then (-1 : ℂ) else 1) •
            (match g with
              | .closed I k p =>
                ∑ J : Finset (Fin 3), sl3PolyMat M I J •
                  (glPolyMultiCoeff M p).sum fun r c => c • univGen (.closed J k r)
              | .trace n => univGlTrace M n.word) := by
        intro g; cases g with
        | trace n =>
          simpa [univOdd] using univGlTrace_reflect M n.word
        | closed I k p =>
          rw [map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          by_cases hM : sl3PolyMat M I J = 0
          · simp [hM]
          · have hcard := sl3PolyMat_card_eq hM
            rw [map_smul, smul_comm]
            congr 1
            rw [Finsupp.sum, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [map_smul, univGen, reflect_jet, smul_comm]
            simp [fieldSign, univOdd, hcard]
      have hcomm := alg_supercommute (odd := univOdd) (H := 0)
        (a := univOdd g₁) (b := univOdd g₂) (hpar g₁) (hpar g₂)
      simpa [exchange] using hcomm)

theorem univSl3Alg_closed (M : Matrix (Fin 3) (Fin 3) ℂ) (I : Finset (Fin 3)) (k : ℕ) (p : Fin 3 → ℕ) :
    univSl3Alg M (univGen (.closed I k p)) =
      ∑ J : Finset (Fin 3), sl3PolyMat M I J •
        (glPolyMultiCoeff M p).sum fun r c => c • univGen (.closed J k r) := by
  unfold univSl3Alg univGen; exact Operator.lift_jet _ _ _ (UnivGen.closed I k p) Fin.elim0

theorem univSl3Alg_trace (M : Matrix (Fin 3) (Fin 3) ℂ) (n : Necklace) :
    univSl3Alg M (univGen (.trace n)) = univGlTrace M n.word := by
  unfold univSl3Alg univGen; exact Operator.lift_jet _ _ _ (UnivGen.trace n) Fin.elim0

theorem evalUnivAlg_univSl3Alg (K : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) (x : UnivAlg) :
    evalUnivAlg K (univSl3Alg M x) = sl3PhysAlg (glSuper K) M (evalUnivAlg K x) := by
  induction x using Operator.induction univOdd with
  | c z => simp [AlgHom.commutes]
  | j g q =>
    have hq : q = Fin.elim0 := Subsingleton.elim q Fin.elim0
    subst hq
    cases g with
    | closed I k p =>
      change evalUnivAlg K (univSl3Alg M (univGen (.closed I k p))) =
        sl3PhysAlg (glSuper K) M (evalUnivAlg K (univGen (.closed I k p)))
      rw [evalUnivAlg_closed, univSl3Alg_closed, map_sum]
      simp only [sl3PhysAlg, AlgHom.comp_apply]
      have hemb : (sl3PhysLabelEmb (glSuper K) M).algMap
          (jet (bcovOdd (glSuper K)) (.closed I k) p) =
          ∑ J : Finset (Fin 3), sl3PolyMat M I J • jet (bcovOdd (glSuper K)) (.closed J k) p := by
        rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, JetEmbedding.genImg]
        change polyDeriv (bcovOdd (glSuper K)) (orders p)
          (((sl3PhysLabelMap (glSuper K) M (.closed I k)).mapRange
              (MvPolynomial.C (σ := Fin 3)) (map_zero _)).sum
            fun l P => polyDeriv (bcovOdd (glSuper K)) P
              (jet (bcovOdd (glSuper K)) (H := 3) l 0)) = _
        rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
        dsimp only [sl3PhysLabelMap]
        have hsum_f : (∑ J : Finset (Fin 3),
              Finsupp.single (BCOVField.closed J k : BCOVField (glSuper K)) (sl3PolyMat M I J)).sum
              (fun l c => polyDeriv (bcovOdd (glSuper K)) (MvPolynomial.C (σ := Fin 3) c)
                (jet (bcovOdd (glSuper K)) (H := 3) l 0)) =
            ∑ J : Finset (Fin 3),
              sl3PolyMat M I J • jet (bcovOdd (glSuper K)) (H := 3) (.closed J k) 0 := by
          have haux : ∀ s : Finset (Finset (Fin 3)),
              (∑ J ∈ s, Finsupp.single (BCOVField.closed J k : BCOVField (glSuper K))
                (sl3PolyMat M I J)).sum
                (fun l c => polyDeriv (bcovOdd (glSuper K)) (MvPolynomial.C (σ := Fin 3) c)
                  (jet (bcovOdd (glSuper K)) (H := 3) l 0)) =
              ∑ J ∈ s, sl3PolyMat M I J • jet (bcovOdd (glSuper K)) (H := 3) (.closed J k) 0 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert J s hJ ih =>
              rw [Finset.sum_insert hJ, Finsupp.sum_add_index' (fun _ => by simp)
                (fun _ _ _ => by simp [map_add]), Finsupp.sum_single_index (by simp),
                polyDeriv_C, ih, Finset.sum_insert hJ]
          exact haux Finset.univ
        rw [hsum_f, map_sum]
        refine Finset.sum_congr rfl fun J _ => by
          rw [map_smul, polyDeriv_orders_jet, zero_add]
      rw [hemb, map_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [map_smul, map_smul, glAlg_jet, polyDeriv_glPoly_orders, Finsupp.sum, Finsupp.sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by rw [map_smul, evalUnivAlg_closed]
    | trace n =>
      change evalUnivAlg K (univSl3Alg M (univGen (.trace n))) =
        sl3PhysAlg (glSuper K) M (evalUnivAlg K (univGen (.trace n)))
      rw [univSl3Alg_trace, evalUnivAlg_univGlTrace, evalUnivAlg_trace]
      simp only [sl3PhysAlg, AlgHom.comp_apply]
      congr 1
      have hfix : ∀ (L : List (Fin 3 → ℕ)) (a : (glSuper K).Index),
          (sl3PhysLabelEmb (glSuper K) M).algMap (evalMatWordFun (glSuper K) L a) =
            evalMatWordFun (glSuper K) L a := by
        intro L
        induction L with
        | nil => intro a; simp [evalMatWordFun]
        | cons q rest ih =>
          have hj : ∀ a : (glSuper K).Index,
              (sl3PhysLabelEmb (glSuper K) M).algMap (jet (bcovOdd (glSuper K)) (.openF a) q) =
                jet (bcovOdd (glSuper K)) (.openF a) q := by
            intro a
            rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, JetEmbedding.genImg]
            change polyDeriv (bcovOdd (glSuper K)) (orders q)
              (((sl3PhysLabelMap (glSuper K) M (.openF a)).mapRange
                  (MvPolynomial.C (σ := Fin 3)) (map_zero _)).sum
                fun l P => polyDeriv (bcovOdd (glSuper K)) P
                  (jet (bcovOdd (glSuper K)) (H := 3) l 0)) = _
            rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
            simp [sl3PhysLabelMap, polyDeriv_orders_jet]
          cases rest with
          | nil => intro a; exact hj a
          | cons q' tail =>
            intro ⟨i, j⟩
            simp only [evalMatWordFun, matMul_glSuper_apply, map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, ih (k, j)]
            congr 1
            unfold matAct; split_ifs
            · exact ((sl3PhysLabelEmb (glSuper K) M).algMap_reflect
                (jet (bcovOdd (glSuper K)) (.openF (i, k)) q)).symm.trans
                (congrArg (reflectFields (bcovOdd (glSuper K)) 3) (hj (i, k)))
            · exact hj (i, k)
      unfold evalTraceAlgFun
      rw [matStr_glSuper_apply, map_sum]
      exact (Finset.sum_congr rfl fun i _ => by rw [map_smul, hfix n.word (i, i)]).symm
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

end BCOV
end

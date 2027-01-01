module

public import BCOV.OpenClosedParameters
public import BCOV.AnnulusCancellation
public import HTProof.Fields.Embeddings.Symmetries

/-!
# The coupling of one closed field to the disk

The coupling of one closed field to the disk consists of four series of functionals `disk1R0`, …, `disk1R3`, for the components `|I| = 0, 1, 2, 3`
of the closed field. The term `k` of each series has the closed field with `k` descendants and `2k` more letters `A` without derivatives.

* The bracket with the Chern–Simons action is an odd derivation `hcsDerivIn` (`hcs_binary_eq_hcsDerivIn`).
* The classical master equation consists of the identities `D_{t∂}` of one term plus the Chern–Simons differential of the next one
  (`tDiv_disk1R0_add_hcs_disk1R1`, `tDiv_disk1R1_add_hcs_disk1R2`, `tDiv_disk1R2_add_hcs_disk1R3`, `tDivIn_disk1R3`).
* So the sum of the Chern–Simons action and of a multiple of the coupling solves the master equation modulo `u²` (`disk1Full_satisfies_CME`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord MvPolynomial
  TensorProduct
open scoped Classical

/-! ### The Chern–Simons differential -/

section HCSOddDeriv

variable (A : TracedSuperAlg)

private theorem constant_matMul_fieldA_sq (d : A.Index) :
    constant (bcovOdd A) 3 (matMul A (fieldA A) (fieldA A) d) = 0 := by
  unfold matMul
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [map_smul]
  have hmul : constant (bcovOdd A) 3 (matAct A b (fieldA A a) * fieldA A b) =
      constant (bcovOdd A) 3 (matAct A b (fieldA A a)) * constant (bcovOdd A) 3 (fieldA A b) :=
    map_mul _ _ _
  rw [hmul]
  simp only [fieldA, openJet, constant_jet, mul_zero, smul_zero]

/-- **The Chern–Simons differential** as an odd derivation: `μ_{I,k} ↦ 0`, and `A_d` is mapped to the component of `A²`, with a sign. -/
def hcsOddDeriv : OddJetDeriv (bcovOdd A) 3 where
  gen
    | .closed _ _ => 0
    | .openF d => -(gradeSign (A.isOdd d)) • (matMul A (fieldA A) (fieldA A) d)
  const_zero i := by
    cases i with
    | closed I k => simp
    | openF d => rw [map_smul, constant_matMul_fieldA_sq, smul_zero]
  parity_flip i := by
    cases i with
    | closed I k => simp
    | openF d =>
      have hhom : MatHomog A false (matMul A (fieldA A) (fieldA A)) := by
        simpa using matMul_homog A (fieldA_homog A) (fieldA_homog A)
      have href := hhom d
      simp only [Bool.false_eq_true, ↓reduceIte] at href
      rw [map_smul, href, smul_smul, smul_smul]
      congr 1
      cases h : A.isOdd d <;> simp [fieldSign, bcovOdd, gradeSign, h]

/-- The Chern–Simons differential of polynomials. -/
def hcsDerivAlg : Alg (bcovOdd A) 3 →ₗ[ℂ] Alg (bcovOdd A) 3 := (hcsOddDeriv A).toAlg

/-- The Chern–Simons differential of local functionals. -/
def hcsDerivIn : In (bcovOdd A) 3 →ₗ[ℂ] In (bcovOdd A) 3 := (hcsOddDeriv A).toIn

theorem hcsDerivIn_algToIn (x : Alg (bcovOdd A) 3) :
    hcsDerivIn A (algToIn (bcovOdd A) 3 x) = algToIn (bcovOdd A) 3 (hcsDerivAlg A x) :=
  oddJetDeriv_toIn_algToIn (hcsOddDeriv A) x

theorem hcsDerivAlg_closed (I : Finset (Fin 3)) (k : ℕ) :
    hcsDerivAlg A (closedJet A I k) = 0 := by
  change (hcsOddDeriv A).toAlg (jet (bcovOdd A) (.closed I k) 0) = 0
  rw [OddJetDeriv.toAlg_jet_zero]; rfl

theorem hcsDerivAlg_open (d : A.Index) :
    hcsDerivAlg A (openJet A d) = -(gradeSign (A.isOdd d)) • (matMul A (fieldA A) (fieldA A) d) := by
  change (hcsOddDeriv A).toAlg (jet (bcovOdd A) (.openF d) 0) = _
  rw [OddJetDeriv.toAlg_jet_zero]; rfl

theorem hcsDerivAlg_deriv (c : Fin 3) (x : Alg (bcovOdd A) 3) :
    hcsDerivAlg A ((derivatives (bcovOdd A) 3).D c x) =
      (derivatives (bcovOdd A) 3).D c (hcsDerivAlg A x) :=
  (hcsOddDeriv A).toAlg_deriv c x

theorem hcsDerivAlg_mul (x y : Alg (bcovOdd A) 3) :
    hcsDerivAlg A (x * y) =
      hcsDerivAlg A x * y + reflectFields (bcovOdd A) 3 x * hcsDerivAlg A y :=
  (hcsOddDeriv A).toAlg_mul x y

theorem hcsDerivAlg_reflect (x : Alg (bcovOdd A) 3) :
    reflectFields (bcovOdd A) 3 (hcsDerivAlg A x) =
      -hcsDerivAlg A (reflectFields (bcovOdd A) 3 x) :=
  (hcsOddDeriv A).toAlg_reflect x

theorem matMul_neg_left (f g : MatAlg A) : matMul A (-f) g = -matMul A f g := by
  funext c
  simp only [matMul, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold matAct; split_ifs <;> simp

theorem matMul_neg_right (f g : MatAlg A) : matMul A f (-g) = -matMul A f g := by
  funext c; simp [matMul, Finset.sum_neg_distrib]

/-- The Chern–Simons differential on `MatAlg A`. -/
def matDeltaCS (f : MatAlg A) : MatAlg A :=
  fun a => gradeSign (A.isOdd a) • hcsDerivAlg A (f a)

theorem matDeltaCS_deriv (c : Fin 3) (f : MatAlg A) :
    matDeltaCS A (matDeriv A c f) = matDeriv A c (matDeltaCS A f) := by
  funext a
  simp only [matDeltaCS, matDeriv, hcsDerivAlg_deriv, map_smul]

theorem matDeltaCS_fieldA :
    matDeltaCS A (fieldA A) = -matMul A (fieldA A) (fieldA A) := by
  funext d
  simp only [matDeltaCS, fieldA, hcsDerivAlg_open, smul_smul, Pi.neg_apply]
  have hsq : gradeSign (A.isOdd d) * -(gradeSign (A.isOdd d)) = -1 := by
    cases A.isOdd d <;> norm_num [gradeSign]
  rw [hsq, neg_one_smul]

private theorem hcsDerivAlg_matAct (b : A.Index) (x : Alg (bcovOdd A) 3) :
    hcsDerivAlg A (matAct A b x) = gradeSign (A.isOdd b) • matAct A b (hcsDerivAlg A x) := by
  unfold matAct
  cases hb : A.isOdd b
  · simp [gradeSign]
  · simp only [↓reduceIte, gradeSign, neg_one_smul]
    have h := hcsDerivAlg_reflect A (reflectFields (bcovOdd A) 3 x)
    rw [reflect_twice] at h
    have h2 := congrArg (reflectFields (bcovOdd A) 3) h
    rw [reflect_twice, map_neg] at h2
    exact h2

/-- The differential of a product. -/
theorem matDeltaCS_matMul {p : Bool} {f : MatAlg A} (hf : MatHomog A p f) (g : MatAlg A) :
    matDeltaCS A (matMul A f g) =
      matMul A (matDeltaCS A f) g + (if p then (-1 : ℂ) else 1) • matMul A f (matDeltaCS A g) := by
  funext c
  simp only [matDeltaCS, matMul, map_sum, map_smul, Finset.smul_sum, Pi.add_apply, Pi.smul_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hrep : A.basis.repr (A.basis a * A.basis b) c = 0
  · simp [hrep]
  · have hpar := basis_repr_mul_parity A a b c hrep
    have hgs : gradeSign (A.isOdd c) = gradeSign (A.isOdd a) * gradeSign (A.isOdd b) := by
      rw [hpar]
      cases A.isOdd a <;> cases A.isOdd b <;> norm_num [gradeSign]
    have hsq_b : gradeSign (A.isOdd b) * gradeSign (A.isOdd b) = 1 := by
      cases A.isOdd b <;> norm_num [gradeSign]
    have hsq_a : gradeSign (A.isOdd a) * gradeSign (A.isOdd a) = 1 := by
      cases A.isOdd a <;> norm_num [gradeSign]
    have hrf_act : reflectFields (bcovOdd A) 3 (matAct A b (f a)) =
        ((if p = true then -gradeSign (A.isOdd a) else gradeSign (A.isOdd a))) •
          matAct A b (f a) := by
      unfold matAct
      cases hb : A.isOdd b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hf a
      · simp only [↓reduceIte]
        rw [reflect_twice, hf a, smul_smul]
        cases p <;> simp [hsq_a]
    rw [hcsDerivAlg_mul, hcsDerivAlg_matAct, hrf_act, smul_add, smul_add,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, matAct_smul, smul_mul_assoc]
    simp only [smul_smul]
    congr 1
    · congr 1
      rw [hgs]
      calc
        gradeSign (A.isOdd a) * gradeSign (A.isOdd b) *
            (A.basis.repr (A.basis a * A.basis b) c * gradeSign (A.isOdd b))
          = A.basis.repr (A.basis a * A.basis b) c * gradeSign (A.isOdd a) *
              (gradeSign (A.isOdd b) * gradeSign (A.isOdd b)) := by ring
        _ = A.basis.repr (A.basis a * A.basis b) c * gradeSign (A.isOdd a) := by
            rw [hsq_b, mul_one]
    · congr 1
      rw [hgs]
      cases p
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        calc
          gradeSign (A.isOdd a) * gradeSign (A.isOdd b) *
              (A.basis.repr (A.basis a * A.basis b) c * gradeSign (A.isOdd a))
            = A.basis.repr (A.basis a * A.basis b) c * gradeSign (A.isOdd b) *
                (gradeSign (A.isOdd a) * gradeSign (A.isOdd a)) := by ring
          _ = A.basis.repr (A.basis a * A.basis b) c * gradeSign (A.isOdd b) := by
              rw [hsq_a, mul_one]
      · simp only [↓reduceIte, neg_mul, one_mul]
        calc
          gradeSign (A.isOdd a) * gradeSign (A.isOdd b) *
              (A.basis.repr (A.basis a * A.basis b) c * -gradeSign (A.isOdd a))
            = -(A.basis.repr (A.basis a * A.basis b) c * gradeSign (A.isOdd b)) *
                (gradeSign (A.isOdd a) * gradeSign (A.isOdd a)) := by ring
          _ = -(A.basis.repr (A.basis a * A.basis b) c * gradeSign (A.isOdd b)) := by
              rw [hsq_a, mul_one]

/-- The differential commutes with the supertrace. -/
theorem hcsDerivAlg_matStr (f : MatAlg A) :
    hcsDerivAlg A (matStr A f) = matStr A (matDeltaCS A f) := by
  unfold matStr matDeltaCS
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : A.str (A.basis a) = 0
  · simp [ha]
  · have haf : A.isOdd a = false := by
      by_contra h
      have ht : A.isOdd a = true := by cases hm : A.isOdd a <;> simp_all
      have hsp := A.str_parity (A.basis a)
      rw [A.parity_basis a, map_smul, smul_eq_mul] at hsp
      simp only [gradeSign, ht, ↓reduceIte, neg_one_mul] at hsp
      have h2 : (2 : ℂ) * A.str (A.basis a) = 0 := by linear_combination -hsp
      exact ha ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    rw [map_smul, haf]
    simp [gradeSign]

theorem hcsDerivAlg_sq_zero (x : Alg (bcovOdd A) 3) :
    hcsDerivAlg A (hcsDerivAlg A x) = 0 := by
  refine (hcsOddDeriv A).toAlg_sq_eq_zero (fun i => ?_) x
  cases i with
  | closed I k => simp [hcsOddDeriv]
  | openF d =>
    change hcsDerivAlg A (-(gradeSign (A.isOdd d)) • (matMul A (fieldA A) (fieldA A) d)) = 0
    rw [map_smul]
    have hcube : matDeltaCS A (matMul A (fieldA A) (fieldA A)) = 0 := by
      rw [matDeltaCS_matMul A (fieldA_homog A), matDeltaCS_fieldA]
      simp only [↓reduceIte, neg_one_smul]
      rw [matMul_neg_left, matMul_neg_right, matMul_assoc, neg_neg, neg_add_cancel]
    have h0 := congrFun hcube d
    simp only [matDeltaCS, Pi.zero_apply] at h0
    have hgs : gradeSign (A.isOdd d) ≠ 0 := by cases A.isOdd d <;> norm_num [gradeSign]
    have hderiv0 : hcsDerivAlg A (matMul A (fieldA A) (fieldA A) d) = 0 :=
      (smul_eq_zero.mp h0).resolve_left hgs
    rw [hderiv0, smul_zero]

theorem hcsDerivIn_sq_zero (x : In (bcovOdd A) 3) :
    hcsDerivIn A (hcsDerivIn A x) = 0 := by
  obtain ⟨y, rfl⟩ := (totalsOp (bcovOdd A) 3).mkQ_surjective x
  have hmk : (totalsOp (bcovOdd A) 3).mkQ y = algToIn (bcovOdd A) 3 y.val := by
    change _ = (totalsOp (bcovOdd A) 3).mkQ (remove (bcovOdd A) 3 y.val)
    congr 1
    apply Subtype.ext
    have hy0 : constant (bcovOdd A) 3 y.val = 0 := y.prop
    rw [remove_val, hy0, map_zero, sub_zero]
  rw [hmk, hcsDerivIn_algToIn, hcsDerivIn_algToIn, hcsDerivAlg_sq_zero, map_zero]

private theorem takeWhile_append_of_exists_false {α : Type*} (L₁ L₂ : List α) (p : α → Bool)
    (hex : ∃ x ∈ L₁, p x = false) :
    (L₁ ++ L₂).takeWhile p = L₁.takeWhile p := by
  induction L₁ with
  | nil => obtain ⟨x, hx, _⟩ := hex; simp at hx
  | cons a L₁' ih =>
    cases hpa : p a
    · simp [List.takeWhile_cons_of_neg, hpa]
    · simp only [List.cons_append, List.takeWhile_cons_of_pos hpa]
      congr 1
      apply ih
      obtain ⟨x, hx, hpx⟩ := hex
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [hpa] at hpx; exact Bool.noConfusion hpx
      · exact ⟨x, hx', hpx⟩

/-- An odd derivation of a word: the sum over its letters, in which the letter with the derivation is moved to the front. -/
theorem oddJetDeriv_toAlg_word {ι : Type} {odd : ι → Bool} {H : ℕ}
    (D : OddJetDeriv odd H) (y : JetWord ι H) :
    D.toAlg (orderedProduct fun r : Fin y.len =>
        polyDeriv odd (y.jet r) (jet odd (y.label r) 0)) =
      ∑ j : Fin y.len,
        (if odd (y.label j) = true then wordPrefixSign odd y.label j else 1) •
          (polyDeriv odd (y.jet j) (D.gen (y.label j)) * wordRest odd y j) := by
  let f : Fin y.len → Alg odd H := fun r => polyDeriv odd (y.jet r) (jet odd (y.label r) 0)
  have href_f : ∀ r : Fin y.len, reflectFields odd H (f r) = fieldSign odd (y.label r) • f r := by
    intro r
    simp only [f, polyDeriv_reflect, reflect_jet, map_smul]
  have href_Df : ∀ r : Fin y.len,
      reflectFields odd H (D.toAlg (f r)) = (-fieldSign odd (y.label r)) • D.toAlg (f r) := by
    intro r
    rw [D.toAlg_reflect, href_f r, map_smul, ← neg_smul]
  have hprod_list : orderedProduct f = ((List.finRange y.len).map f).prod := by
    have haux : ∀ (n : ℕ) (g : Fin n → Alg odd H),
        orderedProduct g = ((List.finRange n).map g).prod := by
      intro n
      induction n with
      | zero => intro g; simp [orderedProduct]
      | succ n ih =>
        intro g
        rw [orderedProduct, List.finRange_succ, List.map_cons, List.prod_cons,
          List.map_map, ih (fun i => g i.succ)]
        rfl
    exact haux y.len f
  have hleib : ∀ (L : List (Fin y.len)), L.Nodup →
      D.toAlg (L.map f).prod =
        (L.map fun j =>
          (∏ r ∈ (L.takeWhile (· ≠ j)).toFinset, fieldSign odd (y.label r)) •
            (((L.takeWhile (· ≠ j)).map f).prod * D.toAlg (f j) *
              (((L.dropWhile (· ≠ j)).tail).map f).prod)).sum := by
    intro L
    induction L with
    | nil =>
      intro _
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      simpa [map_one] using D.toAlg_scalar 1
    | cons a L' ih =>
      intro hnd
      obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [D.toAlg_mul, ih hnd', href_f a, smul_mul_assoc]
      have hmul_sum : ∀ (M : List (Alg odd H)) (u : Alg odd H),
          u * M.sum = (M.map (u * ·)).sum := by
        intro M u
        induction M with
        | nil => simp
        | cons m M' ihm => simp [mul_add, ihm]
      rw [hmul_sum, List.map_map]
      congr 1
      · rw [List.takeWhile_cons_of_neg (p := fun x => decide (x ≠ a)) (by simp),
          List.dropWhile_cons_of_neg (p := fun x => decide (x ≠ a)) (by simp)]
        simp
      · have hsmul_sum : ∀ (M : List (Alg odd H)) (c : ℂ),
            c • M.sum = (M.map (c • ·)).sum := by
          intro M c
          induction M with
          | nil => simp
          | cons m M' ihm => simp [smul_add, ihm]
        rw [hsmul_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun j hj => ?_
        have haj : a ≠ j := fun h => ha_not (h ▸ hj)
        have hpos : decide (a ≠ j) = true := decide_eq_true haj
        have hne_a : a ∉ (L'.takeWhile (· ≠ j)).toFinset := by
          rw [List.mem_toFinset]
          have hsub : ∀ (M : List (Fin y.len)), a ∈ M.takeWhile (· ≠ j) → a ∈ M := by
            intro M
            induction M with
            | nil => simp
            | cons b M' ihM =>
              by_cases hb : decide (b ≠ j) = true
              · rw [List.takeWhile_cons_of_pos (p := fun x => decide (x ≠ j)) hb,
                  List.mem_cons, List.mem_cons]
                rintro (rfl | h)
                · exact Or.inl rfl
                · exact Or.inr (ihM h)
              · rw [List.takeWhile_cons_of_neg (p := fun x => decide (x ≠ j)) hb]; simp
          exact fun h => ha_not (hsub L' h)
        dsimp only [Function.comp_apply]
        rw [List.takeWhile_cons_of_pos (p := fun x => decide (x ≠ j)) hpos,
          List.dropWhile_cons_of_pos (p := fun x => decide (x ≠ j)) hpos,
          List.toFinset_cons, Finset.prod_insert hne_a, List.map_cons, List.prod_cons,
          mul_smul_comm, smul_smul, ← mul_assoc, ← mul_assoc]
  have hsplit_finRange : ∀ j : Fin y.len,
      (List.finRange y.len).takeWhile (· ≠ j) = (List.finRange y.len).filter (· < j) ∧
      ((List.finRange y.len).dropWhile (· ≠ j)).tail = (List.finRange y.len).filter (j < ·) := by
    intro j
    have h1 : (List.finRange y.len).takeWhile (· ≠ j) = (List.finRange y.len).filter (· < j) := by
      have hpw : ∀ (k : ℕ) (hk : k ≤ y.len),
          ((List.finRange y.len).take k).takeWhile (· ≠ j) =
            ((List.finRange y.len).take k).filter (· < j) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          have htake : (List.finRange y.len).take (k + 1) =
              (List.finRange y.len).take k ++ [⟨k, hk⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]
            simp
          rw [htake, List.filter_append]
          by_cases hkj : k < j.val
          · have hall : ∀ x ∈ (List.finRange y.len).take k, decide (x ≠ j) = true := by
              intro x hx
              have hxlt : x.val < k := by
                rw [List.mem_iff_getElem] at hx
                obtain ⟨i, hi, rfl⟩ := hx
                simp at hi ⊢; omega
              simp only [decide_eq_true_eq]
              intro h; subst h; omega
            have hfilt_self : ((List.finRange y.len).take k).filter (· < j) =
                (List.finRange y.len).take k := by
              refine List.filter_eq_self.mpr fun x hx => ?_
              have hxlt : x.val < k := by
                rw [List.mem_iff_getElem] at hx
                obtain ⟨i, hi, rfl⟩ := hx
                simp at hi ⊢; omega
              simp only [decide_eq_true_eq, Fin.lt_def]; omega
            rw [List.takeWhile_append_of_pos hall, hfilt_self]
            have hne : (⟨k, hk⟩ : Fin y.len) ≠ j := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hlt : (⟨k, hk⟩ : Fin y.len) < j := hkj
            simp [hne, hlt]
          · by_cases heq : k = j.val
            · have hall : ∀ x ∈ (List.finRange y.len).take k, decide (x ≠ j) = true := by
                intro x hx
                have hxlt : x.val < k := by
                  rw [List.mem_iff_getElem] at hx
                  obtain ⟨i, hi, rfl⟩ := hx
                  simp at hi ⊢; omega
                simp only [decide_eq_true_eq]
                intro h; subst h; omega
              have hfilt_self : ((List.finRange y.len).take k).filter (· < j) =
                  (List.finRange y.len).take k := by
                refine List.filter_eq_self.mpr fun x hx => ?_
                have hxlt : x.val < k := by
                  rw [List.mem_iff_getElem] at hx
                  obtain ⟨i, hi, rfl⟩ := hx
                  simp at hi ⊢; omega
                simp only [decide_eq_true_eq, Fin.lt_def]; omega
              rw [List.takeWhile_append_of_pos hall, hfilt_self]
              have heqj : (⟨k, hk⟩ : Fin y.len) = j := Fin.ext heq
              simp [heqj]
            · have hex : ∃ x ∈ (List.finRange y.len).take k, decide (x ≠ j) = false := by
                refine ⟨j, ?_, by simp⟩
                rw [List.mem_iff_getElem]
                refine ⟨j.val, by simp; omega, ?_⟩
                simp
              rw [takeWhile_append_of_exists_false _ _ _ hex, ihk (by omega)]
              have hnlt : ¬((⟨k, hk⟩ : Fin y.len) < j) := by
                show ¬(k < j.val); omega
              simp [hnlt]
      have htake_all : (List.finRange y.len).take y.len = List.finRange y.len :=
        List.take_of_length_le (by simp)
      simpa [htake_all] using hpw y.len le_rfl
    have h2 : ((List.finRange y.len).dropWhile (· ≠ j)).tail =
        (List.finRange y.len).filter (j < ·) := by
      have hfull := List.takeWhile_append_dropWhile (p := fun x => decide (x ≠ j)) (l := List.finRange y.len)
      have hlen_lt : ((List.finRange y.len).filter (· < j)).length = j.val := by
        have hperm : ((List.finRange y.len).filter (· < j)).toFinset =
            Finset.univ.filter (· < j) := by
          ext x; simp
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange y.len).filter _), hperm]
        rw [← Fintype.card_fin j.val]
        refine Finset.card_bij (fun (x : Fin y.len) hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
          (fun b _ => ⟨⟨b.val, lt_trans b.isLt j.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
      have hdrop_eq : (List.finRange y.len).dropWhile (· ≠ j) = (List.finRange y.len).drop j.val := by
        have := congrArg (List.drop j.val) hfull
        rw [h1, List.drop_append_of_le_length (le_of_eq hlen_lt.symm),
          List.drop_eq_nil_of_le (le_of_eq hlen_lt), List.nil_append] at this
        exact this
      rw [hdrop_eq]
      have hdrop_succ : ((List.finRange y.len).drop j.val).tail =
          (List.finRange y.len).drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp)]
        rfl
      rw [hdrop_succ]
      have hfilt_eq : (List.finRange y.len).filter (j < ·) =
          (List.finRange y.len).drop (j.val + 1) := by
        have hperm : ((List.finRange y.len).filter (j < ·)).Perm
            ((List.finRange y.len).drop (j.val + 1)) := by
          refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
            (List.nodup_finRange _).drop).mpr fun x => ?_
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · intro hx
            rw [List.mem_iff_getElem]
            refine ⟨x.val - (j.val + 1), by simp; omega, ?_⟩
            simp [Fin.ext_iff]; omega
          · intro hx
            rw [List.mem_iff_getElem] at hx
            obtain ⟨i, hi, rfl⟩ := hx
            simp [Fin.lt_def]; omega
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          ((List.pairwise_lt_finRange y.len).filter _ |>.imp le_of_lt)
          ((List.pairwise_lt_finRange y.len).drop.imp le_of_lt)
      exact hfilt_eq.symm
    exact ⟨h1, h2⟩
  rw [hprod_list, hleib (List.finRange y.len) (List.nodup_finRange y.len)]
  rw [← List.sum_toFinset _ (List.nodup_finRange y.len)]
  have htoFin : (List.finRange y.len).toFinset = Finset.univ := by ext x; simp
  rw [htoFin]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ⟨h1, h2⟩ := hsplit_finRange j
  rw [h1, h2]
  have hpref_sign : (∏ r ∈ ((List.finRange y.len).filter (· < j)).toFinset,
        fieldSign odd (y.label r)) = wordPrefixSign odd y.label j := by
    have hset : ((List.finRange y.len).filter (· < j)).toFinset = Finset.univ.filter (· < j) := by
      ext r; simp
    rw [hset, wordPrefixSign]
    have hodd_part : (oddPlaces odd y.label).filter (· < j) =
        (Finset.univ.filter (· < j)).filter (fun r => odd (y.label r) = true) := by
      ext r; simp [oddPlaces, and_comm]
    rw [hodd_part]
    calc
      ∏ r ∈ Finset.univ.filter (· < j), fieldSign odd (y.label r)
        = ∏ r ∈ Finset.univ.filter (· < j), (if odd (y.label r) = true then (-1 : ℂ) else 1) := by
            rfl
      _ = ∏ r ∈ (Finset.univ.filter (· < j)).filter (fun r => odd (y.label r) = true), (-1 : ℂ) := by
            exact (Finset.prod_filter _ _).symm
      _ = (-1 : ℂ) ^ ((Finset.univ.filter (· < j)).filter (fun r => odd (y.label r) = true)).card := by
            rw [Finset.prod_const]
  rw [hpref_sign]
  have hpref_refl : reflectFields odd H (((List.finRange y.len).filter (· < j)).map f).prod =
      wordPrefixSign odd y.label j • (((List.finRange y.len).filter (· < j)).map f).prod := by
    have haux : ∀ (L : List (Fin y.len)), L.Nodup →
        reflectFields odd H (L.map f).prod =
          (∏ r ∈ L.toFinset, fieldSign odd (y.label r)) • (L.map f).prod := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a L' ih =>
        intro hnd
        obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
        have ha' : a ∉ L'.toFinset := by rwa [List.mem_toFinset]
        simp only [List.map_cons, List.prod_cons, map_mul, List.toFinset_cons,
          Finset.prod_insert ha']
        rw [href_f a, ih hnd', smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [haux _ ((List.nodup_finRange y.len).filter _), hpref_sign]
  have hcomm : (((List.finRange y.len).filter (· < j)).map f).prod * D.toAlg (f j) =
      (if odd (y.label j) = true then (1 : ℂ) else wordPrefixSign odd y.label j) •
        (D.toAlg (f j) * (((List.finRange y.len).filter (· < j)).map f).prod) := by
    cases hj : odd (y.label j)
    · have hoddD : reflectFields odd H (D.toAlg (f j)) = -D.toAlg (f j) := by
        rw [href_Df j]; simp [fieldSign, hj]
      have h := alg_odd_comm hoddD (((List.finRange y.len).filter (· < j)).map f).prod
      rw [hpref_refl, mul_smul_comm] at h
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact h.symm
    · have hevD : reflectFields odd H (D.toAlg (f j)) = D.toAlg (f j) := by
        rw [href_Df j]; simp [fieldSign, hj]
      simp only [↓reduceIte, one_smul]
      exact (alg_even_comm hevD _).symm
  have hrest : (((List.finRange y.len).filter (· < j)).map f).prod *
      (((List.finRange y.len).filter (j < ·)).map f).prod = wordRest odd y j := by
    rw [← List.prod_append, ← List.map_append]
    congr 2
    have hperm : ((List.finRange y.len).filter (· < j) ++ (List.finRange y.len).filter (j < ·)).Perm
        ((List.finRange y.len).filter (· ≠ j)) := by
      refine (List.perm_ext_iff_of_nodup ?_ ((List.nodup_finRange _).filter _)).mpr fun x => ?_
      · rw [List.nodup_append]
        refine ⟨(List.nodup_finRange _).filter _, (List.nodup_finRange _).filter _, ?_⟩
        intro a ha b hb hab
        subst hab
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
        exact lt_asymm ha hb
      · simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ne_iff_lt_or_gt.symm
    refine hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) ?_
      ((List.pairwise_lt_finRange _).filter _ |>.imp le_of_lt)
    rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange _).filter _ |>.imp le_of_lt,
      (List.pairwise_lt_finRange _).filter _ |>.imp le_of_lt, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
    exact le_of_lt (lt_trans ha hb)
  have hDf_eq : D.toAlg (f j) = polyDeriv odd (y.jet j) (D.gen (y.label j)) := by
    simp only [f, D.toAlg_polyDeriv, D.toAlg_jet_zero]
  rw [hcomm, smul_mul_assoc, mul_assoc, hrest, smul_smul, hDf_eq]
  congr 1
  cases hj : odd (y.label j)
  · simp only [Bool.false_eq_true, ↓reduceIte, wordPrefixSign]
    rw [← mul_pow]; norm_num
  · simp

/-- **The bracket with the Chern–Simons action is the Chern–Simons differential**, for every word. -/
theorem hcs_binary_eq_hcsDerivIn (y : JetWord (BCOVField A) 3) :
    ∑ p : A.Index × A.Index × A.Index,
      ((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2) •
        (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p) y =
      hcsDerivIn A ((trivialPairing (bcovOdd A) 3 0).wordClass y) := by
  rw [wordClass_eq_algToIn, hcsDerivIn_algToIn, hcsDerivAlg, oddJetDeriv_toAlg_word, map_sum]
  have hlen : ∀ p, 2 < (hcsWord A p).len + y.len := fun p => by
    have hy : 0 < y.len := y.pos
    change 2 < 3 + y.len; omega
  have hdiag : diagonal (3 + 0) 2 = -1 := by unfold diagonal; norm_num
  have hterm : ∀ p : A.Index × A.Index × A.Index,
      ((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2) •
        (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p) y =
      ∑ j : Fin y.len, ∑ i : Fin 3,
        (-(3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2 *
          (if bcovOdd A ((hcsWord A p).label i) = true then
            wordPrefixSign (bcovOdd A) (hcsWord A p).label i else 1) *
          (if bcovOdd A (y.label j) = true then wordPrefixSign (bcovOdd A) y.label j else 1) *
          (match y.label j with
           | .closed _ _ => 0
           | .openF d => A.invMetric (match (hcsWord A p).label i with
               | .openF x => x | .closed _ _ => d) d)) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A) (y.jet j) (wordRest (bcovOdd A) (hcsWord A p) i) *
              wordRest (bcovOdd A) y j) := by
    intro p
    unfold JetEmbedding.effBinaryContraction
    rw [ite_eq_left (hlen p), Finset.smul_sum]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hcub : A.cubic p.1 p.2.1 p.2.2 = 0
    · simp [superCubic, hcub]
    · have hodd_p : (-1 : ℂ) ^ degree (bcovOdd A) (hcsWord A p) = -1 :=
        hcsWord_degree_odd A hcub
      cases hyj : y.label j with
      | closed I k =>
        have hpair0 : (bcovEmb A).effPair (doubledPairing A) rfl ((hcsWord A p).label i)
            (.closed I k) = 0 := by
          fin_cases i <;> exact bcov_effPair_open_closed A _ I k
        rw [hpair0, zero_mul, map_zero, zero_mul, map_zero, LinearMap.zero_apply, zero_mul,
          map_zero, smul_zero, smul_zero, mul_zero, zero_smul]
      | openF d =>
        have hlab_open : ∃ x : A.Index, (hcsWord A p).label i = .openF x := by
          fin_cases i
          · exact ⟨p.1, rfl⟩
          · exact ⟨p.2.1, rfl⟩
          · exact ⟨p.2.2, rfl⟩
        obtain ⟨x, hx⟩ := hlab_open
        have hx' : ![BCOVField.openF p.1, BCOVField.openF p.2.1, BCOVField.openF p.2.2] i =
            .openF x := hx
        rw [hx']
        have hpair : (bcovEmb A).effPair (doubledPairing A) rfl (.openF x) (.openF d) =
            MvPolynomial.C (A.invMetric x d) := bcov_effPair_open A x d
        rw [hpair, mul_one]
        have hsub : substNeg 3 (MvPolynomial.C (A.invMetric x d)) =
            MvPolynomial.C (A.invMetric x d) := by simp [substNeg]
        rw [hsub, map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, polyDeriv_C,
          smul_mul_assoc, map_smul, smul_smul, smul_smul]
        by_cases hxd : A.isOdd x = A.isOdd d
        · have hpar : bcovOdd A ((hcsWord A p).label i) = bcovOdd A (y.label j) := by
            rw [hx, hyj]; simp [bcovOdd, hxd]
          have hbs := binarySign_odd_same (bcovOdd A) (hcsWord A p) y i j hodd_p hpar
          rw [hbs, hdiag, hx]
          congr 1
          have hodd_x : bcovOdd A (.openF x) = bcovOdd A (.openF d) := by simp [bcovOdd, hxd]
          rw [hodd_x]
          cases bcovOdd A (.openF d) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
        · dsimp only
          rw [A.invMetric_eq_zero_of_ne_parity hxd]
          simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  cases hyj : y.label j with
  | closed I k =>
    simp only [hcsOddDeriv, map_zero, zero_mul, map_zero, smul_zero, mul_zero, zero_smul,
      Finset.sum_const_zero]
  | openF d =>
    have hinner : ∀ i : Fin 3,
        ∑ p : A.Index × A.Index × A.Index,
          (-(3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2 *
            (if bcovOdd A ((hcsWord A p).label i) = true then
              wordPrefixSign (bcovOdd A) (hcsWord A p).label i else 1) *
            (if bcovOdd A (.openF d) = true then wordPrefixSign (bcovOdd A) y.label j else 1) *
            A.invMetric (match (hcsWord A p).label i with | .openF x => x | .closed _ _ => d) d) •
            algToIn (bcovOdd A) 3
              (polyDeriv (bcovOdd A) (y.jet j) (wordRest (bcovOdd A) (hcsWord A p) i) *
                wordRest (bcovOdd A) y j) =
        (3 : ℂ)⁻¹ • ((if bcovOdd A (.openF d) = true then wordPrefixSign (bcovOdd A) y.label j else 1) •
          algToIn (bcovOdd A) 3
            (polyDeriv (bcovOdd A) (y.jet j) ((hcsOddDeriv A).gen (.openF d)) *
              wordRest (bcovOdd A) y j)) := by
      intro i
      have hfactor : ∀ p : A.Index × A.Index × A.Index,
          (-(3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2 *
            (if bcovOdd A ((hcsWord A p).label i) = true then
              wordPrefixSign (bcovOdd A) (hcsWord A p).label i else 1) *
            (if bcovOdd A (.openF d) = true then wordPrefixSign (bcovOdd A) y.label j else 1) *
            A.invMetric (match (hcsWord A p).label i with | .openF x => x | .closed _ _ => d) d) •
            algToIn (bcovOdd A) 3
              (polyDeriv (bcovOdd A) (y.jet j) (wordRest (bcovOdd A) (hcsWord A p) i) *
                wordRest (bcovOdd A) y j) =
          (-(3 : ℂ)⁻¹ * (if bcovOdd A (.openF d) = true then wordPrefixSign (bcovOdd A) y.label j else 1)) •
            algToIn (bcovOdd A) 3
              (polyDeriv (bcovOdd A) (y.jet j)
                ((superCubic A p.1 p.2.1 p.2.2 *
                  (if bcovOdd A ((hcsWord A p).label i) = true then
                    wordPrefixSign (bcovOdd A) (hcsWord A p).label i else 1) *
                  A.invMetric (match (hcsWord A p).label i with | .openF x => x | .closed _ _ => d) d) •
                  wordRest (bcovOdd A) (hcsWord A p) i) *
                wordRest (bcovOdd A) y j) := by
        intro p
        rw [map_smul, smul_mul_assoc, map_smul, smul_smul]
        congr 1; ring
      simp_rw [hfactor, ← Finset.smul_sum, ← map_sum, ← Finset.sum_mul, ← map_sum]
      have hsc : ∑ x : A.Index × A.Index × A.Index,
            ((superCubic A x.1 x.2.1 x.2.2 *
              (if bcovOdd A (![BCOVField.openF x.1, BCOVField.openF x.2.1, BCOVField.openF x.2.2] i) = true then
                wordPrefixSign (bcovOdd A) ![BCOVField.openF x.1, BCOVField.openF x.2.1, BCOVField.openF x.2.2] i else 1)) *
              A.invMetric (match ![BCOVField.openF x.1, BCOVField.openF x.2.1, BCOVField.openF x.2.2] i with
                | .openF x => x | .closed _ _ => d) d) •
              wordRest (bcovOdd A) (hcsWord A x) i =
          gradeSign (A.isOdd d) • matMul A (fieldA A) (fieldA A) d := hcs_slot_contract A d i
      rw [hsc]
      simp only [hcsOddDeriv, map_smul, smul_mul_assoc, smul_smul]
      congr 1; ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, map_smul]
    norm_num

/-- The bracket of an odd word with the Chern–Simons vertex is symmetric. -/
theorem effBinaryContraction_hcsWord_comm (p : A.Index × A.Index × A.Index)
    (y : JetWord (BCOVField A) 3)
    (hy : (-1 : ℂ) ^ degree (bcovOdd A) y = -1)
    (hp : A.cubic p.1 p.2.1 p.2.2 ≠ 0) :
    (bcovEmb A).effBinaryContraction (doubledPairing A) y (hcsWord A p) =
      (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p) y := by
  have hodd_p : (-1 : ℂ) ^ degree (bcovOdd A) (hcsWord A p) = -1 := hcsWord_degree_odd A hp
  have hlen1 : 2 < y.len + (hcsWord A p).len := by have := y.pos; change 2 < y.len + 3; omega
  have hlen2 : 2 < (hcsWord A p).len + y.len := by have := y.pos; change 2 < 3 + y.len; omega
  unfold JetEmbedding.effBinaryContraction
  rw [ite_eq_left hlen1, ite_eq_left hlen2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hlab_open : ∃ x : A.Index, (hcsWord A p).label i = .openF x := by
    fin_cases i
    · exact ⟨p.1, rfl⟩
    · exact ⟨p.2.1, rfl⟩
    · exact ⟨p.2.2, rfl⟩
  obtain ⟨x, hx⟩ := hlab_open
  cases hyj : y.label j with
  | closed I k =>
    have h1 : (bcovEmb A).effPair (doubledPairing A) rfl (.closed I k) ((hcsWord A p).label i) = 0 := by
      rw [hx]; exact bcov_effPair_closed_open A I k x
    have h2 : (bcovEmb A).effPair (doubledPairing A) rfl ((hcsWord A p).label i) (.closed I k) = 0 := by
      rw [hx]; exact bcov_effPair_open_closed A x I k
    rw [h1, h2]; simp
  | openF d =>
    have hjet1 : (hcsWord A p).jet i = 1 := rfl
    have hp1 : (bcovEmb A).effPair (doubledPairing A) rfl (.openF d) (.openF x) =
        MvPolynomial.C (A.invMetric d x) := bcov_effPair_open A d x
    have hp2 : (bcovEmb A).effPair (doubledPairing A) rfl (.openF x) (.openF d) =
        MvPolynomial.C (A.invMetric x d) := bcov_effPair_open A x d
    rw [hx, hp1, hp2, hjet1, mul_one, mul_one]
    by_cases hxd : A.isOdd x = A.isOdd d
    · have hpar1 : bcovOdd A (y.label j) = bcovOdd A ((hcsWord A p).label i) := by
        rw [hx, hyj]; simp [bcovOdd, hxd]
      have hpar2 : bcovOdd A ((hcsWord A p).label i) = bcovOdd A (y.label j) := hpar1.symm
      rw [binarySign_odd_same (bcovOdd A) y (hcsWord A p) j i hy hpar1,
        binarySign_odd_same (bcovOdd A) (hcsWord A p) y i j hodd_p hpar2]
      have hbs_eq :
          (if bcovOdd A (y.label j) = true then
            wordPrefixSign (bcovOdd A) y.label j * wordPrefixSign (bcovOdd A) (hcsWord A p).label i
           else 1) =
          (if bcovOdd A ((hcsWord A p).label i) = true then
            wordPrefixSign (bcovOdd A) (hcsWord A p).label i * wordPrefixSign (bcovOdd A) y.label j
           else 1) := by
        rw [hpar1]; split_ifs <;> ring
      rw [hbs_eq]
      have hsub1 : substNeg 3 (MvPolynomial.C (A.invMetric d x) * y.jet j) =
          MvPolynomial.C (A.invMetric d x) * substNeg 3 (y.jet j) := by
        simp [substNeg]
      have hsub2 : substNeg 3 (MvPolynomial.C (A.invMetric x d)) =
          MvPolynomial.C (A.invMetric x d) := by
        simp [substNeg]
      rw [hsub1, hsub2, map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp, polyDeriv_C,
        smul_mul_assoc, map_smul, map_mul (polyDeriv (bcovOdd A)), mul_apply_eq_comp,
        polyDeriv_C, smul_mul_assoc, map_smul, A.invMetric_swap x d, algToIn_polyDeriv_mul,
        substNeg_invol]
      have hrest_refl : ∀ (w : JetWord (BCOVField A) 3) (k : Fin w.len),
          (-1 : ℂ) ^ degree (bcovOdd A) w = -1 →
          reflectFields (bcovOdd A) 3 (wordRest (bcovOdd A) w k) =
            (-fieldSign (bcovOdd A) (w.label k)) • wordRest (bcovOdd A) w k := by
        intro w k hw
        have haux : ∀ (L : List (Fin w.len)), L.Nodup →
            reflectFields (bcovOdd A) 3
              (L.map fun r => polyDeriv (bcovOdd A) (w.jet r) (jet (bcovOdd A) (w.label r) 0)).prod =
            (∏ r ∈ L.toFinset, fieldSign (bcovOdd A) (w.label r)) •
              (L.map fun r => polyDeriv (bcovOdd A) (w.jet r) (jet (bcovOdd A) (w.label r) 0)).prod := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons a L' ih =>
            intro hnd
            obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
            have ha' : a ∉ L'.toFinset := by rwa [List.mem_toFinset]
            simp only [List.map_cons, List.prod_cons, map_mul, List.toFinset_cons,
              Finset.prod_insert ha', polyDeriv_reflect, reflect_jet, map_smul]
            rw [ih hnd', smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [wordRest, haux _ ((List.nodup_finRange w.len).filter _)]
        congr 1
        have hto : ((List.finRange w.len).filter (· ≠ k)).toFinset = Finset.univ.erase k := by
          ext r; simp
        rw [hto]
        have hfull : (∏ r : Fin w.len, fieldSign (bcovOdd A) (w.label r)) = -1 := by
          have h1 : (∏ r : Fin w.len, fieldSign (bcovOdd A) (w.label r)) =
              ∏ r ∈ oddPlaces (bcovOdd A) w.label, (-1 : ℂ) := by
            rw [oddPlaces, Finset.prod_filter]; rfl
          rw [h1, Finset.prod_const]; exact hw
        have hmul := Finset.mul_prod_erase Finset.univ (fun r => fieldSign (bcovOdd A) (w.label r))
          (Finset.mem_univ k)
        rw [hfull] at hmul
        have hsq : fieldSign (bcovOdd A) (w.label k) * fieldSign (bcovOdd A) (w.label k) = 1 := by
          cases h : bcovOdd A (w.label k) <;> simp [fieldSign, h]
        calc
          ∏ r ∈ Finset.univ.erase k, fieldSign (bcovOdd A) (w.label r)
            = fieldSign (bcovOdd A) (w.label k) *
                (fieldSign (bcovOdd A) (w.label k) *
                  ∏ r ∈ Finset.univ.erase k, fieldSign (bcovOdd A) (w.label r)) := by
                rw [← mul_assoc, hsq, one_mul]
          _ = -fieldSign (bcovOdd A) (w.label k) := by rw [hmul, mul_neg, mul_one]
      have hrf1 := hrest_refl y j hy
      have hrf2 : reflectFields (bcovOdd A) 3
            (polyDeriv (bcovOdd A) (y.jet j) (wordRest (bcovOdd A) (hcsWord A p) i)) =
          (-fieldSign (bcovOdd A) (.openF x)) •
            polyDeriv (bcovOdd A) (y.jet j) (wordRest (bcovOdd A) (hcsWord A p) i) := by
        rw [polyDeriv_reflect, hrest_refl (hcsWord A p) i hodd_p, map_smul, hx]
      rw [hyj] at hrf1
      have hswap : wordRest (bcovOdd A) y j *
            polyDeriv (bcovOdd A) (y.jet j) (wordRest (bcovOdd A) (hcsWord A p) i) =
          gradeSign (A.isOdd x) •
            (polyDeriv (bcovOdd A) (y.jet j) (wordRest (bcovOdd A) (hcsWord A p) i) *
              wordRest (bcovOdd A) y j) := by
        cases hxo : A.isOdd x
        · have hdo : A.isOdd d = false := by rw [← hxd, hxo]
          have h1 : reflectFields (bcovOdd A) 3 (wordRest (bcovOdd A) y j) =
              wordRest (bcovOdd A) y j := by simpa [fieldSign, bcovOdd, hdo] using hrf1
          simp only [gradeSign, Bool.false_eq_true, ↓reduceIte, one_smul]
          exact alg_even_comm h1 _
        · have hdo : A.isOdd d = true := by rw [← hxd, hxo]
          have h1 : reflectFields (bcovOdd A) 3 (wordRest (bcovOdd A) y j) =
              -wordRest (bcovOdd A) y j := by simpa [fieldSign, bcovOdd, hdo] using hrf1
          have h2 : reflectFields (bcovOdd A) 3
              (polyDeriv (bcovOdd A) (y.jet j) (wordRest (bcovOdd A) (hcsWord A p) i)) =
              -polyDeriv (bcovOdd A) (y.jet j) (wordRest (bcovOdd A) (hcsWord A p) i) := by
            simpa [fieldSign, bcovOdd, hxo] using hrf2
          have h := alg_odd_comm h1 (polyDeriv (bcovOdd A) (y.jet j)
            (wordRest (bcovOdd A) (hcsWord A p) i))
          rw [h2, mul_neg] at h
          simp only [gradeSign, ↓reduceIte, neg_one_smul]
          exact neg_eq_iff_eq_neg.mp h
      rw [hswap, map_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hsq : gradeSign (A.isOdd x) * gradeSign (A.isOdd x) = 1 := by
        cases A.isOdd x <;> norm_num [gradeSign]
      linear_combination
        (diagonal (3 + 0) 2 *
          (if bcovOdd A ((hcsWord A p).label i) = true then
            wordPrefixSign (bcovOdd A) (hcsWord A p).label i * wordPrefixSign (bcovOdd A) y.label j
           else 1) * A.invMetric x d) * hsq
    · rw [A.invMetric_eq_zero_of_ne_parity hxd, A.invMetric_eq_zero_of_ne_parity (Ne.symm hxd)]
      simp

/-- The same for the Chern–Simons action on the right. -/
theorem binary_hcs_eq_hcsDerivIn (y : JetWord (BCOVField A) 3)
    (hy : (-1 : ℂ) ^ degree (bcovOdd A) y = -1) :
    ∑ p : A.Index × A.Index × A.Index,
      ((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2) •
        (bcovEmb A).effBinaryContraction (doubledPairing A) y (hcsWord A p) =
      hcsDerivIn A ((trivialPairing (bcovOdd A) 3 0).wordClass y) := by
  rw [← hcs_binary_eq_hcsDerivIn A y]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : A.cubic p.1 p.2.1 p.2.2 = 0
  · simp [superCubic, hp]
  · rw [effBinaryContraction_hcsWord_comm A p y hy hp]

/-- **The master operator modulo** `u²`: if a coupling is the sum of the Chern–Simons action and of a term `d` with the factor `u`, then the
value is `D_{t∂} d` plus the Chern–Simons differential of `d`. -/
theorem bcov_etaTot_hcs_add_disk_eq (B_eps : ℕ)
    (d : In (bcovOdd A) 3 ⊗[ℂ] OpenClosedRing B_eps 2)
    (hd_mem : d ∈ couplings (AlgHom.id ℂ (OpenClosedRing B_eps 2)) (bcovOdd A) 3
      (Ideal.span {Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 1)}) (3 + 0))
    (g : (doubledPairing A).SpaceAt (openClosedParameters B_eps 2) (3 + 0))
    (hg : g.val = ((bcovEmb A).inMap.rTensor (OpenClosedRing B_eps 2))
      (hcsIn A ⊗ₜ[ℂ] Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 0) + d)) :
    ((bcovMCSystem A).etaTot (openClosedParameters B_eps 2) g).val =
      ((bcovEmb A).inMap.rTensor (OpenClosedRing B_eps 2))
        (((tDivIn A).rTensor (OpenClosedRing B_eps 2)) d +
          ((hcsDerivIn A).rTensor (OpenClosedRing B_eps 2))
            ((LinearMap.lTensor (In (bcovOdd A) 3)
              (LinearMap.mulLeft ℂ
                (Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 0)))) d)) := by
  let R := OpenClosedRing B_eps 2
  let ε : R := Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 0)
  let u : R := Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 1)
  have hu2 : u * u = 0 := by
    have hmem : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ 2 ∈ openClosedIdeal B_eps 2 :=
      Ideal.subset_span (by simp)
    have hq : Ideal.Quotient.mk (openClosedIdeal B_eps 2) ((MvPolynomial.X 1) ^ 2) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    simpa [u, sq] using hq
  by_cases hB0 : B_eps = 0
  · subst hB0
    have h1 : (1 : OpenClosedRing 0 2) = 0 := by
      have hmem : (1 : MvPolynomial (Fin 2) ℂ) ∈ openClosedIdeal 0 2 := by
        rw [openClosedIdeal, ← pow_zero (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)]
        exact Ideal.subset_span (by simp)
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    have hzero : ∀ z : In (doubledOdd A) 3 ⊗[ℂ] OpenClosedRing 0 2, z = 0 := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul a r =>
        have hr : r = 0 := by rw [← mul_one r, h1, mul_zero]
        rw [hr, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact (hzero _).trans (hzero _).symm
  · have hBpos : 2 < B_eps + 2 := by omega
    let I : Ideal R := (openClosedParameters B_eps 2).ideal
    have hb : I ^ (B_eps + 2) = ⊥ := (openClosedParameters B_eps 2).nil
    have hPeq : openClosedParameters B_eps 2 = commParameters I (B_eps + 2) hb 0 := by
      have hhb : Ideal.Quotient.mk (openClosedIdeal B_eps 2)
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ 2) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))
      unfold openClosedParameters quotParameters commParameters
      congr 1
    let g0 : (doubledPairing A).SpaceAt (commParameters I (B_eps + 2) hb 0) (3 + 0) :=
      ⟨g.val, by rw [← hPeq]; exact g.prop⟩
    have heta_eq : ((bcovMCSystem A).etaTot (openClosedParameters B_eps 2) g).val =
        ((bcovMCSystem A).etaTot (commParameters I (B_eps + 2) hb 0) g0).val := by
      have hcast : ∀ (P Q : Parameters R) (h : P = Q)
          (x : (doubledPairing A).SpaceAt P (3 + 0))
          (y : (doubledPairing A).SpaceAt Q (3 + 0)), x.val = y.val →
          ((bcovMCSystem A).etaTot P x).val = ((bcovMCSystem A).etaTot Q y).val := by
        intro P Q h x y hxy; subst h
        have : x = y := Subtype.ext hxy
        rw [this]
      exact hcast _ _ hPeq g g0 rfl
    rw [heta_eq]
    obtain ⟨βD0, _, XD0, vD0, cD0, hpD0, hcD0, htD0, hpresD0⟩ :=
      (trivialPairing (bcovOdd A) 3 0).coupling_presentation
        (AlgHom.id ℂ R) (Ideal.span {u}) (3 + 0) (fun _ => rfl) (fun _ h => h) hd_mem
    let βD := {j : βD0 // cD0 j ≠ 0}
    let βC := {p : A.Index × A.Index × A.Index // A.cubic p.1 p.2.1 p.2.2 ≠ 0}
    let β := βC ⊕ βD
    let X : β → JetWord (BCOVField A) 3 :=
      Sum.elim (fun p => hcsWord A p.val) (fun j => XD0 j.val)
    let c : β → R :=
      Sum.elim (fun p => ((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2) • ε)
        (fun j => cD0 j.val)
    have hdeg_D : ∀ j : βD, (-1 : ℂ) ^ degree (bcovOdd A) (XD0 j.val) = -1 := by
      intro j
      have ht := htD0 j.val
      simp only [AlgHom.id_apply] at ht
      have hp := hpD0 j.val
      rw [pow_add] at hp
      have hv1 : (-1 : ℂ) ^ vD0 j.val = 1 := by
        rcases Nat.even_or_odd (vD0 j.val) with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, pow_mul]; norm_num
        · exfalso
          have hneg : (-1 : ℂ) ^ vD0 j.val = -1 := by
            rw [hk, pow_succ, pow_mul]; norm_num
          rw [hneg, neg_one_smul] at ht
          have h2 : (2 : ℂ) • cD0 j.val = 0 := by
            rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp ht
          exact j.prop ((smul_eq_zero.mp h2).resolve_left (by norm_num))
      rw [hv1, mul_one] at hp
      norm_num at hp
      exact hp
    have hdeg_X : ∀ z : β, (-1 : ℂ) ^ degree (bcovOdd A) (X z) = (-1 : ℂ) ^ (3 + 0) := by
      intro z
      rcases z with p | j
      · change (-1 : ℂ) ^ degree (bcovOdd A) (hcsWord A p.val) = _
        rw [hcsWord_degree_odd A p.prop]; norm_num
      · change (-1 : ℂ) ^ degree (bcovOdd A) (XD0 j.val) = _
        rw [hdeg_D j]; norm_num
    have hεI : ε ∈ I := Ideal.mem_map_of_mem _ (X_mem_augIdeal (Fin 2) 0)
    have huI : u ∈ I := Ideal.mem_map_of_mem _ (X_mem_augIdeal (Fin 2) 1)
    have hmem_c : ∀ z : β, c z ∈ I := by
      intro z
      rcases z with p | j
      · change ((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2) • ε ∈ I
        rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hεI
      · have hle : Ideal.span {u} ≤ I := Ideal.span_le.mpr (by simpa using huI)
        exact hle (hcD0 j.val)
    have hmul_D : ∀ j₁ j₂ : βD, cD0 j₁.val * cD0 j₂.val = 0 := by
      intro j₁ j₂
      obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton.mp (hcD0 j₁.val)
      obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton.mp (hcD0 j₂.val)
      rw [hr₁, hr₂]
      calc (u * r₁) * (u * r₂) = (u * u) * (r₁ * r₂) := by ring
        _ = 0 := by rw [hu2, zero_mul]
    have hpresD : ∑ j : βD, (trivialPairing (bcovOdd A) 3 0).wordClass (XD0 j.val) ⊗ₜ[ℂ] cD0 j.val =
        d := by
      rw [← hpresD0]
      let sD : Finset βD0 := Finset.univ.filter fun j => cD0 j ≠ 0
      have hsub : ∑ j : βD, (trivialPairing (bcovOdd A) 3 0).wordClass (XD0 j.val) ⊗ₜ[ℂ] cD0 j.val =
          ∑ j ∈ sD, (trivialPairing (bcovOdd A) 3 0).wordClass (XD0 j) ⊗ₜ[ℂ] cD0 j :=
        (Finset.sum_subtype sD (fun j => by simp only [sD, Finset.mem_filter, Finset.mem_univ, true_and])
          (fun j => (trivialPairing (bcovOdd A) 3 0).wordClass (XD0 j) ⊗ₜ[ℂ] cD0 j)).symm
      rw [hsub]
      refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun j _ hj => ?_
      simp only [sD, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      rw [hj, TensorProduct.tmul_zero]
    have hpresC : ∑ p : βC, (trivialPairing (bcovOdd A) 3 0).wordClass (hcsWord A p.val) ⊗ₜ[ℂ]
          (((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2) • ε) = hcsIn A ⊗ₜ[ℂ] ε := by
      let sC : Finset (A.Index × A.Index × A.Index) :=
        Finset.univ.filter fun p => A.cubic p.1 p.2.1 p.2.2 ≠ 0
      have hsub : ∑ p : βC, (trivialPairing (bcovOdd A) 3 0).wordClass (hcsWord A p.val) ⊗ₜ[ℂ]
            (((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2) • ε) =
          ∑ p ∈ sC, (trivialPairing (bcovOdd A) 3 0).wordClass (hcsWord A p) ⊗ₜ[ℂ]
            (((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2) • ε) :=
        (Finset.sum_subtype sC (fun p => by simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and])
          (fun p => (trivialPairing (bcovOdd A) 3 0).wordClass (hcsWord A p) ⊗ₜ[ℂ]
            (((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2) • ε))).symm
      rw [hsub]
      have hfull : ∑ p ∈ sC, (trivialPairing (bcovOdd A) 3 0).wordClass (hcsWord A p) ⊗ₜ[ℂ]
            (((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2) • ε) =
          ∑ p : A.Index × A.Index × A.Index,
            (((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2) •
              (trivialPairing (bcovOdd A) 3 0).wordClass (hcsWord A p)) ⊗ₜ[ℂ] ε := by
        refine (Finset.sum_congr rfl fun p _ => (TensorProduct.smul_tmul _ _ _).symm).trans
          (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun p _ hp => ?_)
        simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
        simp [superCubic, hp]
      rw [hfull, ← TensorProduct.sum_tmul]
      refine congrArg (· ⊗ₜ[ℂ] ε) ?_
      unfold hcsIn
      rw [matStr_fieldA_cube, map_sum, Finset.smul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, Finset.smul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [hcsWord_wordClass, map_smul, smul_smul]
    have hpres : ((bcovEmb A).inMap.rTensor R) ((trivialPairing (bcovOdd A) 3 0).present X c) =
        g0.val := by
      have hp_eq : (trivialPairing (bcovOdd A) 3 0).present X c = hcsIn A ⊗ₜ[ℂ] ε + d := by
        change ∑ z : β, (trivialPairing (bcovOdd A) 3 0).wordClass (X z) ⊗ₜ[ℂ] c z = _
        rw [Fintype.sum_sum_type]
        exact congrArg₂ (· + ·) hpresC hpresD
      rw [hp_eq]; exact hg.symm
    rw [bcov_etaTot_classical_comm A I (B_eps + 2) hb hBpos g0 X c hdeg_X hmem_c
        (hcsIn A ⊗ₜ[ℂ] ε + d) hg.symm hpres]
    congr 1
    have hD : ((tDivIn A).rTensor R) (hcsIn A ⊗ₜ[ℂ] ε + d) = ((tDivIn A).rTensor R) d := by
      rw [map_add, LinearMap.rTensor_tmul, hcs_tDiv_eq_zero, TensorProduct.zero_tmul, zero_add]
    rw [hD]
    congr 1
    have hCC : ∑ p : βC, ∑ q : βC,
        (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p.val) (hcsWord A q.val) ⊗ₜ[ℂ]
          ((((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2) • ε) *
            (((3 : ℂ)⁻¹ * superCubic A q.val.1 q.val.2.1 q.val.2.2) • ε)) = 0 := by
      let sC : Finset (A.Index × A.Index × A.Index) :=
        Finset.univ.filter fun p => A.cubic p.1 p.2.1 p.2.2 ≠ 0
      have hpull : ∀ (p q : βC),
          (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p.val) (hcsWord A q.val) ⊗ₜ[ℂ]
            ((((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2) • ε) *
              (((3 : ℂ)⁻¹ * superCubic A q.val.1 q.val.2.1 q.val.2.2) • ε)) =
          (((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2 *
            ((3 : ℂ)⁻¹ * superCubic A q.val.1 q.val.2.1 q.val.2.2)) •
            (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p.val) (hcsWord A q.val)) ⊗ₜ[ℂ]
              (ε * ε) := fun p q => by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← TensorProduct.smul_tmul]
      simp_rw [hpull]
      have h1 : ∑ p : βC, ∑ q : βC,
            (((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2 *
              ((3 : ℂ)⁻¹ * superCubic A q.val.1 q.val.2.1 q.val.2.2)) •
              (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p.val) (hcsWord A q.val)) ⊗ₜ[ℂ]
                (ε * ε) =
          (∑ p : A.Index × A.Index × A.Index, ∑ q : A.Index × A.Index × A.Index,
            ((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2 *
              ((3 : ℂ)⁻¹ * superCubic A q.1 q.2.1 q.2.2)) •
              (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p) (hcsWord A q)) ⊗ₜ[ℂ]
                (ε * ε) := by
        rw [TensorProduct.sum_tmul]
        have hs1 : ∑ p : βC, ∑ q : βC,
              (((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2 *
                ((3 : ℂ)⁻¹ * superCubic A q.val.1 q.val.2.1 q.val.2.2)) •
                (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p.val) (hcsWord A q.val)) ⊗ₜ[ℂ]
                  (ε * ε) =
            ∑ p ∈ sC, ∑ q : βC,
              (((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2 *
                ((3 : ℂ)⁻¹ * superCubic A q.val.1 q.val.2.1 q.val.2.2)) •
                (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p) (hcsWord A q.val)) ⊗ₜ[ℂ]
                  (ε * ε) :=
          Finset.sum_bij (fun p _ => p.val)
            (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.prop⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hs1]
        refine (Finset.sum_congr rfl fun p _ => ?_).trans
          (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun p _ hp => ?_)
        · rw [TensorProduct.sum_tmul]
          have hs2 : ∑ q : βC,
                (((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2 *
                  ((3 : ℂ)⁻¹ * superCubic A q.val.1 q.val.2.1 q.val.2.2)) •
                  (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p) (hcsWord A q.val)) ⊗ₜ[ℂ]
                    (ε * ε) =
              ∑ q ∈ sC,
                (((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2 *
                  ((3 : ℂ)⁻¹ * superCubic A q.1 q.2.1 q.2.2)) •
                  (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p) (hcsWord A q)) ⊗ₜ[ℂ]
                    (ε * ε) :=
            Finset.sum_bij (fun q _ => q.val)
              (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.prop⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [hs2]
          refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun q _ hq => ?_
          simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq
          simp [superCubic, hq]
        · simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
          rw [TensorProduct.sum_tmul]
          exact Finset.sum_eq_zero fun q _ => by simp [superCubic, hp]
      rw [h1]
      exact (congrArg (· ⊗ₜ[ℂ] (ε * ε)) (hcs_binary_self_zero A)).trans
        (TensorProduct.zero_tmul (In (bcovOdd A) 3) (ε * ε))
    have hCD : ∑ p : βC, ∑ j : βD,
        (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p.val) (XD0 j.val) ⊗ₜ[ℂ]
          ((((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2) • ε) * cD0 j.val) =
        ((hcsDerivIn A).rTensor R)
          ((LinearMap.lTensor (In (bcovOdd A) 3) (LinearMap.mulLeft ℂ ε)) d) := by
      rw [Finset.sum_comm, ← hpresD, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, LinearMap.rTensor_tmul]
      let sC : Finset (A.Index × A.Index × A.Index) :=
        Finset.univ.filter fun p => A.cubic p.1 p.2.1 p.2.2 ≠ 0
      have hsub : ∑ p : βC,
            (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p.val) (XD0 j.val) ⊗ₜ[ℂ]
              ((((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2) • ε) * cD0 j.val) =
          ∑ p ∈ sC,
            (((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2) •
              (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p) (XD0 j.val)) ⊗ₜ[ℂ]
              (ε * cD0 j.val) := by
        refine Finset.sum_bij (fun p _ => p.val)
          (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.prop⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
          (fun p _ => by rw [smul_mul_assoc, ← TensorProduct.smul_tmul])
      rw [hsub]
      have hfull : ∑ p ∈ sC,
            (((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2) •
              (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p) (XD0 j.val)) ⊗ₜ[ℂ]
              (ε * cD0 j.val) =
          (∑ p : A.Index × A.Index × A.Index,
            ((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2) •
              (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p) (XD0 j.val)) ⊗ₜ[ℂ]
              (ε * cD0 j.val) := by
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun p _ hp => ?_
        simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
        simp [superCubic, hp]
      rw [hfull, hcs_binary_eq_hcsDerivIn A (XD0 j.val)]
    have hDC : ∑ j : βD, ∑ p : βC,
        (bcovEmb A).effBinaryContraction (doubledPairing A) (XD0 j.val) (hcsWord A p.val) ⊗ₜ[ℂ]
          (cD0 j.val * (((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2) • ε)) =
        ((hcsDerivIn A).rTensor R)
          ((LinearMap.lTensor (In (bcovOdd A) 3) (LinearMap.mulLeft ℂ ε)) d) := by
      rw [← hCD, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
      rw [effBinaryContraction_hcsWord_comm A p.val (XD0 j.val) (hdeg_D j) p.prop, mul_comm]
    have hDD : ∑ j₁ : βD, ∑ j₂ : βD,
        (bcovEmb A).effBinaryContraction (doubledPairing A) (XD0 j₁.val) (XD0 j₂.val) ⊗ₜ[ℂ]
          (cD0 j₁.val * cD0 j₂.val) = 0 :=
      Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => by
        rw [hmul_D j₁ j₂, TensorProduct.tmul_zero]
    have hsum : ∑ x : β, ∑ y : β,
        (bcovEmb A).effBinaryContraction (doubledPairing A) (X x) (X y) ⊗ₜ[ℂ] (c x * c y) =
        (2 : ℂ) • ((hcsDerivIn A).rTensor R)
          ((LinearMap.lTensor (In (bcovOdd A) 3) (LinearMap.mulLeft ℂ ε)) d) := by
      dsimp only [β]
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      dsimp only [X, c, Sum.elim_inl, Sum.elim_inr]
      rw [hCC, hCD, hDC, hDD, zero_add, add_zero, two_smul]
    rw [hsum, smul_smul, show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul]

end HCSOddDeriv

/-! ### Powers of the open field -/

section MatPowAlgebra

variable (A : TracedSuperAlg)

/-- The product `A^n f`. -/
def matPowMul : ℕ → MatAlg A → MatAlg A
  | 0, f => f
  | n + 1, f => matMul A (fieldA A) (matPowMul n f)

/-- The power `A^(n+1)` of the open field. -/
def matPow (n : ℕ) : MatAlg A := matPowMul A n (fieldA A)

@[simp] theorem matPowMul_zero (f : MatAlg A) : matPowMul A 0 f = f := rfl
@[simp] theorem matPowMul_succ (n : ℕ) (f : MatAlg A) :
    matPowMul A (n + 1) f = matMul A (fieldA A) (matPowMul A n f) := rfl

theorem matPowMul_neg (n : ℕ) (f : MatAlg A) :
    matPowMul A n (-f) = -matPowMul A n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [matPowMul_succ, ih]
    funext c; simp [matMul, Finset.sum_neg_distrib]

theorem matPowMul_add_right (n : ℕ) (f g : MatAlg A) :
    matPowMul A n (f + g) = matPowMul A n f + matPowMul A n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [matPowMul_succ, ih]
    funext c; simp [matMul, mul_add, smul_add, Finset.sum_add_distrib]

theorem matPowMul_smul_right (n : ℕ) (z : ℂ) (f : MatAlg A) :
    matPowMul A n (z • f) = z • matPowMul A n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [matPowMul_succ, ih]
    funext c
    simp only [matMul, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [smul_comm]

theorem matMul_matPowMul_right (n : ℕ) (f g : MatAlg A) :
    matMul A (matPowMul A n f) g = matPowMul A n (matMul A f g) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [matPowMul_succ, matMul_assoc, ih]

theorem matPowMul_homog {p : Bool} {f : MatAlg A} (hf : MatHomog A p f) (n : ℕ) :
    MatHomog A (decide (n % 2 = 1) != p) (matPowMul A n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    have h := matMul_homog A (fieldA_homog A) ih
    have hxor : (true != (decide (n % 2 = 1) != p)) = (decide ((n + 1) % 2 = 1) != p) := by
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> cases p <;> simp [hn, Nat.add_mod]
    rwa [hxor] at h

theorem matPowMul_homog_even {p : Bool} {f : MatAlg A} (hf : MatHomog A p f) (m : ℕ) :
    MatHomog A p (matPowMul A (2 * m) f) := by
  simpa [Nat.mul_mod_right] using matPowMul_homog A hf (2 * m)

theorem matPowMul_homog_odd {p : Bool} {f : MatAlg A} (hf : MatHomog A p f) (m : ℕ) :
    MatHomog A (!p) (matPowMul A (2 * m + 1) f) := by
  have h := matPowMul_homog A hf (2 * m + 1)
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  simpa [hmod] using h

theorem matPow_homog_even (m : ℕ) : MatHomog A true (matPow A (2 * m)) := by
  unfold matPow
  exact matPowMul_homog_even A (fieldA_homog A) m

/-- The differential of a product with an even power of `A`. -/
theorem matDeltaCS_matPowMul_even (m : ℕ) (f : MatAlg A) :
    matDeltaCS A (matPowMul A (2 * m) f) = matPowMul A (2 * m) (matDeltaCS A f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, matPowMul_succ, matPowMul_succ]
    rw [matDeltaCS_matMul A (fieldA_homog A), matDeltaCS_fieldA,
      matDeltaCS_matMul A (fieldA_homog A), matDeltaCS_fieldA, ih]
    simp only [↓reduceIte, neg_one_smul]
    have haddR : ∀ x y z : MatAlg A, matMul A x (y + z) = matMul A x y + matMul A x z :=
      fun x y z => by funext e; simp [matMul, mul_add, smul_add, Finset.sum_add_distrib]
    rw [matMul_neg_left, haddR, matMul_neg_left, matMul_neg_right, matMul_neg_right,
      matMul_assoc, matMul_assoc]
    abel

/-- The differential of a product with an odd power of `A`. -/
theorem matDeltaCS_matPowMul_odd (m : ℕ) (f : MatAlg A) :
    matDeltaCS A (matPowMul A (2 * m + 1) f) =
      -matPowMul A (2 * m + 2) f - matPowMul A (2 * m + 1) (matDeltaCS A f) := by
  rw [matPowMul_succ, matDeltaCS_matMul A (fieldA_homog A), matDeltaCS_fieldA,
    matDeltaCS_matPowMul_even]
  simp only [↓reduceIte, neg_one_smul]
  have hnegL : matMul A (-matMul A (fieldA A) (fieldA A)) (matPowMul A (2 * m) f) =
      -matPowMul A (2 * m + 2) f := by
    rw [matMul_neg_left, show 2 * m + 2 = (2 * m + 1) + 1 by omega, matPowMul_succ,
      matPowMul_succ, ← matMul_assoc]
  rw [hnegL]
  funext c; simp [sub_eq_add_neg]

/-- The differential of `∂_a A`. -/
theorem matDeltaCS_derivA (a : Fin 3) :
    matDeltaCS A (derivA A a) =
      -matMul A (derivA A a) (fieldA A) - matMul A (fieldA A) (derivA A a) := by
  change matDeltaCS A (matDeriv A a (fieldA A)) = _
  rw [matDeltaCS_deriv, matDeltaCS_fieldA]
  have hneg : matDeriv A a (-matMul A (fieldA A) (fieldA A)) =
      -matDeriv A a (matMul A (fieldA A) (fieldA A)) := by
    funext c; simp [matDeriv, map_neg]
  rw [hneg, matDeriv_matMul]
  have hd : matDeriv A a (fieldA A) = derivA A a := rfl
  rw [hd]
  abel

/-- The supertrace of an even power of `A` is zero. -/
theorem matStr_matPow_even_eq_zero (m : ℕ) :
    matStr A (matPow A (2 * m + 1)) = 0 := by
  have hcomm := matStr_comm A (fieldA_homog A) (matPow_homog_even A m)
  simp at hcomm
  have hleft : matMul A (fieldA A) (matPow A (2 * m)) = matPow A (2 * m + 1) := rfl
  have hright : matMul A (matPow A (2 * m)) (fieldA A) = matPow A (2 * m + 1) := by
    unfold matPow
    rw [matMul_matPowMul_right]
    clear hcomm hleft
    induction (2 * m) with
    | zero => rfl
    | succ n ih => simp [matPowMul_succ, ih]
  rw [hleft, hright] at hcomm
  have h2 : (2 : ℂ) • matStr A (matPow A (2 * m + 1)) = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hcomm
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The supertrace is cyclic, for a factor `A` on the right side. -/
theorem matStr_mul_fieldA_cycle {p : Bool} {f : MatAlg A} (hf : MatHomog A p f) :
    matStr A (matMul A f (fieldA A)) =
      (if p then (-1 : ℂ) else 1) • matStr A (matMul A (fieldA A) f) := by
  have h := matStr_comm A hf (fieldA_homog A)
  simpa using h

/-- The derivative of a product with a power of `A`. -/
theorem matDeriv_matPowMul (c : Fin 3) (n : ℕ) (f : MatAlg A) :
    matDeriv A c (matPowMul A n f) =
      (∑ j : Fin n, matPowMul A j.val (matMul A (derivA A c) (matPowMul A (n - 1 - j.val) f))) +
      matPowMul A n (matDeriv A c f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [matPowMul_succ, matDeriv_matMul, ih, Fin.sum_univ_succ]
    have hadd : ∀ (x y : MatAlg A), matMul A (fieldA A) (x + y) =
        matMul A (fieldA A) x + matMul A (fieldA A) y := fun x y => by
      funext a; simp [matMul, mul_add, smul_add, Finset.sum_add_distrib]
    have hsum : ∀ {k : ℕ} (g : Fin k → MatAlg A),
        matMul A (fieldA A) (∑ i : Fin k, g i) = ∑ i : Fin k, matMul A (fieldA A) (g i) := by
      intro k g
      induction k with
      | zero => funext a; simp [matMul]
      | succ k ihk => rw [Fin.sum_univ_succ, hadd, ihk, Fin.sum_univ_succ]
    rw [hadd, hsum]
    have hderiv_A : matDeriv A c (fieldA A) = derivA A c := rfl
    rw [hderiv_A]
    simp only [Fin.val_zero, matPowMul_zero, Nat.sub_zero,
      Fin.val_succ, matPowMul_succ, Nat.succ_sub_succ_eq_sub]
    have hsub : ∀ i : Fin n, n - 1 - i.val = n - (i.val + 1) := fun i => by omega
    simp_rw [hsub]
    abel

theorem matPowMul_matRestricts {K m : ℕ} (n : ℕ)
    {M : MatAlg (TracedSuperAlg.glSuper (K + m))} {N : MatAlg (TracedSuperAlg.glSuper K)}
    (h : MatRestricts K m M N) :
    MatRestricts K m (matPowMul (TracedSuperAlg.glSuper (K + m)) n M)
      (matPowMul (TracedSuperAlg.glSuper K) n N) := by
  induction n with
  | zero => exact h
  | succ n ih => exact matMul_matRestricts (fieldA_matRestricts K m) ih

theorem tDivAlg_matMul_zero {f g : MatAlg A}
    (hf : ∀ a, tDivAlg A (f a) = 0) (hg : ∀ a, tDivAlg A (g a) = 0) (c : A.Index) :
    tDivAlg A (matMul A f g c) = 0 := by
  unfold matMul
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [map_smul]
  have hleib : tDivAlg A (matAct A b (f a) * g b) =
      tDivAlg A (matAct A b (f a)) * g b +
        reflectFields (bcovOdd A) 3 (matAct A b (f a)) * tDivAlg A (g b) :=
    (tDivDeriv A).toAlg_mul _ _
  rw [hleib, tDivAlg_matAct A b (hf a), hg b, zero_mul, mul_zero, add_zero, smul_zero]

theorem tDivAlg_matPowMul_zero (n : ℕ) {f : MatAlg A} (hf : ∀ a, tDivAlg A (f a) = 0) (c : A.Index) :
    tDivAlg A (matPowMul A n f c) = 0 := by
  induction n generalizing c with
  | zero => exact hf c
  | succ n ih => exact tDivAlg_matMul_zero A (fun a => tDivAlg_open A a) ih c

theorem tDivAlg_matStr_zero {f : MatAlg A} (hf : ∀ a, tDivAlg A (f a) = 0) :
    tDivAlg A (matStr A f) = 0 := by
  unfold matStr
  rw [map_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [map_smul, hf a, smul_zero]

theorem tDivAlg_derivA (k : Fin 3) (a : A.Index) : tDivAlg A (derivA A k a) = 0 := by
  change tDivAlg A ((derivatives (bcovOdd A) 3).D k (jet (bcovOdd A) (.openF a) 0)) = 0
  rw [tDivAlg_deriv, tDivAlg_open, map_zero]

theorem insertSign_singleton (a b : Fin 3) :
    insertSign b ({a} : Finset (Fin 3)) = -pairSign a b := by
  fin_cases a <;> fin_cases b <;> simp [insertSign, pairSign, Finset.filter_singleton]

theorem pairSign_mul_insertSign (a b c : Fin 3) :
    pairSign a b * insertSign c ({a, b} : Finset (Fin 3)) = leviCivita a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [pairSign, insertSign, leviCivita, Finset.filter_insert, Finset.filter_singleton]

end MatPowAlgebra

/-! ### The couplings to the disk -/

section Disk1FullTerms

variable (A : TracedSuperAlg)

/-- **The coupling for** `|I| = 0`: `disk1R0 A k = (k! / (2k + 1)!) ∫ μ_{∅, k} STr(A^{2k+1})`. -/
def disk1R0 (k : ℕ) : In (bcovOdd A) 3 :=
  ((Nat.factorial k : ℂ) / (Nat.factorial (2 * k + 1) : ℂ)) •
    algToIn (bcovOdd A) 3 (closedJet A ∅ k * matStr A (matPow A (2 * k)))

/-- **The coupling for** `|I| = 1`: `disk1R1 A k = -((k + 1)! / (2k + 2)!) ∑_a ∫ μ_{a, k} STr(A^{2k+1} ∂_a A)`. -/
def disk1R1 (k : ℕ) : In (bcovOdd A) 3 :=
  -(((Nat.factorial (k + 1) : ℂ) / (Nat.factorial (2 * k + 2) : ℂ))) •
    ∑ a : Fin 3, algToIn (bcovOdd A) 3
      (closedJet A {a} k * matStr A (matPowMul A (2 * k + 1) (derivA A a)))

/-- **The coupling for** `|I| = 2`: `disk1R2 A k` is `-(k! / (2k + 3)!)` times the sum over `s ≤ k` and over `a, b` of
`± (k + 1 - s) ∫ μ_{ab, k} STr(A^{2k+1-2s} ∂_a A A^{2s} ∂_b A)`. -/
def disk1R2 (k : ℕ) : In (bcovOdd A) 3 :=
  -(((Nat.factorial k : ℂ) / (Nat.factorial (2 * k + 3) : ℂ))) •
    ∑ s : Fin (k + 1), ((k + 1 - s.val : ℕ) : ℂ) •
      ∑ a : Fin 3, ∑ b : Fin 3, pairSign a b •
        algToIn (bcovOdd A) 3
          (closedJet A {a, b} k *
            matStr A (matPowMul A (2 * (k - s.val) + 1)
              (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b)))))

/-- **The coupling for** `|I| = 3`: `disk1R3 A k` is `k! / (2k + 4)!` times the sum over `u + v + w = k` and over `a, b, c` of
`(w + 1) ε_{abc} ∫ μ_{012, k} STr(A^{2u} ∂_a A A^{2v} ∂_b A A^{2w+1} ∂_c A)`. -/
def disk1R3 (k : ℕ) : In (bcovOdd A) 3 :=
  ((Nat.factorial k : ℂ) / (Nat.factorial (2 * k + 4) : ℂ)) •
    ∑ p : {q : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) // q.1.val + q.2.1.val + q.2.2.val = k},
      ((p.val.2.2.val + 1 : ℕ) : ℂ) •
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c •
          algToIn (bcovOdd A) 3
            (closedJet A Finset.univ k *
              matStr A (matPowMul A (2 * p.val.1.val)
                (matMul A (derivA A a)
                  (matPowMul A (2 * p.val.2.1.val)
                    (matMul A (derivA A b)
                      (matPowMul A (2 * p.val.2.2.val + 1) (derivA A c)))))))

/-- The four series of couplings, for `|I| = r`. -/
def disk1Term : Fin 4 → ℕ → In (bcovOdd A) 3
  | 0, k => disk1R0 A k
  | 1, k => disk1R1 A k
  | 2, k => disk1R2 A k
  | 3, k => disk1R3 A k

/-- The first term for `|I| = 0`. -/
theorem disk1R0_zero : disk1R0 A 0 = disk0In A := by
  simp [disk1R0, disk0In, matPow]

/-- The first term for `|I| = 1`. -/
theorem disk1R1_zero : disk1R1 A 0 = -(2 : ℂ)⁻¹ • disk10In A := by
  unfold disk1R1 disk10In
  norm_num [Nat.factorial]

/-- The first term for `|I| = 2`. -/
theorem disk1R2_zero : disk1R2 A 0 = -(6 : ℂ)⁻¹ • disk20In A := by
  unfold disk1R2 disk20In
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.sub_zero, mul_zero, zero_add, Nat.cast_one, one_smul]
  have hfac : -((Nat.factorial 0 : ℂ) / (Nat.factorial 3 : ℂ)) = -(6 : ℂ)⁻¹ := by
    norm_num [Nat.factorial]
  rw [hfac]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [matPowMul_succ, matPowMul_zero, matPowMul_zero, ← matMul_assoc]

/-- The second term for `|I| = 0`. -/
theorem disk1R0_one : disk1R0 A 1 = -(2 : ℂ)⁻¹ • disk11In A := by
  unfold disk1R0 disk11In
  rw [smul_smul]
  have hcoeff : (Nat.factorial 1 : ℂ) / (Nat.factorial (2 * 1 + 1) : ℂ) =
      -(2 : ℂ)⁻¹ * -(3 : ℂ)⁻¹ := by norm_num [Nat.factorial]
  rw [hcoeff]
  congr 1
  unfold matPow
  simp only [matPowMul_succ, matPowMul_zero, ← matMul_assoc]

/-! ### Parity -/

theorem reflectIn_disk1R0 (k : ℕ) : reflectIn (bcovOdd A) 3 (disk1R0 A k) = -disk1R0 A k := by
  unfold disk1R0
  rw [map_smul, reflectIn_algToIn, map_mul, reflect_closedJet, Finset.card_empty, pow_zero,
    one_smul, matStr_reflect A (matPow_homog_even A k)]
  simp [smul_neg]

theorem reflectIn_disk1R1 (k : ℕ) : reflectIn (bcovOdd A) 3 (disk1R1 A k) = -disk1R1 A k := by
  unfold disk1R1
  rw [map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hhom : MatHomog A false (matPowMul A (2 * k + 1) (derivA A a)) := by
    simpa using matPowMul_homog_odd A (derivA_homog A a) k
  rw [reflectIn_algToIn, map_mul, reflect_closedJet, Finset.card_singleton, pow_one,
    neg_one_smul, matStr_reflect A hhom]
  simp

theorem reflectIn_disk1R2 (k : ℕ) : reflectIn (bcovOdd A) 3 (disk1R2 A k) = -disk1R2 A k := by
  unfold disk1R2
  rw [map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : pairSign a b = 0
  · simp [hab]
  · have hcard := card_pair_of_pairSign_ne_zero hab
    have h1 := matPowMul_homog_even A (derivA_homog A b) s.val
    have h2 : MatHomog A false (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))) := by
      simpa using matMul_homog A (derivA_homog A a) h1
    have h3 : MatHomog A true (matPowMul A (2 * (k - s.val) + 1)
        (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b)))) := by
      simpa using matPowMul_homog_odd A h2 (k - s.val)
    rw [map_smul, reflectIn_algToIn, map_mul, reflect_closedJet, hcard, matStr_reflect A h3]
    simp [smul_neg]

theorem reflectIn_disk1R3 (k : ℕ) : reflectIn (bcovOdd A) 3 (disk1R3 A k) = -disk1R3 A k := by
  unfold disk1R3
  rw [map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : MatHomog A false (matPowMul A (2 * p.val.2.2.val + 1) (derivA A c)) := by
    simpa using matPowMul_homog_odd A (derivA_homog A c) p.val.2.2.val
  have h2 : MatHomog A true (matMul A (derivA A b) (matPowMul A (2 * p.val.2.2.val + 1) (derivA A c))) := by
    simpa using matMul_homog A (derivA_homog A b) h1
  have h3 := matPowMul_homog_even A h2 p.val.2.1.val
  have h4 : MatHomog A false (matMul A (derivA A a)
      (matPowMul A (2 * p.val.2.1.val)
        (matMul A (derivA A b) (matPowMul A (2 * p.val.2.2.val + 1) (derivA A c))))) := by
    simpa using matMul_homog A (derivA_homog A a) h3
  have h5 := matPowMul_homog_even A h4 p.val.1.val
  rw [map_smul, reflectIn_algToIn, map_mul, reflect_closedJet, Finset.card_univ, Fintype.card_fin,
    matStr_reflect A h5]
  simp only [show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_smul, Bool.false_eq_true, ↓reduceIte,
    one_smul, neg_mul, map_neg, smul_neg]

theorem reflectIn_disk1Term (r : Fin 4) (k : ℕ) :
    reflectIn (bcovOdd A) 3 (disk1Term A r k) = -disk1Term A r k := by
  fin_cases r
  · exact reflectIn_disk1R0 A k
  · exact reflectIn_disk1R1 A k
  · exact reflectIn_disk1R2 A k
  · exact reflectIn_disk1R3 A k

end Disk1FullTerms

/-! ### The equations for the couplings -/

section AllOrdersDiskCME

variable (A : TracedSuperAlg)

private theorem matStr_neg (f : MatAlg A) : matStr A (-f) = -matStr A f := by
  unfold matStr; simp [smul_neg, Finset.sum_neg_distrib]

private theorem matStr_sum {ι : Type*} (s : Finset ι) (f : ι → MatAlg A) :
    matStr A (∑ i ∈ s, f i) = ∑ i ∈ s, matStr A (f i) := by
  unfold matStr
  simp_rw [Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

private theorem matMul_add_right (f g₁ g₂ : MatAlg A) :
    matMul A f (g₁ + g₂) = matMul A f g₁ + matMul A f g₂ := by
  funext c; simp [matMul, mul_add, smul_add, Finset.sum_add_distrib]

private theorem matMul_sub_left (f₁ f₂ g : MatAlg A) :
    matMul A (f₁ - f₂) g = matMul A f₁ g - matMul A f₂ g := by
  rw [sub_eq_add_neg, matMul_add_left, matMul_neg_left, sub_eq_add_neg]

private theorem matMul_sub_right (f g₁ g₂ : MatAlg A) :
    matMul A f (g₁ - g₂) = matMul A f g₁ - matMul A f g₂ := by
  rw [sub_eq_add_neg, matMul_add_right, matMul_neg_right, sub_eq_add_neg]

private theorem matMul_sum_right {ι : Type*} (s : Finset ι) (f : MatAlg A) (g : ι → MatAlg A) :
    matMul A f (∑ i ∈ s, g i) = ∑ i ∈ s, matMul A f (g i) := by
  induction s using Finset.induction_on with
  | empty => funext c; simp [matMul]
  | insert i s hi ih => rw [Finset.sum_insert hi, matMul_add_right, ih, Finset.sum_insert hi]

private theorem matPowMul_sub_right (n : ℕ) (f g : MatAlg A) :
    matPowMul A n (f - g) = matPowMul A n f - matPowMul A n g := by
  rw [sub_eq_add_neg, matPowMul_add_right, matPowMul_neg, sub_eq_add_neg]

private theorem matPowMul_sum_right {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → MatAlg A) :
    matPowMul A n (∑ i ∈ s, f i) = ∑ i ∈ s, matPowMul A n (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    induction n with
    | zero => rfl
    | succ n ih => rw [matPowMul_succ, ih]; funext c; simp [matMul]
  | insert i s hi ih => rw [Finset.sum_insert hi, matPowMul_add_right, ih, Finset.sum_insert hi]

private theorem matPowMul_fieldA_shift (n : ℕ) (f : MatAlg A) :
    matPowMul A n (matMul A (fieldA A) f) = matPowMul A (n + 1) f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [matPowMul_succ, ih]

/-- The supertrace is cyclic, after an even power of `A`. -/
private theorem matStr_cycle_matPowMul_even (m : ℕ) {p : Bool} {f : MatAlg A} (hf : MatHomog A p f) :
    matStr A (matPowMul A (2 * m) (matMul A f (fieldA A))) =
      (if p then (-1 : ℂ) else 1) • matStr A (matPowMul A (2 * m + 1) f) := by
  rw [← matMul_matPowMul_right, matStr_mul_fieldA_cycle A (matPowMul_homog_even A hf m)]
  rfl

/-- The supertrace is cyclic, after an odd power of `A`. -/
private theorem matStr_cycle_matPowMul_odd (m : ℕ) {p : Bool} {f : MatAlg A} (hf : MatHomog A p f) :
    matStr A (matPowMul A (2 * m + 1) (matMul A f (fieldA A))) =
      (if p then (1 : ℂ) else -1) • matStr A (matPowMul A (2 * m + 2) f) := by
  rw [← matMul_matPowMul_right, matStr_mul_fieldA_cycle A (matPowMul_homog_odd A hf m)]
  cases p <;> rfl

private theorem matPow_succ_right (n : ℕ) :
    matPow A (n + 1) = matMul A (matPow A n) (fieldA A) := by
  unfold matPow
  rw [matMul_matPowMul_right, matPowMul_fieldA_shift]

/-- The supertrace is cyclic, for an odd number of factors. -/
private theorem matStr_cycle_derivA_odd_total (r : ℕ) :
    ∀ (j : ℕ), Even (j + r + 1) → ∀ (a : Fin 3),
      matStr A (matPowMul A j (matMul A (derivA A a) (matPow A r))) =
        matStr A (matPowMul A (j + r + 1) (derivA A a)) := by
  induction r with
  | zero =>
    intro j hj a
    obtain ⟨q, hq⟩ := hj
    cases q with
    | zero => omega
    | succ q =>
      have hj' : j = 2 * q + 1 := by omega
      subst hj'
      change matStr A (matPowMul A (2 * q + 1) (matMul A (derivA A a) (fieldA A))) = _
      rw [matStr_cycle_matPowMul_odd A q (derivA_homog A a)]
      simp only [↓reduceIte, one_smul]
  | succ r ih =>
    intro j hj a
    rw [matPow_succ_right, ← matMul_assoc, ← matMul_matPowMul_right]
    have hhom_inner : MatHomog A false
        (matPowMul A j (matMul A (derivA A a) (matPow A r))) := by
      have hp1 : MatHomog A (decide (r % 2 = 1) != true) (matPow A r) :=
        matPowMul_homog A (fieldA_homog A) r
      have hp2 := matMul_homog A (derivA_homog A a) hp1
      have hp3 := matPowMul_homog A hp2 j
      obtain ⟨q, hq⟩ := hj
      have hpar : (decide (j % 2 = 1) != (true != (decide (r % 2 = 1) != true))) = false := by
        rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2 <;>
          rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2 <;>
          simp [hj2, hr2] <;> omega
      rwa [hpar] at hp3
    rw [matStr_mul_fieldA_cycle A hhom_inner]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    change matStr A (matPowMul A (j + 1) (matMul A (derivA A a) (matPow A r))) = _
    have hj' : Even ((j + 1) + r + 1) := by
      obtain ⟨q, hq⟩ := hj; exact ⟨q, by omega⟩
    rw [ih (j + 1) hj' a]
    congr 2; omega

/-- The Chern–Simons differential of the couplings for `|I| = 0` is zero. -/
theorem hcsDerivIn_disk1R0 (k : ℕ) : hcsDerivIn A (disk1R0 A k) = 0 := by
  unfold disk1R0
  rw [map_smul, hcsDerivIn_algToIn, hcsDerivAlg_mul, hcsDerivAlg_closed, zero_mul, zero_add,
    hcsDerivAlg_matStr]
  have hd : matDeltaCS A (matPow A (2 * k)) = -matPow A (2 * k + 1) := by
    unfold matPow
    rw [matDeltaCS_matPowMul_even, matDeltaCS_fieldA, matPowMul_neg, matPowMul_fieldA_shift]
  rw [hd, matStr_neg, matStr_matPow_even_eq_zero, neg_zero, mul_zero, map_zero, smul_zero]

/-- **The master equation for** `|I| = 1`. -/
theorem tDiv_disk1R0_add_hcs_disk1R1 (k : ℕ) :
    tDivIn A (disk1R0 A (k + 1)) + hcsDerivIn A (disk1R1 A k) = 0 := by
  have ht : tDivIn A (disk1R0 A (k + 1)) =
      -(((Nat.factorial (k + 1) : ℂ) / (Nat.factorial (2 * k + 2) : ℂ))) •
        ∑ a : Fin 3, algToIn (bcovOdd A) 3
          (closedJet A {a} k * matStr A (matPowMul A (2 * k + 2) (derivA A a))) := by
    unfold disk1R0
    rw [map_smul, tDivIn_algToIn]
    have htd : tDivAlg A (closedJet A ∅ (k + 1) * matStr A (matPow A (2 * (k + 1)))) =
        ∑ a : Fin 3, (derivatives (bcovOdd A) 3).D a (closedJet A {a} k) *
          matStr A (matPow A (2 * k + 2)) := by
      change (tDivDeriv A).toAlg _ = _
      rw [(tDivDeriv A).toAlg_mul]
      have hop : (tDivDeriv A).toAlg (matStr A (matPow A (2 * (k + 1)))) = 0 :=
        tDivAlg_matStr_zero A (tDivAlg_matPowMul_zero A _ (fun a => tDivAlg_open A a))
      have hcl : (tDivDeriv A).toAlg (closedJet A ∅ (k + 1)) =
          ∑ a : Fin 3, (derivatives (bcovOdd A) 3).D a (closedJet A {a} k) := by
        change tDivAlg A (jet (bcovOdd A) (.closed ∅ (k + 1)) 0) = _
        rw [tDivAlg_closed_succ]
        refine Finset.sum_congr rfl fun a _ => by simp [insertSign, closedJet]
      rw [hop, mul_zero, add_zero, hcl, Finset.sum_mul, show 2 * (k + 1) = 2 * k + 2 by omega]
    rw [htd, map_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [algToIn_deriv_mul, matDeriv_matStr]
    have hderiv_pow : matStr A (matDeriv A a (matPow A (2 * k + 2))) =
        ((2 * k + 3 : ℕ) : ℂ) • matStr A (matPowMul A (2 * k + 2) (derivA A a)) := by
      unfold matPow
      rw [matDeriv_matPowMul, matStr_add, matStr_sum]
      have hsum : ∑ j : Fin (2 * k + 2),
            matStr A (matPowMul A j.val
              (matMul A (derivA A a) (matPowMul A (2 * k + 2 - 1 - j.val) (fieldA A)))) =
          ((2 * k + 2 : ℕ) : ℂ) • matStr A (matPowMul A (2 * k + 2) (derivA A a)) := by
        have hpt : ∀ j : Fin (2 * k + 2),
            matStr A (matPowMul A j.val
              (matMul A (derivA A a) (matPowMul A (2 * k + 2 - 1 - j.val) (fieldA A)))) =
            matStr A (matPowMul A (2 * k + 2) (derivA A a)) := fun j => by
          change matStr A (matPowMul A j.val (matMul A (derivA A a) (matPow A (2 * k + 2 - 1 - j.val)))) = _
          have hev : Even (j.val + (2 * k + 2 - 1 - j.val) + 1) := ⟨k + 1, by omega⟩
          rw [matStr_cycle_derivA_odd_total A _ j.val hev a]
          congr 2; omega
        simp_rw [hpt]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
      rw [hsum]
      have hdA : matDeriv A a (fieldA A) = derivA A a := rfl
      rw [hdA, show ((2 * k + 3 : ℕ) : ℂ) = ((2 * k + 2 : ℕ) : ℂ) + 1 by push_cast; ring,
        add_smul, one_smul]
    rw [hderiv_pow, mul_smul_comm, map_smul, smul_neg, smul_smul, ← neg_smul]
    congr 1; congr 1
    have hfac : (Nat.factorial (2 * (k + 1) + 1) : ℂ) =
        ((2 * k + 3 : ℕ) : ℂ) * (Nat.factorial (2 * k + 2) : ℂ) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hnz : ((2 * k + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac]
    field_simp [hnz]
  have hh : hcsDerivIn A (disk1R1 A k) =
      ((Nat.factorial (k + 1) : ℂ) / (Nat.factorial (2 * k + 2) : ℂ)) •
        ∑ a : Fin 3, algToIn (bcovOdd A) 3
          (closedJet A {a} k * matStr A (matPowMul A (2 * k + 2) (derivA A a))) := by
    unfold disk1R1
    rw [map_smul, map_sum, neg_smul, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hcsDerivIn_algToIn, hcsDerivAlg_mul, hcsDerivAlg_closed, zero_mul, zero_add,
      reflect_closedJet, Finset.card_singleton, pow_one, neg_one_smul, neg_mul, map_neg, neg_neg,
      hcsDerivAlg_matStr]
    congr 2
    rw [matDeltaCS_matPowMul_odd, matDeltaCS_derivA, matPowMul_sub_right, matPowMul_neg,
      matPowMul_fieldA_shift]
    have hsimp : -matPowMul A (2 * k + 2) (derivA A a) -
        (-matPowMul A (2 * k + 1) (matMul A (derivA A a) (fieldA A)) -
          matPowMul A (2 * k + 2) (derivA A a)) =
        matPowMul A (2 * k + 1) (matMul A (derivA A a) (fieldA A)) := by abel
    rw [hsimp, matStr_cycle_matPowMul_odd A k (derivA_homog A a)]
    simp only [↓reduceIte, one_smul]
  rw [ht, hh, neg_smul, neg_add_cancel]

/-- The supertrace of two derivatives of `A` with even powers of `A` between them. -/
private def pairTrace (k p : ℕ) (a b : Fin 3) : Alg (bcovOdd A) 3 :=
  matStr A (matPowMul A (2 * (k + 1 - p))
    (matMul A (derivA A a) (matPowMul A (2 * p) (derivA A b))))

/-- The antisymmetric combination of these supertraces. -/
private def pairTerm (k p : ℕ) : In (bcovOdd A) 3 :=
  ∑ a : Fin 3, ∑ b : Fin 3, pairSign a b •
    algToIn (bcovOdd A) 3 (closedJet A {a, b} k * pairTrace A k p a b)

/-- The symmetry of this combination. -/
private theorem pairTerm_rev (k p : ℕ) (hp : p ≤ k + 1) :
    pairTerm A k (k + 1 - p) = pairTerm A k p := by
  unfold pairTerm pairTrace
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hsub : k + 1 - (k + 1 - p) = p := by omega
  rw [hsub, pairSign_swap, Finset.pair_comm b a]
  have hcomm : matStr A (matPowMul A (2 * p)
        (matMul A (derivA A b) (matPowMul A (2 * (k + 1 - p)) (derivA A a)))) =
      -matStr A (matPowMul A (2 * (k + 1 - p))
        (matMul A (derivA A a) (matPowMul A (2 * p) (derivA A b)))) := by
    rw [← matMul_matPowMul_right]
    have h1 := matPowMul_homog_even A (derivA_homog A b) p
    have h2 := matPowMul_homog_even A (derivA_homog A a) (k + 1 - p)
    rw [matStr_comm A h1 h2, matMul_matPowMul_right]
    simp
  rw [hcomm, mul_neg, map_neg, neg_smul, smul_neg, neg_neg]

/-- The combinations with odd powers of `A` are zero. -/
private theorem pairTerm_odd_sum_zero (k : ℕ) :
    ∑ p : Fin (k + 1), ∑ a : Fin 3, ∑ b : Fin 3, pairSign a b •
      algToIn (bcovOdd A) 3 (closedJet A {a, b} k *
        matStr A (matPowMul A (2 * p.val + 1)
          (matMul A (derivA A b) (matPowMul A (2 * (k - p.val) + 1) (derivA A a))))) = 0 := by
  set S := ∑ p : Fin (k + 1), ∑ a : Fin 3, ∑ b : Fin 3, pairSign a b •
      algToIn (bcovOdd A) 3 (closedJet A {a, b} k *
        matStr A (matPowMul A (2 * p.val + 1)
          (matMul A (derivA A b) (matPowMul A (2 * (k - p.val) + 1) (derivA A a)))))
  have hneg : S = -S := by
    dsimp only [S]
    let rev : Fin (k + 1) ≃ Fin (k + 1) :=
      { toFun := fun p => ⟨k - p.val, by omega⟩
        invFun := fun p => ⟨k - p.val, by omega⟩
        left_inv := fun p => Fin.ext (by dsimp; omega)
        right_inv := fun p => Fin.ext (by dsimp; omega) }
    conv_lhs => rw [← Fintype.sum_equiv rev _ _ (fun _ => rfl)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsub : k - (k - p.val) = p.val := by omega
    dsimp only [rev, Equiv.coe_fn_mk]
    rw [hsub, pairSign_swap, Finset.pair_comm b a]
    have hcomm : matStr A (matPowMul A (2 * (k - p.val) + 1)
          (matMul A (derivA A a) (matPowMul A (2 * p.val + 1) (derivA A b)))) =
        matStr A (matPowMul A (2 * p.val + 1)
          (matMul A (derivA A b) (matPowMul A (2 * (k - p.val) + 1) (derivA A a)))) := by
      rw [← matMul_matPowMul_right]
      have h1 : MatHomog A false (matPowMul A (2 * (k - p.val) + 1) (derivA A a)) := by
        simpa using matPowMul_homog_odd A (derivA_homog A a) (k - p.val)
      have h2 : MatHomog A false (matPowMul A (2 * p.val + 1) (derivA A b)) := by
        simpa using matPowMul_homog_odd A (derivA_homog A b) p.val
      rw [matStr_comm A h1 h2, matMul_matPowMul_right]
      simp
    rw [hcomm, neg_smul]
  have h2 : (2 : ℂ) • S = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **The master equation for** `|I| = 2`. -/
theorem tDiv_disk1R1_add_hcs_disk1R2 (k : ℕ) :
    tDivIn A (disk1R1 A (k + 1)) + hcsDerivIn A (disk1R2 A k) = 0 := by
  have ht : tDivIn A (disk1R1 A (k + 1)) =
      ((Nat.factorial (k + 2) : ℂ) / (Nat.factorial (2 * k + 4) : ℂ)) •
        ∑ p : Fin (k + 2), pairTerm A k p.val := by
    unfold disk1R1
    rw [map_smul, map_sum]
    have hper_a : ∀ a : Fin 3,
        tDivIn A (algToIn (bcovOdd A) 3
          (closedJet A {a} (k + 1) * matStr A (matPowMul A (2 * (k + 1) + 1) (derivA A a)))) =
        ∑ b : Fin 3, pairSign a b • algToIn (bcovOdd A) 3
          (closedJet A {a, b} k *
            matStr A (matDeriv A b (matPowMul A (2 * k + 3) (derivA A a)))) := by
      intro a
      rw [tDivIn_algToIn]
      have htd : tDivAlg A (closedJet A {a} (k + 1) *
            matStr A (matPowMul A (2 * (k + 1) + 1) (derivA A a))) =
          ∑ b : Fin 3, (-pairSign a b) •
            ((derivatives (bcovOdd A) 3).D b (closedJet A {a, b} k) *
              matStr A (matPowMul A (2 * k + 3) (derivA A a))) := by
        change (tDivDeriv A).toAlg _ = _
        rw [(tDivDeriv A).toAlg_mul]
        have hop : (tDivDeriv A).toAlg (matStr A (matPowMul A (2 * (k + 1) + 1) (derivA A a))) = 0 :=
          tDivAlg_matStr_zero A (tDivAlg_matPowMul_zero A _ (tDivAlg_derivA A a))
        have hcl : (tDivDeriv A).toAlg (closedJet A {a} (k + 1)) =
            ∑ b : Fin 3, (-pairSign a b) • (derivatives (bcovOdd A) 3).D b (closedJet A {a, b} k) := by
          change tDivAlg A (jet (bcovOdd A) (.closed {a} (k + 1)) 0) = _
          rw [tDivAlg_closed_succ]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [insertSign_singleton, Finset.insert_eq, Finset.union_singleton, Finset.pair_comm]
          rfl
        rw [hop, mul_zero, add_zero, hcl, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by
          rw [smul_mul_assoc, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
      rw [htd, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, algToIn_deriv_mul, matDeriv_matStr, neg_smul, smul_neg, neg_neg]
    simp_rw [hper_a]
    have hexpand : ∑ a : Fin 3, ∑ b : Fin 3, pairSign a b • algToIn (bcovOdd A) 3
          (closedJet A {a, b} k *
            matStr A (matDeriv A b (matPowMul A (2 * k + 3) (derivA A a)))) =
        -∑ p : Fin (k + 2), pairTerm A k p.val := by
      have hterm : ∀ a b : Fin 3,
          matStr A (matDeriv A b (matPowMul A (2 * k + 3) (derivA A a))) =
          (∑ j : Fin (2 * k + 3), matStr A (matPowMul A j.val
            (matMul A (derivA A b) (matPowMul A (2 * k + 2 - j.val) (derivA A a))))) +
          matStr A (matPowMul A (2 * k + 3) (matDeriv A b (derivA A a))) := fun a b => by
        rw [matDeriv_matPowMul, matStr_add, matStr_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) rfl
        have hsub : 2 * k + 3 - 1 - j.val = 2 * k + 2 - j.val := by omega
        rw [hsub]
      simp_rw [hterm, mul_add, map_add, smul_add, Finset.sum_add_distrib]
      have hsymm : ∑ a : Fin 3, ∑ b : Fin 3, pairSign a b • algToIn (bcovOdd A) 3
            (closedJet A {a, b} k *
              matStr A (matPowMul A (2 * k + 3) (matDeriv A b (derivA A a)))) = 0 := by
        set T := ∑ a : Fin 3, ∑ b : Fin 3, pairSign a b • algToIn (bcovOdd A) 3
            (closedJet A {a, b} k *
              matStr A (matPowMul A (2 * k + 3) (matDeriv A b (derivA A a))))
        have hneg : T = -T := by
          dsimp only [T]
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hcomm : matDeriv A a (derivA A b) = matDeriv A b (derivA A a) := by
            funext d; exact derivatives_commute (bcovOdd A) a b (openJet A d)
          rw [pairSign_swap, Finset.pair_comm b a, neg_smul, hcomm]
        have h2 : (2 : ℂ) • T = 0 := by
          rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hsymm, add_zero]
      simp_rw [Finset.mul_sum, map_sum, Finset.smul_sum]
      have hpull : ∀ F : Fin 3 → Fin 3 → Fin (2 * k + 3) → In (bcovOdd A) 3,
          ∑ a, ∑ b, ∑ j, F a b j = ∑ j, ∑ a, ∑ b, F a b j := fun F => by
        trans ∑ a, ∑ j, ∑ b, F a b j
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hpull]
      let eSplit : Fin (k + 2) ⊕ Fin (k + 1) ≃ Fin (2 * k + 3) :=
        { toFun := Sum.elim (fun p => ⟨2 * p.val, by omega⟩) (fun p => ⟨2 * p.val + 1, by omega⟩)
          invFun := fun j =>
            if h : j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩
            else Sum.inr ⟨j.val / 2, by omega⟩
          left_inv := fun x => by
            rcases x with p | p
            · dsimp only [Sum.elim_inl]
              split_ifs with h
              · congr 1; exact Fin.ext (by dsimp; omega)
              · exfalso; exact h (by omega)
            · dsimp only [Sum.elim_inr]
              split_ifs with h
              · exfalso; omega
              · congr 1; exact Fin.ext (by dsimp; omega)
          right_inv := fun j => by
            dsimp only
            split_ifs with h
            · exact Fin.ext (by dsimp; omega)
            · exact Fin.ext (by dsimp; omega) }
      rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_sum_type]
      dsimp only [eSplit, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
      have hodd : ∑ p : Fin (k + 1), ∑ a : Fin 3, ∑ b : Fin 3, pairSign a b • algToIn (bcovOdd A) 3
            (closedJet A {a, b} k *
              matStr A (matPowMul A (2 * p.val + 1)
                (matMul A (derivA A b) (matPowMul A (2 * k + 2 - (2 * p.val + 1)) (derivA A a))))) = 0 := by
        rw [← pairTerm_odd_sum_zero A k]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        have hsub : 2 * k + 2 - (2 * p.val + 1) = 2 * (k - p.val) + 1 := by omega
        rw [hsub]
      rw [hodd, add_zero]
      rw [← Finset.sum_neg_distrib]
      let rev : Fin (k + 2) ≃ Fin (k + 2) :=
        { toFun := fun p => ⟨k + 1 - p.val, by omega⟩
          invFun := fun p => ⟨k + 1 - p.val, by omega⟩
          left_inv := fun p => Fin.ext (by dsimp; omega)
          right_inv := fun p => Fin.ext (by dsimp; omega) }
      rw [← Fintype.sum_equiv rev _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold pairTerm pairTrace
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [rev, Equiv.coe_fn_mk]
      have h1 : 2 * k + 2 - 2 * (k + 1 - p.val) = 2 * p.val := by omega
      rw [pairSign_swap a b, Finset.pair_comm b a, neg_smul, h1]
    rw [hexpand, smul_neg, neg_smul, neg_neg, show 2 * (k + 1) + 2 = 2 * k + 4 by omega]
  have hh : hcsDerivIn A (disk1R2 A k) =
      -((Nat.factorial (k + 2) : ℂ) / (Nat.factorial (2 * k + 4) : ℂ)) •
        ∑ p : Fin (k + 2), pairTerm A k p.val := by
    unfold disk1R2
    rw [map_smul, map_sum]
    have hper_s : ∀ s : Fin (k + 1),
        hcsDerivIn A (((k + 1 - s.val : ℕ) : ℂ) •
          ∑ a : Fin 3, ∑ b : Fin 3, pairSign a b • algToIn (bcovOdd A) 3
            (closedJet A {a, b} k *
              matStr A (matPowMul A (2 * (k - s.val) + 1)
                (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b)))))) =
        ((k + 1 - s.val : ℕ) : ℂ) • pairTerm A k s.val := by
      intro s
      rw [map_smul, map_sum]
      congr 1
      unfold pairTerm pairTrace
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : pairSign a b = 0
      · simp [hab]
      · have hcard := card_pair_of_pairSign_ne_zero hab
        rw [map_smul, hcsDerivIn_algToIn, hcsDerivAlg_mul, hcsDerivAlg_closed, zero_mul, zero_add,
          reflect_closedJet, hcard]
        simp only [show (-1 : ℂ) ^ 2 = 1 by norm_num, one_smul, hcsDerivAlg_matStr]
        congr 3
        rw [matDeltaCS_matPowMul_odd, matDeltaCS_matMul A (derivA_homog A a),
          matDeltaCS_derivA, matDeltaCS_matPowMul_even, matDeltaCS_derivA]
        simp only [↓reduceIte, neg_one_smul]
        have hinner :
            matMul A (-matMul A (derivA A a) (fieldA A) - matMul A (fieldA A) (derivA A a))
                (matPowMul A (2 * s.val) (derivA A b)) +
              -matMul A (derivA A a) (matPowMul A (2 * s.val)
                (-matMul A (derivA A b) (fieldA A) - matMul A (fieldA A) (derivA A b))) =
            -matMul A (fieldA A) (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))) +
              matMul A (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))) (fieldA A) := by
          rw [matMul_sub_left, matMul_neg_left, matMul_assoc, matMul_assoc,
            matPowMul_sub_right, matPowMul_neg, matMul_sub_right, matMul_neg_right,
            matMul_assoc A (derivA A a), matMul_matPowMul_right, matPowMul_fieldA_shift]
          have hshift1 : matMul A (fieldA A) (matPowMul A (2 * s.val) (derivA A b)) =
              matPowMul A (2 * s.val + 1) (derivA A b) := rfl
          rw [hshift1]
          abel
        rw [hinner, matPowMul_add_right, matPowMul_neg, matPowMul_fieldA_shift]
        have hcancel :
            -matPowMul A (2 * (k - s.val) + 2)
                (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))) -
              (-matPowMul A (2 * (k - s.val) + 2)
                  (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))) +
                matPowMul A (2 * (k - s.val) + 1)
                  (matMul A (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))) (fieldA A))) =
            -matPowMul A (2 * (k - s.val) + 1)
              (matMul A (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))) (fieldA A)) := by
          abel
        rw [hcancel, matStr_neg]
        have hf_hom : MatHomog A false
            (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))) := by
          simpa using matMul_homog A (derivA_homog A a) (matPowMul_homog_even A (derivA_homog A b) s.val)
        rw [matStr_cycle_matPowMul_odd A (k - s.val) hf_hom]
        simp only [Bool.false_eq_true, ↓reduceIte, neg_one_smul, neg_neg]
        congr 2; omega
    simp_rw [hper_s]
    have hreweight :
        (2 : ℂ) • ∑ s : Fin (k + 1), ((k + 1 - s.val : ℕ) : ℂ) • pairTerm A k s.val =
          ((k + 1 : ℕ) : ℂ) • ∑ p : Fin (k + 2), pairTerm A k p.val := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, smul_add]
      have hmid :
          (2 : ℂ) • ∑ s : Fin k, ((k - s.val : ℕ) : ℂ) • pairTerm A k (s.val + 1) =
            ((k + 1 : ℕ) : ℂ) • ∑ s : Fin k, pairTerm A k (s.val + 1) := by
        let rev : Fin k ≃ Fin k :=
          { toFun := fun s => ⟨k - 1 - s.val, by omega⟩
            invFun := fun s => ⟨k - 1 - s.val, by omega⟩
            left_inv := fun s => Fin.ext (by dsimp; omega)
            right_inv := fun s => Fin.ext (by dsimp; omega) }
        have hswap : ∑ s : Fin k, ((k - s.val : ℕ) : ℂ) • pairTerm A k (s.val + 1) =
            ∑ s : Fin k, ((s.val + 1 : ℕ) : ℂ) • pairTerm A k (s.val + 1) := by
          conv_lhs => rw [← Fintype.sum_equiv rev _ _ (fun _ => rfl)]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [rev, Equiv.coe_fn_mk]
          have h1 : k - (k - 1 - s.val) = s.val + 1 := by omega
          have h2 : (k - 1 - s.val) + 1 = k + 1 - (s.val + 1) := by omega
          rw [h1, h2, pairTerm_rev A k (s.val + 1) (by omega)]
        rw [two_smul]
        nth_rw 2 [hswap]
        rw [← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← add_smul]
        congr 1
        have hadd : (k - s.val) + (s.val + 1) = k + 1 := by omega
        exact_mod_cast hadd
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hlast : pairTerm A k (k + 1) = pairTerm A k 0 := by
        have := pairTerm_rev A k 0 (by omega); simpa using this
      rw [hlast, hmid]
      simp only [smul_add, smul_smul]
      rw [show (2 : ℂ) * ((k + 1 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) + ((k + 1 : ℕ) : ℂ) by ring,
        add_smul]
      abel
    have hhalf : ∑ s : Fin (k + 1), ((k + 1 - s.val : ℕ) : ℂ) • pairTerm A k s.val =
        (((k + 1 : ℕ) : ℂ) / 2) • ∑ p : Fin (k + 2), pairTerm A k p.val := by
      have h := congrArg ((2 : ℂ)⁻¹ • ·) hreweight
      simp only [smul_smul] at h
      rw [show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul] at h
      rw [h]
      congr 1; ring
    rw [hhalf, smul_smul, neg_mul, neg_smul, neg_smul]
    congr 1; congr 1
    have hfac1 : (Nat.factorial (k + 2) : ℂ) =
        ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hfac2 : (Nat.factorial (2 * k + 4) : ℂ) =
        (2 * ((k + 2 : ℕ) : ℂ)) * (Nat.factorial (2 * k + 3) : ℂ) := by
      rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hnz : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac1, hfac2]
    field_simp [hnz]
  rw [ht, hh, neg_smul, add_neg_cancel]

/-- The supertrace of three derivatives of `A` with powers of `A` between them. -/
private def tripleTrace (u v w : ℕ) (a b c : Fin 3) : Alg (bcovOdd A) 3 :=
  matStr A (matPowMul A u
    (matMul A (derivA A a)
      (matPowMul A v
        (matMul A (derivA A b)
          (matPowMul A w (derivA A c))))))

/-- The antisymmetric combination of these supertraces. -/
private def tripleTerm (k u v w : ℕ) : In (bcovOdd A) 3 :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c •
    algToIn (bcovOdd A) 3 (closedJet A Finset.univ k * tripleTrace A u v w a b c)

private theorem leviCivita_cycle (a b c : Fin 3) : leviCivita b c a = leviCivita a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]

private theorem leviCivita_swap_bc (a b c : Fin 3) : leviCivita a c b = -leviCivita a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]

private theorem leviCivita_swap_ac (a b c : Fin 3) : leviCivita c b a = -leviCivita a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita]

/-- The combination is cyclic if the number of factors is odd. -/
private theorem tripleTerm_cycle (k u v w : ℕ) (heven : Even (u + v + w)) :
    tripleTerm A k u v w = tripleTerm A k v w u := by
  unfold tripleTerm tripleTrace
  have hsum_rot : ∀ F : Fin 3 → Fin 3 → Fin 3 → In (bcovOdd A) 3,
      ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ b, ∑ c, F c a b := fun F => by
    rw [Finset.sum_comm]
    trans ∑ b, ∑ c, ∑ a, F a b c
    · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    · rw [Finset.sum_comm]
  rw [hsum_rot]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [leviCivita_cycle c a b]
  congr 3
  rw [← matMul_matPowMul_right]
  have h1 := matPowMul_homog A (derivA_homog A c) u
  have h2 := matPowMul_homog A (matMul_homog A (derivA_homog A a)
    (matPowMul_homog A (derivA_homog A b) w)) v
  rw [matStr_comm A h1 h2]
  have hsign : ((decide (u % 2 = 1) != true) = true ∧
      (decide (v % 2 = 1) != (true != (decide (w % 2 = 1) != true))) = true) ↔ False := by
    obtain ⟨q, hq⟩ := heven
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;>
      rcases Nat.mod_two_eq_zero_or_one w with hw | hw <;>
      simp [hu, hv, hw] <;> omega
  rw [ite_eq_right (hsign.mp), one_smul, matMul_matPowMul_right, matMul_assoc,
    matMul_matPowMul_right]

private abbrev DiskTriples (n : ℕ) :=
  {q : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) // q.1.val + q.2.1.val + q.2.2.val = n}

private def rotDiskTriples (n : ℕ) : DiskTriples n ≃ DiskTriples n where
  toFun p := ⟨(p.val.2.1, p.val.2.2, p.val.1), by have := p.prop; dsimp only; omega⟩
  invFun p := ⟨(p.val.2.2, p.val.1, p.val.2.1), by have := p.prop; dsimp only; omega⟩
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl

private def tripleEvenSum (k : ℕ) : In (bcovOdd A) 3 :=
  ∑ p : DiskTriples (k + 1),
    tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val)

private theorem hcsDerivIn_disk1R3_eq (k : ℕ) :
    hcsDerivIn A (disk1R3 A k) =
      -(((Nat.factorial (k + 1) : ℂ) / (3 * (Nat.factorial (2 * k + 4) : ℂ)))) •
        tripleEvenSum A k := by
  unfold disk1R3
  rw [map_smul, map_sum]
  have hper_p : ∀ p : DiskTriples k,
      hcsDerivIn A (((p.val.2.2.val + 1 : ℕ) : ℂ) •
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c •
          algToIn (bcovOdd A) 3 (closedJet A Finset.univ k *
            matStr A (matPowMul A (2 * p.val.1.val)
              (matMul A (derivA A a)
                (matPowMul A (2 * p.val.2.1.val)
                  (matMul A (derivA A b)
                    (matPowMul A (2 * p.val.2.2.val + 1) (derivA A c)))))))) =
      -(((p.val.2.2.val + 1 : ℕ) : ℂ) •
        tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * (p.val.2.2.val + 1))) := by
    intro p
    rw [map_smul, map_sum, ← smul_neg]
    congr 1
    unfold tripleTerm tripleTrace
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, ← smul_neg, hcsDerivIn_algToIn, hcsDerivAlg_mul, hcsDerivAlg_closed,
      zero_mul, zero_add, reflect_closedJet, Finset.card_univ, Fintype.card_fin]
    simp only [show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_smul, neg_mul, map_neg,
      hcsDerivAlg_matStr]
    congr 3
    set u := p.val.1.val
    set v := p.val.2.1.val
    set w := p.val.2.2.val
    set Xc := matPowMul A (2 * w + 1) (derivA A c)
    set Yb := matPowMul A (2 * v) (matMul A (derivA A b) Xc)
    have hΔXc : matDeltaCS A Xc = matPowMul A (2 * w + 1) (matMul A (derivA A c) (fieldA A)) := by
      dsimp only [Xc]
      rw [matDeltaCS_matPowMul_odd, matDeltaCS_derivA, matPowMul_sub_right, matPowMul_neg,
        matPowMul_fieldA_shift]
      abel
    have hΔYb : matDeltaCS A Yb =
        matPowMul A (2 * v)
          (-matMul A (derivA A b) (matMul A (fieldA A) Xc) -
            matMul A (fieldA A) (matMul A (derivA A b) Xc) -
            matMul A (derivA A b) (matPowMul A (2 * w + 1) (matMul A (derivA A c) (fieldA A)))) := by
      dsimp only [Yb]
      rw [matDeltaCS_matPowMul_even, matDeltaCS_matMul A (derivA_homog A b),
        matDeltaCS_derivA, hΔXc]
      simp only [↓reduceIte, neg_one_smul]
      congr 1
      rw [matMul_sub_left, matMul_neg_left, matMul_assoc, matMul_assoc]
      abel
    rw [matDeltaCS_matPowMul_even, matDeltaCS_matMul A (derivA_homog A a),
      matDeltaCS_derivA, hΔYb]
    simp only [↓reduceIte, neg_one_smul]
    have hmid :
        matMul A (-matMul A (derivA A a) (fieldA A) - matMul A (fieldA A) (derivA A a)) Yb +
          -matMul A (derivA A a)
            (matPowMul A (2 * v)
              (-matMul A (derivA A b) (matMul A (fieldA A) Xc) -
                matMul A (fieldA A) (matMul A (derivA A b) Xc) -
                matMul A (derivA A b) (matPowMul A (2 * w + 1) (matMul A (derivA A c) (fieldA A))))) =
        -matMul A (fieldA A) (matMul A (derivA A a) Yb) +
          matMul A (derivA A a) (matPowMul A (2 * v)
            (matMul A (derivA A b) (matPowMul A (2 * w + 2) (derivA A c)))) +
          matMul A (matMul A (derivA A a) Yb) (fieldA A) := by
      rw [matMul_sub_left, matMul_neg_left, matMul_assoc, matMul_assoc,
        matPowMul_sub_right, matPowMul_sub_right, matPowMul_neg,
        matMul_sub_right, matMul_sub_right, matMul_neg_right, matPowMul_fieldA_shift]
      have h1 : matMul A (fieldA A) Yb =
          matPowMul A (2 * v + 1) (matMul A (derivA A b) Xc) := rfl
      have h2 : matMul A (fieldA A) Xc = matPowMul A (2 * w + 2) (derivA A c) := rfl
      have h3 : matMul A (derivA A a) (matPowMul A (2 * v)
            (matMul A (derivA A b) (matPowMul A (2 * w + 1) (matMul A (derivA A c) (fieldA A))))) =
          matMul A (matMul A (derivA A a) Yb) (fieldA A) := by
        dsimp only [Yb, Xc]
        rw [matMul_assoc, matMul_matPowMul_right, matMul_assoc, matMul_matPowMul_right]
      rw [h1, h2, h3]
      abel
    rw [hmid, matPowMul_add_right, matPowMul_add_right, matPowMul_neg,
      matStr_add, matStr_add, matStr_neg, matPowMul_fieldA_shift]
    have hYb_hom : MatHomog A true Yb := by
      dsimp only [Yb, Xc]
      have hXc : MatHomog A false (matPowMul A (2 * w + 1) (derivA A c)) := by
        simpa using matPowMul_homog_odd A (derivA_homog A c) w
      have hb : MatHomog A true (matMul A (derivA A b) (matPowMul A (2 * w + 1) (derivA A c))) := by
        simpa using matMul_homog A (derivA_homog A b) hXc
      exact matPowMul_homog_even A hb v
    have haY_hom : MatHomog A false (matMul A (derivA A a) Yb) := by
      simpa using matMul_homog A (derivA_homog A a) hYb_hom
    rw [matStr_cycle_matPowMul_even A u haY_hom]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [show 2 * (w + 1) = 2 * w + 2 by omega, neg_add_cancel_comm]
  simp_rw [hper_p, Finset.sum_neg_distrib, smul_neg, neg_smul]
  congr 1
  have hreindex :
      ∑ p : DiskTriples k, ((p.val.2.2.val + 1 : ℕ) : ℂ) •
        tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * (p.val.2.2.val + 1)) =
      ∑ p : DiskTriples (k + 1), (p.val.2.2.val : ℂ) •
        tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) := by
    let sPos : Finset (DiskTriples (k + 1)) := Finset.univ.filter fun p => 0 < p.val.2.2.val
    have hsub : ∑ p : DiskTriples (k + 1), (p.val.2.2.val : ℂ) •
          tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) =
        ∑ p ∈ sPos, (p.val.2.2.val : ℂ) •
          tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun p _ hp => ?_
      simp only [sPos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
        Nat.le_zero] at hp
      simp [hp]
    rw [hsub]
    refine Finset.sum_bij
      (fun p _ => ⟨(⟨p.val.1.val, by omega⟩, ⟨p.val.2.1.val, by omega⟩,
        ⟨p.val.2.2.val + 1, by omega⟩), by have := p.prop; dsimp; omega⟩)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun p₁ _ p₂ _ h => by
        apply Subtype.ext
        have h1 : p₁.val.1.val = p₂.val.1.val := congrArg (fun x => x.val.1.val) h
        have h2 : p₁.val.2.1.val = p₂.val.2.1.val := congrArg (fun x => x.val.2.1.val) h
        have h3 : p₁.val.2.2.val + 1 = p₂.val.2.2.val + 1 := congrArg (fun x => x.val.2.2.val) h
        exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext (by omega))))
      (fun q hq => by
        have hpos : 0 < q.val.2.2.val := (Finset.mem_filter.mp hq).2
        have hqsum := q.prop
        refine ⟨⟨(⟨q.val.1.val, by omega⟩, ⟨q.val.2.1.val, by omega⟩,
          ⟨q.val.2.2.val - 1, by omega⟩), by dsimp; omega⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext
        exact Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))))
      (fun p _ => by simp)
  have havg :
      (3 : ℂ) • ∑ p : DiskTriples (k + 1), (p.val.2.2.val : ℂ) •
        tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) =
      ((k + 1 : ℕ) : ℂ) • tripleEvenSum A k := by
    have hrot1 : ∑ p : DiskTriples (k + 1), (p.val.2.2.val : ℂ) •
          tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) =
        ∑ p : DiskTriples (k + 1), (p.val.1.val : ℂ) •
          tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) := by
      conv_lhs => rw [← Fintype.sum_equiv (rotDiskTriples (k + 1)) _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [rotDiskTriples, Equiv.coe_fn_mk]
      congr 1
      exact (tripleTerm_cycle A k _ _ _ ⟨p.val.1.val + p.val.2.1.val + p.val.2.2.val, by omega⟩).symm
    have hrot2 : ∑ p : DiskTriples (k + 1), (p.val.2.2.val : ℂ) •
          tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) =
        ∑ p : DiskTriples (k + 1), (p.val.2.1.val : ℂ) •
          tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) := by
      rw [hrot1]
      conv_lhs => rw [← Fintype.sum_equiv (rotDiskTriples (k + 1)) _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [rotDiskTriples, Equiv.coe_fn_mk]
      congr 1
      exact (tripleTerm_cycle A k _ _ _ ⟨p.val.1.val + p.val.2.1.val + p.val.2.2.val, by omega⟩).symm
    set Z := ∑ p : DiskTriples (k + 1), (p.val.2.2.val : ℂ) •
      tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val)
    have h3 : (3 : ℂ) • Z = Z + Z + Z := by
      rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [h3]
    nth_rw 1 [hrot1]
    nth_rw 2 [hrot2]
    dsimp only [Z, tripleEvenSum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← add_smul, ← add_smul]
    congr 1
    have hp : p.val.1.val + p.val.2.1.val + p.val.2.2.val = k + 1 := p.prop
    have hp' : (p.val.1.val : ℂ) + (p.val.2.1.val : ℂ) + (p.val.2.2.val : ℂ) = ((k + 1 : ℕ) : ℂ) := by
      exact_mod_cast hp
    linear_combination hp'
  have hthird : ∑ p : DiskTriples (k + 1), (p.val.2.2.val : ℂ) •
        tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) =
      (((k + 1 : ℕ) : ℂ) / 3) • tripleEvenSum A k := by
    have h := congrArg ((3 : ℂ)⁻¹ • ·) havg
    simp only [smul_smul] at h
    rw [show (3 : ℂ)⁻¹ * 3 = 1 by norm_num, one_smul] at h
    rw [h]; congr 1; ring
  rw [hreindex, hthird, smul_smul]
  congr 1
  have hfac : (Nat.factorial (k + 1) : ℂ) = ((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac]; ring

private theorem tDiv_disk1R2_per_s (k : ℕ) (s : Fin (k + 2)) :
    tDivIn A (((k + 2 - s.val : ℕ) : ℂ) •
      ∑ a : Fin 3, ∑ b : Fin 3, pairSign a b • algToIn (bcovOdd A) 3
        (closedJet A {a, b} (k + 1) *
          matStr A (matPowMul A (2 * (k + 1 - s.val) + 1)
            (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b)))))) =
    -(((k + 2 - s.val : ℕ) : ℂ) •
      ((∑ j : Fin (2 * (k + 1 - s.val) + 1),
          tripleTerm A k (2 * (k + 1 - s.val) - j.val) (2 * s.val) j.val) -
       (∑ j : Fin (2 * s.val),
          tripleTerm A k (2 * (k + 1 - s.val) + 1) j.val (2 * s.val - 1 - j.val)))) := by
  rw [map_smul, map_sum, ← smul_neg]
  congr 1
  have hper_ab : ∀ a b : Fin 3,
      tDivIn A (pairSign a b • algToIn (bcovOdd A) 3
        (closedJet A {a, b} (k + 1) *
          matStr A (matPowMul A (2 * (k + 1 - s.val) + 1)
            (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b)))))) =
      -∑ c : Fin 3, leviCivita a b c • algToIn (bcovOdd A) 3
        (closedJet A Finset.univ k *
          matStr A (matDeriv A c (matPowMul A (2 * (k + 1 - s.val) + 1)
            (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b)))))) := by
    intro a b
    rw [map_smul, tDivIn_algToIn]
    have htd : tDivAlg A (closedJet A {a, b} (k + 1) *
          matStr A (matPowMul A (2 * (k + 1 - s.val) + 1)
            (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))))) =
        ∑ c : Fin 3, insertSign c {a, b} •
          ((derivatives (bcovOdd A) 3).D c (closedJet A (insert c {a, b}) k) *
            matStr A (matPowMul A (2 * (k + 1 - s.val) + 1)
              (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))))) := by
      change (tDivDeriv A).toAlg _ = _
      rw [(tDivDeriv A).toAlg_mul]
      have hop : (tDivDeriv A).toAlg (matStr A (matPowMul A (2 * (k + 1 - s.val) + 1)
          (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))))) = 0 :=
        tDivAlg_matStr_zero A (tDivAlg_matPowMul_zero A _
          (tDivAlg_matMul_zero A (tDivAlg_derivA A a)
            (tDivAlg_matPowMul_zero A _ (tDivAlg_derivA A b))))
      have hcl : (tDivDeriv A).toAlg (closedJet A {a, b} (k + 1)) =
          ∑ c : Fin 3, insertSign c {a, b} •
            (derivatives (bcovOdd A) 3).D c (closedJet A (insert c {a, b}) k) := by
        change tDivAlg A (jet (bcovOdd A) (.closed {a, b} (k + 1)) 0) = _
        exact tDivAlg_closed_succ A {a, b} k
      rw [hop, mul_zero, add_zero, hcl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by rw [smul_mul_assoc]
    rw [htd, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, smul_smul, pairSign_mul_insertSign, algToIn_deriv_mul, matDeriv_matStr,
      smul_neg]
    by_cases hlc : leviCivita a b c = 0
    · simp [hlc]
    · have huniv : insert c ({a, b} : Finset (Fin 3)) = Finset.univ := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          simp [leviCivita] at hlc ⊢ <;> decide
      rw [huniv]
  simp_rw [map_sum, hper_ab, Finset.sum_neg_distrib]
  congr 1
  set r := k + 1 - s.val
  have hexp : ∀ a b c : Fin 3,
      matStr A (matDeriv A c (matPowMul A (2 * r + 1)
        (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))))) =
      (∑ j : Fin (2 * r + 1), matStr A (matPowMul A j.val
        (matMul A (derivA A c)
          (matPowMul A (2 * r - j.val)
            (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))))))) +
      matStr A (matPowMul A (2 * r + 1)
        (matMul A (matDeriv A c (derivA A a)) (matPowMul A (2 * s.val) (derivA A b)))) +
      (∑ j : Fin (2 * s.val), matStr A (matPowMul A (2 * r + 1)
        (matMul A (derivA A a)
          (matPowMul A j.val
            (matMul A (derivA A c)
              (matPowMul A (2 * s.val - 1 - j.val) (derivA A b))))))) +
      matStr A (matPowMul A (2 * r + 1)
        (matMul A (derivA A a) (matPowMul A (2 * s.val) (matDeriv A c (derivA A b))))) := by
    intro a b c
    rw [matDeriv_matPowMul, matDeriv_matMul, matDeriv_matPowMul,
      matMul_add_right, matPowMul_add_right, matPowMul_add_right,
      matMul_sum_right, matPowMul_sum_right, matStr_add, matStr_add, matStr_add,
      matStr_sum, matStr_sum]
    have hsub : 2 * r + 1 - 1 = 2 * r := by omega
    simp only [hsub]
    abel
  simp_rw [hexp, mul_add, map_add, smul_add, Finset.sum_add_distrib]
  have hsymm_ca : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c •
        algToIn (bcovOdd A) 3 (closedJet A Finset.univ k *
          matStr A (matPowMul A (2 * r + 1)
            (matMul A (matDeriv A c (derivA A a)) (matPowMul A (2 * s.val) (derivA A b))))) = 0 := by
    set T := ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c •
        algToIn (bcovOdd A) 3 (closedJet A Finset.univ k *
          matStr A (matPowMul A (2 * r + 1)
            (matMul A (matDeriv A c (derivA A a)) (matPowMul A (2 * s.val) (derivA A b)))))
    have hneg : T = -T := by
      dsimp only [T]
      have hswap_ac : ∀ F : Fin 3 → Fin 3 → Fin 3 → In (bcovOdd A) 3,
          ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ b, ∑ c, F c b a := fun F => by
        trans ∑ a, ∑ c, ∑ b, F a b c
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      conv_lhs => rw [hswap_ac]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcomm : matDeriv A a (derivA A c) = matDeriv A c (derivA A a) := by
        funext d; exact derivatives_commute (bcovOdd A) a c (openJet A d)
      rw [leviCivita_swap_ac, neg_smul, hcomm]
    have h2 : (2 : ℂ) • T = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsymm_cb : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c •
        algToIn (bcovOdd A) 3 (closedJet A Finset.univ k *
          matStr A (matPowMul A (2 * r + 1)
            (matMul A (derivA A a) (matPowMul A (2 * s.val) (matDeriv A c (derivA A b)))))) = 0 := by
    set T := ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c •
        algToIn (bcovOdd A) 3 (closedJet A Finset.univ k *
          matStr A (matPowMul A (2 * r + 1)
            (matMul A (derivA A a) (matPowMul A (2 * s.val) (matDeriv A c (derivA A b))))))
    have hneg : T = -T := by
      dsimp only [T]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcomm : matDeriv A b (derivA A c) = matDeriv A c (derivA A b) := by
        funext d; exact derivatives_commute (bcovOdd A) b c (openJet A d)
      rw [leviCivita_swap_bc a b c, neg_smul, hcomm]
    have h2 : (2 : ℂ) • T = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hsymm_ca, hsymm_cb, add_zero, add_zero]
  have h1 : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c • algToIn (bcovOdd A) 3
        (closedJet A Finset.univ k * ∑ j : Fin (2 * r + 1),
          tripleTrace A j.val (2 * r - j.val) (2 * s.val) c a b) =
      ∑ j : Fin (2 * r + 1), tripleTerm A k (2 * r - j.val) (2 * s.val) j.val := by
    simp_rw [Finset.mul_sum, map_sum, Finset.smul_sum]
    have hpull : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin (2 * r + 1) → In (bcovOdd A) 3,
        ∑ a, ∑ b, ∑ c, ∑ j, F a b c j = ∑ j, ∑ a, ∑ b, ∑ c, F a b c j := fun F => by
      trans ∑ a, ∑ b, ∑ j, ∑ c, F a b c j
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      · trans ∑ a, ∑ j, ∑ b, ∑ c, F a b c j
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · exact Finset.sum_comm
    rw [hpull]
    refine Finset.sum_congr rfl fun j _ => ?_
    have htr : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c •
          algToIn (bcovOdd A) 3 (closedJet A Finset.univ k *
            tripleTrace A j.val (2 * r - j.val) (2 * s.val) c a b) =
        tripleTerm A k j.val (2 * r - j.val) (2 * s.val) := by
      unfold tripleTerm
      have hrot : ∀ F : Fin 3 → Fin 3 → Fin 3 → In (bcovOdd A) 3,
          ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := fun F => by
        trans ∑ a, ∑ c, ∑ b, F a b c
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hrot]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by rw [leviCivita_cycle c a b]
    rw [htr]
    exact tripleTerm_cycle A k j.val (2 * r - j.val) (2 * s.val) ⟨k + 1, by omega⟩
  have h2 : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c • algToIn (bcovOdd A) 3
        (closedJet A Finset.univ k * ∑ j : Fin (2 * s.val),
          tripleTrace A (2 * r + 1) j.val (2 * s.val - 1 - j.val) a c b) =
      -∑ j : Fin (2 * s.val), tripleTerm A k (2 * r + 1) j.val (2 * s.val - 1 - j.val) := by
    simp_rw [Finset.mul_sum, map_sum, Finset.smul_sum]
    have hpull : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin (2 * s.val) → In (bcovOdd A) 3,
        ∑ a, ∑ b, ∑ c, ∑ j, F a b c j = ∑ j, ∑ a, ∑ b, ∑ c, F a b c j := fun F => by
      trans ∑ a, ∑ b, ∑ j, ∑ c, F a b c j
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      · trans ∑ a, ∑ j, ∑ b, ∑ c, F a b c j
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · exact Finset.sum_comm
    rw [hpull, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold tripleTerm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => by rw [leviCivita_swap_bc a b c, neg_smul]
  change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c • algToIn (bcovOdd A) 3
        (closedJet A Finset.univ k * ∑ j : Fin (2 * r + 1),
          tripleTrace A j.val (2 * r - j.val) (2 * s.val) c a b)) +
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita a b c • algToIn (bcovOdd A) 3
        (closedJet A Finset.univ k * ∑ j : Fin (2 * s.val),
          tripleTrace A (2 * r + 1) j.val (2 * s.val - 1 - j.val) a c b)) = _
  rw [h1, h2, sub_eq_add_neg]

private theorem tDiv_disk1R2_split1 (k : ℕ) :
    ∑ s : Fin (k + 2), ((k + 2 - s.val : ℕ) : ℂ) •
      ∑ j : Fin (2 * (k + 1 - s.val) + 1),
        tripleTerm A k (2 * (k + 1 - s.val) - j.val) (2 * s.val) j.val =
    (∑ p : DiskTriples (k + 1), ((k + 2 - p.val.2.1.val : ℕ) : ℂ) •
      tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val)) +
    (∑ p : DiskTriples k, ((k + 2 - p.val.2.2.val : ℕ) : ℂ) •
      tripleTerm A k (2 * p.val.1.val + 1) (2 * p.val.2.1.val + 1) (2 * p.val.2.2.val)) := by
  have hper : ∀ s : Fin (k + 2),
      ∑ j : Fin (2 * (k + 1 - s.val) + 1),
          tripleTerm A k (2 * (k + 1 - s.val) - j.val) (2 * s.val) j.val =
      (∑ u : Fin (k + 1 - s.val + 1),
          tripleTerm A k (2 * (k + 1 - s.val - u.val)) (2 * s.val) (2 * u.val)) +
      (∑ u : Fin (k + 1 - s.val),
          tripleTerm A k (2 * u.val + 1) (2 * (k - s.val - u.val) + 1) (2 * s.val)) := by
    intro s
    set m := k + 1 - s.val
    let eJ : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) :=
      { toFun := Sum.elim (fun u => ⟨2 * u.val, by omega⟩) (fun u => ⟨2 * u.val + 1, by omega⟩)
        invFun := fun j =>
          if h : j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩
          else Sum.inr ⟨j.val / 2, by omega⟩
        left_inv := fun x => by
          rcases x with u | u
          · dsimp only [Sum.elim_inl]
            split_ifs with h
            · congr 1; exact Fin.ext (by dsimp; omega)
            · exfalso; exact h (by omega)
          · dsimp only [Sum.elim_inr]
            split_ifs with h
            · exfalso; omega
            · congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun j => by
          dsimp only; split_ifs with h
          · exact Fin.ext (by dsimp; omega)
          · exact Fin.ext (by dsimp; omega) }
    rw [← Fintype.sum_equiv eJ _ _ (fun _ => rfl), Fintype.sum_sum_type]
    dsimp only [eJ, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun u _ => by
        have hsub : 2 * m - 2 * u.val = 2 * (m - u.val) := by omega
        rw [hsub]
    · refine Finset.sum_congr rfl fun u _ => ?_
      have hcyc2 := tripleTerm_cycle A k (2 * m - (2 * u.val + 1)) (2 * s.val) (2 * u.val + 1)
        ⟨k + 1, by omega⟩
      rw [hcyc2, tripleTerm_cycle A k (2 * s.val) (2 * u.val + 1) (2 * m - (2 * u.val + 1))
        ⟨k + 1, by omega⟩]
      have hsub : 2 * m - (2 * u.val + 1) = 2 * (k - s.val - u.val) + 1 := by omega
      rw [hsub]
  simp_rw [hper, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Fintype.sum_sigma']
    refine Finset.sum_bij
      (fun x _ => ⟨(⟨k + 1 - x.1.val - x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩, x.1,
        ⟨x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩),
        by have := x.1.isLt; have := x.2.isLt; dsimp only; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by
        have hs : x₁.1 = x₂.1 := congrArg (fun q => q.val.2.1) h
        have hu : x₁.2.val = x₂.2.val := congrArg (fun q => q.val.2.2.val) h
        cases x₁; cases x₂; dsimp only at hs hu; subst hs; congr 1; exact Fin.ext hu)
      (fun p _ => by
        have hp := p.prop
        refine ⟨⟨p.val.2.1, ⟨p.val.2.2.val, by omega⟩⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext
        exact Prod.ext (Fin.ext (by dsimp only; omega))
          (Prod.ext rfl (Fin.ext rfl)))
      (fun _ _ => rfl)
  · rw [← Fintype.sum_sigma']
    refine Finset.sum_bij
      (fun x _ => ⟨(⟨x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩,
        ⟨k - x.1.val - x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩,
        ⟨x.1.val, by have := x.1.isLt; have := x.2.isLt; omega⟩),
        by have := x.1.isLt; have := x.2.isLt; dsimp only; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by
        have hs : x₁.1.val = x₂.1.val := congrArg (fun q => q.val.2.2.val) h
        have hu : x₁.2.val = x₂.2.val := congrArg (fun q => q.val.1.val) h
        have hs' : x₁.1 = x₂.1 := Fin.ext hs
        cases x₁; cases x₂; dsimp only at hs' hu; subst hs'; congr 1; exact Fin.ext hu)
      (fun p _ => by
        have hp := p.prop
        refine ⟨⟨⟨p.val.2.2.val, by omega⟩, ⟨p.val.1.val, by dsimp only; omega⟩⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext
        exact Prod.ext (Fin.ext rfl)
          (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)))
      (fun _ _ => rfl)

private theorem tDiv_disk1R2_split2 (k : ℕ) :
    ∑ s : Fin (k + 2), ((k + 2 - s.val : ℕ) : ℂ) •
      ∑ j : Fin (2 * s.val),
        tripleTerm A k (2 * (k + 1 - s.val) + 1) j.val (2 * s.val - 1 - j.val) =
    ∑ p : DiskTriples k,
      (((k + 2 - (p.val.1.val + p.val.2.2.val + 1) : ℕ) : ℂ) +
        ((k + 2 - (p.val.2.1.val + p.val.2.2.val + 1) : ℕ) : ℂ)) •
      tripleTerm A k (2 * p.val.1.val + 1) (2 * p.val.2.1.val + 1) (2 * p.val.2.2.val) := by
  have hper : ∀ s : Fin (k + 2),
      ∑ j : Fin (2 * s.val),
          tripleTerm A k (2 * (k + 1 - s.val) + 1) j.val (2 * s.val - 1 - j.val) =
      (∑ w : Fin s.val,
          tripleTerm A k (2 * (s.val - 1 - w.val) + 1) (2 * (k + 1 - s.val) + 1) (2 * w.val)) +
      (∑ v : Fin s.val,
          tripleTerm A k (2 * (k + 1 - s.val) + 1) (2 * v.val + 1) (2 * (s.val - 1 - v.val))) := by
    intro s
    let eJ : Fin s.val ⊕ Fin s.val ≃ Fin (2 * s.val) :=
      { toFun := Sum.elim (fun w => ⟨2 * w.val, by omega⟩) (fun v => ⟨2 * v.val + 1, by omega⟩)
        invFun := fun j =>
          if h : j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩
          else Sum.inr ⟨j.val / 2, by omega⟩
        left_inv := fun x => by
          rcases x with w | v
          · dsimp only [Sum.elim_inl]
            split_ifs with h
            · congr 1; exact Fin.ext (by dsimp; omega)
            · exfalso; exact h (by omega)
          · dsimp only [Sum.elim_inr]
            split_ifs with h
            · exfalso; omega
            · congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun j => by
          dsimp only; split_ifs with h
          · exact Fin.ext (by dsimp; omega)
          · exact Fin.ext (by dsimp; omega) }
    rw [← Fintype.sum_equiv eJ _ _ (fun _ => rfl), Fintype.sum_sum_type]
    dsimp only [eJ, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun w _ => ?_
      have h1 := tripleTerm_cycle A k (2 * (k + 1 - s.val) + 1) (2 * w.val)
        (2 * s.val - 1 - 2 * w.val) ⟨k + 1, by omega⟩
      have h2 := tripleTerm_cycle A k (2 * w.val) (2 * s.val - 1 - 2 * w.val)
        (2 * (k + 1 - s.val) + 1) ⟨k + 1, by omega⟩
      rw [h1, h2]
      have hsub : 2 * s.val - 1 - 2 * w.val = 2 * (s.val - 1 - w.val) + 1 := by omega
      rw [hsub]
    · refine Finset.sum_congr rfl fun v _ => by
        have hsub : 2 * s.val - 1 - (2 * v.val + 1) = 2 * (s.val - 1 - v.val) := by omega
        rw [hsub]
  simp_rw [hper, smul_add, Finset.sum_add_distrib, Finset.smul_sum, add_smul,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Fintype.sum_sigma']
    refine Finset.sum_bij
      (fun x _ => ⟨(⟨x.1.val - 1 - x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩,
        ⟨k + 1 - x.1.val, by have := x.1.isLt; have := x.2.isLt; omega⟩,
        ⟨x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩),
        by have := x.1.isLt; have := x.2.isLt; dsimp only; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by
        have hs : k + 1 - x₁.1.val = k + 1 - x₂.1.val := congrArg (fun q => q.val.2.1.val) h
        have hw : x₁.2.val = x₂.2.val := congrArg (fun q => q.val.2.2.val) h
        have hs' : x₁.1 = x₂.1 := Fin.ext (by omega)
        cases x₁; cases x₂; dsimp only at hs' hw; subst hs'; congr 1; exact Fin.ext hw)
      (fun p _ => by
        have hp := p.prop
        refine ⟨⟨⟨p.val.1.val + p.val.2.2.val + 1, by omega⟩,
          ⟨p.val.2.2.val, by dsimp only; omega⟩⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext
        exact Prod.ext (Fin.ext (by dsimp only; omega))
          (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)))
      (fun x _ => by
        have := x.1.isLt; have := x.2.isLt
        congr 1; congr 1; dsimp only; omega)
  · rw [← Fintype.sum_sigma']
    refine Finset.sum_bij
      (fun x _ => ⟨(⟨k + 1 - x.1.val, by have := x.1.isLt; have := x.2.isLt; omega⟩,
        ⟨x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩,
        ⟨x.1.val - 1 - x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩),
        by have := x.1.isLt; have := x.2.isLt; dsimp only; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by
        have hs : k + 1 - x₁.1.val = k + 1 - x₂.1.val := congrArg (fun q => q.val.1.val) h
        have hv : x₁.2.val = x₂.2.val := congrArg (fun q => q.val.2.1.val) h
        have hs' : x₁.1 = x₂.1 := Fin.ext (by omega)
        cases x₁; cases x₂; dsimp only at hs' hv; subst hs'; congr 1; exact Fin.ext hv)
      (fun p _ => by
        have hp := p.prop
        refine ⟨⟨⟨p.val.2.1.val + p.val.2.2.val + 1, by omega⟩,
          ⟨p.val.2.1.val, by dsimp only; omega⟩⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext
        exact Prod.ext (Fin.ext (by dsimp only; omega))
          (Prod.ext rfl (Fin.ext (by dsimp only; omega))))
      (fun x _ => by
        have := x.1.isLt; have := x.2.isLt
        congr 1; congr 1; dsimp only; omega)

/-- **The master equation for** `|I| = 3`. -/
theorem tDiv_disk1R2_add_hcs_disk1R3 (k : ℕ) :
    tDivIn A (disk1R2 A (k + 1)) + hcsDerivIn A (disk1R3 A k) = 0 := by
  have hh := hcsDerivIn_disk1R3_eq A k
  have ht : tDivIn A (disk1R2 A (k + 1)) =
      (((Nat.factorial (k + 1) : ℂ) / (3 * (Nat.factorial (2 * k + 4) : ℂ)))) •
        tripleEvenSum A k := by
    unfold disk1R2
    rw [map_smul, map_sum, neg_smul]
    simp_rw [tDiv_disk1R2_per_s A k, Finset.sum_neg_distrib, smul_neg, neg_neg, smul_sub,
      Finset.sum_sub_distrib]
    have hOOE_eq :
        ∑ p : DiskTriples k,
            (((k + 2 - (p.val.1.val + p.val.2.2.val + 1) : ℕ) : ℂ) +
              ((k + 2 - (p.val.2.1.val + p.val.2.2.val + 1) : ℕ) : ℂ)) •
            tripleTerm A k (2 * p.val.1.val + 1) (2 * p.val.2.1.val + 1) (2 * p.val.2.2.val) =
        ∑ p : DiskTriples k, ((k + 2 - p.val.2.2.val : ℕ) : ℂ) •
            tripleTerm A k (2 * p.val.1.val + 1) (2 * p.val.2.1.val + 1) (2 * p.val.2.2.val) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      have hp := p.prop
      have hnat : (k + 2 - (p.val.1.val + p.val.2.2.val + 1)) +
          (k + 2 - (p.val.2.1.val + p.val.2.2.val + 1)) = k + 2 - p.val.2.2.val := by omega
      exact_mod_cast hnat
    rw [tDiv_disk1R2_split1 A k, tDiv_disk1R2_split2 A k, hOOE_eq, add_sub_cancel_right]
    have havg2 :
        (3 : ℂ) • ∑ p : DiskTriples (k + 1), ((k + 2 - p.val.2.1.val : ℕ) : ℂ) •
          tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) =
        ((2 * k + 5 : ℕ) : ℂ) • tripleEvenSum A k := by
      have hrot1 : ∑ p : DiskTriples (k + 1), ((k + 2 - p.val.2.1.val : ℕ) : ℂ) •
            tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) =
          ∑ p : DiskTriples (k + 1), ((k + 2 - p.val.2.2.val : ℕ) : ℂ) •
            tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) := by
        conv_lhs => rw [← Fintype.sum_equiv (rotDiskTriples (k + 1)) _ _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [rotDiskTriples, Equiv.coe_fn_mk]
        congr 1
        exact (tripleTerm_cycle A k _ _ _ ⟨p.val.1.val + p.val.2.1.val + p.val.2.2.val, by omega⟩).symm
      have hrot2 : ∑ p : DiskTriples (k + 1), ((k + 2 - p.val.2.1.val : ℕ) : ℂ) •
            tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) =
          ∑ p : DiskTriples (k + 1), ((k + 2 - p.val.1.val : ℕ) : ℂ) •
            tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) := by
        rw [hrot1]
        conv_lhs => rw [← Fintype.sum_equiv (rotDiskTriples (k + 1)) _ _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [rotDiskTriples, Equiv.coe_fn_mk]
        congr 1
        exact (tripleTerm_cycle A k _ _ _ ⟨p.val.1.val + p.val.2.1.val + p.val.2.2.val, by omega⟩).symm
      set Z := ∑ p : DiskTriples (k + 1), ((k + 2 - p.val.2.1.val : ℕ) : ℂ) •
        tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val)
      have h3 : (3 : ℂ) • Z = Z + Z + Z := by
        rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      rw [h3]
      nth_rw 1 [hrot2]
      nth_rw 2 [hrot1]
      dsimp only [Z, tripleEvenSum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← add_smul, ← add_smul]
      congr 1
      have hp := p.prop
      have hnat : (k + 2 - p.val.1.val) + (k + 2 - p.val.2.1.val) + (k + 2 - p.val.2.2.val) =
          2 * k + 5 := by omega
      exact_mod_cast hnat
    have hthird2 : ∑ p : DiskTriples (k + 1), ((k + 2 - p.val.2.1.val : ℕ) : ℂ) •
          tripleTerm A k (2 * p.val.1.val) (2 * p.val.2.1.val) (2 * p.val.2.2.val) =
        (((2 * k + 5 : ℕ) : ℂ) / 3) • tripleEvenSum A k := by
      have h := congrArg ((3 : ℂ)⁻¹ • ·) havg2
      simp only [smul_smul] at h
      rw [show (3 : ℂ)⁻¹ * 3 = 1 by norm_num, one_smul] at h
      rw [h]; congr 1; ring
    rw [hthird2, smul_smul]
    congr 1
    have hfac : (Nat.factorial (2 * (k + 1) + 3) : ℂ) =
        ((2 * k + 5 : ℕ) : ℂ) * (Nat.factorial (2 * k + 4) : ℂ) := by
      rw [show 2 * (k + 1) + 3 = (2 * k + 4) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hnz : ((2 * k + 5 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac]
    field_simp [hnz]
  rw [ht, hh, neg_smul, add_neg_cancel]

/-- The differential `D_{t∂}` of the couplings for `|I| = 3` is zero. -/
theorem tDivIn_disk1R3 (k : ℕ) : tDivIn A (disk1R3 A k) = 0 := by
  unfold disk1R3
  rw [map_smul, map_sum]
  refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun p _ => ?_))
  rw [map_smul, map_sum]
  refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun a _ => ?_))
  rw [map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [map_smul, tDivIn_algToIn]
  have h0 : tDivAlg A (closedJet A Finset.univ k *
      matStr A (matPowMul A (2 * p.val.1.val)
        (matMul A (derivA A a)
          (matPowMul A (2 * p.val.2.1.val)
            (matMul A (derivA A b)
              (matPowMul A (2 * p.val.2.2.val + 1) (derivA A c))))))) = 0 := by
    change (tDivDeriv A).toAlg _ = 0
    rw [(tDivDeriv A).toAlg_mul]
    have hcl : (tDivDeriv A).toAlg (closedJet A Finset.univ k) = 0 := by
      cases k with
      | zero => exact tDivAlg_closed_zero A Finset.univ
      | succ k =>
        change tDivAlg A (jet (bcovOdd A) (.closed Finset.univ (k + 1)) 0) = 0
        rw [tDivAlg_closed_succ]
        exact Finset.sum_eq_zero fun d _ => by simp [insertSign]
    have hop : (tDivDeriv A).toAlg (matStr A (matPowMul A (2 * p.val.1.val)
        (matMul A (derivA A a)
          (matPowMul A (2 * p.val.2.1.val)
            (matMul A (derivA A b)
              (matPowMul A (2 * p.val.2.2.val + 1) (derivA A c))))))) = 0 :=
      tDivAlg_matStr_zero A (tDivAlg_matPowMul_zero A _
        (tDivAlg_matMul_zero A (tDivAlg_derivA A a)
          (tDivAlg_matPowMul_zero A _
            (tDivAlg_matMul_zero A (tDivAlg_derivA A b)
              (tDivAlg_matPowMul_zero A _ (tDivAlg_derivA A c))))))
    rw [hcl, hop, zero_mul, mul_zero, add_zero]
  rw [h0, map_zero, smul_zero]

/-- The differential `D_{t∂}` of the couplings without descendants is zero. -/
theorem tDivIn_disk1Term_zero (r : Fin 4) : tDivIn A (disk1Term A r 0) = 0 := by
  fin_cases r
  · change tDivIn A (disk1R0 A 0) = 0
    rw [disk1R0_zero]; exact disk0_tDiv_eq_zero A
  · change tDivIn A (disk1R1 A 0) = 0
    rw [disk1R1_zero, map_smul, disk10_tDiv_eq_zero, smul_zero]
  · change tDivIn A (disk1R2 A 0) = 0
    rw [disk1R2_zero, map_smul, tDivIn_disk20In, smul_zero]
  · exact tDivIn_disk1R3 A 0

end AllOrdersDiskCME

/-! ### The classical action -/

section Disk1FullAction

variable (A : TracedSuperAlg)

theorem reflectIn_hcsIn : reflectIn (bcovOdd A) 3 (hcsIn A) = -hcsIn A := by
  unfold hcsIn
  have h1 : MatHomog A false (matMul A (fieldA A) (fieldA A)) := by
    simpa using matMul_homog A (fieldA_homog A) (fieldA_homog A)
  have h2 : MatHomog A true (matMul A (matMul A (fieldA A) (fieldA A)) (fieldA A)) := by
    simpa using matMul_homog A h1 (fieldA_homog A)
  rw [map_smul, reflectIn_algToIn, matStr_reflect A h2]
  simp [smul_neg]

/-- The sum of the couplings with their powers of `ε` and `u`. -/
def disk1FullPhys (B_eps : ℕ) : In (bcovOdd A) 3 ⊗[ℂ] OpenClosedRing B_eps 2 :=
  let ε : OpenClosedRing B_eps 2 := Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 0)
  let u : OpenClosedRing B_eps 2 := Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 1)
  ∑ r : Fin 4, ∑ k ∈ Finset.range B_eps,
    disk1Term A r k ⊗ₜ[ℂ] (ε ^ (2 * k + r.val + 1) * u)

theorem disk1FullPhys_mem_u_couplings (B_eps : ℕ) (lam : ℂ) :
    lam • disk1FullPhys A B_eps ∈
      couplings (AlgHom.id ℂ (OpenClosedRing B_eps 2)) (bcovOdd A) 3
        (Ideal.span {Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 1)}) (3 + 0) := by
  let R := OpenClosedRing B_eps 2
  let ε : R := Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 0)
  let u : R := Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 1)
  refine Submodule.smul_mem _ lam (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun k _ => ?_)
  rw [couplings, Submodule.mem_inf]
  constructor
  · have hmem : ε ^ (2 * k + r.val + 1) * u ∈ Ideal.span {u} :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    exact ⟨disk1Term A r k ⊗ₜ[ℂ] ⟨ε ^ (2 * k + r.val + 1) * u, hmem⟩, rfl⟩
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
      LinearMap.id_apply, TensorProduct.map_tmul, reflectIn_disk1Term, AlgHom.toLinearMap_apply,
      AlgHom.id_apply, TensorProduct.neg_tmul]
    norm_num

/-- **The classical action**: the Chern–Simons action and `lam` times the couplings of one closed field to the disk, with coefficients in
`ℂ[ε, u] / (ε^B, u²)`. -/
def disk1FullAction (B_eps : ℕ) (lam : ℂ) :
    (doubledPairing A).SpaceAt (openClosedParameters B_eps 2) (3 + 0) :=
  let R := OpenClosedRing B_eps 2
  let ε : R := Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 0)
  let u : R := Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 1)
  ⟨((bcovEmb A).inMap.rTensor R) (hcsIn A ⊗ₜ[ℂ] ε + lam • disk1FullPhys A B_eps), by
    have hcs_mem : hcsIn A ⊗ₜ[ℂ] ε ∈
        couplings (openClosedParameters B_eps 2).parity (bcovOdd A) 3
          (openClosedParameters B_eps 2).ideal (3 + 0) := by
      rw [couplings, Submodule.mem_inf]
      constructor
      · have hε_mem : ε ∈ (openClosedParameters B_eps 2).ideal :=
          Ideal.mem_map_of_mem _ (X_mem_augIdeal (Fin 2) 0)
        exact ⟨hcsIn A ⊗ₜ[ℂ] ⟨ε, hε_mem⟩, rfl⟩
      · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
          LinearMap.id_apply, TensorProduct.map_tmul, reflectIn_hcsIn, AlgHom.toLinearMap_apply]
        change (-hcsIn A) ⊗ₜ[ℂ] ε = ((-1 : ℂ) ^ 3) • (hcsIn A ⊗ₜ[ℂ] ε)
        rw [TensorProduct.neg_tmul]; norm_num
    have hd_mem : lam • disk1FullPhys A B_eps ∈
        couplings (openClosedParameters B_eps 2).parity (bcovOdd A) 3
          (openClosedParameters B_eps 2).ideal (3 + 0) := by
      have h0 := disk1FullPhys_mem_u_couplings A B_eps lam
      rw [couplings, Submodule.mem_inf] at h0 ⊢
      refine ⟨?_, h0.2⟩
      have hu_mem : u ∈ (openClosedParameters B_eps 2).ideal :=
        Ideal.mem_map_of_mem _ (X_mem_augIdeal (Fin 2) 1)
      have hle : Ideal.span {u} ≤ (openClosedParameters B_eps 2).ideal :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
      obtain ⟨y, hy⟩ := h0.1
      rw [← hy]; clear hy
      induction y using TensorProduct.inductionOn with
      | tmul a r => exact ⟨a ⊗ₜ[ℂ] ⟨r.val, hle r.prop⟩, rfl⟩
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    exact (bcovEmb A).inMap_mem_couplings (openClosedParameters B_eps 2)
      (Submodule.add_mem _ hcs_mem hd_mem)⟩

/-- **The classical master equation** for every gauge algebra, every order in `ε` and every `lam`. This is the corresponding lemma of Costello
and Li, arXiv:1505.06703. -/
theorem disk1Full_satisfies_CME (B_eps : ℕ) (lam : ℂ) :
    (bcovMCSystem A).etaTot (openClosedParameters B_eps 2) (disk1FullAction A B_eps lam) = 0 := by
  apply Subtype.ext
  rw [bcov_etaTot_hcs_add_disk_eq A B_eps (lam • disk1FullPhys A B_eps)
    (disk1FullPhys_mem_u_couplings A B_eps lam) (disk1FullAction A B_eps lam) rfl]
  refine (congrArg ((bcovEmb A).inMap.rTensor (OpenClosedRing B_eps 2)) ?_).trans (map_zero _)
  let R := OpenClosedRing B_eps 2
  let ε : R := Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 0)
  let u : R := Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 1)
  have hεB : ∀ m : ℕ, B_eps ≤ m → ε ^ m = 0 := fun m hm => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h0 : ε ^ B_eps = 0 := by
      have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ B_eps ∈ openClosedIdeal B_eps 2 :=
        Ideal.subset_span (by simp)
      simpa [ε] using (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [pow_add, h0, zero_mul]
  rw [map_smul, map_smul, map_smul, ← smul_add]
  refine smul_eq_zero.mpr (Or.inr ?_)
  unfold disk1FullPhys
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  -- Simplify each of the 4 `r`-sectors.
  have hD3 : ∑ k ∈ Finset.range B_eps, tDivIn A (disk1R3 A k) ⊗ₜ[ℂ] (ε ^ (2 * k + 3 + 1) * u) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [tDivIn_disk1R3, TensorProduct.zero_tmul]
  have hH0 : ∑ k ∈ Finset.range B_eps,
      hcsDerivIn A (disk1R0 A k) ⊗ₜ[ℂ] (ε * (ε ^ (2 * k + 0 + 1) * u)) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hcsDerivIn_disk1R0, TensorProduct.zero_tmul]
  -- Pair `tDivIn (disk1R_r (k+1))` with `hcsDerivIn (disk1R_{r+1} k)`.
  have hpair : ∀ (f g : ℕ → In (bcovOdd A) 3) (r : ℕ),
      tDivIn A (f 0) = 0 →
      (∀ k, tDivIn A (f (k + 1)) + hcsDerivIn A (g k) = 0) →
      (∑ k ∈ Finset.range B_eps, tDivIn A (f k) ⊗ₜ[ℂ] (ε ^ (2 * k + r + 1) * u)) +
      (∑ k ∈ Finset.range B_eps, hcsDerivIn A (g k) ⊗ₜ[ℂ] (ε * (ε ^ (2 * k + (r + 1) + 1) * u))) = 0 := by
    intro f g r hf0 hfg
    cases B_eps with
    | zero => simp
    | succ B =>
      rw [Finset.sum_range_succ', hf0, TensorProduct.zero_tmul, add_zero, Finset.sum_range_succ]
      have hlast : ε * (ε ^ (2 * B + (r + 1) + 1) * u) = 0 := by
        rw [← mul_assoc, ← pow_succ', hεB (2 * B + (r + 1) + 2) (by omega), zero_mul]
      rw [hlast, TensorProduct.tmul_zero, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hexp : ε * (ε ^ (2 * k + (r + 1) + 1) * u) = ε ^ (2 * (k + 1) + r + 1) * u := by
        rw [← mul_assoc, ← pow_succ']; congr 2; omega
      rw [hexp, ← TensorProduct.add_tmul, hfg k, TensorProduct.zero_tmul]
  have hp01 := hpair (disk1R0 A) (disk1R1 A) 0 (tDivIn_disk1Term_zero A 0) (tDiv_disk1R0_add_hcs_disk1R1 A)
  have hp12 := hpair (disk1R1 A) (disk1R2 A) 1 (tDivIn_disk1Term_zero A 1) (tDiv_disk1R1_add_hcs_disk1R2 A)
  have hp23 := hpair (disk1R2 A) (disk1R3 A) 2 (tDivIn_disk1Term_zero A 2) (tDiv_disk1R2_add_hcs_disk1R3 A)
  change ((∑ k ∈ Finset.range B_eps, tDivIn A (disk1R0 A k) ⊗ₜ[ℂ] (ε ^ (2 * k + 0 + 1) * u)) +
      (∑ k ∈ Finset.range B_eps, tDivIn A (disk1R1 A k) ⊗ₜ[ℂ] (ε ^ (2 * k + 1 + 1) * u)) +
      (∑ k ∈ Finset.range B_eps, tDivIn A (disk1R2 A k) ⊗ₜ[ℂ] (ε ^ (2 * k + 2 + 1) * u)) +
      (∑ k ∈ Finset.range B_eps, tDivIn A (disk1R3 A k) ⊗ₜ[ℂ] (ε ^ (2 * k + 3 + 1) * u))) +
    ((∑ k ∈ Finset.range B_eps, hcsDerivIn A (disk1R0 A k) ⊗ₜ[ℂ] (ε * (ε ^ (2 * k + 0 + 1) * u))) +
      (∑ k ∈ Finset.range B_eps, hcsDerivIn A (disk1R1 A k) ⊗ₜ[ℂ] (ε * (ε ^ (2 * k + 1 + 1) * u))) +
      (∑ k ∈ Finset.range B_eps, hcsDerivIn A (disk1R2 A k) ⊗ₜ[ℂ] (ε * (ε ^ (2 * k + 2 + 1) * u))) +
      (∑ k ∈ Finset.range B_eps, hcsDerivIn A (disk1R3 A k) ⊗ₜ[ℂ] (ε * (ε ^ (2 * k + 3 + 1) * u)))) = 0
  rw [hD3, hH0, add_zero, zero_add]
  have hrearr :
      ∀ (a b c d e f : In (bcovOdd A) 3 ⊗[ℂ] R),
        (a + b + c) + (d + e + f) = (a + d) + (b + e) + (c + f) := fun a b c d e f => by abel
  rw [hrearr, hp01, hp12, hp23, zero_add, zero_add]

end Disk1FullAction

end BCOV
end


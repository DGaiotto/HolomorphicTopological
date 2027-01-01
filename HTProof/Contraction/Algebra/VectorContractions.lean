module

public import HTProof.Contraction.Algebra.GroupCochains

/-!
# Contractions with vectors, and multilinear cocycles

Layer A. The contraction of the forms with a vector `v` is `∑_a v_a ∂/∂θ_a` (`contract`). It is an odd derivation
(`exists_contract_derivation`), and contractions with two vectors anticommute (`contract_contract`). The contraction with the point `y_1`
and the exterior derivative in this point satisfy Euler's formula (`exteriorD_contract`). `contractAt l` is the product of the contractions
with the vectors `y_j`, for the numbers `j` in the list `l`.

For a form `ω` of degree `n` in the odd letters `θ_a`, whose coefficients depend on the parameter `y_0`, the function `ω(y_1 ∧ … ∧ y_n)` is
the contraction of `ω` with `y_1, …, y_n`, one after the other. It is a cocycle of the additive group. Its class is `n! ω`
(`cochainClass_multilinear`).
-/

@[expose] public section

noncomputable section

namespace HTProof.Graded

open scoped Classical

/-- Derivatives in two letters commute, up to the sign of their parities. -/
theorem partialDeriv_exchange {L : Type*} {p : L → ZMod 2} (x y : L) (X : Poly p) :
    partialDeriv x (partialDeriv y X) = sign (p x * p y) • partialDeriv y (partialDeriv x X) := by
  have h (x y z : L) : partialDeriv (p := p) x (if z = y then 1 else 0) = 0 := by
    split
    · exact partialDeriv_one x
    · exact map_zero _
  refine derivation_comm _ _ (fun z => ?_) X
  exact (h x y z).trans ((congrArg (sign (p x * p y) • ·) (h y x z)).trans (smul_zero _)).symm

variable {H : ℕ}

/-! ### Contractions with vectors -/

/-- The polynomials in the vectors are even. -/
theorem even_of_momentum {X : Cochain H} (hX : X ∈ lettersIn _ ChainLetter.IsMomentum) : X ∈ parts _ 0 := by
  induction hX using lettersIn_induction with
  | one => exact one_mem
  | cons x hx X _ ih =>
    cases x with
    | mom j a => exact even_mul_mem (mom_mem j a) ih
    | form a => exact hx.elim
  | add X Y _ _ hX hY => exact Submodule.add_mem _ hX hY
  | smul z X _ hX => exact Submodule.smul_mem _ z hX

/-- A vector whose components are polynomials in the vectors `y_j`. -/
def IsVector (v : Fin H → Cochain H) : Prop := ∀ a, v a ∈ lettersIn _ ChainLetter.IsMomentum

theorem isVector_mom (j : ℕ) : IsVector (mom (H := H) j) := fun a =>
  var_mem_lettersIn (x := ChainLetter.mom j a) trivial

/-- **The contraction** of forms with a vector `v`: `v_a ∂/∂θ_a`. -/
def contract (v : Fin H → Cochain H) : Cochain H →ₗ[ℂ] Cochain H :=
  ∑ a, LinearMap.mulLeft ℂ (v a) ∘ₗ partialDeriv (.form a)

theorem contract_apply (v : Fin H → Cochain H) (X : Cochain H) :
    contract v X = ∑ a, v a * partialDeriv (.form a) X := by
  rw [contract, LinearMap.sum_apply]
  rfl

theorem contract_add (v w : Fin H → Cochain H) (X : Cochain H) :
    contract (v + w) X = contract v X + contract w X := by
  simp only [contract_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem contract_zero (X : Cochain H) : contract 0 X = 0 := by
  simp only [contract_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

theorem contract_sum {ι : Type*} (s : Finset ι) (v : ι → Fin H → Cochain H) (X : Cochain H) :
    contract (∑ i ∈ s, v i) X = ∑ i ∈ s, contract (v i) X := by
  simp only [contract_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem partialDeriv_form_momentum (a : Fin H) {X : Cochain H} (hX : X ∈ lettersIn _ ChainLetter.IsMomentum) :
    partialDeriv (.form a) X = 0 := partialDeriv_eq_zero (P := ChainLetter.IsMomentum) id hX

/-- Contractions of polynomials without forms are zero. -/
theorem contract_of_momentum (v : Fin H → Cochain H) {X : Cochain H} (hX : X ∈ lettersIn _ ChainLetter.IsMomentum) : contract v X = 0 := by
  rw [contract_apply]
  exact Finset.sum_eq_zero fun a _ => by rw [partialDeriv_form_momentum a hX, mul_zero]

/-- The contraction with a vector is a derivation. -/
theorem contract_eq_derivation {v : Fin H → Cochain H} {W : ChainLetter H → Cochain H}
    (hW : ∀ x, W x ∈ parts (ChainLetter.parity (H := H)) (1 + ChainLetter.parity x))
    (h1 : ∀ j a, W (.mom j a) = 0) (h2 : ∀ a, W (.form a) = v a) (X : Cochain H) :
    contract v X = derivation (p := ChainLetter.parity (H := H)) 1 W hW X := by
  obtain ⟨S, hS⟩ := exists_letters X
  have hS' : X ∈ lettersIn _ (· ∈ S ∪ Finset.univ.image ChainLetter.form) := lettersIn_mono (fun x hx => Finset.mem_union_left _ hx) hS
  rw [derivation_eq_sum hW hS', contract_apply, ← Finset.sum_subset Finset.subset_union_right fun x _ hx => ?_,
    Finset.sum_image fun _ _ _ _ h => by injection h]
  · exact Finset.sum_congr rfl fun a _ => by rw [h2]
  · cases x with
    | mom j a => rw [h1, zero_mul]
    | form a => exact (hx (Finset.mem_image_of_mem _ (Finset.mem_univ a))).elim

/-- **The contraction with a vector** is an odd derivation. -/
theorem exists_contract_derivation {v : Fin H → Cochain H} (hv : IsVector v) :
    ∃ (W : ChainLetter H → Cochain H) (hW : ∀ x, W x ∈ parts _ (1 + ChainLetter.parity x)),
      contract v = derivation (p := ChainLetter.parity) 1 W hW ∧ (∀ j a, W (.mom j a) = 0) ∧ ∀ a, W (.form a) = v a := by
  let W : ChainLetter H → Cochain H
    | .mom _ _ => 0
    | .form a => v a
  have hW (x : ChainLetter H) : W x ∈ parts _ (1 + x.parity) := by
    cases x with
    | mom j a => exact Submodule.zero_mem _
    | form a => exact even_of_momentum (hv a)
  exact ⟨W, hW, LinearMap.ext (contract_eq_derivation hW (fun _ _ => rfl) fun _ => rfl), fun _ _ => rfl, fun _ => rfl⟩

theorem contract_form (v : Fin H → Cochain H) (a : Fin H) : contract v (form a) = v a := by
  have h (b : Fin H) : partialDeriv (.form b) (form (H := H) a) = if a = b then 1 else 0 :=
    (partialDeriv_letter _ _).trans (if_congr (by simp) rfl rfl)
  simp [contract_apply, h]

/-- **Euler's formula** for the exterior derivative in the point `y_1` and the contraction with this point. -/
theorem exteriorD_contract (X : Cochain H) :
    exteriorD (contract (mom 1) X) + contract (mom 1) (exteriorD X) = weightOperator pointDegree 0 X := by
  obtain ⟨W, hW, h, h1, h2⟩ := exists_contract_derivation (isVector_mom (H := H) 1)
  rw [h]
  refine weight_of_letters pointForm_mem hW (fun x => ?_) X
  rw [← h]
  cases x with
  | mom j a =>
    rw [h1, map_zero, zero_add]
    change contract (mom 1) (if j = 1 then form a else 0) = ((if j = 1 then 1 else 0 : ℤ) : ℂ) • mom j a
    split_ifs with hj
    · rw [contract_form, hj, Int.cast_one, one_smul]
    · rw [map_zero, Int.cast_zero, zero_smul]
  | form a =>
    rw [h2]
    change exteriorD (mom 1 a) + contract (mom 1) 0 = ((1 : ℤ) : ℂ) • form a
    rw [map_zero, add_zero, exteriorD_mom, ite_eq_left rfl, Int.cast_one, one_smul]

/-- The contraction of a product with `θ_a`. -/
theorem contract_form_mul {v : Fin H → Cochain H} (hv : IsVector v) (a : Fin H) (X : Cochain H) :
    contract v (form a * X) = v a * X - form a * contract v X := by
  have h : contract v (form a * X) = contract v (form a) * X + sign (1 * 1) • (form a * contract v X) := by
    obtain ⟨W, hW, h, -⟩ := exists_contract_derivation hv
    rw [h]
    exact derivation_mul_of_mem hW (form_mem a) X
  rw [h, contract_form, mul_one, sign_one, neg_one_smul, ← sub_eq_add_neg]

/-- The contraction of a product with a polynomial in the vectors. -/
theorem contract_even_mul {v : Fin H → Cochain H} (hv : IsVector v) {Y : Cochain H} (hY : Y ∈ lettersIn _ ChainLetter.IsMomentum)
    (X : Cochain H) : contract v (Y * X) = Y * contract v X := by
  have h : contract v (Y * X) = contract v Y * X + sign (1 * 0) • (Y * contract v X) := by
    obtain ⟨W, hW, h, -⟩ := exists_contract_derivation hv
    rw [h]
    exact derivation_mul_of_mem hW (even_of_momentum hY) X
  rw [h, contract_of_momentum v hY, zero_mul, zero_add, mul_zero, sign_zero, one_smul]

/-- **Contractions with two vectors anticommute.** -/
theorem contract_contract {v w : Fin H → Cochain H} (hv : IsVector v) (hw : IsVector w) (X : Cochain H) :
    contract v (contract w X) = -contract w (contract v X) := by
  have h1 {v w : Fin H → Cochain H} (hv : IsVector v) (hw : IsVector w) : contract v (contract w X) =
      ∑ b, ∑ a, w b * (v a * partialDeriv (.form a) (partialDeriv (.form b) X)) := by
    rw [contract_apply w, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [contract_even_mul hv (hw b), contract_apply, Finset.mul_sum]
  have h2 (a b : Fin H) : partialDeriv (.form a) (partialDeriv (.form b) X) = -partialDeriv (.form b) (partialDeriv (.form a) X) := by
    refine (partialDeriv_exchange (p := ChainLetter.parity (H := H)) (.form a) (.form b) X).trans ?_
    change sign ((1 : ZMod 2) * 1) • _ = _
    rw [mul_one, sign_one, neg_one_smul]
  rw [h1 hv hw, h1 hw hv, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h2, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, even_mul_comm (even_of_momentum (hv a))]

theorem contract_self {v : Fin H → Cochain H} (hv : IsVector v) (X : Cochain H) : contract v (contract v X) = 0 :=
  eq_zero_of_eq_neg (contract_contract hv hv X)

/-- **Substitutions of vectors** and contractions. -/
theorem momentumHom_contract {f : ℕ → Fin H → Cochain H} (hf : ∀ j a, f j a ∈ parts _ 0) (hf' : ∀ j, IsVector (f j))
    (v : Fin H → Cochain H) (X : Cochain H) : momentumHom f hf (contract v X) =
      contract (fun a => momentumHom f hf (v a)) (momentumHom f hf X) := by
  rw [contract_apply, contract_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul]
  refine congrArg (fun Y => momentumHom f hf (v a) * Y) ?_
  have h1 (x : ChainLetter H) : momentumHom f hf (if x = .form a then 1 else 0) =
      partialDeriv (.form a) (momentumHom f hf (var _ x)) := by
    cases x with
    | mom j b =>
      have h2 : momentumHom f hf (var _ (.mom j b)) = f j b := momentumHom_mom hf j b
      rw [h2, partialDeriv_form_momentum a (hf' j b), ite_eq_right (by simp), map_zero]
    | form b =>
      have h2 : momentumHom f hf (var _ (.form b)) = var _ (.form b) := momentumHom_form hf b
      rw [h2, partialDeriv_letter]
      split
      · exact map_one _
      · exact map_zero _
  exact Rule.hom_derivation (W := fun y => if y = ChainLetter.form a then 1 else 0)
    (W' := fun y => if y = ChainLetter.form a then 1 else 0) (momentumHom_mem hf) h1 X

/-! ### Several contractions -/

/-- **The contractions with the vectors** `y_j` for the numbers `j` in a list. The first one stands in front. -/
def contractAt : List ℕ → Module.End ℂ (Cochain H)
  | [] => LinearMap.id
  | j :: l => contract (mom j) ∘ₗ contractAt l

theorem contractAt_nil (X : Cochain H) : contractAt [] X = X := rfl

theorem contractAt_cons (j : ℕ) (l : List ℕ) (X : Cochain H) :
    contractAt (j :: l) X = contract (mom j) (contractAt l X) := rfl

theorem contractAt_append (l l' : List ℕ) (X : Cochain H) :
    contractAt (l ++ l') X = contractAt l (contractAt l' X) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (contract (mom j)) ih

/-- **A contraction passes the others** with a sign. -/
theorem contract_contractAt {v : Fin H → Cochain H} (hv : IsVector v) (l : List ℕ) (X : Cochain H) :
    contract v (contractAt l X) = (-1 : ℂ) ^ l.length • contractAt l (contract v X) := by
  induction l with
  | nil => rw [contractAt_nil, contractAt_nil, List.length_nil, pow_zero, one_smul]
  | cons j l ih =>
    rw [contractAt_cons, contract_contract hv (isVector_mom j), ih, map_smul, contractAt_cons, List.length_cons,
      pow_succ, mul_neg_one, neg_smul]

/-- A vector which occurs twice gives zero. -/
theorem contractAt_mem {j : ℕ} {l : List ℕ} (h : j ∈ l) (X : Cochain H) : contractAt l (contract (mom j) X) = 0 := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
  have h1 : contract (mom j) (contractAt l₂ (contract (mom j) X)) = 0 := by
    rw [contract_contractAt (isVector_mom j), contract_self (isVector_mom j), map_zero, smul_zero]
  rw [contractAt_append, contractAt_cons, h1, map_zero]

/-- Operators which commute with the contractions with the single vectors `y_j` commute with several contractions, one after the other. -/
theorem contractAt_comm {T : Module.End ℂ (Cochain H)} {l : List ℕ} (h : ∀ j ∈ l, ∀ X, T (contract (mom j) X) = contract (mom j) (T X))
    (X : Cochain H) : T (contractAt l X) = contractAt l (T X) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [contractAt_cons, h j List.mem_cons_self, ih fun i hi => h i (List.mem_cons_of_mem _ hi)]; rfl

/-- Substitutions which map the vectors in a list to other vectors `y`. -/
theorem momentumHom_contractAt {f : ℕ → Fin H → Cochain H} (hf : ∀ j a, f j a ∈ parts _ 0)
    (hf' : ∀ j, IsVector (f j)) {l : List ℕ} {s : ℕ → ℕ} (h : ∀ j ∈ l, f j = mom (s j)) (X : Cochain H) :
    momentumHom f hf (contractAt l X) = contractAt (l.map s) (momentumHom f hf X) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h1 : (fun a => momentumHom f hf (mom j a)) = mom (s j) := funext fun a => by
      rw [momentumHom_mom, h j List.mem_cons_self]
    rw [contractAt_cons, momentumHom_contract hf hf', ih fun j hj => h j (List.mem_cons_of_mem _ hj), h1]
    rfl

/-- The vectors `y_j` with a property of `j` occur. -/
theorem contractAt_letters {P : ChainLetter H → Prop} {l : List ℕ} (hl : ∀ j ∈ l, ∀ a, P (.mom j a)) {X : Cochain H}
    (hX : X ∈ lettersIn _ P) : contractAt l X ∈ lettersIn _ P := by
  induction l with
  | nil => exact hX
  | cons j l ih =>
    rw [contractAt_cons, contract_apply]
    exact Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _
      (var_mem_lettersIn (x := ChainLetter.mom j a) (hl j List.mem_cons_self a))
        (partialDeriv_mem_lettersIn _ (ih fun i hi => hl i (List.mem_cons_of_mem _ hi)))

theorem contract_upto {j m : ℕ} (h : j < m) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto m)) :
    contract (mom j) X ∈ lettersIn _ (ChainLetter.Upto (H := H) m) :=
  contractAt_letters (l := [j]) (fun _ hi _ => (List.mem_singleton.mp hi).symm ▸ h) hX

/-! ### Degrees -/

/-- **The degrees after a contraction.** -/
theorem contract_degree {deg : ChainLetter H → ℤ} {e : ℤ} {j : ℕ} (h : ∀ a, deg (.mom j a) = deg (.form a) + e) :
    ShiftsDegree deg deg e (contract (mom (H := H) j)) := by
  obtain ⟨W, hW, h1, h2, h3⟩ := exists_contract_derivation (isVector_mom (H := H) j)
  rw [h1]
  refine derivation_shifts hW fun x => ?_
  cases x with
  | mom i a => rw [h2]; exact .zero
  | form a => rw [h3, ← h]; exact homogeneous_var (ChainLetter.mom j a)

theorem contractAt_degree {deg : ChainLetter H → ℤ} {e : ℤ} (h : ∀ j a, deg (.mom j a) = deg (.form a) + e) (l : List ℕ) :
    ShiftsDegree deg deg (l.length * e) (contractAt (H := H) l) := by
  induction l with
  | nil => exact fun f X => by simp [contractAt]
  | cons j l ih => exact ((contract_degree (h j)).comp ih).cast (by rw [List.length_cons]; push_cast; ring)

theorem contract_formDegree (j : ℕ) : ShiftsDegree formDegree formDegree (-1) (contract (mom (H := H) j)) :=
  contract_degree fun _ => rfl

theorem contractAt_homogeneous {X : Cochain H} {d : ℤ} (hX : IsHomogeneous formDegree d X) (l : List ℕ) :
    IsHomogeneous formDegree (d - l.length) (contractAt l X) := by
  have h := (contractAt_degree (e := -1) (fun _ _ => rfl) l).homogeneous hX
  rwa [mul_neg_one, ← sub_eq_add_neg] at h

/-- **As many contractions as the degree of a form** leave a polynomial in the vectors. -/
theorem contractAt_vectors {l : List ℕ} {m : ℕ} (hl : ∀ j ∈ l, j < m) {X : Cochain H} (hX : X ∈ lettersIn _ (ChainLetter.Upto m))
    (hd : IsHomogeneous formDegree (l.length : ℤ) X) : contractAt l X ∈ lettersIn _ (ChainLetter.VectorsUpto m) := by
  have h : formless (contractAt l X) = contractAt l X := ((contractAt_homogeneous hd l).cast (sub_self _)).degreePart
  exact h ▸ formless_momentum (contractAt_letters (fun j hj _ => hl j hj) hX)

/-! ### Multilinear cocycles -/

theorem merge_isVector (i j : ℕ) :
    IsVector (H := H) (fun a => if j < i then mom j a else if j = i then mom i a + mom (i + 1) a else mom (j + 1) a) :=
  fun a => by
    split
    · exact isVector_mom j a
    · split
      · exact Subalgebra.add_mem _ (isVector_mom i a) (isVector_mom (i + 1) a)
      · exact isVector_mom (j + 1) a

theorem skip_isVector (j : ℕ) : IsVector (H := H) (fun a => if j = 0 then mom 0 a else mom (j + 1) a) := fun a => by
  split
  · exact isVector_mom 0 a
  · exact isVector_mom (j + 1) a

theorem zeroPoint_isVector (j : ℕ) : IsVector (H := H) fun a => if j = 0 then mom 0 a else if j = 1 then 0 else mom (j - 1) a := fun a => by
  split_ifs
  · exact isVector_mom 0 a
  · exact Subalgebra.zero_mem _
  · exact isVector_mom (j - 1) a

theorem map_range'_succ (a n : ℕ) : (List.range' a n).map (· + 1) = List.range' (a + 1) n := by
  rw [show (fun x : ℕ => x + 1) = (1 + ·) from funext fun x => add_comm x 1, List.map_add_range', add_comm 1 a]

section Multilinear

variable {ω : Cochain H} (hω : ω ∈ lettersIn _ (ChainLetter.Upto 1))

include hω

theorem merge_parameter (i : ℕ) : merge (i + 1) ω = ω :=
  momentumHom_congr (φ := merge (i + 1)) (ψ := AlgHom.id ℂ _) (m := 1) (fun j hj a => merge_lt (by omega) a)
    (fun a => merge_form (i + 1) a) hω

/-- A face of the multilinear cochain: the vector in the slot is a sum. -/
theorem merge_multilinear {n k : ℕ} (hk : k < n) : merge (k + 1) (contractAt (List.range' 1 n) ω) =
    contractAt (List.range' 1 (k + 1) ++ List.range' (k + 1 + 2) (n - (k + 1))) ω +
      contractAt (List.range' 1 k ++ List.range' (k + 2) (n - k)) ω := by
  have h1 : List.range' 1 n = List.range' 1 k ++ ((k + 1) :: List.range' (k + 2) (n - (k + 1))) := by
    have h2 : n = k + ((n - (k + 1)) + 1) := by omega
    conv_lhs => rw [h2]
    rw [← List.range'_append_1, List.range'_succ]
    congr 2
    · omega
    · congr 1
      omega
  have h3 (X : Cochain H) : merge (k + 1) (contractAt (List.range' 1 k) X) =
      contractAt (List.range' 1 k) (merge (k + 1) X) := by
    refine (momentumHom_contractAt _ (merge_isVector (k + 1)) (s := id) (fun j hj => funext fun a => ?_) X).trans ?_
    · have h4 := List.mem_range'_1.mp hj
      exact ite_eq_left (by omega)
    · rw [List.map_id]; rfl
  have h5 (X : Cochain H) : merge (k + 1) (contractAt (List.range' (k + 2) (n - (k + 1))) X) =
      contractAt (List.range' (k + 1 + 2) (n - (k + 1))) (merge (k + 1) X) := by
    refine (momentumHom_contractAt _ (merge_isVector (k + 1)) (s := (· + 1)) (fun j hj => funext fun a => ?_)
      X).trans ?_
    · have h4 := List.mem_range'_1.mp hj
      exact (ite_eq_right (by omega)).trans (ite_eq_right (by omega))
    · rw [map_range'_succ]; rfl
  have h6 : (fun a => merge (k + 1) (mom (H := H) (k + 1) a)) = mom (k + 1) + mom (k + 2) :=
    funext fun a => merge_self (k + 1) a
  have h7 : List.range' (k + 2) (n - k) = (k + 2) :: List.range' (k + 1 + 2) (n - (k + 1)) := by
    rw [show n - k = (n - (k + 1)) + 1 by omega, List.range'_succ]
  have h8 : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
    rw [List.range'_1_concat, add_comm]
  rw [h1, contractAt_append, contractAt_cons, h3]
  refine (congrArg (contractAt (List.range' 1 k)) (momentumHom_contract _ (merge_isVector (k + 1)) (mom (k + 1)) _)).trans ?_
  change contractAt (List.range' 1 k) (contract (fun a => merge (k + 1) (mom (k + 1) a)) (merge (k + 1) _)) = _
  rw [h5, h6, contract_add, map_add, merge_parameter hω, h7, h8, contractAt_append, contractAt_append, contractAt_append]
  rfl

theorem skip_multilinear (n : ℕ) : skip (contractAt (List.range' 1 n) ω) = contractAt (List.range' 2 n) ω := by
  refine (momentumHom_contractAt _ skip_isVector (s := (· + 1)) (fun j hj => funext fun a => ?_) ω).trans ?_
  · have h4 := List.mem_range'_1.mp hj
    exact ite_eq_right (by omega)
  · rw [map_range'_succ]
    exact congrArg _ (skip_parameter hω)

/-! ### The class of a multilinear cocycle -/

/-- The contractions of `ω` with the vectors `y_2, …, y_(k+1)` do not contain the point `y_1`. -/
theorem multilinear_letters (k : ℕ) :
    contractAt (List.range' 2 k) ω ∈ lettersIn _ fun x : ChainLetter H => pointDegree x = formDegree x := by
  refine contractAt_letters (fun j hj a => ite_eq_right (by have := (List.mem_range'_1.mp hj).1; omega))
    (lettersIn_mono (fun x hx => ?_) hω)
  cases x with
  | mom j a => exact ite_eq_right (by have : j < 1 := hx; omega)
  | form a => rfl

omit hω in
/-- **The exterior derivative of a contraction with the point**, for a form of degree `d` which does not contain the point. -/
theorem exteriorD_contract_point {X : Cochain H} {d : ℤ} (hd : IsHomogeneous formDegree d X)
    (hX : X ∈ lettersIn _ fun x : ChainLetter H => pointDegree x = formDegree x) : exteriorD (contract (mom 1) X) = (d : ℂ) • X := by
  have h1 : exteriorD X = 0 := derivation_zero_on_letters pointForm_mem (fun x hx => by
    cases x with
    | mom j a => exact ite_eq_right fun h => one_ne_zero ((ite_eq_left h).symm.trans hx)
    | form a => rfl) hX
  have h2 := exteriorD_contract X
  rwa [h1, map_zero, add_zero, weightOperator, scaleTerms_congr (fun _ h => h) _ hX, hd, add_zero] at h2

/-- **One step down** for a multilinear cochain. -/
theorem stepDown_multilinear {N : ℤ} (hd : IsHomogeneous formDegree N ω) (k : ℕ) :
    stepDown (contractAt (List.range' 1 (k + 1)) ω) = ((N : ℂ) - k) • contractAt (List.range' 1 k) ω := by
  rw [List.range'_succ, contractAt_cons, stepDown_apply, exteriorD_contract_point (contractAt_homogeneous hd _) (multilinear_letters hω k),
    map_smul, ← skip_multilinear hω, zeroPoint_skip, List.length_range', Int.cast_sub, Int.cast_natCast]

omit hω in
theorem prod_range_sub (n : ℕ) : ∏ i ∈ Finset.range n, ((n : ℂ) - i) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.prod_range_succ', Nat.factorial_succ, ih, mul_comm]

omit hω in
theorem cochainClass_homogeneous (n : ℕ) {X : Cochain H} (hX : X ∈ lettersIn _ ChainLetter.IsMomentum) :
    IsHomogeneous formDegree (n : ℤ) (cochainClass n X) := by
  induction n with
  | zero => exact homogeneous_of_momentum hX
  | succ n ih =>
    rw [cochainClass, pow_succ', mul_apply_eq_comp, Nat.cast_succ]
    exact stepDown_formDegree.homogeneous ih

/-- **The class of a multilinear cocycle** is a multiple of the form. -/
theorem cochainClass_multilinear {n : ℕ} (hd : IsHomogeneous formDegree (n : ℤ) ω) :
    cochainClass n (contractAt (List.range' 1 n) ω) = (n.factorial : ℂ) • ω := by
  have h (k : ℕ) : (stepDown ^ k) (contractAt (List.range' 1 k) ω) = (∏ i ∈ Finset.range k, ((n : ℂ) - i)) • ω := by
    induction k with
    | zero => rw [Finset.prod_range_zero, one_smul]; rfl
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, stepDown_multilinear hω hd, map_smul, ih, smul_smul, Finset.prod_range_succ, mul_comm,
        Int.cast_natCast]
  rw [cochainClass, h, prod_range_sub]

end Multilinear

end HTProof.Graded

end

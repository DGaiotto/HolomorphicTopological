module

public import HTProof.Fields.Embeddings.Brackets
public import HTProof.Fields.ExteriorEvaluation
public import HTProof.Fields.FreeAmplitude
public import HTProof.Fields.VariedTestField
public import HTProof.Universal.AmplitudeParity
public import HTProof.Universal.AmplitudeRules
public import HTProof.Universal.ExternalJets

/-!
# The variation of a test field along a linear map of the fields

Layer F. An odd linear map `Q` of the fields with holomorphic derivatives (`OddFieldMap`) is given by finitely many terms
`(Q φ)_i = ∑_κ c_{i,κ} ∂^{w_{i,κ}} φ_{t(i,κ)}`, which change the parity of the field. An example is a linear differential such as `t∂` in BCOV
theory. For a new odd parameter `θ` the test field `φ.varyBy Q` is `φ + θ Q φ`. Its components are those of `φ`, and one for each term of `Q`
and each component of `φ`. This is the analogue of `φ + θ dφ` in `VariedTestField.lean`.

**The coefficient of `θ` in the value of a graph** with the letters `b_r` on the external legs is the sum over the letters, in which one of
them is replaced by the terms of `Q φ`, with the sign of the odd letters in front of it (`TestField.evaluateEdges_varyBy`,
`TestField.exteriorValue_varyBy`, and `TestField.integrateJets_varyBy` for a single vertex). Here `θ` is written on the left of the other
parameters, and behind the differentials. This gives the sign `(-1)^(d n + (d+1) m)` for a graph with `n` vertices and `m` edges, `d = H+T`,
because the integral depends only on the component of the form of degree `d n - (d-1) m`.

*Proof.* The components with two terms of `Q` vanish, because `θ² = 0` (`TestField.firstCoeff_varyBy_zero`). For one term, at the letter `r`, the
parameter `θ` is moved to the front (`Koszul.collect_front`), and the derivatives in `Q` become derivatives of this letter
(`edgeValue_letter`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open TensorProduct Grassmann
open scoped Classical

namespace Pairing

/-- If one factor of an ordered product of parameters is `z y`, with an odd `z`, then `z` can be written in front. -/
theorem Koszul.collect_front {A : Type} [Ring A] [Algebra ℂ A] {z : A} {k : ℕ} (f t : Fin k → ℕ)
    (p : Fin k → A) (r : Fin k) (y : A) (hz : ∀ i, p i * z = (-1 : ℂ) ^ t i • (z * p i)) :
    Koszul.collect f (Function.update t r (t r + 1)) (Function.update p r (z * y)) Finset.univ =
      (-1 : ℂ) ^ ((∑ i, if i < r then t i else 0) + ∑ i, if r < i then f i else 0) •
        (z * Koszul.collect f t (Function.update p r y) Finset.univ) := by
  induction k with
  | zero => exact r.elim0
  | succ k ih =>
    rw [Koszul.collect_cons, Koszul.collect_cons, Fin.sum_univ_succ (fun i => if i < r then t i else 0),
      Fin.sum_univ_succ (fun i => if r < i then f i else 0)]
    refine Fin.cases ?_ (fun r => ?_) r
    · simp only [Function.update_self, lt_irrefl, ite_false, Fin.not_lt_zero, Finset.sum_const_zero, Fin.succ_pos, ite_true,
        zero_add, ne_eq, Fin.succ_ne_zero, not_false_eq_true, Function.update_of_ne, mul_smul_comm, smul_smul, mul_assoc]
      congr 1
      rw [add_mul, one_mul, pow_add, mul_comm]
    · have h0 : (0 : Fin (k+1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
      have hu {B : Type} (g : Fin (k+1) → B) (b : B) : (fun i : Fin k => Function.update g r.succ b i.succ) =
          Function.update (fun i : Fin k => g i.succ) r b := by
        funext i
        by_cases hi : i = r
        · subst hi; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne fun h => hi (Fin.succ_injective _ h)]
      rw [hu, hu, hu, ih (fun i => f i.succ) (fun i => t i.succ) (fun i => p i.succ) r fun i => hz i.succ,
        Function.update_of_ne h0, Function.update_of_ne h0, Function.update_of_ne h0]
      simp only [Fin.succ_pos, ite_true, Fin.succ_lt_succ_iff, Fin.not_lt_zero, ite_false, zero_add, mul_smul_comm, smul_smul]
      rw [← mul_assoc, hz 0, smul_mul_assoc, smul_smul, mul_assoc, mul_assoc]
      congr 1
      rw [pow_add, pow_add, pow_add]
      ring

/-- A word of derivatives in the position `r` of a product of functions of separate positions acts on the factor at `r`. -/
theorem positionWord_factor {H T k : ℕ} (w : List (Fin H)) (r : Fin k) (g : Fin k → Space H T → ℂ)
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i)) :
    positionWord (w.reverse.map fun a => (r, a)) (fun z => ∏ i, g i (z i)) =
      fun z => ∏ i, Function.update g r (holWord w (g r)) i (z i) := by
  induction w using List.reverseRecOn generalizing g with
  | nil => simp [positionWord, holWord]
  | append_singleton w a ih =>
    have h1 : (fun z : Fin k → Space H T => wirt r a (fun z => ∏ i, g i (z i)) z) =
        fun z => ∏ i, Function.update g r (holDir a (g r)) i (z i) := funext fun z => wirt_external_prod g hg r a z
    have h2 := ih (Function.update g r (holDir a (g r))) fun i => by
      by_cases hi : i = r
      · subst hi; rw [Function.update_self]; exact holDir_smooth a (hg i)
      · rw [Function.update_of_ne hi]; exact hg i
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
    change positionWord _ (wirt r a fun z => ∏ i, g i (z i)) = _
    rw [show wirt r a (fun z => ∏ i, g i (z i)) = _ from h1, h2, Function.update_self, Function.update_idem]
    simp [holWord]

/-- **An odd linear map of the fields** with holomorphic derivatives, `(Q φ)_i = ∑_κ c_{i,κ} ∂^{w_{i,κ}} φ_{t(i,κ)}`, with the same finite set
of labels `κ` for all fields. -/
structure OddFieldMap {ι : Type} (odd : ι → Bool) (H : ℕ) (K : Type) where
  target : ι → K → ι
  word : ι → K → List (Fin H)
  coeff : ι → K → ℂ
  flip : ∀ i κ, odd (target i κ) = !odd i

namespace TestField
open Operator MvPolynomial

variable {ι σ J K : Type} [LinearOrder σ] {odd : ι → Bool} {H T k n m : ℕ}

/-- The holomorphic derivatives of a function with compact support have compact support. -/
theorem holDir_compact (a : Fin H) {f : Space H T → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (holDir a f) :=
  (hf.fderiv_apply ℝ _).add ((hf.fderiv_apply ℝ _).mul_left (f := fun _ => Complex.I))

/-- The same for a word of derivatives. -/
theorem holWord_compact (w : List (Fin H)) {f : Space H T → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (holWord w f) := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact holDir_compact a ih

/-- **The test field `φ + θ Q φ`**, with a new odd parameter `θ`, which is the first one. -/
def varyBy (Q : OddFieldMap odd H K) (φ : TestField odd H T σ J) : TestField odd H T (Unit ⊕ₗ σ) (J ⊕ J × K) where
  fn i := Sum.elim (φ.fn i) fun q =>
    ((-1 : ℂ) ^ (φ.forms (Q.target i q.2) q.1).card * Q.coeff i q.2) • holWord (Q.word i q.2) (φ.fn (Q.target i q.2) q.1)
  forms i := Sum.elim (φ.forms i) fun q => φ.forms (Q.target i q.2) q.1
  params i := Sum.elim (fun j => (φ.params i j).map (oldParam σ)) fun q =>
    insert (Sum.inlₗ ()) ((φ.params (Q.target i q.2) q.1).map (oldParam σ))
  smooth i := by
    rintro (j | q)
    · exact φ.smooth i j
    · exact contDiff_const.smul (holWord_smooth _ (φ.smooth _ _))
  compact i := by
    rintro (j | q)
    · exact φ.compact i j
    · exact (holWord_compact _ (φ.compact _ _)).smul_left (f := fun _ => _)
  parity i := by
    rintro (j | q) hn
    · simp only [Sum.elim_inl, Finset.card_map]
      exact φ.parity i j hn
    · have h1 : φ.fn (Q.target i q.2) q.1 ≠ 0 := fun h0 => hn (by
        simp only [Sum.elim_inr, h0]
        have h2 (w : List (Fin H)) : holWord w (0 : Space H T → ℂ) = 0 := by
          induction w with
          | nil => rfl
          | cons a w ih =>
            change holDir a (holWord w 0) = 0
            rw [ih]
            funext x
            simp [holDir, Frame.deriv, show (0 : Space H T → ℂ) = fun _ => 0 from rfl]
        rw [h2, smul_zero])
      have h2 : Sum.inlₗ () ∉ (φ.params (Q.target i q.2) q.1).map (oldParam σ) := fun hm => by
        obtain ⟨s, -, hs⟩ := Finset.mem_map.mp hm
        exact Sum.inr_ne_inl hs
      have h3 := φ.parity _ _ h1
      rw [Q.flip] at h3
      simp only [Sum.elim_inr]
      rw [Finset.card_insert_of_notMem h2, Finset.card_map, ← add_assoc, pow_succ, h3]
      cases odd i <;> simp

end TestField

/-- A property of the polynomials in the derivatives of the edges and the free letters which holds for words holds for all of them. -/
theorem edgeJets_induction {k m H : ℕ} {p : EdgeJets m (Fin k) H → Prop} (h0 : ∀ q l, p (edgeSymbol q l))
    (hadd : ∀ U V, p U → p V → p (U + V)) (hsmul : ∀ (c : ℂ) U, p U → p (c • U)) (U : EdgeJets m (Fin k) H) : p U := by
  suffices ∀ q l, p (edgeSymbol q l * U) by
    have h := this [] []
    rwa [show edgeSymbol ([] : List (Fin m × Fin H)) ([] : List (Fin k × Fin H)) = 1 by simp [edgeSymbol], one_mul] at h
  induction U using MvPolynomial.induction_on with
  | C c =>
    intro q l
    rw [mul_comm, MvPolynomial.C_mul']
    exact hsmul c _ (h0 q l)
  | add U V hU hV =>
    intro q l
    rw [mul_add]
    exact hadd _ _ (hU q l) (hV q l)
  | mul_X U j hU =>
    rintro q l
    obtain ⟨e | r, a⟩ := j
    · have h : edgeSymbol q l * (U * MvPolynomial.X (Sum.inl e, a)) = edgeSymbol ((e, a) :: q) l * U := by
        simp only [edgeSymbol, List.map_cons, List.prod_cons, shiftVar]
        ring
      rw [h]
      exact hU _ _
    · have h : edgeSymbol q l * (U * MvPolynomial.X (Sum.inr r, a)) = edgeSymbol q ((r, a) :: l) * U := by
        simp only [edgeSymbol, List.map_cons, List.prod_cons, freeVar]
        ring
      rw [h]
      exact hU _ _

/-- The derivatives along the word `w` of the free letter `r`. -/
def letterMonomial (m : ℕ) {k H : ℕ} (r : Fin k) (w : List (Fin H)) : EdgeJets m (Fin k) H :=
  (w.map fun a => freeVar m (r, a)).prod

/-- A derivative of the letter `r` can be written as a derivative of the function of this letter. -/
theorem edgeValue_letter {k n m H T : ℕ} (G : Graph n m) (ρ : Fin k → Fin n) (L : ℝ) (g : Fin k → Space H T → ℂ)
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i)) (hg' : ∀ i, HasCompactSupport (g i)) (hk : 0 < k) (D : Grassmann (PosDir k H T)) (r : Fin k)
    (w : List (Fin H)) (c : ℂ) (U : EdgeJets m (Fin k) H) :
    edgeValue G ρ (separatedForm (Function.update g r (c • holWord w (g r))) D) L U =
      c * edgeValue G ρ (separatedForm g D) L (letterMonomial m r w * U) := by
  have hu (i : Fin k) : ContDiff ℝ (⊤ : ℕ∞) (Function.update g r (c • holWord w (g r)) i) ∧
      HasCompactSupport (Function.update g r (c • holWord w (g r)) i) := by
    by_cases hi : i = r
    · subst hi
      rw [Function.update_self]
      exact ⟨contDiff_const.smul (holWord_smooth _ (hg i)), (TestField.holWord_compact _ (hg' i)).smul_left (f := fun _ => c)⟩
    · rw [Function.update_of_ne hi]
      exact ⟨hg i, hg' i⟩
  have h1 := separated_test g D hk hg hg'
  have h2 := separated_test _ D hk (fun i => (hu i).1) fun i => (hu i).2
  induction U using edgeJets_induction with
  | hadd U V hU hV => rw [map_add, hU, hV, mul_add, map_add, mul_add]
  | hsmul z U hU => rw [map_smul, hU, mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | h0 q l =>
    have h3 : letterMonomial m r w * edgeSymbol q l = edgeSymbol q ((w.reverse.map fun a => (r, a)) ++ l) := by
      simp only [edgeSymbol, letterMonomial, List.map_append, List.prod_append, List.map_map, Function.comp_def, List.map_reverse,
        List.prod_reverse, mul_assoc]
    have h4 : (fun z : Fin k → Space H T => ∏ i, Function.update g r (c • holWord w (g r)) i (z i)) =
        c • positionWord (w.reverse.map fun a => (r, a)) fun z => ∏ i, g i (z i) := by
      rw [positionWord_factor w r g hg]
      funext z
      rw [Pi.smul_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r), ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
        Function.update_self, Function.update_self, Pi.smul_apply, smul_mul_assoc]
      refine congrArg (fun x => c • (_ * x)) (Finset.prod_congr rfl fun i hi => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h3, edgeValue_symbol _ _ _ _ h2, edgeValue_symbol _ _ _ _ h1, ← G.WL_scale]
    refine congrArg (fun a => G.WL a _ L) (funext fun x => ?_)
    rw [Pi.smul_apply]
    unfold partialJet
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have h5 (f : Fin k → Space H T → ℂ) : Form.coeff I (separatedForm f D) =
        Grassmann.coeff I D • fun z => ∏ i, f i (z i) := by
      funext z
      rw [Form.coeff, separatedForm, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    have h6 (f : (Fin k → Space H T) → ℂ) : positionWord ((w.reverse.map fun a => (r, a)) ++ l) f =
        positionWord l (positionWord (w.reverse.map fun a => (r, a)) f) := by
      simp only [positionWord, List.foldl_append]
    rw [h5, h5, h4, positionWord_smul, positionWord_smul, positionWord_smul, h6]
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    ring

namespace TestField
open Operator MvPolynomial

variable {ι σ J K : Type} [LinearOrder σ] {odd : ι → Bool} {H T k n m : ℕ}

/-- The component of `φ + θ Q φ` in which the letter `r` has the term `κ` of `θ Q φ` and the other letters have the components of `φ`. -/
def markLetter (j : Fin k → J) (r : Fin k) (κ : K) : Fin k → J ⊕ J × K :=
  Function.update (fun i => Sum.inl (j i)) r (Sum.inr (j r, κ))

variable (Q : OddFieldMap odd H K) (φ : TestField odd H T σ J) (b : Fin k → ι) (j : Fin k → J) (r : Fin k) (κ : K)

/-- The labels of the letters after `Q` acts on the letter `r`. -/
abbrev markedLabels : Fin k → ι := Function.update b r (Q.target (b r) κ)

/-- The differentials in such a component are those of `φ` for the letters after `Q` acts on `r`. -/
theorem varyBy_forms (i : Fin k) : (φ.varyBy Q).forms (b i) (markLetter j r κ i) = φ.forms (markedLabels Q b r κ i) (j i) := by
  by_cases hi : i = r
  · subst hi; simp [markLetter, markedLabels, varyBy]
  · simp [markLetter, markedLabels, varyBy, Function.update_of_ne hi]

/-- The form of such a component is that of `φ` for the letters after `Q` acts on `r`, with the derivatives in `Q` on the letter `r`. -/
theorem varyBy_separated : (φ.varyBy Q).separated b (markLetter j r κ) =
    separatedForm (Function.update (fun i => φ.fn (markedLabels Q b r κ i) (j i)) r
      (((-1 : ℂ) ^ (φ.forms (markedLabels Q b r κ r) (j r)).card * Q.coeff (b r) κ) •
        holWord (Q.word (b r) κ) (φ.fn (markedLabels Q b r κ r) (j r)))) (φ.differentials (markedLabels Q b r κ) j) := by
  unfold separated
  congr 1
  · funext i
    by_cases hi : i = r
    · subst hi; simp [markLetter, markedLabels, varyBy]
    · simp [markLetter, markedLabels, varyBy, Function.update_of_ne hi]
  · unfold differentials
    exact congrArg _ (funext fun i => by rw [varyBy_forms])

/-- The differentials of a component have the parity of their number. -/
theorem differentials_parity : HasParity (∑ i, (φ.forms (b i) (j i)).card) (φ.differentials b j) := by
  have h {l m : ℕ} (u : Fin l → Grassmann (PosDir m H T)) (f : Fin l → ℕ) (hu : ∀ i, HasParity (f i) (u i)) :
      HasParity (∑ i, f i) (orderedProduct u) := by
    induction l with
    | zero => simp [orderedProduct, HasParity]
    | succ l ih =>
      rw [orderedProduct, Fin.sum_univ_succ]
      exact (hu 0).mul (ih _ _ fun i => hu i.succ)
  refine h _ _ fun i => ?_
  rw [← Finset.card_map]
  exact dilate_monomial (-1) _

/-- The derivatives of the functions do not change the parity of the differentials. -/
theorem partialJet_parity {d : ℕ} {a : Grassmann (PosDir k H T)} (ha : HasParity d a) (f : Fin k → Space H T → ℂ) (ρ : Fin k → Fin n)
    (l : List (Fin k × Fin H)) (x : Fin n → Space H T) : HasParity d (partialJet ρ l (separatedForm f a) x) := by
  refine .sum _ _ fun I _ => ?_
  by_cases hI : (-1 : ℂ) ^ I.card = (-1 : ℂ) ^ d
  · refine .smul (HasParity.map ?_ _) _
    rw [HasParity, ← hI]
    exact dilate_monomial (-1) I
  · have h1 : Grassmann.coeff I a = 0 := by
      have h2 := coeff_dilate (-1) I a
      rw [show dilate (-1) a = (-1 : ℂ) ^ d • a from ha, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left fun h => hI (sub_eq_zero.mp h).symm
    have h2 : Form.coeff I (separatedForm f a) = (0 : ℂ) • fun _ => 0 := by
      funext z
      rw [Form.coeff, separatedForm, map_smul, h1, smul_zero, zero_smul]
      rfl
    rw [h2, positionWord_smul, zero_smul, Pi.zero_apply, zero_smul]
    exact .zero _

/-- The value of a graph on a component of a test field is zero, unless the degree of its form has the right parity. -/
theorem edgeValue_degree (hk : 0 < k) (G : Graph n m) (ρ : Fin k → Fin n) (L : ℝ) (U : EdgeJets m (Fin k) H) :
    (-1 : ℂ) ^ (∑ i, (φ.forms (b i) (j i)).card) * edgeValue G ρ (φ.separated b j) L U =
      (-1 : ℂ) ^ ((H+T)*n + (H+T+1)*m) * edgeValue G ρ (φ.separated b j) L U := by
  induction U using edgeJets_induction with
  | hadd U V hU hV => rw [map_add, mul_add, hU, hV, mul_add]
  | hsmul z U hU => rw [map_smul, smul_eq_mul, mul_left_comm, hU, mul_left_comm]
  | h0 q l =>
    rw [edgeValue_symbol _ _ _ _ (φ.separated_regular b hk j), ← G.WL_involute, ← G.WL_scale]
    exact congrArg (fun a => G.WL a _ L) (funext fun x =>
      (partialJet_parity (φ.differentials_parity b j) _ ρ l x).involute_eq.symm)

/-- The parameters of the other letters do not contain `θ`. -/
theorem varyBy_params (i : Fin k) (hi : i ≠ r) :
    (φ.varyBy Q).params (b i) (markLetter j r κ i) = (φ.params (markedLabels Q b r κ i) (j i)).map (oldParam σ) := by
  simp [markLetter, markedLabels, varyBy, Function.update_of_ne hi]

/-- The parameters of the letter `r` are `θ` and those of `φ`. -/
theorem varyBy_params_self :
    (φ.varyBy Q).params (b r) (markLetter j r κ r) =
      insert (Sum.inlₗ ()) ((φ.params (markedLabels Q b r κ r) (j r)).map (oldParam σ)) := by
  simp [markLetter, markedLabels, varyBy]

omit [LinearOrder σ] in
/-- The new parameter is not one of the old ones. -/
theorem notMem_old (P : Finset σ) : Sum.inlₗ () ∉ P.map (oldParam σ) := fun h => by
  obtain ⟨s, -, hs⟩ := Finset.mem_map.mp h
  exact Sum.inr_ne_inl hs

variable [Fintype σ]

/-- A product of old parameters. -/
theorem monomial_old (P : Finset σ) : monomial (P.map (oldParam σ)) = oldMap σ (monomial P) :=
  monomial_map _ (fun _ _ h => Sum.Lex.inr h) P

/-- The product of `θ` and some old parameters, with `θ` in front. -/
theorem monomial_insert_old (P : Finset σ) : monomial (insert (Sum.inlₗ ()) (P.map (oldParam σ))) =
    newParam σ * monomial (P.map (oldParam σ)) := by
  have hl {s} (hs : s ∈ P.map (oldParam σ)) : ¬ s < Sum.inlₗ () := by
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hs
    exact Sum.Lex.not_inr_lt_inl
  rw [newParam, θ_mul_monomial (notMem_old P) fun i => Finset.mem_insert,
    Finset.filter_eq_empty_iff.mpr fun {s} => hl, Finset.card_empty, pow_zero, one_smul]

/-- The sign for exchanging `θ` and a product of parameters. -/
theorem monomial_newParam (P : Finset (Unit ⊕ₗ σ)) :
    monomial P * newParam σ = (-1 : ℂ) ^ P.card • (newParam σ * monomial P) := by
  have h := (show HasParity P.card (monomial P) from dilate_monomial (-1) P).comm (hasParity_θ (Sum.inlₗ ()))
  rwa [mul_one] at h

/-- The product of the parameters of such a component is `θ` times that of `φ` for the letters after `Q` acts on `r`, up to a sign. -/
theorem varyBy_coefficient : (φ.varyBy Q).coefficient b (markLetter j r κ) =
    (-1 : ℂ) ^ ((∑ i, if i < r then (φ.params (markedLabels Q b r κ i) (j i)).card else 0) +
      ∑ i, if r < i then (φ.forms (markedLabels Q b r κ i) (j i)).card else 0) •
        (newParam σ * oldMap σ (φ.coefficient (markedLabels Q b r κ) j)) := by
  let p (i : Fin k) := (φ.params (markedLabels Q b r κ i) (j i)).map (oldParam σ)
  have h1 : (φ.varyBy Q).coefficient b (markLetter j r κ) =
      Koszul.collect (fun i => (φ.forms (markedLabels Q b r κ i) (j i)).card)
        (Function.update (fun i => (p i).card) r ((p r).card + 1))
        (Function.update (fun i => monomial (p i)) r (newParam σ * monomial (p r))) Finset.univ := by
    unfold coefficient
    congr 1
    · exact funext fun i => by rw [varyBy_forms]
    · funext i
      by_cases hi : i = r
      · subst hi
        rw [Function.update_self, varyBy_params_self, Finset.card_insert_of_notMem (notMem_old _)]
      · rw [Function.update_of_ne hi, varyBy_params _ _ _ _ _ _ _ hi]
    · funext i
      by_cases hi : i = r
      · subst hi
        rw [Function.update_self, varyBy_params_self, monomial_insert_old]
      · rw [Function.update_of_ne hi, varyBy_params _ _ _ _ _ _ _ hi]
  rw [h1, Koszul.collect_front _ (fun i => (p i).card) _ _ _ fun i => monomial_newParam _, Function.update_eq_self]
  simp only [p, Finset.card_map, monomial_old]
  congr 2
  exact (Koszul.collect_map _ _ _ _ (oldMap σ)).symm

end TestField

namespace TestField
open Operator MvPolynomial

variable {ι σ J K : Type} [LinearOrder σ] [Fintype σ] {odd : ι → Bool} {H T k n m : ℕ}

/-- The new parameter of one factor of a product of parameters can be written in front. -/
theorem collect_insert (f : Fin k → ℕ) (p : Fin k → Finset (Unit ⊕ₗ σ)) (r : Fin k) (P : Finset σ)
    (h : p r = insert (Sum.inlₗ ()) (P.map (oldParam σ))) :
    ∃ c : ℂ, Koszul.collect f (fun i => (p i).card) (fun i => monomial (p i)) Finset.univ =
      c • (newParam σ * Koszul.collect f (fun i => (Function.update p r (P.map (oldParam σ)) i).card)
        (fun i => monomial (Function.update p r (P.map (oldParam σ)) i)) Finset.univ) := by
  let p₀ := Function.update p r (P.map (oldParam σ))
  have h1 := Koszul.collect_front f (fun i => (p₀ i).card) (fun i => monomial (p₀ i)) r (monomial (p₀ r))
    fun i => monomial_newParam (p₀ i)
  have h2 : p₀ r = P.map (oldParam σ) := Function.update_self _ _ _
  rw [Function.update_eq_self] at h1
  refine ⟨_, Eq.trans ?_ h1⟩
  congr 1 <;> funext i <;> by_cases hi : i = r
  · subst hi; rw [Function.update_self, h2, h, Finset.card_insert_of_notMem (notMem_old _)]
  · rw [Function.update_of_ne hi]; simp only [p₀, Function.update_of_ne hi]
  · subst hi; rw [Function.update_self, h2, h, monomial_insert_old]
  · rw [Function.update_of_ne hi]; simp only [p₀, Function.update_of_ne hi]

/-- The product of the parameters is zero if two components belong to `θ Q φ`. -/
theorem collect_two (f : Fin k → ℕ) (p : Fin k → Finset (Unit ⊕ₗ σ)) {r r' : Fin k} (hr : r' ≠ r) {P P' : Finset σ}
    (h : p r = insert (Sum.inlₗ ()) (P.map (oldParam σ))) (h' : p r' = insert (Sum.inlₗ ()) (P'.map (oldParam σ))) :
    Koszul.collect f (fun i => (p i).card) (fun i => monomial (p i)) Finset.univ = 0 := by
  obtain ⟨c, hc⟩ := collect_insert f p r P h
  obtain ⟨c', hc'⟩ := collect_insert f (Function.update p r (P.map (oldParam σ))) r' P' (by rw [Function.update_of_ne hr, h'])
  rw [hc, hc', mul_smul_comm, ← mul_assoc, newParam, θ_mul_self, zero_mul, smul_zero, smul_zero]

variable (Q : OddFieldMap odd H K) (φ : TestField odd H T σ J) (b : Fin k → ι)

/-- Only the components with one term of `θ Q φ` contribute to the coefficient of `θ`. -/
theorem firstCoeff_varyBy_zero (c : Fin k → J ⊕ J × K) (hc : ∀ (j : Fin k → J) r κ, markLetter j r κ ≠ c) :
    firstCoeff σ ((φ.varyBy Q).coefficient b c) = 0 := by
  by_cases h1 : ∃ r q, c r = Sum.inr q
  · obtain ⟨r, q, hr⟩ := h1
    by_cases h2 : ∃ r' q', r' ≠ r ∧ c r' = Sum.inr q'
    · obtain ⟨r', q', hne, hr'⟩ := h2
      have h3 : (φ.varyBy Q).coefficient b c = 0 := by
        unfold coefficient
        exact collect_two _ (fun i => (φ.varyBy Q).params (b i) (c i)) hne (P := φ.params (Q.target (b r) q.2) q.1)
          (P' := φ.params (Q.target (b r') q'.2) q'.1) (by rw [hr]; rfl) (by rw [hr']; rfl)
      rw [h3, map_zero]
    · push Not at h2
      have h4 (i : Fin k) : ∃ x : J, (i = r → x = q.1) ∧ (i ≠ r → c i = Sum.inl x) := by
        by_cases hi : i = r
        · exact ⟨q.1, fun _ => rfl, fun h => absurd hi h⟩
        · rcases h5 : c i with x | q'
          · exact ⟨x, fun h => absurd h hi, fun _ => rfl⟩
          · exact absurd h5 (h2 i q' hi)
      choose j hj using h4
      refine (hc j r q.2 (funext fun i => ?_)).elim
      by_cases hi : i = r
      · subst hi
        rw [markLetter, Function.update_self, (hj i).1 rfl, hr]
      · rw [markLetter, Function.update_of_ne hi, (hj i).2 hi]
  · push Not at h1
    have h4 (i : Fin k) : ∃ x : J, c i = Sum.inl x := by
      rcases h5 : c i with x | q
      · exact ⟨x, rfl⟩
      · exact absurd h5 (h1 i q)
    choose j hj using h4
    have h5 : (φ.varyBy Q).coefficient b c = oldMap σ (φ.coefficient b j) := by
      unfold coefficient
      rw [Koszul.collect_map]
      congr 1 <;> funext i <;> rw [hj i]
      · rfl
      · exact Finset.card_map _
      · exact monomial_old _
    rw [h5, (firstCoeff_oldMap _).1]

/-- The letter, the term of `Q` and the components of `φ` can be recovered from the component of `φ + θ Q φ`. -/
theorem markLetter_injective : Function.Injective fun q : (Fin k × K) × (Fin k → J) => markLetter q.2 q.1.1 q.1.2 := by
  rintro ⟨⟨r, κ⟩, j⟩ ⟨⟨r', κ'⟩, j'⟩ h
  have h1 (i) := congrFun h i
  simp only [markLetter] at h1
  have hr : r = r' := by
    by_contra hn
    have := h1 r
    rw [Function.update_self, Function.update_of_ne hn] at this
    cases this
  subst hr
  have h2 := h1 r
  rw [Function.update_self, Function.update_self] at h2
  have h3 := Prod.ext_iff.mp (Sum.inr.inj h2)
  have h4 : j = j' := funext fun i => by
    by_cases hi : i = r
    · subst hi; exact h3.1
    · have := h1 i
      rw [Function.update_of_ne hi, Function.update_of_ne hi] at this
      exact Sum.inl.inj this
  rw [h4, show κ = κ' from h3.2]

variable [Fintype J] [Fintype K]

/-- **The coefficient of `θ` in the value of a graph** for the test field `φ + θ Q φ`: the sum over the free letters on which `Q` acts. -/
theorem evaluateEdges_varyBy (hk : 0 < k) (ρ : Fin k → Fin (n+1)) (G : Graph (n+1) m) (L : ℝ) (U : EdgeJets m (Fin k) H) :
    firstCoeff σ ((φ.varyBy Q).evaluateEdges b ρ G L U) = (-1 : ℂ) ^ ((H+T)*(n+1) + (H+T+1)*m) •
      ∑ r, ∑ κ, (wordPrefixSign odd b r * Q.coeff (b r) κ) •
        φ.evaluateEdges (Function.update b r (Q.target (b r) κ)) ρ G L (letterMonomial m r (Q.word (b r) κ) * U) := by
  rw [evaluateEdges_apply, map_sum]
  simp only [map_smul]
  rw [← Fintype.sum_of_injective (fun q : (Fin k × K) × (Fin k → J) => markLetter q.2 q.1.1 q.1.2) markLetter_injective
    (fun q => edgeValue G ρ ((φ.varyBy Q).separated b (markLetter q.2 q.1.1 q.1.2)) L U •
      firstCoeff σ ((φ.varyBy Q).coefficient b (markLetter q.2 q.1.1 q.1.2))) _ (fun c hc => ?_) fun _ => rfl]
  swap
  · rw [firstCoeff_varyBy_zero Q φ b c fun j r κ h => hc ⟨((r, κ), j), h⟩, smul_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [evaluateEdges_apply, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let b' := markedLabels Q b r κ
  let f (i : Fin k) := (φ.forms (b' i) (j i)).card
  let t (i : Fin k) := (φ.params (b' i) (j i)).card
  rw [varyBy_separated, edgeValue_letter G ρ L (fun i => φ.fn (b' i) (j i)) (fun i => φ.smooth _ _) (fun i => φ.compact _ _) hk,
    varyBy_coefficient, map_smul, (firstCoeff_oldMap _).2]
  change ((-1 : ℂ) ^ f r * Q.coeff (b r) κ * edgeValue G ρ (φ.separated b' j) L (letterMonomial m r (Q.word (b r) κ) * U)) •
      ((-1 : ℂ) ^ ((∑ i, if i < r then t i else 0) + ∑ i, if r < i then f i else 0) • φ.coefficient b' j) =
    (-1 : ℂ) ^ ((H+T)*(n+1) + (H+T+1)*m) • (wordPrefixSign odd b r * Q.coeff (b r) κ) •
      edgeValue G ρ (φ.separated b' j) L (letterMonomial m r (Q.word (b r) κ) * U) • φ.coefficient b' j
  have h1 := φ.edgeValue_degree b' j hk G ρ L (letterMonomial m r (Q.word (b r) κ) * U)
  generalize hE : edgeValue G ρ (φ.separated b' j) L (letterMonomial m r (Q.word (b r) κ) * U) = E at h1 ⊢
  by_cases hE0 : E = 0
  · simp only [hE0, mul_zero, zero_smul, smul_zero]
  have h2 (i : Fin k) : (-1 : ℂ) ^ (f i + t i) = (-1 : ℂ) ^ (odd (b' i)).toNat := by
    refine φ.parity _ _ fun h0 => hE0 ?_
    rw [← hE, show φ.separated b' j = 0 from funext fun x => by
      rw [separated, separatedForm, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; rfl), zero_smul]; rfl]
    exact edgeValue_zero _ _ _ _
  have h3 : wordPrefixSign odd b r = (-1 : ℂ) ^ ∑ i, if i < r then f i + t i else 0 := by
    rw [wordPrefixSign, ← Finset.prod_pow_eq_pow_sum, Finset.card_filter, ← Finset.prod_pow_eq_pow_sum, oddPlaces, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i < r
    · rw [ite_eq_left hi, ite_eq_left hi, h2, show b' i = b i from Function.update_of_ne hi.ne _ _]
      cases odd (b i) <;> simp
    · rw [ite_eq_right hi, ite_eq_right hi, pow_zero]
      split_ifs <;> rfl
  have h4 : ∑ i, f i = (∑ i, if i < r then f i else 0) + f r + ∑ i, if r < i then f i else 0 := by
    rw [← Finset.sum_ite_eq' Finset.univ r f |>.trans (ite_eq_left (Finset.mem_univ r)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i r with hi | hi | hi
    · simp [hi, hi.ne, hi.not_gt]
    · subst hi; simp
    · simp [hi, hi.ne', hi.not_gt]
  have h5 : (∑ i, if i < r then f i + t i else 0) = (∑ i, if i < r then f i else 0) + ∑ i, if i < r then t i else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  simp only [smul_smul]
  congr 1
  have h6 (x : ℕ) : (-1 : ℂ) ^ x * (-1 : ℂ) ^ x = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h7 : (-1 : ℂ) ^ ((H+T)*(n+1) + (H+T+1)*m) * E = (-1 : ℂ) ^ (∑ i, f i) * E := h1.symm
  rw [show (-1 : ℂ) ^ ((H+T)*(n+1) + (H+T+1)*m) * (wordPrefixSign odd b r * Q.coeff (b r) κ * E) =
    wordPrefixSign odd b r * Q.coeff (b r) κ * ((-1 : ℂ) ^ ((H+T)*(n+1) + (H+T+1)*m) * E) by ring, h7, h3, h4, h5]
  simp only [pow_add]
  linear_combination (-(-1 : ℂ) ^ f r * (-1 : ℂ) ^ (∑ i, if i < r then t i else 0) * (-1 : ℂ) ^ (∑ i, if r < i then f i else 0) *
    Q.coeff (b r) κ * E) * h6 (∑ i, if i < r then f i else 0)

end TestField

namespace OddFieldMap
open Operator MvPolynomial
variable {ι K : Type} {odd : ι → Bool} {H : ℕ} (Q : OddFieldMap odd H K)

/-- The polynomial in the derivatives of the term `κ` of `(Q φ)_i`. -/
def poly (i : ι) (κ : K) : MvPolynomial (Fin H) ℂ := C (Q.coeff i κ) * ((Q.word i κ).map X).prod

end OddFieldMap

namespace TestField
open Operator MvPolynomial

variable {ι σ J K : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype K] {odd : ι → Bool} {H T k n m : ℕ}
variable (Q : OddFieldMap odd H K) (φ : TestField odd H T σ J) (b : Fin k → ι)

/-- The coefficient of `θ` as a function of the derivatives at the ends of the edges and of the free letters. -/
theorem exteriorValue_varyBy (hk : 0 < k) (ρ : Fin k → Fin (n+1)) (G : Graph (n+1) m) (L : ℝ) (U : Jets (Letter m (Fin k)) H) :
    firstCoeff σ ((φ.varyBy Q).exteriorValue b ρ G L U) = (-1 : ℂ) ^ ((H+T)*(n+1) + (H+T+1)*m) •
      ∑ r, ∑ κ, wordPrefixSign odd b r •
        φ.exteriorValue (Function.update b r (Q.target (b r) κ)) ρ G L (freeLift r (Q.poly (b r) κ) * U) := by
  unfold exteriorValue
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [evaluateEdges_varyBy Q φ b hk]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun κ _ => ?_)
  have h1 : differences m (Fin k) H (freeLift r (Q.poly (b r) κ)) = C (Q.coeff (b r) κ) * letterMonomial m r (Q.word (b r) κ) := by
    rw [OddFieldMap.poly, map_mul, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map, letterMonomial, ← algebraMap_eq,
      AlgHom.commutes, AlgHom.commutes]
    congr 2
    refine List.map_congr_left fun a _ => ?_
    simp [freeLift, differences, freeVar]
  rw [map_mul (differences m (Fin k) H), h1, mul_assoc, C_mul', map_smul, smul_smul]

/-- The value of a word at a single vertex as the value of the graph with one vertex and no edges. -/
theorem integrateJets_eq (hk : 0 < k) (U : Jets (Fin k) H) : φ.integrateJets b U =
    φ.evaluateEdges b (fun _ => (0 : Fin 1)) pointGraph 0 (rename (Prod.map Sum.inr id) U) := by
  rw [integrateJets_apply, evaluateEdges_apply]
  refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
  induction U using MvPolynomial.induction_on' with
  | add U V hU hV => rw [map_add, hU, hV, map_add, map_add]
  | monomial p c =>
    rw [show monomial p c = c • monomial p (1 : ℂ) by rw [← map_smul, smul_eq_mul, mul_one], map_smul, map_smul, map_smul]
    congr 1
    have h1 : rename (Prod.map Sum.inr id) (monomial p (1 : ℂ)) =
        edgeSymbol ([] : List (Fin 0 × Fin H)) (Finsupp.toMultiset p).toList := by
      rw [← Graph.variablesOf_list, Graph.variablesOf, map_list_prod, List.map_map, edgeSymbol, List.map_nil, List.prod_nil, mul_one]
      refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
      simp [freeVar]
      rfl
    rw [h1, edgeValue_symbol _ _ _ _ (φ.separated_regular b hk j), Graph.WL_single, vertexJet_monomial]

/-- The same for a single vertex. -/
theorem integrateJets_varyBy (hk : 0 < k) (U : Jets (Fin k) H) :
    firstCoeff σ ((φ.varyBy Q).integrateJets b U) = (-1 : ℂ) ^ (H+T) •
      ∑ r, ∑ κ, wordPrefixSign odd b r •
        φ.integrateJets (Function.update b r (Q.target (b r) κ)) (placeJet r (Q.poly (b r) κ) * U) := by
  rw [integrateJets_eq _ b hk, evaluateEdges_varyBy Q φ b hk]
  refine congrArg₂ (· • ·) (by simp) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun κ _ => ?_)
  have h1 : rename (Prod.map Sum.inr id) (placeJet r (Q.poly (b r) κ)) = C (Q.coeff (b r) κ) * letterMonomial 0 r (Q.word (b r) κ) := by
    rw [OddFieldMap.poly, map_mul, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map, letterMonomial, ← algebraMap_eq,
      AlgHom.commutes, AlgHom.commutes]
    congr 2
    refine List.map_congr_left fun a _ => ?_
    simp [placeJet, freeVar]
  rw [integrateJets_eq _ _ hk, map_mul (rename (Prod.map Sum.inr id)), h1, mul_assoc, C_mul', map_smul, smul_smul]

end TestField

end Pairing
end HTProof
end

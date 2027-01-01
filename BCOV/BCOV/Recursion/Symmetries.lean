module

public import BCOV.Recursion.LinearChanges
public import BCOV.Recursion.FormMatrices

/-!
# The symmetries of the universal algebra as linear changes of the coordinates

The action `univSl3Alg M` of a matrix `M` of determinant one on the universal algebra realizes the transposed matrix (`realizes_sl3`), and
the scaling automorphism `scaledUnivAlg s` realizes `s⁻²` times the unit matrix (`realizes_scaled`). So the contraction with the Casimir
element commutes with them (`casimir_sl3`, `casimir_scaled`).
-/

@[expose] public section
noncomputable section

namespace BCOV.Recursion

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg
open HTProof.Graded (Cochain ChainLetter mom form lettersIn average cyclicSpace vectorChange)
open MvPolynomial (X)
open scoped Classical

/-! ### Traces -/

/-- **Traces.** It is enough to know the action on the traces of the necklaces. -/
theorem realizes_word {T : UnivAlg →ₐ[ℂ] UnivAlg} {A : Matrix (Fin 3) (Fin 3) ℂ}
    (h : ∀ (m : Necklace) (n : ℕ), m.word.length = n + 1 → T (univGen (.trace m)) = ofWord n (vectorChange A (wordMono m.word)))
    (lam : ℂ) (n : ℕ) {Z : Cochain 3} (hZ : Z ∈ cyclicSpace n) :
    T (toUniv lam (.word n) Z) = toUniv lam (.word n) (vectorChange A Z) := by
  have hv {Y : Cochain 3} (hY : Y ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
      vectorChange A Y ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1)) :=
    HTProof.Graded.vectorChange_lettersIn A (fun _ _ _ h => h) (fun _ _ h => h) hY
  have h0 {Y : Cochain 3} (hY : Y ∈ lettersIn _ (ChainLetter.VectorsUpto (n + 1))) :
      ofWord n (vectorChange A (((n + 1 : ℕ) : ℂ)⁻¹ • average n Y)) = ofWord n (vectorChange A Y) := by
    rw [map_smul, HTProof.Graded.vectorChange_average, map_smul, ofWord_average (hv hY), inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero)]
  have h1 : ∀ w : List (Fin 3 → ℕ), w.length = n + 1 → T (ofWord n (cyclicMono n w)) = ofWord n (vectorChange A (cyclicMono n w)) :=
    fun w hw => by
      rw [ofWord_cyclicMono hw]
      rcases cyclicMono_necklace hw with ⟨h2, h3⟩ | ⟨m, c, hm, h2, h3⟩
      · rw [h2, h3, map_zero, map_zero, map_zero]
      · rw [h2, h3, map_smul, map_smul, map_smul, h m n hm, cyclicMono, h0 (wordMono_mem hm)]
  have h2 : Z = ((n + 1 : ℕ) : ℂ)⁻¹ • average n Z := by
    rw [HTProof.Graded.average_of_turn hZ.2, inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero)]
  have h3 := words_ext (A := T.toLinearMap ∘ₗ ofWord n ∘ₗ (((n + 1 : ℕ) : ℂ)⁻¹ • average n))
    (B := ofWord n ∘ₗ (vectorChange A).toLinearMap ∘ₗ (((n + 1 : ℕ) : ℂ)⁻¹ • average n)) (fun w hw => h1 w hw) hZ.1
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply] at h3
  rw [← h2] at h3
  rw [toUniv_word, toUniv_word, map_smul, h3]

/-- The linear change of the coordinates on the commutative polynomials in the momenta. -/
def glMv (M : Matrix (Fin 3) (Fin 3) ℂ) : Momenta →ₐ[ℂ] Momenta := MvPolynomial.aeval fun x : ℕ × Fin 3 => ∑ b, M x.2 b • X (x.1, b)

theorem toMv_vectorChange (M : Matrix (Fin 3) (Fin 3) ℂ) (Z : Cochain 3) : toMv (vectorChange M.transpose Z) = glMv M (toMv Z) := by
  refine AlgHom.congr_fun (φ₁ := toMv.comp (vectorChange M.transpose)) (φ₂ := (glMv M).comp toMv) (HTProof.Graded.algHom_ext fun x => ?_) Z
  match x with
  | .mom j a =>
    change toMv (vectorChange M.transpose (mom j a)) = glMv M (toMv (mom j a))
    rw [HTProof.Graded.vectorChange_mom, toMv_mom, glMv, MvPolynomial.aeval_X, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, toMv_mom, Matrix.transpose_apply]
  | .form a =>
    change toMv (vectorChange M.transpose (form a)) = glMv M (toMv (form a))
    rw [HTProof.Graded.vectorChange_form, toMv_form, map_zero, map_sum]
    exact Finset.sum_eq_zero fun b _ => by rw [map_smul, toMv_form, smul_zero]

/-- The monomials after a linear change. -/
theorem glPoly_orders (M : Matrix (Fin 3) (Fin 3) ℂ) (q : Fin 3 → ℕ) :
    glPoly M (orders q) = ∑ r ∈ (glPolyMultiCoeff M q).support, glPolyMultiCoeff M q r • orders r := by
  have hmon (p : Fin 3 →₀ ℕ) (z : ℂ) : MvPolynomial.monomial p z = z • orders (Finsupp.equivFunOnFinite p) := by
    rw [orders, MvPolynomial.monomial_eq, MvPolynomial.smul_eq_C_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl
  conv_lhs => rw [(glPoly M (orders q)).as_sum]
  refine Finset.sum_bij (fun p _ => Finsupp.equivFunOnFinite p) (fun p hp => ?_) (fun p _ p' _ h => Finsupp.equivFunOnFinite.injective h)
    (fun r hr => ⟨Finsupp.equivFunOnFinite.symm r, ?_, Finsupp.equivFunOnFinite.apply_symm_apply r⟩) fun p _ => ?_
  · rw [Finsupp.mem_support_iff, glPolyMultiCoeff_apply, Finsupp.equivFunOnFinite.symm_apply_apply]
    exact MvPolynomial.mem_support_iff.mp hp
  · rw [Finsupp.mem_support_iff, glPolyMultiCoeff_apply] at hr
    exact MvPolynomial.mem_support_iff.mpr hr
  · rw [glPolyMultiCoeff_apply, Finsupp.equivFunOnFinite.symm_apply_apply, hmon]

theorem glMv_letterPoly (M : Matrix (Fin 3) (Fin 3) ℂ) (j : ℕ) (q : Fin 3 → ℕ) :
    glMv M (letterPoly j q) = ∑ r ∈ (glPolyMultiCoeff M q).support, glPolyMultiCoeff M q r • letterPoly j r := by
  have h1 (q : Fin 3 → ℕ) : letterPoly j q = MvPolynomial.rename (fun a => (j, a)) (orders q) := by
    rw [letterPoly, orders, map_prod]
    exact Finset.prod_congr rfl fun a _ => by rw [map_pow, MvPolynomial.rename_X]
  have h2 (f : MvPolynomial (Fin 3) ℂ) : glMv M (MvPolynomial.rename (fun a => (j, a)) f) = MvPolynomial.rename (fun a => (j, a)) (glPoly M f) := by
    refine AlgHom.congr_fun (φ₁ := (glMv M).comp (MvPolynomial.rename fun a => (j, a)))
      (φ₂ := (MvPolynomial.rename fun a => (j, a)).comp (glPoly M)) (MvPolynomial.algHom_ext fun a => ?_) f
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, glMv, MvPolynomial.aeval_X, glPoly_X, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, MvPolynomial.rename_X]
  rw [h1, h2, glPoly_orders, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [map_smul, h1]

theorem wordPoly_eq_prod (j : ℕ) (w : List (Fin 3 → ℕ)) : wordPoly j w = ∏ t : Fin w.length, letterPoly (j + t) w[t] := by
  induction w generalizing j with
  | nil => rfl
  | cons q w ih =>
    rw [wordPoly, ih]
    change _ = ∏ t : Fin (w.length + 1), letterPoly (j + t) (q :: w)[t]
    rw [Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun t _ => ?_)
    rw [Fin.val_succ, show j + ((t : ℕ) + 1) = j + 1 + t by omega]
    rfl

/-- **The action of a matrix on the trace of a word**, as a linear change of the coordinates. -/
theorem univGlTrace_eq (M : Matrix (Fin 3) (Fin 3) ℂ) {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) :
    univGlTrace M w = ofWord n (vectorChange M.transpose (wordMono w)) := by
  have h1 : univGlTrace M w = ∑ r ∈ Fintype.piFinset (fun t : Fin w.length => (glPolyMultiCoeff M (w[t])).support),
      (∏ t : Fin w.length, glPolyMultiCoeff M (w[t]) (r t)) • univTrace ((List.finRange w.length).map r) := by
    cases w with
    | nil => simp at hw
    | cons q w => rfl
  rw [h1, ofWord_apply, toMv_vectorChange, toMv_wordMono, wordPoly_eq_prod, map_prod, Finset.prod_congr rfl fun t _ => glMv_letterPoly M _ _,
    Finset.prod_univ_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hlen : ((List.finRange w.length).map r).length = w.length := by rw [List.length_map, List.length_finRange]
  rw [Finset.prod_smul, map_smul, ← traceMv_wordPoly (n := n) (by rw [hlen, hw]), wordPoly_eq_prod]
  refine congrArg (fun f => _ • traceMv n f) (Fintype.prod_equiv (finCongr hlen) _ _ fun t => ?_)
  simp only [zero_add, Fin.getElem_fin, List.getElem_map, List.getElem_finRange, finCongr_apply, Fin.val_cast]
  rfl

/-! ### Closed fields -/

theorem X_mul_orders (a : Fin 3) (p : Fin 3 → ℕ) : X a * orders p = orders (p + Pi.single a 1) := by
  have h (r : Fin 3 → ℕ) : orders r = (X a : MvPolynomial (Fin 3) ℂ) ^ r a * ∏ b ∈ Finset.univ.erase a, X b ^ r b :=
    (Finset.mul_prod_erase Finset.univ (fun b => (X b : MvPolynomial (Fin 3) ℂ) ^ r b) (Finset.mem_univ a)).symm
  rw [h, h, ← mul_assoc, Pi.add_apply, Pi.single_eq_same, pow_succ']
  congr 1
  exact Finset.prod_congr rfl fun b hb => by rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hb), add_zero]

theorem basisMonomials_eq (p : Fin 3 →₀ ℕ) : MvPolynomial.basisMonomials (Fin 3) ℂ p = orders p := by
  rw [MvPolynomial.coe_basisMonomials]
  change MvPolynomial.monomial p 1 = orders p
  rw [orders, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]

/-- The symbols with the components `J`, for polynomials in the momentum. -/
def symPoly (J : Finset (Fin 3)) : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] ClosedSpan :=
  (MvPolynomial.basisMonomials (Fin 3) ℂ).constr ℂ fun p => sym J p

theorem symPoly_orders (J : Finset (Fin 3)) (p : Fin 3 → ℕ) : symPoly J (orders p) = sym J p := by
  have h := (MvPolynomial.basisMonomials (Fin 3) ℂ).constr_basis ℂ (fun p => sym J p) (Finsupp.equivFunOnFinite.symm p)
  rw [basisMonomials_eq] at h
  exact h

theorem symPoly_X_mul (J : Finset (Fin 3)) (a : Fin 3) (f : MvPolynomial (Fin 3) ℂ) : symPoly J (X a * f) = mulMom a (symPoly J f) := by
  refine LinearMap.congr_fun (f := symPoly J ∘ₗ LinearMap.mulLeft ℂ (X a)) (g := mulMom a ∘ₗ symPoly J)
    ((MvPolynomial.basisMonomials (Fin 3) ℂ).ext fun p => ?_) f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, basisMonomials_eq, X_mul_orders, symPoly_orders,
    symPoly_orders, mulMom_sym]

theorem mulForm_symPoly (b : Fin 3) (K : Finset (Fin 3)) (f : MvPolynomial (Fin 3) ℂ) :
    mulForm b (symPoly K f) = if b ∈ K then insertSign b (K.erase b) • symPoly (K.erase b) f else 0 := by
  refine LinearMap.congr_fun (f := mulForm b ∘ₗ symPoly K) (g := if b ∈ K then insertSign b (K.erase b) • symPoly (K.erase b) else 0)
    ((MvPolynomial.basisMonomials (Fin 3) ℂ).ext fun p => ?_) f |>.trans ?_
  · rw [LinearMap.comp_apply, symPoly, Module.Basis.constr_basis, mulForm_sym]
    split_ifs
    · rw [LinearMap.smul_apply, symPoly, Module.Basis.constr_basis]
    · rfl
  · split_ifs <;> rfl

/-- **The action of a matrix of determinant one on the symbols** of the closed fields. -/
def symChange (M : Matrix (Fin 3) (Fin 3) ℂ) : Module.End ℂ ClosedSpan :=
  onSym fun I p => ∑ J, sl3PolyMat M I J • symPoly J (glPoly M (orders p))

theorem symChange_sym (M : Matrix (Fin 3) (Fin 3) ℂ) (I : Finset (Fin 3)) (p : Fin 3 → ℕ) :
    symChange M (sym I p) = ∑ J, sl3PolyMat M I J • symPoly J (glPoly M (orders p)) := onSym_sym _ I p

theorem symChange_mulMom (M : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 3) (v : ClosedSpan) :
    symChange M (mulMom a v) = ∑ b, M a b • mulMom b (symChange M v) := by
  refine LinearMap.congr_fun (f := symChange M ∘ₗ mulMom a) (g := ∑ b, M a b • mulMom b ∘ₗ symChange M) (sym_ext fun I p => ?_) v |>.trans ?_
  · have h2 (J : Finset (Fin 3)) : symPoly J (glPoly M (orders (p + Pi.single a 1))) =
        ∑ b, M a b • mulMom b (symPoly J (glPoly M (orders p))) := by
      rw [← X_mul_orders, map_mul, glPoly_X, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [smul_mul_assoc, map_smul, symPoly_X_mul]
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, mulMom_sym, symChange_sym, h2, map_sum, map_smul,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun J _ => smul_comm _ _ _
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

theorem symChange_mulForm {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.det = 1) (a : Fin 3) (v : ClosedSpan) :
    symChange M (mulForm a v) = ∑ b, M a b • mulForm b (symChange M v) := by
  refine LinearMap.congr_fun (f := symChange M ∘ₗ mulForm a) (g := ∑ b, M a b • mulForm b ∘ₗ symChange M) (sym_ext fun I p => ?_) v |>.trans ?_
  · simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, mulForm_sym, symChange_sym, map_sum, map_smul, mulForm_symPoly]
    -- the sets `K` which contain `b` are the sets `insert b J` with `b ∉ J`
    have h1 (b : Fin 3) (f : MvPolynomial (Fin 3) ℂ) :
        ∑ K, sl3PolyMat M I K • (if b ∈ K then insertSign b (K.erase b) • symPoly (K.erase b) f else 0) =
          ∑ J, if b ∉ J then (sl3PolyMat M I (insert b J) * insertSign b J) • symPoly J f else 0 := by
      simp only [smul_ite, smul_zero, smul_smul]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun K => K.erase b) (fun J => insert b J) (fun K _ => ?_) (fun J _ => ?_) (fun K hK => ?_) (fun J hJ => ?_)
        fun K hK => ?_
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase b K⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self b J⟩
      · exact Finset.insert_erase (Finset.mem_filter.mp hK).2
      · exact Finset.erase_insert (Finset.mem_filter.mp hJ).2
      · rw [Finset.insert_erase (Finset.mem_filter.mp hK).2]
    have h2 : symChange M (if a ∈ I then insertSign a (I.erase a) • sym (I.erase a) p else 0) =
        ∑ J, (if a ∈ I then insertSign a (I.erase a) * sl3PolyMat M (I.erase a) J else 0) • symPoly J (glPoly M (orders p)) := by
      split_ifs
      · rw [map_smul, symChange_sym, Finset.smul_sum]
        exact Finset.sum_congr rfl fun J _ => smul_smul _ _ _
      · rw [map_zero]
        exact (Finset.sum_eq_zero fun J _ => zero_smul _ _).symm
    rw [h2, Finset.sum_congr rfl fun b _ => congrArg (M a b • ·) (h1 b _)]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [sl3PolyMat_mulForm M hM I J a, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ J
    · rw [ite_eq_left hb, ite_eq_right (not_not.mpr hb), zero_smul, smul_zero]
    · rw [ite_eq_right hb, ite_eq_left hb, smul_smul]
      congr 1
      ring
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

/-- **The action of a matrix of determinant one on forms** is the linear change of the coordinates. -/
theorem ofForm_vectorChange {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.det = 1) (Z : Cochain 3) :
    ofForm (vectorChange M.transpose Z) = symChange M (ofForm Z) := by
  refine LinearMap.congr_fun (f := ofForm ∘ₗ (vectorChange M.transpose).toLinearMap) (g := symChange M ∘ₗ ofForm)
    (cochain_ext ?_ (fun a Y h => ?_) (fun j a Y => ?_) fun a Y h => ?_) Z
  · change ofForm (vectorChange M.transpose 1) = symChange M (ofForm 1)
    have h1 : orders (0 : Fin 3 → ℕ) = 1 := by simp [orders]
    rw [map_one, ofForm_one, symChange_sym, h1, map_one, Finset.sum_eq_single Finset.univ (fun J _ hJ => by
      rw [sl3PolyMat_univ, ite_eq_right hJ, zero_smul]) (fun h => (h (Finset.mem_univ _)).elim), sl3PolyMat_univ, ite_eq_left rfl, one_smul, ← h1,
      symPoly_orders]
  · change ofForm (vectorChange M.transpose Y) = symChange M (ofForm Y) at h
    change ofForm (vectorChange M.transpose (mom 0 a * Y)) = symChange M (ofForm (mom 0 a * Y))
    rw [map_mul, HTProof.Graded.vectorChange_mom, ofForm_mom, symChange_mulMom, Finset.sum_mul, map_sum, ← h]
    exact Finset.sum_congr rfl fun b _ => by rw [smul_mul_assoc, map_smul, ofForm_mom, Matrix.transpose_apply]
  · change ofForm (vectorChange M.transpose (mom (j + 1) a * Y)) = symChange M (ofForm (mom (j + 1) a * Y))
    rw [map_mul, HTProof.Graded.vectorChange_mom, ofForm_mom_succ, map_zero, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun b _ => by rw [smul_mul_assoc, map_smul, ofForm_mom_succ, smul_zero]
  · change ofForm (vectorChange M.transpose Y) = symChange M (ofForm Y) at h
    change ofForm (vectorChange M.transpose (form a * Y)) = symChange M (ofForm (form a * Y))
    rw [map_mul, HTProof.Graded.vectorChange_form, ofForm_form, symChange_mulForm hM, Finset.sum_mul, map_sum, ← h]
    exact Finset.sum_congr rfl fun b _ => by rw [smul_mul_assoc, map_smul, ofForm_form, Matrix.transpose_apply]

theorem univSl3Alg_toGen (M : Matrix (Fin 3) (Fin 3) ℂ) (k : ℕ) (v : ClosedSpan) : univSl3Alg M (toGen k v) = toGen k (symChange M v) := by
  refine LinearMap.congr_fun (f := (univSl3Alg M).toLinearMap ∘ₗ toGen k) (g := toGen k ∘ₗ symChange M) (sym_ext fun I p => ?_) v
  change univSl3Alg M (toGen k (sym I p)) = toGen k (symChange M (sym I p))
  rw [toGen_sym, map_smul, univSl3Alg_closed, symChange_sym, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, smul_comm]
  by_cases h : sl3PolyMat M I J = 0
  · rw [h, zero_smul, zero_smul]
  · have h1 : genFactor I k = genFactor J k := by
      have h2 : I = ∅ ↔ J = ∅ := by rw [← Finset.card_eq_zero, sl3PolyMat_card_eq h, Finset.card_eq_zero]
      simp only [genFactor, h2]
    rw [glPoly_orders, map_sum, map_sum, Finsupp.sum, Finset.smul_sum, h1]
    refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
    rw [map_smul, map_smul, symPoly_orders, toGen_sym, smul_comm]

/-- **The action of a matrix of determinant one on the universal algebra** realizes the transposed matrix. -/
theorem realizes_sl3 (lam : ℂ) {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.det = 1) : Realizes lam (univSl3Alg M) M.transpose := fun γ Z hZ => by
  cases γ with
  | form l => rw [toUniv_form, toUniv_form, univSl3Alg_toGen, ofForm_vectorChange hM]
  | word n => exact realizes_word (fun m n hm => by rw [univSl3Alg_trace, univGlTrace_eq M hm]) lam n hZ

/-- **The contraction with the Casimir element is equivariant** under `SL(3)`. -/
theorem casimir_sl3 {lam : ℂ} (hlam : lam ≠ 0) {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.det = 1) (x : UnivAlg) :
    univSl3Alg M (casimir lam x) = casimir lam (univSl3Alg M x) := by
  have h : M.transpose⁻¹ * M.transpose = 1 := Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose, hM]; exact isUnit_one)
  exact (realizes_sl3 lam hM).casimir hlam (dCL_Alg_sl3 lam M hM) h x

/-! ### Scaling -/

/-- The total degree of a symbol in the momentum and the odd letters. -/
def symDegree (I : Finset (Fin 3)) (p : Fin 3 → ℕ) : ℕ := jetOrder p + (3 - I.card)

/-- The scaling of the symbols. -/
def symScale (c : ℂ) : Module.End ℂ ClosedSpan := onSym fun I p => c ^ symDegree I p • sym I p

theorem symScale_sym (c : ℂ) (I : Finset (Fin 3)) (p : Fin 3 → ℕ) : symScale c (sym I p) = c ^ symDegree I p • sym I p := onSym_sym _ I p

theorem jetOrder_add_single (p : Fin 3 → ℕ) (a : Fin 3) : jetOrder (p + Pi.single a 1) = jetOrder p + 1 := by
  simp [jetOrder, Finset.sum_add_distrib]

theorem vectorChange_smul_one_mom (c : ℂ) (j : ℕ) (a : Fin 3) :
    vectorChange (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) (mom j a) = c • mom j a := by
  rw [HTProof.Graded.vectorChange_mom, Finset.sum_eq_single a (fun b _ hb => by simp [hb]) fun h => (h (Finset.mem_univ a)).elim]
  simp

theorem vectorChange_smul_one_form (c : ℂ) (a : Fin 3) :
    vectorChange (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) (form a) = c • form a := by
  rw [HTProof.Graded.vectorChange_form, Finset.sum_eq_single a (fun b _ hb => by simp [hb]) fun h => (h (Finset.mem_univ a)).elim]
  simp

theorem ofForm_scale (c : ℂ) (Z : Cochain 3) :
    ofForm (vectorChange (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) Z) = symScale c (ofForm Z) := by
  have hm (a : Fin 3) (v : ClosedSpan) : symScale c (mulMom a v) = c • mulMom a (symScale c v) := by
    refine LinearMap.congr_fun (f := symScale c ∘ₗ mulMom a) (g := c • mulMom a ∘ₗ symScale c) (sym_ext fun I p => ?_) v
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, mulMom_sym, symScale_sym, symScale_sym, map_smul, mulMom_sym, smul_smul]
    congr 1
    rw [symDegree, symDegree, jetOrder_add_single]
    ring
  have hf (a : Fin 3) (v : ClosedSpan) : symScale c (mulForm a v) = c • mulForm a (symScale c v) := by
    refine LinearMap.congr_fun (f := symScale c ∘ₗ mulForm a) (g := c • mulForm a ∘ₗ symScale c) (sym_ext fun I p => ?_) v
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, mulForm_sym, symScale_sym, map_smul, mulForm_sym]
    split_ifs with h
    · rw [map_smul, symScale_sym, smul_smul, smul_smul, smul_smul]
      congr 1
      have h1 := Finset.card_erase_add_one h
      have h2 := Finset.card_le_univ I
      rw [Fintype.card_fin] at h2
      rw [symDegree, symDegree, show jetOrder p + (3 - (I.erase a).card) = jetOrder p + (3 - I.card) + 1 by omega]
      ring
    · rw [map_zero, smul_zero, smul_zero]
  refine LinearMap.congr_fun (f := ofForm ∘ₗ (vectorChange (c • (1 : Matrix (Fin 3) (Fin 3) ℂ))).toLinearMap) (g := symScale c ∘ₗ ofForm)
    (cochain_ext ?_ (fun a Y h => ?_) (fun j a Y => ?_) fun a Y h => ?_) Z
  · change ofForm (vectorChange _ 1) = symScale c (ofForm 1)
    rw [map_one, ofForm_one, symScale_sym]
    simp [symDegree, jetOrder]
  · change ofForm (vectorChange _ Y) = symScale c (ofForm Y) at h
    change ofForm (vectorChange _ (mom 0 a * Y)) = symScale c (ofForm (mom 0 a * Y))
    rw [map_mul, vectorChange_smul_one_mom, smul_mul_assoc, map_smul, ofForm_mom, ofForm_mom, h, hm]
  · change ofForm (vectorChange _ (mom (j + 1) a * Y)) = symScale c (ofForm (mom (j + 1) a * Y))
    rw [map_mul, vectorChange_smul_one_mom, smul_mul_assoc, map_smul, ofForm_mom_succ, ofForm_mom_succ, map_zero, smul_zero]
  · change ofForm (vectorChange _ Y) = symScale c (ofForm Y) at h
    change ofForm (vectorChange _ (form a * Y)) = symScale c (ofForm (form a * Y))
    rw [map_mul, vectorChange_smul_one_form, smul_mul_assoc, map_smul, ofForm_form, ofForm_form, h, hf]

/-- The trace of a word is multiplied by a power which counts the derivatives. -/
theorem ofWord_scale (c : ℂ) {n : ℕ} {w : List (Fin 3 → ℕ)} (hw : w.length = n + 1) :
    ofWord n (vectorChange (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) (wordMono w)) = c ^ (w.map jetOrder).sum • univTrace w := by
  have h1 (Z : Cochain 3) : toMv (vectorChange (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) Z) =
      MvPolynomial.aeval (fun x : ℕ × Fin 3 => c • (X x : Momenta)) (toMv Z) := by
    refine AlgHom.congr_fun (φ₁ := toMv.comp (vectorChange _)) (φ₂ := (MvPolynomial.aeval fun x : ℕ × Fin 3 => c • (X x : Momenta)).comp toMv)
      (HTProof.Graded.algHom_ext fun x => ?_) Z
    match x with
    | .mom j a =>
      change toMv (vectorChange _ (mom j a)) = MvPolynomial.aeval _ (toMv (mom j a))
      rw [vectorChange_smul_one_mom, map_smul, toMv_mom, MvPolynomial.aeval_X]
    | .form a =>
      change toMv (vectorChange _ (form a)) = MvPolynomial.aeval _ (toMv (form a))
      rw [vectorChange_smul_one_form, map_smul, toMv_form, map_zero, smul_zero]
  have h2 (j : ℕ) (q : Fin 3 → ℕ) : MvPolynomial.aeval (fun x : ℕ × Fin 3 => c • (X x : Momenta)) (letterPoly j q) = c ^ jetOrder q • letterPoly j q := by
    rw [letterPoly, map_prod, jetOrder, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_smul]
    exact Finset.prod_congr rfl fun a _ => by rw [map_pow, MvPolynomial.aeval_X, smul_pow]
  have h3 (j : ℕ) (w : List (Fin 3 → ℕ)) :
      MvPolynomial.aeval (fun x : ℕ × Fin 3 => c • (X x : Momenta)) (wordPoly j w) = c ^ (w.map jetOrder).sum • wordPoly j w := by
    induction w generalizing j with
    | nil => rw [wordPoly, map_one, List.map_nil, List.sum_nil, pow_zero, one_smul]
    | cons q w ih => rw [wordPoly, map_mul, h2, ih, List.map_cons, List.sum_cons, pow_add, smul_mul_smul_comm]
  rw [ofWord_apply, h1, toMv_wordMono, h3, map_smul, traceMv_wordPoly hw]

/-- **The scaling automorphisms** realize multiples of the unit matrix. -/
theorem realizes_scaled (lam : ℂ) (s : ℂˣ) :
    Realizes lam (scaledUnivAlg s) (((s ^ (-2 : ℤ) : ℂˣ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := fun γ Z hZ => by
  have hp (n : ℕ) : (((s ^ (-2 : ℤ) : ℂˣ) : ℂ)) ^ n = ((s ^ (-2 * (n : ℤ)) : ℂˣ) : ℂ) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  cases γ with
  | form l =>
    rw [toUniv_form, toUniv_form, ofForm_scale]
    generalize ofForm Z = v
    refine LinearMap.congr_fun (f := (scaledUnivAlg s).toLinearMap ∘ₗ toGen l) (g := toGen l ∘ₗ symScale _) (sym_ext fun I p => ?_) v
    change scaledUnivAlg s (toGen l (sym I p)) = toGen l (symScale _ (sym I p))
    rw [symScale_sym, map_smul, toGen_sym, map_smul, scaledUnivAlg_gen, smul_comm, hp]
    congr 3
    have h2 := Finset.card_le_univ I
    rw [Fintype.card_fin] at h2
    rw [scaledUnivExp, symDegree]
    push_cast [Nat.cast_sub h2]
    ring
  | word n =>
    refine realizes_word (fun m n hm => ?_) lam n hZ
    rw [scaledUnivAlg_gen, ofWord_scale _ hm, univTrace_necklace, hp, scaledUnivExp]

/-- **The contraction with the Casimir element commutes with the scaling.** -/
theorem casimir_scaled {lam : ℂ} (hlam : lam ≠ 0) (s : ℂˣ) (x : UnivAlg) :
    scaledUnivAlg s (casimir lam x) = casimir lam (scaledUnivAlg s x) := by
  refine (realizes_scaled lam s).casimir hlam (dCL_Alg_scaled lam s) (B := ((s ^ (2 : ℤ) : ℂˣ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ?_ x
  rw [smul_mul_smul_comm, mul_one, ← Units.val_mul, ← zpow_add]
  simp

end BCOV.Recursion
end

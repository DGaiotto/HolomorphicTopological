module

public import HTProof.Fields.Embeddings.Brackets
public import HTProof.Universal.GraphLinearChange
public import HTProof.Universal.GraphTree

/-!
# Linear changes of the holomorphic coordinates and the brackets

Layer F. Let there be holomorphic directions only. An invertible matrix `A` acts on the polynomials in the derivatives of the letters (`glJets`),
on the algebra of the polynomials in the fields and their derivatives (`glAlg`) and on local functionals (`glIn`).

The action of a graph with `L` loops on polynomials is multiplied by `(det A)^L` (`applyI_gl`). This follows from the statement on the integrals
of graphs (`Graph.Iz_matrix`). So the sum of the brackets commutes with `A`, if the loop parameter `ħ` is multiplied by `(det A)⁻¹` (`eta_gl`).
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Koszul LoopPolynomial Graph Matrix MvPolynomial TensorProduct

open scoped Classical

/-! ### The action of a graph on polynomials -/

section GraphGL

/-- The action of a matrix on polynomials in the derivatives of one letter. -/
def glPoly {H : ℕ} (A : Matrix (Fin H) (Fin H) ℂ) :
    MvPolynomial (Fin H) ℂ →ₐ[ℂ] MvPolynomial (Fin H) ℂ :=
  MvPolynomial.aeval fun c => ∑ d : Fin H, A c d • MvPolynomial.X d

/-- The action of a matrix on polynomials in the derivatives of several letters. -/
def glJets {ι : Type} {H : ℕ} (A : Matrix (Fin H) (Fin H) ℂ) :
    Jets ι H →ₐ[ℂ] Jets ι H :=
  MvPolynomial.aeval fun p => ∑ d : Fin H, A p.2 d • MvPolynomial.X (p.1, d)

theorem glPoly_X {H : ℕ} (A : Matrix (Fin H) (Fin H) ℂ) (c : Fin H) :
    glPoly A (MvPolynomial.X c) = ∑ d : Fin H, A c d • MvPolynomial.X d := by
  simp [glPoly]

theorem glJets_X {ι : Type} {H : ℕ} (A : Matrix (Fin H) (Fin H) ℂ) (i : ι) (c : Fin H) :
    glJets A (MvPolynomial.X (i, c)) = ∑ d : Fin H, A c d • MvPolynomial.X (i, d) := by
  simp [glJets]

theorem eval_glJets {ι : Type} {H : ℕ} (A : Matrix (Fin H) (Fin H) ℂ)
    (x : ι × Fin H → ℂ) (P : Jets ι H) :
    MvPolynomial.eval x (glJets A P) =
      MvPolynomial.eval (fun p => ∑ d : Fin H, A p.2 d * x (p.1, d)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [glJets]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P p hP =>
    rw [map_mul, map_mul, map_mul, hP, glJets_X, map_sum]
    simp [MvPolynomial.eval_X]

theorem glJets_rename {ι₁ ι₂ : Type} {H : ℕ} (A : Matrix (Fin H) (Fin H) ℂ)
    (f : ι₁ → ι₂) (P : Jets ι₁ H) :
    glJets A (MvPolynomial.rename (Prod.map f id) P) =
      MvPolynomial.rename (Prod.map f id) (glJets A P) := by
  have h : (glJets A).comp (MvPolynomial.rename (Prod.map f id)) =
      (MvPolynomial.rename (Prod.map f id)).comp (glJets A) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, c⟩
    simp [glJets]
  exact DFunLike.congr_fun h P

theorem glJets_tensorJets {l H : ℕ} (A : Matrix (Fin H) (Fin H) ℂ)
    (u : Fin l → MvPolynomial (Fin H) ℂ) :
    glJets A (tensorJets u) = tensorJets (fun r => glPoly A (u r)) := by
  unfold tensorJets
  rw [map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h : (glJets A).comp (MvPolynomial.rename (fun c : Fin H => (r, c))) =
      (MvPolynomial.rename (fun c : Fin H => (r, c))).comp (glPoly A) := by
    apply MvPolynomial.algHom_ext
    intro c
    simp [glJets, glPoly]
  exact DFunLike.congr_fun h (u r)

/-- **The action of a graph on polynomials and a linear change of the coordinates**: there is one factor `det A` for each loop. -/
theorem applyI_gl {ι : Type} [Fintype ι] {H N M : ℕ} (F : Graph N M) (r : ι → Fin N)
    (A : Matrix (Fin H) (Fin H) ℂ) (hA : IsUnit A.det) (P : Jets (Letter M ι) H) :
    glJets A (applyI F 0 r P) = A.det ^ loops N M • applyI F 0 r (glJets A P) := by
  cases N with
  | zero => simp [applyI]
  | succ n =>
  cases M with
  | zero => simp [applyI]
  | succ m =>
  by_cases h : F.Connected ∧ F.Laman H 0
  swap
  · simp [applyI, h]
  rw [applyI_eq F h.1 h.2, applyI_eq F h.1 h.2]
  refine MvPolynomial.funext fun x => ?_
  let y : ι × Fin H → ℂ := fun p => ∑ d, A p.2 d * x (p.1, d)
  -- the momenta and the letters after the change
  have h1 : (fun v : Fin n => remainder r y v.castSucc) = fun v c => ∑ d, A c d * remainder r x v.castSucc d := by
    funext v c
    simp only [remainder, Finset.mul_sum, y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have h2 : MvPolynomial.aeval (fun i : Fin (m + 1) × Fin H => ∑ d, A i.2 d • MvPolynomial.X (i.1, d)) (substitute (m + 1) y P) =
      substitute (m + 1) x (glJets A P) := by
    have h3 : ((MvPolynomial.aeval fun i : Fin (m + 1) × Fin H => ∑ d, A i.2 d • (MvPolynomial.X (i.1, d) : Jets (Fin (m + 1)) H)).comp
        (substitute (m + 1) y)) = (substitute (m + 1) x).comp (glJets A) := by
      refine MvPolynomial.algHom_ext fun p => ?_
      obtain ⟨e | e | i, c⟩ := p
      · simp [substitute, glJets]
      · simp [substitute, glJets, Finset.sum_neg_distrib]
      · simp [substitute, glJets, y, MvPolynomial.smul_eq_C_mul]
    exact DFunLike.congr_fun h3 P
  have h3 := Graph.Iz_matrix (G := F) (hG := h.1) (hL := h.2) A (fun v => remainder r x v.castSucc) (substitute (m + 1) y P)
  have hn : n ≤ m + 1 := by
    rw [← F.card_tree h.1]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hp : A.det ^ (m + 1) = A.det ^ n * A.det ^ (m + 1 - n) := by rw [← pow_add, Nat.add_sub_cancel' hn]
  rw [h2, ← h1, hp, mul_assoc] at h3
  rw [eval_glJets, eval_contract, MvPolynomial.smul_eval, eval_contract]
  refine (mul_left_cancel₀ (pow_ne_zero n hA.ne_zero) h3).trans ?_
  rw [loops, show m + 1 + 1 - (n + 1) = m + 1 - n by omega]
  rfl

/-- The same for the polynomial of a matching. -/
theorem wickJet_gl {n l H : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w)
    (A : Matrix (Fin H) (Fin H) ℂ) (hA : IsUnit A.det) (P : Jets (Fin l) H) :
    glJets A (wickJet p 0 P) =
      (Matrix.det A) ^ loops (n + 1) p.val.card • wickJet p 0 (glJets A P) := by
  simp only [wickJet, LinearMap.comp_apply, AlgHom.toLinearMap_apply, linearI,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [applyI_gl (graph p) (freeOwner p) A hA (arrange p P), arrange, glJets_rename]

end GraphGL

/-! ### Linear changes of the coordinates and the brackets -/

section OperatorGL

variable {ι : Type} {H : ℕ}

/-- The action of a matrix on the algebra of functionals. -/
def glAlg (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) : Alg odd H →ₐ[ℂ] Alg odd H :=
  Operator.lift odd (fun i p => polyDeriv odd (glPoly A (orders p)) (jet odd i 0)) (by
    intro i j p q
    exact polyDeriv_commute_jet odd _ _ i j)

theorem glAlg_jet (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) (i : ι) (p : Fin H → ℕ) :
    glAlg odd A (jet odd i p) = polyDeriv odd (glPoly A (orders p)) (jet odd i 0) :=
  Operator.lift_jet odd _ _ i p

theorem glAlg_jet_zero (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) (i : ι) :
    glAlg odd A (jet odd i 0) = jet odd i 0 := by
  rw [glAlg_jet, orders_zero, map_one, map_one, one_apply_eq_self]

theorem glAlg_deriv (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) (c : Fin H) (x : Alg odd H) :
    glAlg odd A ((derivatives odd H).D c x) =
      ∑ d : Fin H, A c d • (derivatives odd H).D d (glAlg odd A x) := by
  induction x using Operator.induction odd with
  | c z =>
    rw [derivative_scalar, map_zero, AlgHom.commutes]
    exact (Finset.sum_eq_zero fun d _ => by rw [derivative_scalar, smul_zero]).symm
  | j i p =>
    rw [step, glAlg_jet, glAlg_jet, orders_add_single, map_mul, glPoly_X, map_mul,
      mul_apply_eq_comp, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul, LinearMap.smul_apply, polyDeriv_X]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, map_mul]
    simp_rw [Derivatives.leibniz, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]

theorem glAlg_polyDeriv (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ)
    (P : MvPolynomial (Fin H) ℂ) (x : Alg odd H) :
    glAlg odd A (polyDeriv odd P x) = polyDeriv odd (glPoly A P) (glAlg odd A x) := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C r =>
    simp [glPoly]
  | add P Q hP hQ =>
    simp only [map_add, LinearMap.add_apply, hP, hQ]
  | mul_X P c hP =>
    rw [map_mul, mul_apply_eq_comp, polyDeriv_X, map_mul, glPoly_X, map_mul,
      mul_apply_eq_comp, hP, glAlg_deriv, map_sum, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, polyDeriv_X, map_smul, polyDeriv_comm_D]

theorem glAlg_constant (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) (x : Alg odd H) :
    constant odd H (glAlg odd A x) = constant odd H x := by
  induction x using Operator.induction odd with
  | c z => rw [AlgHom.commutes, AlgHom.commutes]
  | j i p => rw [glAlg_jet, constant_jet, polyDeriv_constant odd _ (constant_jet odd i 0)]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem glAlg_reflect (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) (x : Alg odd H) :
    reflectFields odd H (glAlg odd A x) = glAlg odd A (reflectFields odd H x) := by
  induction x using Operator.induction odd with
  | c z => simp [AlgHom.commutes]
  | j i p =>
    rw [glAlg_jet, reflect_jet, map_smul, glAlg_jet, polyDeriv_reflect, reflect_jet, map_smul]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The action on elements without constant term. -/
def glOp (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) : Op odd H →ₗ[ℂ] Op odd H :=
  LinearMap.codRestrict (positive odd H) ((glAlg odd A).toLinearMap.comp (positive odd H).subtype)
    fun x => by
      change constant odd H (glAlg odd A x.val) = 0
      rw [glAlg_constant]; exact x.prop

theorem glOp_remove (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) (x : Alg odd H) :
    glOp odd A (remove odd H x) = remove odd H (glAlg odd A x) := by
  apply Subtype.ext
  change glAlg odd A (x - algebraMap ℂ _ (constant odd H x)) =
    glAlg odd A x - algebraMap ℂ _ (constant odd H (glAlg odd A x))
  rw [map_sub, AlgHom.commutes, glAlg_constant]

/-- The action on local functionals. -/
def glIn (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) : In odd H →ₗ[ℂ] In odd H :=
  (totalsOp odd H).mapQ (totalsOp odd H) (glOp odd A) (by
    refine iSup_le fun c => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have hEq : glOp odd A (partialOp odd c x) =
        ∑ d : Fin H, A c d • partialOp odd d (glOp odd A x) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      change glAlg odd A ((derivatives odd H).D c x.val) =
        ∑ d : Fin H, A c d • (derivatives odd H).D d (glAlg odd A x.val)
      exact glAlg_deriv odd A c x.val
    rw [hEq]
    exact Submodule.sum_mem _ fun d _ =>
      Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem d ⟨glOp odd A x, rfl⟩))

theorem glIn_mkQ (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) (x : Op odd H) :
    glIn odd A ((totalsOp odd H).mkQ x) = (totalsOp odd H).mkQ (glOp odd A x) := rfl

theorem glIn_reflect (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) (x : In odd H) :
    reflectIn odd H (glIn odd A x) = glIn odd A (reflectIn odd H x) := by
  obtain ⟨y, rfl⟩ := (totalsOp odd H).mkQ_surjective x
  change (totalsOp odd H).mkQ _ = (totalsOp odd H).mkQ _
  congr 1
  apply Subtype.ext
  change (remove odd H (reflectFields odd H (glAlg odd A y.val))).val =
    glAlg odd A (remove odd H (reflectFields odd H y.val)).val
  rw [remove_val, remove_val, map_sub, AlgHom.commutes, glAlg_reflect, glAlg_constant]

theorem glAlg_realize {T l : ℕ} (G : PairingData ι H T) (A : Matrix (Fin H) (Fin H) ℂ)
    (a : Fin l → ι) (P : Jets (Fin l) H) :
    glAlg G.odd A ((G.fields.letters a).realize P) =
      (G.fields.letters a).realize (glJets A P) := by
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsm : MvPolynomial.monomial p (P.coeff p) = P.coeff p • tensorJets (separate p) := by
    rw [tensor_separate, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [glJets_tensorJets, realize_tensorJets_eq_orderedProduct G,
    realize_tensorJets_eq_orderedProduct G]
  have hop : ∀ (k : ℕ) (f : Fin k → Alg G.odd H),
      glAlg G.odd A (orderedProduct f) = orderedProduct (fun r => glAlg G.odd A (f r)) := by
    intro k
    induction k with
    | zero => intro f; simp [orderedProduct]
    | succ k ih =>
      intro f
      rw [orderedProduct, map_mul, ih, orderedProduct]
  rw [hop]
  congr 1
  funext r
  rw [glAlg_polyDeriv, glAlg_jet_zero]

theorem glIn_realizeClass {T l : ℕ} (G : PairingData ι H T) (A : Matrix (Fin H) (Fin H) ℂ)
    (a : Fin l → ι) (P : Jets (Fin l) H) :
    glIn G.odd A (G.realizeClass a (jetClass _ _ P)) =
      G.realizeClass a (jetClass _ _ (glJets A P)) := by
  rw [PairingData.realizeClass_apply, PairingData.realizeClass_apply, glIn_mkQ,
    glOp_remove, glAlg_realize]

/-- The action on words. -/
def glWord (A : Matrix (Fin H) (Fin H) ℂ) (x : JetWord ι H) : JetWord ι H where
  len := x.len
  pos := x.pos
  label := x.label
  jet r := glPoly A (x.jet r)

theorem glWord_degree (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ) (x : JetWord ι H) :
    degree odd (glWord A x) = degree odd x := rfl

theorem glIn_wordClass {T : ℕ} (G : PairingData ι H T) (A : Matrix (Fin H) (Fin H) ℂ)
    (x : JetWord ι H) :
    glIn G.odd A (G.wordClass x) = G.wordClass (glWord A x) := by
  unfold PairingData.wordClass
  rw [glIn_realizeClass, glJets_tensorJets]
  rfl

/-- The action preserves the couplings. -/
theorem glIn_tensor_mem_couplings {R : Type} [Ring R] [Algebra ℂ R]
    (odd : ι → Bool) (A : Matrix (Fin H) (Fin H) ℂ)
    (P : Parameters R) (φ : R →ₐ[ℂ] R)
    (hφ_ideal : ∀ r ∈ P.ideal, φ r ∈ P.ideal)
    (hφ_par : ∀ r, P.parity (φ r) = φ (P.parity r))
    {d : ℕ} {g : In odd H ⊗[ℂ] R} (hg : g ∈ couplings P.parity odd H P.ideal d) :
    TensorProduct.map (glIn odd A) φ.toLinearMap g ∈ couplings P.parity odd H P.ideal d := by
  rw [couplings, Submodule.mem_inf] at hg ⊢
  constructor
  · obtain ⟨y, hy⟩ := hg.1
    rw [← hy]
    clear hy
    induction y using TensorProduct.inductionOn with
    | tmul a r =>
      refine ⟨glIn odd A a ⊗ₜ[ℂ] ⟨φ r.val, hφ_ideal r.val r.prop⟩, ?_⟩
      simp
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
  · have hpar := hg.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
      LinearMap.id_apply] at hpar ⊢
    have hcomm : ∀ z : In odd H ⊗[ℂ] R,
        TensorProduct.map (reflectIn odd H) P.parity.toLinearMap
            (TensorProduct.map (glIn odd A) φ.toLinearMap z) =
          TensorProduct.map (glIn odd A) φ.toLinearMap
            (TensorProduct.map (reflectIn odd H) P.parity.toLinearMap z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a r =>
        simp only [TensorProduct.map_tmul, glIn_reflect, AlgHom.toLinearMap_apply, hφ_par]
      | add x y hx hy => simp [map_add, hx, hy]
    rw [hcomm, hpar, map_smul]

/-- The action on couplings. -/
def glActSpace {R : Type} [Ring R] [Algebra ℂ R] {T : ℕ} (G : PairingData ι H T)
    (A : Matrix (Fin H) (Fin H) ℂ) (P : Parameters R) (φ : R →ₐ[ℂ] R)
    (hφ_ideal : ∀ r ∈ P.ideal, φ r ∈ P.ideal)
    (hφ_par : ∀ r, P.parity (φ r) = φ (P.parity r))
    {d : ℕ} (g : G.SpaceAt P d) : G.SpaceAt P d :=
  ⟨TensorProduct.map (glIn G.odd A) φ.toLinearMap g.val,
    glIn_tensor_mem_couplings G.odd A P φ hφ_ideal hφ_par g.prop⟩

/-- The bracket of words after a linear change of the coordinates. -/
theorem wordBracket_gl {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ}
    (G : PairingData ι H 0) (hd : 0 < H + 0)
    (A : Matrix (Fin H) (Fin H) ℂ) (hA : IsUnit A.det)
    (φ : R →ₐ[ℂ] R) (h : R) (hφ_hbar : φ h = (hA.unit⁻¹ : ℂ) • h)
    (x : Fin (n + 1) → JetWord ι H) (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R) :
    G.wordBracket hd (fun j => glWord A (x j)) t (φ ∘ r) h =
      TensorProduct.map (glIn G.odd A) φ.toLinearMap (G.wordBracket hd x t r h) := by
  have hdet_inv : (Matrix.det A) * (hA.unit⁻¹ : ℂ) = 1 := by
    simpa [IsUnit.unit_spec] using hA.unit.mul_inv
  rw [PairingData.wordBracket, PairingData.wordBracket,
    PairingData.gradedBracket_word, PairingData.gradedBracket_word, map_sum]
  change ∑ p : Matching (JetWord.owner x),
      (G.realizeClass (labels x ∘ freeLabel p)).rTensor R
        (G.gradedOutput (degree G.odd ∘ x) t (φ ∘ r) (labels x) h p
          (tensorJets (fun i : Fin (size x) => glPoly A (jets x i)))) =
    ∑ p : Matching (JetWord.owner x),
      TensorProduct.map (glIn G.odd A) φ.toLinearMap
        ((G.realizeClass (labels x ∘ freeLabel p)).rTensor R
          (G.gradedOutput (degree G.odd ∘ x) t r (labels x) h p (tensorJets (jets x))))
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [PairingData.gradedOutput, PairingData.loopOutput, times_tmul, LinearMap.rTensor_tmul,
    TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
  have hcol : φ (h ^ loops (n + 1) p.val.card * collect (degree G.odd ∘ x) t r Finset.univ) =
      ((hA.unit⁻¹ : ℂ) ^ loops (n + 1) p.val.card) •
        (h ^ loops (n + 1) p.val.card * collect (degree G.odd ∘ x) t (φ ∘ r) Finset.univ) := by
    rw [map_mul, map_pow, hφ_hbar, smul_pow, collect_map, smul_mul_assoc]
  rw [hcol, ← TensorProduct.smul_tmul]
  congr 1
  unfold PairingData.output
  by_cases hcond : p.val.Nonempty ∧ (graph p).Laman H 0 ∧ (unused p).Nonempty
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    simp only [one_pow, one_smul, map_smul, glIn_realizeClass]
    have hgl_tens : tensorJets (fun i => glPoly A (jets x i)) =
        glJets A (tensorJets (jets x)) := (glJets_tensorJets A (jets x)).symm
    change (diagonal (H + 0) (n + 1) * wickFactor (oddPlaces G.odd (labels x))
        (G.fields.coeff (labels x)) p) •
      G.realizeClass (labels x ∘ freeLabel p)
        (jetClass _ _ (wickJet p 0 (tensorJets (fun i => glPoly A (jets x i))))) = _
    rw [hgl_tens]
    have hwick := wickJet_gl p A hA (tensorJets (jets x))
    have hwick' : wickJet p 0 (glJets A (tensorJets (jets x))) =
        (hA.unit⁻¹ : ℂ) ^ loops (n + 1) p.val.card • glJets A (wickJet p 0 (tensorJets (jets x))) := by
      rw [hwick, smul_smul, ← mul_pow, mul_comm, hdet_inv, one_pow, one_smul]
    rw [hwick']
    change (diagonal (H + 0) (n + 1) * wickFactor (oddPlaces G.odd (labels x))
        (G.fields.coeff (labels x)) p) •
      G.realizeClass (labels x ∘ freeLabel p)
        (jetClass _ _ (((hA.unit⁻¹ : ℂ) ^ loops (n + 1) p.val.card) •
          glJets A (wickJet p 0 (tensorJets (jets x))))) = _
    rw [map_smul, map_smul, smul_comm]
  · rw [ite_eq_right hcond, ite_eq_right hcond, map_zero, map_zero, smul_zero]

/-- **The sum of the brackets commutes with linear changes of the coordinates**, if the loop parameter is multiplied by `(det A)⁻¹`. -/
theorem eta_gl {R : Type} [Ring R] [Algebra ℂ R]
    (G : PairingData ι H 0) (hd : 0 < H + 0) (hG : G.fields.Compatible)
    (P : Parameters R) (A : Matrix (Fin H) (Fin H) ℂ) (hA : IsUnit A.det)
    (φ : R →ₐ[ℂ] R)
    (hφ_ideal : ∀ r ∈ P.ideal, φ r ∈ P.ideal)
    (hφ_par : ∀ r, P.parity (φ r) = φ (P.parity r))
    (hφ_hbar : φ P.hbar = (hA.unit⁻¹ : ℂ) • P.hbar)
    (g : G.SpaceAt P (H + 0)) :
    (G.eta hd hG P (glActSpace G A P φ hφ_ideal hφ_par g)).val =
      TensorProduct.map (glIn G.odd A) φ.toLinearMap (G.eta hd hG P g).val := by
  obtain ⟨β, _, X, v, c, hp, hc, ht, hpres⟩ :=
    G.coupling_presentation P.parity P.ideal (H + 0) P.invol P.stable g.prop
  have hpres' : G.present (fun i => glWord A (X i)) (φ ∘ c) =
      (glActSpace G A P φ hφ_ideal hφ_par g).val := by
    change ∑ i : β, G.wordClass (glWord A (X i)) ⊗ₜ[ℂ] φ (c i) =
      TensorProduct.map (glIn G.odd A) φ.toLinearMap g.val
    rw [← hpres]
    change _ = TensorProduct.map (glIn G.odd A) φ.toLinearMap
      (∑ i : β, G.wordClass (X i) ⊗ₜ[ℂ] c i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.map_tmul, glIn_wordClass]; rfl
  rw [G.eta_eq hd hG P _ (fun i => glWord A (X i)) v (φ ∘ c) P.nil hp
      (fun i => hφ_ideal (c i) (hc i))
      (fun i => by simp only [Function.comp_apply, hφ_par, ht, map_smul]) hpres',
    G.eta_eq hd hG P g X v c P.nil hp hc ht hpres]
  simp only [PairingData.finiteEta, PairingData.etaOrder, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  exact wordBracket_gl G hd A hA φ P.hbar hφ_hbar (X ∘ e) (v ∘ e) (c ∘ e)

end OperatorGL

end HTProof.Pairing

end

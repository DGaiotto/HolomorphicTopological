module

public import BCOV.ClassicalFunctionals

/-!
# The restriction of the rank

If we set to zero all components of the open field outside of the first `K` rows and columns of each block, we get a homomorphism from the
functionals for `gl(K+m|K+m)` to those for `gl(K|K)` (`glRestrictAlg`). It commutes with the derivatives, and it maps the supertrace of a
word to the supertrace of the same word (`glRestrictAlg_evalTraceAlg`).

An `AdmissibleFamily` consists of a functional for every `K` which are compatible with these restrictions.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing HTProof.Pairing.Operator MvPolynomial TensorProduct
open scoped Classical

/-! ### Matrix units -/

section GlEmbeddings

open TracedSuperAlg

/-- The inclusion of the indices of rows and columns for the rank `K` into those for the rank `K + m`. -/
def glSumEmbed (K m : ℕ) : (Fin K ⊕ Fin K) → (Fin (K + m) ⊕ Fin (K + m))
  | Sum.inl i => Sum.inl (Fin.castAdd m i)
  | Sum.inr i => Sum.inr (Fin.castAdd m i)

/-- The partial inverse of this inclusion. -/
def glSumProj (K m : ℕ) : (Fin (K + m) ⊕ Fin (K + m)) → Option (Fin K ⊕ Fin K)
  | Sum.inl i => if h : i.val < K then some (Sum.inl ⟨i.val, h⟩) else none
  | Sum.inr i => if h : i.val < K then some (Sum.inr ⟨i.val, h⟩) else none

theorem glSumEmbed_injective (K m : ℕ) : Function.Injective (glSumEmbed K m) := by
  intro x y h
  cases x <;> cases y <;> simp only [glSumEmbed] at h
  · exact congrArg Sum.inl (Fin.castAdd_injective K m (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Fin.castAdd_injective K m (Sum.inr.inj h))

theorem glSumEmbed_isLeft (K m : ℕ) (i : Fin K ⊕ Fin K) :
    (glSumEmbed K m i).isLeft = i.isLeft := by
  cases i <;> rfl

theorem glSumEmbed_blockSign (K m : ℕ) (i : Fin K ⊕ Fin K) :
    blockSign (K + m) (glSumEmbed K m i) = blockSign K i := by
  cases i <;> rfl

theorem glSumProj_embed (K m : ℕ) (i : Fin K ⊕ Fin K) :
    glSumProj K m (glSumEmbed K m i) = some i := by
  cases i with
  | inl a => simp [glSumEmbed, glSumProj, a.isLt]
  | inr a => simp [glSumEmbed, glSumProj, a.isLt]

theorem glSumProj_eq_some_iff (K m : ℕ) (x : Fin (K + m) ⊕ Fin (K + m)) (y : Fin K ⊕ Fin K) :
    glSumProj K m x = some y ↔ x = glSumEmbed K m y := by
  constructor
  · intro h
    cases x with
    | inl a =>
      simp only [glSumProj] at h
      split_ifs at h with ha
      · cases h; rfl
    | inr a =>
      simp only [glSumProj] at h
      split_ifs at h with ha
      · cases h; rfl
  · rintro rfl
    exact glSumProj_embed K m y

/-- The inclusion of the matrix units of `gl(K|K)` into those of `gl(K+m|K+m)`. -/
def glIdxEmbed (K m : ℕ) (a : (glSuper K).Index) : (glSuper (K + m)).Index :=
  (glSumEmbed K m a.1, glSumEmbed K m a.2)

/-- The partial inverse of this inclusion. -/
def glIdxProj (K m : ℕ) (a : (glSuper (K + m)).Index) : Option (glSuper K).Index :=
  match glSumProj K m a.1, glSumProj K m a.2 with
  | some i, some j => some (i, j)
  | _, _ => none

theorem glIdxEmbed_injective (K m : ℕ) : Function.Injective (glIdxEmbed K m) := by
  intro a b h
  exact Prod.ext (glSumEmbed_injective K m (congrArg Prod.fst h))
    (glSumEmbed_injective K m (congrArg Prod.snd h))

theorem glIdxProj_embed (K m : ℕ) (a : (glSuper K).Index) :
    glIdxProj K m (glIdxEmbed K m a) = some a := by
  rcases a with ⟨a1, a2⟩
  simp [glIdxProj, glIdxEmbed, glSumProj_embed]

theorem glIdxProj_eq_some_iff (K m : ℕ) (a : (glSuper (K + m)).Index) (b : (glSuper K).Index) :
    glIdxProj K m a = some b ↔ a = glIdxEmbed K m b := by
  constructor
  · intro h
    unfold glIdxProj at h
    cases h1 : glSumProj K m a.1 with
    | none => simp [h1] at h
    | some i =>
      cases h2 : glSumProj K m a.2 with
      | none => simp [h1, h2] at h
      | some j =>
        simp only [h1, h2] at h
        cases h
        exact Prod.ext ((glSumProj_eq_some_iff K m a.1 i).mp h1)
          ((glSumProj_eq_some_iff K m a.2 j).mp h2)
  · rintro rfl
    exact glIdxProj_embed K m b

theorem sum_glIdxProj {M : Type} [AddCommMonoid M] (K m : ℕ) (f : (glSuper K).Index → M) :
    ∑ a : (glSuper (K + m)).Index,
        (match glIdxProj K m a with | some a' => f a' | none => 0) =
      ∑ a' : (glSuper K).Index, f a' := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (glIdxEmbed K m)))]
  · rw [Finset.sum_image (fun x _ y _ h => glIdxEmbed_injective K m h)]
    refine Finset.sum_congr rfl fun a' _ => by rw [glIdxProj_embed]
  · intro a _ hnot
    cases hp : glIdxProj K m a with
    | none => rfl
    | some a' =>
      exfalso
      exact hnot (Finset.mem_image.mpr
        ⟨a', Finset.mem_univ _, ((glIdxProj_eq_some_iff K m a a').mp hp).symm⟩)

theorem glIdxEmbed_isOdd (K m : ℕ) (a : (glSuper K).Index) :
    (glSuper (K + m)).isOdd (glIdxEmbed K m a) = (glSuper K).isOdd a := by
  simp [glSuper, glIsOdd, glIdxEmbed, glSumEmbed_isLeft]

theorem glIdxProj_isOdd {K m : ℕ} {a : (glSuper (K + m)).Index} {b : (glSuper K).Index}
    (h : glIdxProj K m a = some b) :
    (glSuper (K + m)).isOdd a = (glSuper K).isOdd b := by
  rw [(glIdxProj_eq_some_iff K m a b).mp h]
  exact glIdxEmbed_isOdd K m b

theorem glIdxEmbed_str_basis (K m : ℕ) (a : (glSuper K).Index) :
    (glSuper (K + m)).str ((glSuper (K + m)).basis (glIdxEmbed K m a)) =
      (glSuper K).str ((glSuper K).basis a) := by
  rcases a with ⟨a1, a2⟩
  change ∑ i : Fin (K + m) ⊕ Fin (K + m), blockSign (K + m) i *
      glBasis (K + m) (glSumEmbed K m a1, glSumEmbed K m a2) i i =
    ∑ i : Fin K ⊕ Fin K, blockSign K i * glBasis K (a1, a2) i i
  simp_rw [glBasis_apply]
  rw [Finset.sum_eq_single (glSumEmbed K m a1), Finset.sum_eq_single a1]
  · by_cases h : a1 = a2
    · subst h
      simp [glSumEmbed_blockSign]
    · have hne : glSumEmbed K m a2 ≠ glSumEmbed K m a1 :=
        fun heq => h (glSumEmbed_injective K m heq).symm
      simp [hne, Ne.symm h]
  · intro i _ hi
    simp [Ne.symm hi]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi
    simp [Ne.symm hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The product of two matrix units. -/
theorem glBasis_repr_mul (K : ℕ) (a b c : (glSuper K).Index) :
    (glSuper K).basis.repr ((glSuper K).basis a * (glSuper K).basis b) c =
      if a.2 = b.1 ∧ a.1 = c.1 ∧ b.2 = c.2 then 1 else 0 := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  change ((glBasis K (a1, a2) * glBasis K (b1, b2)) c1 c2 : ℂ) = _
  simp only [Matrix.mul_apply, glBasis_apply]
  rw [Finset.sum_eq_single a2]
  · by_cases h : a2 = b1 ∧ a1 = c1 ∧ b2 = c2
    · rcases h with ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    · split_ifs with h1 h2
      · exfalso; exact h ⟨h2.1.symm, h1.1, h2.2⟩
      · simp
      · simp
      · simp
  · intro k _ hka; simp [Ne.symm hka]
  · intro h; exact (h (Finset.mem_univ _)).elim

end GlEmbeddings

/-! ### The restriction -/

section GlRestriction

open TracedSuperAlg

/-- **The restriction of the rank**: the homomorphism which sets to zero the components of the open field outside of the first `K` rows and
columns of each block. -/
def glRestrictAlg (K m : ℕ) :
    Alg (bcovOdd (glSuper (K + m))) 3 →ₐ[ℂ] Alg (bcovOdd (glSuper K)) 3 :=
  lift (bcovOdd (glSuper (K + m)))
    (fun i p =>
      match i with
      | .closed I k => jet (bcovOdd (glSuper K)) (.closed I k) p
      | .openF a =>
        match glIdxProj K m a with
        | some a' => jet (bcovOdd (glSuper K)) (.openF a') p
        | none => 0)
    (by
      intro i j p q
      cases i with
      | closed I k =>
        cases j with
        | closed J l => exact commute (bcovOdd (glSuper K)) (.closed I k) (.closed J l) p q
        | openF b =>
          dsimp only
          cases hb : glIdxProj K m b with
          | none => simp
          | some b' =>
            have hc := commute (bcovOdd (glSuper K)) (.closed I k) (.openF b') p q
            simpa [exchange, glIdxProj_isOdd hb, bcovOdd] using hc
      | openF a =>
        cases j with
        | closed J l =>
          dsimp only
          cases ha : glIdxProj K m a with
          | none => simp
          | some a' =>
            have hc := commute (bcovOdd (glSuper K)) (.openF a') (.closed J l) p q
            simpa [exchange, glIdxProj_isOdd ha, bcovOdd] using hc
        | openF b =>
          dsimp only
          cases ha : glIdxProj K m a with
          | none => simp
          | some a' =>
            cases hb : glIdxProj K m b with
            | none => simp
            | some b' =>
              have hc := commute (bcovOdd (glSuper K)) (.openF a') (.openF b') p q
              simpa [exchange, glIdxProj_isOdd ha, glIdxProj_isOdd hb, bcovOdd] using hc)

theorem glRestrictAlg_openJet (K m : ℕ) (a : (glSuper (K + m)).Index) :
    glRestrictAlg K m (openJet (glSuper (K + m)) a) =
      match glIdxProj K m a with
      | some a' => openJet (glSuper K) a'
      | none => 0 := by
  simp [glRestrictAlg, openJet, lift_jet]

theorem glRestrictAlg_deriv (K m : ℕ) (a : Fin 3) (x : Alg (bcovOdd (glSuper (K + m))) 3) :
    glRestrictAlg K m ((derivatives (bcovOdd (glSuper (K + m))) 3).D a x) =
      (derivatives (bcovOdd (glSuper K)) 3).D a (glRestrictAlg K m x) := by
  induction x using Operator.induction (bcovOdd (glSuper (K + m))) with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i p =>
    rw [step]
    cases i with
    | closed I k => simp [glRestrictAlg, lift_jet, step]
    | openF idx =>
      simp only [glRestrictAlg, lift_jet]
      cases glIdxProj K m idx <;> simp [step]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, map_mul, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem glRestrictAlg_constant (K m : ℕ) (x : Alg (bcovOdd (glSuper (K + m))) 3) :
    constant (bcovOdd (glSuper K)) 3 (glRestrictAlg K m x) =
      constant (bcovOdd (glSuper (K + m))) 3 x := by
  induction x using Operator.induction (bcovOdd (glSuper (K + m))) with
  | c z => simp [AlgHom.commutes]
  | j i p =>
    cases i with
    | closed I k => simp [glRestrictAlg, lift_jet, constant_jet]
    | openF idx =>
      simp only [glRestrictAlg, lift_jet]
      cases glIdxProj K m idx <;> simp [constant_jet]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem glRestrictAlg_polyDeriv (K m : ℕ) (P : MvPolynomial (Fin 3) ℂ)
    (x : Alg (bcovOdd (glSuper (K + m))) 3) :
    glRestrictAlg K m (polyDeriv (bcovOdd (glSuper (K + m))) P x) =
      polyDeriv (bcovOdd (glSuper K)) P (glRestrictAlg K m x) := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C c => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P a hP =>
    simp only [map_mul, mul_apply_eq_comp, polyDeriv_X]
    rw [hP, glRestrictAlg_deriv]

theorem glRestrictAlg_reflect (K m : ℕ) (x : Alg (bcovOdd (glSuper (K + m))) 3) :
    reflectFields (bcovOdd (glSuper K)) 3 (glRestrictAlg K m x) =
      glRestrictAlg K m (reflectFields (bcovOdd (glSuper (K + m))) 3 x) := by
  induction x using Operator.induction (bcovOdd (glSuper (K + m))) with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [reflect_jet, map_smul]
    cases i with
    | closed I k => simp [glRestrictAlg, lift_jet, reflect_jet, fieldSign, bcovOdd]
    | openF idx =>
      simp only [glRestrictAlg, lift_jet]
      cases hidx : glIdxProj K m idx with
      | none => simp
      | some idx' =>
        simp [reflect_jet, fieldSign, bcovOdd, glIdxProj_isOdd hidx]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The restriction of elements without constant term, and of local functionals. -/
def glRestrictOp (K m : ℕ) :
    Op (bcovOdd (glSuper (K + m))) 3 →ₗ[ℂ] Op (bcovOdd (glSuper K)) 3 :=
  LinearMap.codRestrict (positive (bcovOdd (glSuper K)) 3)
    ((glRestrictAlg K m).toLinearMap.comp (positive (bcovOdd (glSuper (K + m))) 3).subtype)
    (fun x => by
      change constant (bcovOdd (glSuper K)) 3 (glRestrictAlg K m x.val) = 0
      rw [glRestrictAlg_constant]
      exact x.prop)

def glRestrictIn (K m : ℕ) :
    In (bcovOdd (glSuper (K + m))) 3 →ₗ[ℂ] In (bcovOdd (glSuper K)) 3 :=
  (totalsOp (bcovOdd (glSuper (K + m))) 3).mapQ (totalsOp (bcovOdd (glSuper K)) 3)
    (glRestrictOp K m) (by
      refine iSup_le fun a => ?_
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap]
      have h : glRestrictOp K m (partialOp (bcovOdd (glSuper (K + m))) a x) =
          partialOp (bcovOdd (glSuper K)) a (glRestrictOp K m x) := by
        apply Subtype.ext
        exact glRestrictAlg_deriv K m a x.val
      rw [h]
      exact Submodule.mem_iSup_of_mem a ⟨glRestrictOp K m x, rfl⟩)

theorem glRestrictIn_algToIn (K m : ℕ) (x : Alg (bcovOdd (glSuper (K + m))) 3) :
    glRestrictIn K m (algToIn (bcovOdd (glSuper (K + m))) 3 x) =
      algToIn (bcovOdd (glSuper K)) 3 (glRestrictAlg K m x) := by
  change (totalsOp (bcovOdd (glSuper K)) 3).mkQ
      (glRestrictOp K m (remove (bcovOdd (glSuper (K + m))) 3 x)) =
    (totalsOp (bcovOdd (glSuper K)) 3).mkQ
      (remove (bcovOdd (glSuper K)) 3 (glRestrictAlg K m x))
  congr 1
  apply Subtype.ext
  change glRestrictAlg K m (x - algebraMap ℂ _ (constant (bcovOdd (glSuper (K + m))) 3 x)) =
    glRestrictAlg K m x - algebraMap ℂ _ (constant (bcovOdd (glSuper K)) 3 (glRestrictAlg K m x))
  rw [map_sub, AlgHom.commutes, glRestrictAlg_constant]

/-- The restriction for the doubled theory. -/
def glRestrictDoubledAlg (K m : ℕ) :
    Alg (doubledOdd (glSuper (K + m))) 3 →ₐ[ℂ] Alg (doubledOdd (glSuper K)) 3 :=
  lift (doubledOdd (glSuper (K + m)))
    (fun i p =>
      match i with
      | .alphaTilde I => jet (doubledOdd (glSuper K)) (.alphaTilde I) p
      | .alpha I => jet (doubledOdd (glSuper K)) (.alpha I) p
      | .higher I k => jet (doubledOdd (glSuper K)) (.higher I k) p
      | .openF a =>
        match glIdxProj K m a with
        | some a' => jet (doubledOdd (glSuper K)) (.openF a') p
        | none => 0)
    (by
      intro i j p q
      cases i with
      | alphaTilde I =>
        cases j with
        | alphaTilde J => exact commute (doubledOdd (glSuper K)) (.alphaTilde I) (.alphaTilde J) p q
        | alpha J => exact commute (doubledOdd (glSuper K)) (.alphaTilde I) (.alpha J) p q
        | higher J l => exact commute (doubledOdd (glSuper K)) (.alphaTilde I) (.higher J l) p q
        | openF b =>
          dsimp only
          cases hb : glIdxProj K m b with
          | none => simp
          | some b' =>
            have hc := commute (doubledOdd (glSuper K)) (.alphaTilde I) (.openF b') p q
            simpa [exchange, glIdxProj_isOdd hb, doubledOdd] using hc
      | alpha I =>
        cases j with
        | alphaTilde J => exact commute (doubledOdd (glSuper K)) (.alpha I) (.alphaTilde J) p q
        | alpha J => exact commute (doubledOdd (glSuper K)) (.alpha I) (.alpha J) p q
        | higher J l => exact commute (doubledOdd (glSuper K)) (.alpha I) (.higher J l) p q
        | openF b =>
          dsimp only
          cases hb : glIdxProj K m b with
          | none => simp
          | some b' =>
            have hc := commute (doubledOdd (glSuper K)) (.alpha I) (.openF b') p q
            simpa [exchange, glIdxProj_isOdd hb, doubledOdd] using hc
      | higher I k =>
        cases j with
        | alphaTilde J => exact commute (doubledOdd (glSuper K)) (.higher I k) (.alphaTilde J) p q
        | alpha J => exact commute (doubledOdd (glSuper K)) (.higher I k) (.alpha J) p q
        | higher J l => exact commute (doubledOdd (glSuper K)) (.higher I k) (.higher J l) p q
        | openF b =>
          dsimp only
          cases hb : glIdxProj K m b with
          | none => simp
          | some b' =>
            have hc := commute (doubledOdd (glSuper K)) (.higher I k) (.openF b') p q
            simpa [exchange, glIdxProj_isOdd hb, doubledOdd] using hc
      | openF a =>
        cases j with
        | alphaTilde J =>
          dsimp only
          cases ha : glIdxProj K m a with
          | none => simp
          | some a' =>
            have hc := commute (doubledOdd (glSuper K)) (.openF a') (.alphaTilde J) p q
            simpa [exchange, glIdxProj_isOdd ha, doubledOdd] using hc
        | alpha J =>
          dsimp only
          cases ha : glIdxProj K m a with
          | none => simp
          | some a' =>
            have hc := commute (doubledOdd (glSuper K)) (.openF a') (.alpha J) p q
            simpa [exchange, glIdxProj_isOdd ha, doubledOdd] using hc
        | higher J l =>
          dsimp only
          cases ha : glIdxProj K m a with
          | none => simp
          | some a' =>
            have hc := commute (doubledOdd (glSuper K)) (.openF a') (.higher J l) p q
            simpa [exchange, glIdxProj_isOdd ha, doubledOdd] using hc
        | openF b =>
          dsimp only
          cases ha : glIdxProj K m a with
          | none => simp
          | some a' =>
            cases hb : glIdxProj K m b with
            | none => simp
            | some b' =>
              have hc := commute (doubledOdd (glSuper K)) (.openF a') (.openF b') p q
              simpa [exchange, glIdxProj_isOdd ha, glIdxProj_isOdd hb, doubledOdd] using hc)

theorem glRestrictDoubledAlg_deriv (K m : ℕ) (a : Fin 3)
    (x : Alg (doubledOdd (glSuper (K + m))) 3) :
    glRestrictDoubledAlg K m ((derivatives (doubledOdd (glSuper (K + m))) 3).D a x) =
      (derivatives (doubledOdd (glSuper K)) 3).D a (glRestrictDoubledAlg K m x) := by
  induction x using Operator.induction (doubledOdd (glSuper (K + m))) with
  | c z => rw [derivative_scalar, map_zero, AlgHom.commutes, derivative_scalar]
  | j i p =>
    rw [step]
    cases i with
    | alphaTilde I => simp [glRestrictDoubledAlg, lift_jet, step]
    | alpha I => simp [glRestrictDoubledAlg, lift_jet, step]
    | higher I k => simp [glRestrictDoubledAlg, lift_jet, step]
    | openF idx =>
      simp only [glRestrictDoubledAlg, lift_jet]
      cases glIdxProj K m idx <;> simp [step]
  | mul x y hx hy =>
    rw [Derivatives.leibniz, map_add, map_mul, map_mul, hx, hy, map_mul, Derivatives.leibniz]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem glRestrictDoubledAlg_constant (K m : ℕ)
    (x : Alg (doubledOdd (glSuper (K + m))) 3) :
    constant (doubledOdd (glSuper K)) 3 (glRestrictDoubledAlg K m x) =
      constant (doubledOdd (glSuper (K + m))) 3 x := by
  induction x using Operator.induction (doubledOdd (glSuper (K + m))) with
  | c z => simp [AlgHom.commutes]
  | j i p =>
    cases i with
    | alphaTilde I => simp [glRestrictDoubledAlg, lift_jet, constant_jet]
    | alpha I => simp [glRestrictDoubledAlg, lift_jet, constant_jet]
    | higher I k => simp [glRestrictDoubledAlg, lift_jet, constant_jet]
    | openF idx =>
      simp only [glRestrictDoubledAlg, lift_jet]
      cases glIdxProj K m idx <;> simp [constant_jet]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem glRestrictDoubledAlg_polyDeriv (K m : ℕ) (P : MvPolynomial (Fin 3) ℂ)
    (x : Alg (doubledOdd (glSuper (K + m))) 3) :
    glRestrictDoubledAlg K m (polyDeriv (doubledOdd (glSuper (K + m))) P x) =
      polyDeriv (doubledOdd (glSuper K)) P (glRestrictDoubledAlg K m x) := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C c => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P a hP =>
    simp only [map_mul, mul_apply_eq_comp, polyDeriv_X]
    rw [hP, glRestrictDoubledAlg_deriv]

theorem glRestrictDoubledAlg_reflect (K m : ℕ)
    (x : Alg (doubledOdd (glSuper (K + m))) 3) :
    reflectFields (doubledOdd (glSuper K)) 3 (glRestrictDoubledAlg K m x) =
      glRestrictDoubledAlg K m (reflectFields (doubledOdd (glSuper (K + m))) 3 x) := by
  induction x using Operator.induction (doubledOdd (glSuper (K + m))) with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [reflect_jet, map_smul]
    cases i with
    | alphaTilde I => simp [glRestrictDoubledAlg, lift_jet, reflect_jet, fieldSign, doubledOdd]
    | alpha I => simp [glRestrictDoubledAlg, lift_jet, reflect_jet, fieldSign, doubledOdd]
    | higher I k => simp [glRestrictDoubledAlg, lift_jet, reflect_jet, fieldSign, doubledOdd]
    | openF idx =>
      simp only [glRestrictDoubledAlg, lift_jet]
      cases hidx : glIdxProj K m idx with
      | none => simp
      | some idx' =>
        simp [reflect_jet, fieldSign, doubledOdd, glIdxProj_isOdd hidx]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem finset_sum_finsupp_sum_adm {α β γ M : Type*} [AddCommMonoid β] [AddCommMonoid M]
    (s : Finset γ) (f : γ → α →₀ β) (h : α → β → M)
    (h0 : ∀ a, h a 0 = 0) (hadd : ∀ a b₁ b₂, h a (b₁ + b₂) = h a b₁ + h a b₂) :
    (∑ c ∈ s, f c).sum h = ∑ c ∈ s, (f c).sum h := by
  induction s using Finset.induction_on with
  | empty => simp [Finsupp.sum_zero_index]
  | insert c s hc ih =>
    rw [Finset.sum_insert hc, Finsupp.sum_add_index' h0 hadd, ih, Finset.sum_insert hc]

theorem glRestrictDoubledAlg_algMap (K m : ℕ) (x : Alg (bcovOdd (glSuper (K + m))) 3) :
    glRestrictDoubledAlg K m ((bcovEmbedding (glSuper (K + m))).algMap x) =
      (bcovEmbedding (glSuper K)).algMap (glRestrictAlg K m x) := by
  induction x using Operator.induction (bcovOdd (glSuper (K + m))) with
  | c z => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | j i p =>
    rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg, glRestrictDoubledAlg_polyDeriv]
    cases i with
    | closed I k =>
      have hcl : glRestrictAlg K m (jet (bcovOdd (glSuper (K + m))) (.closed I k) p) =
          jet (bcovOdd (glSuper K)) (.closed I k) p := by simp [glRestrictAlg, lift_jet]
      rw [hcl, JetEmbedding.algMap_jet, JetEmbedding.jetImg]
      congr 1
      unfold JetEmbedding.genImg bcovEmbedding
      cases k with
      | zero =>
        dsimp only [bcovEmbedCoeff]
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add]),
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add]),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), map_add]
        congr 1
        · rw [glRestrictDoubledAlg_polyDeriv]; simp [glRestrictDoubledAlg, lift_jet]
        · rw [finset_sum_finsupp_sum_adm _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add]),
            finset_sum_finsupp_sum_adm _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [map_add]),
            map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
            glRestrictDoubledAlg_polyDeriv]
          simp [glRestrictDoubledAlg, lift_jet]
      | succ k =>
        dsimp only [bcovEmbedCoeff]
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          glRestrictDoubledAlg_polyDeriv]
        simp [glRestrictDoubledAlg, lift_jet]
    | openF idx =>
      simp only [glRestrictAlg, lift_jet]
      cases hidx : glIdxProj K m idx with
      | none =>
        rw [map_zero]
        have hgen : glRestrictDoubledAlg K m ((bcovEmbedding (glSuper (K + m))).genImg (.openF idx)) = 0 := by
          unfold JetEmbedding.genImg bcovEmbedding
          dsimp only [bcovEmbedCoeff]
          rw [Finsupp.sum_single_index (by simp), glRestrictDoubledAlg_polyDeriv]
          simp [glRestrictDoubledAlg, lift_jet, hidx]
        rw [hgen, map_zero]
      | some idx' =>
        rw [JetEmbedding.algMap_jet, JetEmbedding.jetImg]
        congr 1
        unfold JetEmbedding.genImg bcovEmbedding
        dsimp only [bcovEmbedCoeff]
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          glRestrictDoubledAlg_polyDeriv]
        simp [glRestrictDoubledAlg, lift_jet, hidx]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The restriction of the local functionals of the doubled theory. -/
def glRestrictDoubledOp (K m : ℕ) :
    Op (doubledOdd (glSuper (K + m))) 3 →ₗ[ℂ] Op (doubledOdd (glSuper K)) 3 :=
  LinearMap.codRestrict (positive (doubledOdd (glSuper K)) 3)
    ((glRestrictDoubledAlg K m).toLinearMap.comp (positive (doubledOdd (glSuper (K + m))) 3).subtype)
    (fun x => by
      change constant (doubledOdd (glSuper K)) 3 (glRestrictDoubledAlg K m x.val) = 0
      rw [glRestrictDoubledAlg_constant]
      exact x.prop)

def glRestrictDoubledIn (K m : ℕ) :
    In (doubledOdd (glSuper (K + m))) 3 →ₗ[ℂ] In (doubledOdd (glSuper K)) 3 :=
  (totalsOp (doubledOdd (glSuper (K + m))) 3).mapQ (totalsOp (doubledOdd (glSuper K)) 3)
    (glRestrictDoubledOp K m) (by
      refine iSup_le fun a => ?_
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap]
      have h : glRestrictDoubledOp K m (partialOp (doubledOdd (glSuper (K + m))) a x) =
          partialOp (doubledOdd (glSuper K)) a (glRestrictDoubledOp K m x) := by
        apply Subtype.ext
        exact glRestrictDoubledAlg_deriv K m a x.val
      rw [h]
      exact Submodule.mem_iSup_of_mem a ⟨glRestrictDoubledOp K m x, rfl⟩)

theorem glRestrictDoubledIn_reflect (K m : ℕ) (x : In (doubledOdd (glSuper (K + m))) 3) :
    reflectIn (doubledOdd (glSuper K)) 3 (glRestrictDoubledIn K m x) =
      glRestrictDoubledIn K m (reflectIn (doubledOdd (glSuper (K + m))) 3 x) := by
  obtain ⟨y, rfl⟩ := (totalsOp (doubledOdd (glSuper (K + m))) 3).mkQ_surjective x
  change (totalsOp _ 3).mkQ (reflectOp _ 3 (glRestrictDoubledOp K m y)) =
    (totalsOp _ 3).mkQ (glRestrictDoubledOp K m (reflectOp _ 3 y))
  congr 1
  apply Subtype.ext
  change (remove _ 3 (reflectFields _ 3 (glRestrictDoubledAlg K m y.val))).val =
    glRestrictDoubledAlg K m (remove _ 3 (reflectFields _ 3 y.val)).val
  rw [remove_val, remove_val, map_sub, AlgHom.commutes, glRestrictDoubledAlg_reflect,
    glRestrictDoubledAlg_constant]

theorem glRestrictDoubledIn_inMap (K m : ℕ) (x : In (bcovOdd (glSuper (K + m))) 3) :
    glRestrictDoubledIn K m ((bcovEmbedding (glSuper (K + m))).inMap x) =
      (bcovEmbedding (glSuper K)).inMap (glRestrictIn K m x) := by
  obtain ⟨y, rfl⟩ := (totalsOp (bcovOdd (glSuper (K + m))) 3).mkQ_surjective x
  change (totalsOp _ 3).mkQ (glRestrictDoubledOp K m ((bcovEmbedding _).opMap y)) =
    (totalsOp _ 3).mkQ ((bcovEmbedding _).opMap (glRestrictOp K m y))
  congr 1
  apply Subtype.ext
  exact glRestrictDoubledAlg_algMap K m y.val

/-- The restriction of couplings. -/
def glRestrictSpaceAt {R : Type} [Ring R] [Algebra ℂ R] (K m : ℕ)
    (P : Parameters R) (d : ℕ) :
    (doubledPairing (glSuper (K + m))).SpaceAt P d →ₗ[ℂ]
      (doubledPairing (glSuper K)).SpaceAt P d where
  toFun g :=
    let gval : In (doubledOdd (glSuper (K + m))) 3 ⊗[ℂ] R := g.val
    ⟨(glRestrictDoubledIn K m).rTensor R gval, by
      have hg : gval ∈ couplings P.parity (doubledOdd (glSuper (K + m))) 3 P.ideal d := g.prop
      change (glRestrictDoubledIn K m).rTensor R gval ∈
        couplings P.parity (doubledOdd (glSuper K)) 3 P.ideal d
      rw [couplings, Submodule.mem_inf] at hg ⊢
      constructor
      · obtain ⟨y, hy⟩ := hg.1
        refine ⟨(glRestrictDoubledIn K m).rTensor _ y, ?_⟩
        rw [← hy]
        clear hy hg gval
        induction y using TensorProduct.inductionOn with
        | tmul v r => simp
        | add a b ha hb => simp [map_add, ha, hb]
      · have hpar := hg.2
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
          LinearMap.id_apply] at hpar ⊢
        have hcomm : ∀ z : In (doubledOdd (glSuper (K + m))) 3 ⊗[ℂ] R,
            TensorProduct.map (reflectIn (doubledOdd (glSuper K)) 3) P.parity.toLinearMap
              ((glRestrictDoubledIn K m).rTensor R z) =
            (glRestrictDoubledIn K m).rTensor R
              (TensorProduct.map (reflectIn (doubledOdd (glSuper (K + m))) 3)
                P.parity.toLinearMap z) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul v r =>
            simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, glRestrictDoubledIn_reflect]
          | add a b ha hb => simp only [map_add, ha, hb]
        rw [hcomm, hpar, map_smul]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The restriction `glRestrictDoubledIn`, with the type of the fields which the brackets need. -/
def glRestrictDoubledInP (K m : ℕ) :
    In (doubledPairing (glSuper (K + m))).odd 3 →ₗ[ℂ]
      In (doubledPairing (glSuper K)).odd 3 :=
  glRestrictDoubledIn K m

theorem glRestrictDoubledInP_bcovEmb (K m : ℕ) (x : In (bcovOdd (glSuper (K + m))) 3) :
    glRestrictDoubledInP K m ((bcovEmb (glSuper (K + m))).inMap x) =
      (bcovEmb (glSuper K)).inMap (glRestrictIn K m x) :=
  glRestrictDoubledIn_inMap K m x

end GlRestriction

section RankZeroEquiv

open TracedSuperAlg

theorem glSuper_zero_index_empty (a : (glSuper 0).Index) : False := by
  rcases a with ⟨i, _⟩
  cases i with
  | inl x => exact Fin.elim0 x
  | inr x => exact Fin.elim0 x

end RankZeroEquiv

/-! ### Traces of words -/

section UniversalMultiTrace

open TracedSuperAlg

/-- The element `f` of `MatAlg` at the rank `K + m` restricts to `g` at the rank `K`. -/
def MatRestricts (K m : ℕ) (M : MatAlg (glSuper (K + m))) (N : MatAlg (glSuper K)) : Prop :=
  ∀ a : (glSuper (K + m)).Index,
    glRestrictAlg K m (M a) =
      match glIdxProj K m a with
      | some a' => N a'
      | none => 0

theorem fieldA_matRestricts (K m : ℕ) :
    MatRestricts K m (fieldA (glSuper (K + m))) (fieldA (glSuper K)) :=
  fun a => glRestrictAlg_openJet K m a

theorem derivA_matRestricts (K m : ℕ) (k : Fin 3) :
    MatRestricts K m (derivA (glSuper (K + m)) k) (derivA (glSuper K) k) := by
  intro a
  change glRestrictAlg K m ((derivatives (bcovOdd (glSuper (K + m))) 3).D k
      (openJet (glSuper (K + m)) a)) = _
  rw [glRestrictAlg_deriv, glRestrictAlg_openJet]
  cases glIdxProj K m a <;> simp [derivA, openDerivJet, openJet]

/-- The derivative `∂^p` of an element of `MatAlg A`. -/
def matDerivPoly (A : TracedSuperAlg) (p : Fin 3 →₀ ℕ) (M : MatAlg A) : MatAlg A :=
  fun a => polyDeriv (bcovOdd A) (orders p) (M a)

theorem matDerivPoly_matRestricts {K m : ℕ} {M : MatAlg (glSuper (K + m))} {N : MatAlg (glSuper K)}
    (h : MatRestricts K m M N) (p : Fin 3 →₀ ℕ) :
    MatRestricts K m (matDerivPoly (glSuper (K + m)) p M) (matDerivPoly (glSuper K) p N) := by
  intro a
  unfold matDerivPoly
  rw [glRestrictAlg_polyDeriv, h a]
  cases glIdxProj K m a <;> simp

/-- The product is compatible with the restriction. -/
theorem matMul_matRestricts {K m : ℕ}
    {M₁ M₂ : MatAlg (glSuper (K + m))} {N₁ N₂ : MatAlg (glSuper K)}
    (h₁ : MatRestricts K m M₁ N₁) (h₂ : MatRestricts K m M₂ N₂) :
    MatRestricts K m (matMul (glSuper (K + m)) M₁ M₂) (matMul (glSuper K) N₁ N₂) := by
  intro c
  unfold matMul
  rw [map_sum]
  have hterm : ∀ a : (glSuper (K + m)).Index,
      glRestrictAlg K m (∑ b, ((glSuper (K + m)).basis.repr
          ((glSuper (K + m)).basis a * (glSuper (K + m)).basis b) c) •
        (matAct (glSuper (K + m)) b (M₁ a) * M₂ b)) =
      match glIdxProj K m a with
      | some a' =>
        ∑ b : (glSuper (K + m)).Index,
          match glIdxProj K m b with
          | some b' =>
            ((glSuper (K + m)).basis.repr
              ((glSuper (K + m)).basis (glIdxEmbed K m a') *
                (glSuper (K + m)).basis (glIdxEmbed K m b')) c) •
              (matAct (glSuper K) b' (N₁ a') * N₂ b')
          | none => 0
      | none => 0 := by
    intro a
    rw [map_sum]
    cases ha : glIdxProj K m a with
    | none =>
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [map_smul, map_mul (glRestrictAlg K m)]
      have hact0 : glRestrictAlg K m (matAct (glSuper (K + m)) b (M₁ a)) = 0 := by
        unfold matAct
        split_ifs
        · rw [← glRestrictAlg_reflect, h₁ a, ha, map_zero]
        · rw [h₁ a, ha]
      rw [hact0, zero_mul, smul_zero]
    | some a' =>
      have hae : a = glIdxEmbed K m a' := (glIdxProj_eq_some_iff K m a a').mp ha
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, map_mul (glRestrictAlg K m)]
      cases hb : glIdxProj K m b with
      | none => rw [h₂ b, hb, mul_zero, smul_zero]
      | some b' =>
        have hbe : b = glIdxEmbed K m b' := (glIdxProj_eq_some_iff K m b b').mp hb
        have hact : glRestrictAlg K m (matAct (glSuper (K + m)) b (M₁ a)) =
            matAct (glSuper K) b' (N₁ a') := by
          unfold matAct
          rw [glIdxProj_isOdd hb]
          split_ifs
          · rw [← glRestrictAlg_reflect, h₁ a, ha]
          · rw [h₁ a, ha]
        rw [hact, h₂ b, hb, hae, hbe]
  simp_rw [hterm]
  rw [sum_glIdxProj K m]
  have hinner : ∀ a' : (glSuper K).Index,
      ∑ b : (glSuper (K + m)).Index,
        (match glIdxProj K m b with
          | some b' =>
            ((glSuper (K + m)).basis.repr
              ((glSuper (K + m)).basis (glIdxEmbed K m a') *
                (glSuper (K + m)).basis (glIdxEmbed K m b')) c) •
              (matAct (glSuper K) b' (N₁ a') * N₂ b')
          | none => 0) =
      ∑ b' : (glSuper K).Index,
        ((glSuper (K + m)).basis.repr
          ((glSuper (K + m)).basis (glIdxEmbed K m a') *
            (glSuper (K + m)).basis (glIdxEmbed K m b')) c) •
          (matAct (glSuper K) b' (N₁ a') * N₂ b') := fun a' =>
    sum_glIdxProj K m (fun b' => _)
  simp_rw [hinner]
  cases hc : glIdxProj K m c with
  | none =>
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
    rw [glBasis_repr_mul]
    have hfalse : ¬((glIdxEmbed K m a').2 = (glIdxEmbed K m b').1 ∧
        (glIdxEmbed K m a').1 = c.1 ∧ (glIdxEmbed K m b').2 = c.2) := by
      rintro ⟨_, hc1, hc2⟩
      let ab : (glSuper K).Index := (a'.1, b'.2)
      have hce : c = glIdxEmbed K m ab := Prod.ext hc1.symm hc2.symm
      rw [hce, glIdxProj_embed] at hc
      cases hc
    rw [ite_eq_right hfalse, zero_smul]
  | some c' =>
    have hce : c = glIdxEmbed K m c' := (glIdxProj_eq_some_iff K m c c').mp hc
    subst hce
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [glBasis_repr_mul, glBasis_repr_mul]
    simp only [glIdxEmbed, (glSumEmbed_injective K m).eq_iff]

/-- The supertrace is compatible with the restriction. -/
theorem glRestrictAlg_matStr {K m : ℕ}
    {M : MatAlg (glSuper (K + m))} {N : MatAlg (glSuper K)}
    (h : MatRestricts K m M N) :
    glRestrictAlg K m (matStr (glSuper (K + m)) M) = matStr (glSuper K) N := by
  unfold matStr
  rw [map_sum]
  have hterm : ∀ a : (glSuper (K + m)).Index,
      glRestrictAlg K m ((glSuper (K + m)).str ((glSuper (K + m)).basis a) • M a) =
      match glIdxProj K m a with
      | some a' => (glSuper K).str ((glSuper K).basis a') • N a'
      | none => 0 := by
    intro a
    rw [map_smul, h a]
    cases ha : glIdxProj K m a with
    | none => simp
    | some a' =>
      have hae : a = glIdxEmbed K m a' := (glIdxProj_eq_some_iff K m a a').mp ha
      rw [hae, glIdxEmbed_str_basis]
  simp_rw [hterm]
  exact sum_glIdxProj K m _

/-- The product `∂^{p_0} A ⋯ ∂^{p_m} A` for a list of multi-indices which is not empty. -/
def evalMatWord (A : TracedSuperAlg) : List (Fin 3 →₀ ℕ) → MatAlg A
  | [] => fun _ => 0
  | [p] => matDerivPoly A p (fieldA A)
  | p :: q :: rest => matMul A (matDerivPoly A p (fieldA A)) (evalMatWord A (q :: rest))

def evalTraceAlg (A : TracedSuperAlg) (w : List (Fin 3 →₀ ℕ)) : Alg (bcovOdd A) 3 :=
  matStr A (evalMatWord A w)

theorem evalMatWord_matRestricts (K m : ℕ) (w : List (Fin 3 →₀ ℕ)) :
    MatRestricts K m (evalMatWord (glSuper (K + m)) w) (evalMatWord (glSuper K) w) := by
  induction w with
  | nil =>
    intro a
    simp only [evalMatWord, map_zero]
    cases glIdxProj K m a <;> rfl
  | cons p rest ih =>
    cases rest with
    | nil => exact matDerivPoly_matRestricts (fieldA_matRestricts K m) p
    | cons q tail =>
      exact matMul_matRestricts (matDerivPoly_matRestricts (fieldA_matRestricts K m) p) ih

theorem glRestrictAlg_evalTraceAlg (K m : ℕ) (w : List (Fin 3 →₀ ℕ)) :
    glRestrictAlg K m (evalTraceAlg (glSuper (K + m)) w) = evalTraceAlg (glSuper K) w :=
  glRestrictAlg_matStr (evalMatWord_matRestricts K m w)

end UniversalMultiTrace

/-! ### Admissible families -/

section AdmissibleFamilies

open TracedSuperAlg

/-- **An admissible family**: a coupling for every rank `K`, compatible with the restriction of the rank. -/
structure AdmissibleFamily {R : Type} [Ring R] [Algebra ℂ R] (P : Parameters R) (d : ℕ) where
  atRank : ∀ K : ℕ, (doubledPairing (glSuper K)).SpaceAt P d
  inPhysical : ∀ K : ℕ, (bcovMCSystem (glSuper K)).InSub R (atRank K).val
  compatible : ∀ K m : ℕ, glRestrictSpaceAt K m P d (atRank (K + m)) = atRank K

namespace AdmissibleFamily

variable {R : Type} [Ring R] [Algebra ℂ R] {P : Parameters R} {d : ℕ}

/-- The member of the family at the rank `K`. -/
def evK (F : AdmissibleFamily P d) (K : ℕ) :
    (doubledPairing (glSuper K)).SpaceAt P d :=
  F.atRank K

/-- The family solves the master equation if this is so at every rank. -/
def SolvesQME (F : AdmissibleFamily P (3 + 0)) : Prop :=
  ∀ K : ℕ, (glKKBCOVMCSystem K).etaTot P (F.evK K) = 0

end AdmissibleFamily

/-- An elementary tensor with a functional of the embedded theory belongs to the subspace of this theory. -/
theorem inMap_tmul_inSub {R : Type} [Ring R] [Algebra ℂ R] (A : TracedSuperAlg)
    (x : In (bcovOdd A) 3) (r : R) :
    (bcovMCSystem A).InSub R ((bcovEmb A).inMap x ⊗ₜ[ℂ] r) :=
  ⟨⟨(bcovEmb A).inMap x, ⟨x, rfl⟩⟩ ⊗ₜ[ℂ] r, rfl⟩

/-- The restriction of an elementary tensor with a functional of the embedded theory. -/
theorem glRestrictDoubledIn_rTensor_inMap {R : Type} [Ring R] [Algebra ℂ R] (K m : ℕ)
    (x : In (bcovOdd (glSuper (K + m))) 3) (r : R) :
    (glRestrictDoubledInP K m).rTensor R ((bcovEmb (glSuper (K + m))).inMap x ⊗ₜ[ℂ] r) =
      (bcovEmb (glSuper K)).inMap (glRestrictIn K m x) ⊗ₜ[ℂ] r := by
  rw [LinearMap.rTensor_tmul, glRestrictDoubledInP_bcovEmb]

end AdmissibleFamilies

end BCOV
end

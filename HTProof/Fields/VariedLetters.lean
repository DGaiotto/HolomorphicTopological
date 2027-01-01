module

public import HTProof.Analysis.GeneratorMaps
public import HTProof.Analysis.SpatialStokes
public import HTProof.Analysis.TopCut
public import HTProof.Fields.DefectDifferentials
public import HTProof.Fields.IntrinsicLift
public import HTProof.Fields.VariedTestField
public import HTProof.Universal.ExternalJets

/-!
# The letters of a varied test field

Layer F, for statement D8 of `SPEC.md`, section 7, in particular for D1. Let `φ` be a test field and
`θ` a new odd parameter. A test field `Φ` varies `φ` along its differential if each letter of `Φ` is
that of `φ` plus `θ` times its differential, `Φ_i(x) = φ_i(x) + θ dφ_i(x)`. This is `Varies`.
`VariesAt` says it for one letter near one position, `VariesUnder` after a holomorphic derivative
and a map of forms. Three examples are `φ.vary e` (`varies_vary`), the restriction of a varied bulk
field to the defect (`varies_test`), and the test fields of a mixed graph, for letters of the defect
at positions on the defect (`variesAt_ambient`).

Consider a word of letters `a i` at the positions `x (ρ i)`, with the holomorphic derivatives `l`.
Its value is `∑ j, φ.remainderForm a j ρ l x ⊗ φ.coefficient a j`, with the forms on the left. Since
`θ d` is an even derivation and `θ θ = 0`, the value for `Φ` is the value for `φ` plus `θ` times its
differential (`remainder_vary`). So the coefficient of `θ`, on the left of the other parameters, is

  `∑ j, (-1)^p d(φ.remainderForm a j ρ l) ⊗ φ.coefficient a j`   (`remainder_firstCoeff`),

where `p` is the degree of `d(φ.remainderForm a j ρ l)`, since `θ` passes this form. In Lean this
sign is the grade involution. The second variation is zero, since `d d = 0` (`remainder_second`).

The proof is an induction on the number of letters (`word_vary`) in the tensor product of the two
Grassmann algebras. `signedMul` is their product, in which differentials and parameters anticommute.
-/

@[expose] public section
noncomputable section

namespace HTProof
open TensorProduct
open scoped Classical

namespace Pairing

namespace TestField
open Grassmann Filter Topology
open Koszul (collect collect_cons collect_nil)

section Words

variable {K σ σ' J J' : Type} [LinearOrder K] [Fintype K] [LinearOrder σ'] [Fintype σ']
  [Fintype J] [Fintype J'] {k : ℕ}

/-- The product of forms with parameters, in which parameters and differentials anticommute. The
forms are written on the left. -/
def signedMul : Grassmann K ⊗[ℂ] Grassmann σ →ₗ[ℂ] Grassmann K ⊗[ℂ] Grassmann σ →ₗ[ℂ]
    Grassmann K ⊗[ℂ] Grassmann σ :=
  let m := LinearMap.mul ℂ (Grassmann K ⊗[ℂ] Grassmann σ)
  let β := (dilate (-1)).toLinearMap.lTensor (Grassmann K) (N := Grassmann σ)
  (2⁻¹ : ℂ) • (m ∘ₗ (LinearMap.id + β) +
    (m ∘ₗ (LinearMap.id - β)).compl₂ ((dilate (-1)).toLinearMap.rTensor _))

omit [LinearOrder K] [Fintype K] in
/-- The sign rule. The parameters `p` pass the differentials in `w`. -/
theorem signedMul_tmul {p : Grassmann σ} {w : Grassmann K} {t s : ℕ} (hp : HasParity t p)
    (hw : HasParity s w) (u : Grassmann K) (c : Grassmann σ) :
    signedMul (u ⊗ₜ p) (w ⊗ₜ c) = (-1 : ℂ)^(t*s) • ((u * w) ⊗ₜ[ℂ] (p * c)) := by
  have hp' : dilate (-1) p = (-1 : ℂ)^t • p := hp
  have hw' : dilate (-1) w = (-1 : ℂ)^s • w := hw
  simp only [signedMul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hp', hw', LinearMap.mul_apply', tmul_smul,
    ← smul_tmul', add_mul, sub_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, pow_mul]
  rcases neg_one_pow_eq_or ℂ t with h | h <;> rw [h]
  · simp only [one_pow, one_smul]
    module
  · module

/-- The differential of the ordered product of forms `u i` with the differentials `v i`. -/
def wordDiff : {k : ℕ} → (Fin k → Grassmann K) → (Fin k → Grassmann K) → Grassmann K
  | 0, _, _ => 0
  | _+1, u, v => v 0 * orderedProduct (fun i => u i.succ) +
      involute (u 0) * wordDiff (fun i => u i.succ) (fun i => v i.succ)

/-- The degrees of a product and of its differential. -/
theorem word_parity {u v : Fin k → Grassmann K} {f : Fin k → ℕ} (hu : ∀ i, HasParity (f i) (u i))
    (hv : ∀ i, HasParity (f i + 1) (v i)) :
    HasParity (∑ i, f i) (orderedProduct u) ∧ HasParity (∑ i, f i + 1) (wordDiff u v) := by
  induction k with
  | zero => exact ⟨by simp [orderedProduct, HasParity], .zero _⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => hu i.succ) fun i => hv i.succ
    rw [orderedProduct, wordDiff, Fin.sum_univ_succ, (hu 0).involute_eq]
    refine ⟨(hu 0).mul h1, .add ?_ ?_⟩
    · have := (hv 0).mul h1
      rwa [add_right_comm] at this
    · have := ((hu 0).smul ((-1)^f 0)).mul h2
      rwa [← add_assoc] at this

variable {old : Grassmann σ →ₐ[ℂ] Grassmann σ'} {z : Grassmann σ'}
  (ho : ∀ {d x}, HasParity d x → HasParity d (old x)) (hz : HasParity 1 z) (hz' : z * z = 0)
include ho hz hz'

/-- One more letter `u p` in front of a word `w c`. The letter is changed by `z v p`, the word by
`z D c`. -/
theorem word_step {u v w D : Grassmann K} {p c : Grassmann σ} {t s : ℕ} (hp : HasParity t p)
    (hw : HasParity s w) (hD : HasParity (s+1) D) :
    signedMul (u ⊗ₜ[ℂ] old p + involute v ⊗ₜ[ℂ] (z * old p))
        (w ⊗ₜ[ℂ] old c + involute D ⊗ₜ[ℂ] (z * old c)) =
      (u * w) ⊗ₜ[ℂ] old ((-1 : ℂ)^(t*s) • (p * c)) +
        involute (v * w + involute u * D) ⊗ₜ[ℂ] (z * old ((-1 : ℂ)^(t*s) • (p * c))) := by
  have hD' : HasParity (s+1) (involute D) := by
    rw [hD.involute_eq]
    exact hD.smul _
  have hq : HasParity (t+1) (z * old p) := by
    rw [add_comm]
    exact hz.mul (ho hp)
  have h1 : old p * z = (-1 : ℂ)^t • (z * old p) := by simpa using (ho hp).comm hz
  have h2 : z * old p * (z * old c) = 0 := by
    rw [mul_assoc, ← mul_assoc (old p), h1, smul_mul_assoc, mul_smul_comm, mul_assoc,
      ← mul_assoc z z, hz', zero_mul, smul_zero]
  have h3 : old p * (z * old c) = (-1 : ℂ)^t • (z * (old p * old c)) := by
    rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc]
  have h4 : involute (v * w) = (-1 : ℂ)^s • (involute v * w) := by
    rw [map_mul, hw.involute_eq, mul_smul_comm]
  have e1 : (-1 : ℂ)^(t*(s+1)) * (-1)^t = (-1)^(t*s) := by
    rw [mul_add, pow_add, mul_assoc, mul_one, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  have e2 : (-1 : ℂ)^((t+1)*s) = (-1)^(t*s) * (-1)^s := by rw [add_mul, pow_add, one_mul]
  simp only [map_add, LinearMap.add_apply, signedMul_tmul (ho hp) hw, signedMul_tmul (ho hp) hD',
    signedMul_tmul hq hw, signedMul_tmul hq hD', h2, h3, h4, map_mul involute (involute u) D,
    involute_sq, map_smul, map_mul old, tmul_smul, add_tmul, tmul_zero, smul_zero, add_zero,
    ← smul_tmul', mul_smul_comm, mul_assoc, smul_add, smul_smul, e1, e2]
  abel

/-- **The variation of a word of letters.** The letter `i` is the sum over `j` of forms `u i j` of
degree `f i j` times products `p i j` of `t i j` parameters. If every letter is changed by `z` times
its differential, so is their product. The forms are written on the left. -/
theorem word_vary {u v : Fin k → J → Grassmann K} {f t : Fin k → J → ℕ}
    {p : Fin k → J → Grassmann σ} {u' : Fin k → J' → Grassmann K} {f' t' : Fin k → J' → ℕ}
    {p' : Fin k → J' → Grassmann σ'}
    (hu : ∀ i j, HasParity (f i j) (u i j)) (hv : ∀ i j, HasParity (f i j + 1) (v i j))
    (hp : ∀ i j, HasParity (t i j) (p i j)) (hu' : ∀ i j, HasParity (f' i j) (u' i j))
    (hp' : ∀ i j, HasParity (t' i j) (p' i j))
    (h : ∀ i, ∑ j, u' i j ⊗ₜ[ℂ] p' i j =
      ∑ j, (u i j ⊗ₜ[ℂ] old (p i j) + involute (v i j) ⊗ₜ[ℂ] (z * old (p i j)))) :
    ∑ j : Fin k → J', orderedProduct (fun i => u' i (j i)) ⊗ₜ[ℂ]
        collect (fun i => f' i (j i)) (fun i => t' i (j i)) (fun i => p' i (j i)) Finset.univ =
      ∑ j : Fin k → J, (orderedProduct (fun i => u i (j i)) ⊗ₜ[ℂ]
          old (collect (fun i => f i (j i)) (fun i => t i (j i)) (fun i => p i (j i)) Finset.univ) +
        involute (wordDiff (fun i => u i (j i)) (fun i => v i (j i))) ⊗ₜ[ℂ]
          (z * old (collect (fun i => f i (j i)) (fun i => t i (j i)) (fun i => p i (j i))
            Finset.univ))) := by
  induction k with
  | zero =>
    simp only [collect_nil, orderedProduct, wordDiff, map_zero, zero_tmul, add_zero, map_one,
      Finset.univ_unique, Finset.sum_singleton]
  | succ k ih =>
    have h1 := ih (fun i => hu i.succ) (fun i => hv i.succ) (fun i => hp i.succ)
      (fun i => hu' i.succ) (fun i => hp' i.succ) (fun i => h i.succ)
    have hw' (j : Fin k → J') := (word_parity (fun i => hu' i.succ (j i)) fun _ => .zero _).1
    have hw (j : Fin k → J) := word_parity (fun i => hu i.succ (j i)) fun i => hv i.succ (j i)
    rw [← (Fin.consEquiv fun _ : Fin (k+1) => J').sum_comp,
      ← (Fin.consEquiv fun _ : Fin (k+1) => J).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, collect_cons, orderedProduct, wordDiff, Fin.cons_zero,
      Fin.cons_succ]
    simp only [tmul_smul _ (_ * orderedProduct fun i => u' i.succ _),
      ← signedMul_tmul (hp' 0 _) (hw' _), ← map_sum, h1]
    rw [← LinearMap.map_sum₂, h 0, LinearMap.map_sum₂]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
      word_step ho hz hz' (hp 0 a) (hw j).1 (hw j).2

end Words

variable {ι σ J J' : Type} [LinearOrder σ] {odd : ι → Bool} {H T n k : ℕ}

/-- The differentials at the position `v`. -/
def formAt (v : Fin n) : Grassmann (Directions H T) →ₐ[ℂ] Grassmann (PosDir n H T) :=
  Grassmann.ext (directionsAt v)

/-- The map `formAt` commutes with the grade involution. -/
theorem involute_formAt (v : Fin n) (w : Grassmann (Directions H T)) :
    involute (formAt v w) = formAt v (involute w) := involute_map _ w

/-- Identifying positions takes the differentials at the place `i` to those at `ρ i`. -/
theorem formAt_pull (ρ : Fin k → Fin n) (i : Fin k) (S : Finset (Directions H T)) :
    partialPull ρ (monomial (S.map (directionsAt i))) = formAt (ρ i) (monomial S) := by
  rw [monomial_map _ fun _ _ h => Prod.Lex.right _ h]
  have h : (partialPull ρ).comp (formAt i) = formAt (H := H) (T := T) (ρ i) := by
    refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ (Directions H T)).ext fun c => ?_)
    rw [Pi.basisFun_apply]
    change partialPull ρ (Grassmann.ext _ (θ c)) = Grassmann.ext _ (θ c)
    rw [ext_θ (directionsAt i).injective, ext_θ (directionsAt (ρ i)).injective, partialPull_θ]
    rfl
  exact DFunLike.congr_fun h _

/-- The component `j` of the letter `i` after the holomorphic derivative `q`, as a form. -/
def letterPart (φ : TestField odd H T σ J) (i : ι) (j : J) (q : List (Fin H)) :
    Form (Space H T) (Directions H T) :=
  fun x => holWord q (φ.fn i j) x • monomial (φ.forms i j)

/-- The test form of a word is the ordered product of its letters. The derivatives `w i` of the
letters depend only on `l`. -/
theorem remainder_letters (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) :
    ∃ w : Fin k → List (Fin H), ∀ {σ J : Type} [LinearOrder σ] (φ : TestField odd H T σ J)
      (a : Fin k → ι) (j : Fin k → J), φ.remainderForm a j ρ l =
        wedgeList fun i x => formAt (ρ i) (φ.letterPart (a i) (j i) (w i) (x (ρ i))) := by
  obtain ⟨w, hw⟩ := partialJet_external (T := T) ρ l
  refine ⟨w, fun φ a j => funext fun x => ?_⟩
  rw [remainderForm, hw _ (fun _ => φ.smooth _ _), differentials, ordered_pull]
  unfold wedgeList letterPart
  simp only [map_smul, ← formAt_pull ρ]
  rfl

section Differential
variable (φ : TestField odd H T σ J) (i : ι) (j : J) (q : List (Fin H))

/-- The holomorphic derivatives of a component of a test field are differentiable. -/
theorem letter_differentiable : Differentiable ℝ (holWord q (φ.fn i j)) :=
  (holWord_smooth q (φ.smooth i j)).differentiable (by simp)

/-- The differential of a component in coordinates. -/
theorem letterPart_d (x : Space H T) : Form.d (sourceFrame H T) (φ.letterPart i j q) x =
    ∑ c, (sourceFrame H T).deriv c (holWord q (φ.fn i j)) x • (θ c * monomial (φ.forms i j)) :=
  Form.d_smul_const _ (φ.letter_differentiable i j q x) _

/-- The degrees of a component and of its differential. -/
theorem letterPart_parity (x : Space H T) :
    HasParity (φ.forms i j).card (φ.letterPart i j q x) ∧
      HasParity ((φ.forms i j).card + 1) (Form.d (sourceFrame H T) (φ.letterPart i j q) x) := by
  refine ⟨.smul (dilate_monomial (-1) _) _, ?_⟩
  rw [letterPart_d, add_comm]
  exact .sum _ _ fun c _ => .smul ((hasParity_θ c).mul (dilate_monomial (-1) _)) _

/-- The differential of a letter at the position `v`, in all positions. -/
theorem formAt_d (v : Fin n) (x : Fin n → Space H T) :
    Form.DiffAt (fun x : Fin n → Space H T => formAt v (φ.letterPart i j q (x v))) x ∧
      Form.d (posFrame n H T) (fun x => formAt v (φ.letterPart i j q (x v))) x =
        formAt v (Form.d (sourceFrame H T) (φ.letterPart i j q) (x v)) := by
  refine Form.d_ext (posFrame n H T) (sourceFrame H T) (ContinuousLinearMap.proj v)
    (directionsAt v) (fun c => ⟨Pi.single_eq_same _ _, Pi.single_eq_same _ _⟩) (fun j hj => ?_)
      (φ.letter_differentiable _ _ _ _) _
  have hv : v ≠ (ofLex j).1 := fun h => hj (ofLex j).2 (by rw [h]; rfl)
  exact ⟨Pi.single_eq_of_ne hv _, Pi.single_eq_of_ne hv _⟩

/-- The differential of an ordered product of forms. -/
theorem d_wedge (A : Fin k → TestForm n H T) (x : Fin n → Space H T)
    (hA : ∀ i, Form.DiffAt (A i) x) : Form.d (posFrame n H T) (wedgeList A) x =
      wordDiff (fun i => A i x) fun i => Form.d (posFrame n H T) (A i) x := by
  induction k with
  | zero =>
    have he : wedgeList A = fun _ => 1 := rfl
    simp [he, wordDiff, Form.d, Form.dOn, Form.mapCoeff_deriv_const]
  | succ k ih =>
    have he : wedgeList A = A 0 * wedgeList fun i => A i.succ := rfl
    rw [he, Form.d_mul_involute _ (hA 0) (wedgeList_diff _ x fun i => hA i.succ),
      ih _ fun i => hA i.succ]
    rfl

end Differential

variable [Fintype σ]

variable [Fintype J] [Fintype J'] (φ : TestField odd H T σ J)
  (Φ : TestField odd H T (Unit ⊕ₗ σ) J')

/-- The letter `i` of `Φ` at the position `x` is that of `φ` plus `θ` times its differential, after
the holomorphic derivative `q` and the map `μ` of forms. The forms are on the left of `θ`, hence the
grade involution. -/
def VariesUnder {A : Type} [Ring A] [Algebra ℂ A] (μ : Grassmann (Directions H T) →ₐ[ℂ] A) (i : ι)
    (q : List (Fin H)) (x : Space H T) : Prop :=
  ∑ j, μ (Φ.letterPart i j q x) ⊗ₜ[ℂ] monomial (Φ.params i j) =
    ∑ j, (μ (φ.letterPart i j q x) ⊗ₜ[ℂ] oldMap σ (monomial (φ.params i j)) +
      μ (involute (Form.d (sourceFrame H T) (φ.letterPart i j q) x)) ⊗ₜ[ℂ]
        (newParam σ * oldMap σ (monomial (φ.params i j))))

/-- Near the position `x` the letter `i` of `Φ` is that of `φ` plus `θ` times its differential. -/
def VariesAt (i : ι) (x : Space H T) : Prop :=
  ∀ᶠ y in 𝓝 x, VariesUnder φ Φ (AlgHom.id ℂ _) i [] y

/-- Every letter of `Φ` is that of `φ` plus `θ` times its differential. -/
def Varies : Prop := ∀ i x, VariesUnder φ Φ (AlgHom.id ℂ _) i [] x

variable {φ Φ}

/-- The relation for all letters and positions gives the local one. -/
theorem Varies.at (h : Varies φ Φ) (i : ι) (x : Space H T) : VariesAt φ Φ i x :=
  Eventually.of_forall (h i)

/-- The relation passes through every map of forms. -/
theorem VariesUnder.map {i : ι} {q : List (Fin H)} {x : Space H T}
    (h : VariesUnder φ Φ (AlgHom.id ℂ _) i q x) {A : Type} [Ring A] [Algebra ℂ A]
    (μ : Grassmann (Directions H T) →ₐ[ℂ] A) : VariesUnder φ Φ μ i q x := by
  have := congrArg (μ.toLinearMap.rTensor _) h
  simp only [map_sum, map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    AlgHom.id_apply] at this
  exact this

omit [Fintype σ] [Fintype J'] in
/-- A linear relation between smooth functions near a point holds for their derivatives. -/
theorem holWord_relation {M : Type} [AddCommGroup M] [Module ℂ M] {g : J → Space H T → ℂ}
    (hg : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (g m)) (e : J → M) {x : Space H T}
    (h : ∀ᶠ y in 𝓝 x, ∑ m, g m y • e m = 0) (q : List (Fin H)) :
    ∀ᶠ y in 𝓝 x, ∑ m, holWord q (g m) y • e m = 0 := by
  induction q with
  | nil => exact h
  | cons a q ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
    by_contra hn
    obtain ⟨p, hp⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
    have h1 : (fun z => ∑ m, holWord q (g m) z * p (e m)) =ᶠ[𝓝 y] fun _ => 0 :=
      hy.mono fun z hz => by simpa using congrArg p hz
    have hd (m) := (holWord_smooth q (hg m)).differentiable (by simp) y
    have h2 := (holDir_locally_zero h1 a).eq_of_nhds
    rw [holDir, Frame.deriv_sum _ _ _ _ fun m _ => (hd m).mul_const _] at h2
    simp only [Frame.deriv_mul_const _ _ (hd _)] at h2
    refine hp ?_
    simp only [map_sum, map_smul, smul_eq_mul]
    exact h2

omit [Fintype σ] [Fintype J] [Fintype J'] in
/-- Holomorphic derivatives commute with the derivatives in the differential. -/
theorem holWord_source (q : List (Fin H)) (c : Directions H T) {f : Space H T → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    holWord q ((sourceFrame H T).deriv c f) = (sourceFrame H T).deriv c (holWord q f) := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    change holDir a (holWord q _) = (sourceFrame H T).deriv c (holDir a (holWord q f))
    rw [ih]
    exact funext fun x => Frame.deriv_deriv_comm _ _ _ _
      (((holWord_smooth q hf).of_le (by simp)).contDiffAt)

/-- The relation between the letters passes to all holomorphic derivatives. -/
theorem VariesAt.word {i : ι} {x : Space H T} (h : VariesAt φ Φ i x) (q : List (Fin H)) :
    VariesUnder φ Φ (AlgHom.id ℂ _) i q x := by
  let g : J' ⊕ J ⊕ J × Directions H T → Space H T → ℂ :=
    Sum.elim (Φ.fn i) (Sum.elim (φ.fn i) fun p => (sourceFrame H T).deriv p.2 (φ.fn i p.1))
  let e : J' ⊕ J ⊕ J × Directions H T → Grassmann (Directions H T) ⊗[ℂ] Grassmann (Unit ⊕ₗ σ) :=
    Sum.elim (fun j => monomial (Φ.forms i j) ⊗ₜ[ℂ] monomial (Φ.params i j)) (Sum.elim
      (fun j => -(monomial (φ.forms i j) ⊗ₜ[ℂ] oldMap σ (monomial (φ.params i j)))) fun p =>
        -(involute (θ p.2 * monomial (φ.forms i p.1)) ⊗ₜ[ℂ]
          (newParam σ * oldMap σ (monomial (φ.params i p.1)))))
  have hg : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (g m) := by
    rintro (j | j | p)
    exacts [Φ.smooth i j, φ.smooth i j, Form.frameDeriv_smooth _ _ (φ.smooth i p.1)]
  have key (q : List (Fin H)) (y : Space H T) :
      VariesUnder φ Φ (AlgHom.id ℂ _) i q y ↔ ∑ m, holWord q (g m) y • e m = 0 := by
    rw [VariesUnder, ← sub_eq_zero]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, g, e, Sum.elim_inl, Sum.elim_inr,
      letterPart_d, letterPart, holWord_source q _ (φ.smooth i _), AlgHom.id_apply, map_sum,
      map_smul, sum_tmul, smul_tmul', smul_neg, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      sub_eq_add_neg, neg_add]
  exact (key q x).mpr (holWord_relation hg e (h.mono fun y hy => (key [] y).mp hy) q).self_of_nhds

section Main
variable (a : Fin k → ι) (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) (x : Fin n → Space H T)

variable (h : ∀ i, VariesAt φ Φ (a i) (x (ρ i)))
include h

/-- **The variation of a word of letters.** The letters are compared only near their positions
`x (ρ i)`. -/
theorem remainder_vary : ∑ j, Φ.remainderForm a j ρ l x ⊗ₜ[ℂ] Φ.coefficient a j =
    ∑ j, (φ.remainderForm a j ρ l x ⊗ₜ[ℂ] oldMap σ (φ.coefficient a j) +
      involute (Form.d (posFrame n H T) (φ.remainderForm a j ρ l) x) ⊗ₜ[ℂ]
        (newParam σ * oldMap σ (φ.coefficient a j))) := by
  obtain ⟨w, hw⟩ := remainder_letters (ι := ι) (odd := odd) (T := T) ρ l
  have hp {d : ℕ} {y : Grassmann (Directions H T)} (hy : HasParity d y) (i : Fin k) :
      HasParity d (formAt (ρ i) y) := by
    rw [HasParity, ← involute_eq_dilate, involute_formAt, hy.involute_eq, map_smul]
  have hd (j : Fin k → J) : Form.d (posFrame n H T) (wedgeList fun i x =>
        formAt (ρ i) (φ.letterPart (a i) (j i) (w i) (x (ρ i)))) x =
      wordDiff (fun i => formAt (ρ i) (φ.letterPart (a i) (j i) (w i) (x (ρ i)))) fun i =>
        formAt (ρ i) (Form.d (sourceFrame H T) (φ.letterPart (a i) (j i) (w i)) (x (ρ i))) := by
    rw [d_wedge _ x fun i => (φ.formAt_d _ _ _ _ x).1]
    exact congrArg _ (funext fun i => (φ.formAt_d _ _ _ _ x).2)
  have h2 (i : Fin k) := ((h i).word (w i)).map (formAt (ρ i))
  unfold VariesUnder at h2
  simp only [← involute_formAt] at h2
  simp only [hw, hd]
  exact word_vary (old := oldMap σ) (z := newParam σ) (fun hx => hx.map _) (hasParity_θ _)
    (θ_mul_self _) (u := fun i j => formAt (ρ i) (φ.letterPart (a i) j (w i) (x (ρ i))))
    (v := fun i j => formAt (ρ i) (Form.d (sourceFrame H T) (φ.letterPart (a i) j (w i))
      (x (ρ i)))) (u' := fun i j => formAt (ρ i) (Φ.letterPart (a i) j (w i) (x (ρ i))))
    (f := fun i j => (φ.forms (a i) j).card) (f' := fun i j => (Φ.forms (a i) j).card)
    (t := fun i j => (φ.params (a i) j).card) (t' := fun i j => (Φ.params (a i) j).card)
    (p := fun i j => monomial (φ.params (a i) j)) (p' := fun i j => monomial (Φ.params (a i) j))
    (fun i j => hp (φ.letterPart_parity _ _ _ _).1 i)
    (fun i j => hp (φ.letterPart_parity _ _ _ _).2 i) (fun i j => dilate_monomial (-1) _)
    (fun i j => hp (Φ.letterPart_parity _ _ _ _).1 i) (fun i j => dilate_monomial (-1) _) h2

/-- **The coefficient of `θ` in a word of letters** is the differential of the word. -/
theorem remainder_firstCoeff :
    ∑ j, Φ.remainderForm a j ρ l x ⊗ₜ[ℂ] firstCoeff σ (Φ.coefficient a j) =
      ∑ j, involute (Form.d (posFrame n H T) (φ.remainderForm a j ρ l) x) ⊗ₜ[ℂ]
        φ.coefficient a j := by
  have := congrArg ((firstCoeff σ).lTensor _) (remainder_vary a ρ l x h)
  simpa only [map_sum, map_add, LinearMap.lTensor_tmul, firstCoeff_oldMap, tmul_zero,
    zero_add] using this

/-- **The second variation of a word of letters is zero.** -/
theorem remainder_second (hk : 0 < k) :
    ∑ j, Form.d (posFrame n H T) (Φ.remainderForm a j ρ l) x ⊗ₜ[ℂ]
      firstCoeff σ (Φ.coefficient a j) = 0 := by
  refine parameterCoeff_ext fun p => ?_
  have h1 : (fun y => ∑ j, (p (firstCoeff σ (Φ.coefficient a j)) • LinearMap.id :
        Module.End ℂ (Grassmann (PosDir n H T))) (Φ.remainderForm a j ρ l y)) =ᶠ[𝓝 x]
      fun y => ∑ j, (p (φ.coefficient a j) • involute.toLinearMap)
        (Form.d (posFrame n H T) (φ.remainderForm a j ρ l) y) := by
    filter_upwards [eventually_all.mpr fun i => ((continuous_apply (ρ i)).tendsto x).eventually
      (eventually_eventually_nhds.mpr (h i))] with y hy
    have := congrArg (parameterCoeff p) (remainder_firstCoeff a ρ l y hy)
    simp only [map_sum, parameterCoeff_tmul] at this
    exact this
  have h2 {F : TestForm n H T} (hF : IsTestData F) : Form.DiffAt F x :=
    fun I => (hF.1 I).differentiable (by simp) x
  have h3 := Form.d_congr (posFrame n H T) h1
  rw [Form.d_sum_linear _ _ (fun j => h2 (Φ.remainder_test a j hk ρ l)) _ 1 fun j c w => by simp,
    Form.d_sum_linear _ _ (fun j => h2 (φ.remainder_test a j hk ρ l).d) _ (-1) fun j c w => by
      simp [show involute (θ c) = -θ c from CliffordAlgebra.involute_ι _]] at h3
  simp only [Form.d_d _ (φ.remainder_test a _ hk ρ l).1, map_zero, Finset.sum_const_zero,
    smul_zero, one_smul, LinearMap.smul_apply, LinearMap.id_apply] at h3
  simpa only [map_sum, parameterCoeff_tmul] using h3

end Main

omit [Fintype J'] in
/-- **The test field `φ + θ dφ`.** -/
theorem varies_vary {K : Type} [Fintype K] (e : Directions H T ↪ K) (φ : TestField odd H T σ J) :
    Varies φ (φ.vary e) := by
  intro i x
  have h1 (P : Finset σ) : monomial (P.map (oldParam σ)) = oldMap σ (monomial P) :=
    monomial_map _ (fun _ _ h => Sum.Lex.inr h) P
  have h2 (P : Finset σ) : monomial (insert (Sum.inlₗ ()) (P.map (oldParam σ))) =
      newParam σ * oldMap σ (monomial P) := by
    have hl {s} (hs : s ∈ P.map (oldParam σ)) : ¬ s < Sum.inlₗ () := by
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hs
      exact Sum.Lex.not_inr_lt_inl
    have hn : Sum.inlₗ () ∉ P.map (oldParam σ) := fun h => by
      obtain ⟨s, -, hs⟩ := Finset.mem_map.mp h
      exact Sum.inr_ne_inl hs
    rw [newParam, ← h1, θ_mul_monomial hn fun i => Finset.mem_insert,
      Finset.filter_eq_empty_iff.mpr fun {s} => hl, Finset.card_empty, pow_zero, one_smul]
  have h3 (j : J) (c : Directions H T) : (φ.vary e).letterPart i (.inr (j, e c)) [] x =
      (sourceFrame H T).deriv c (φ.fn i j) x • involute (θ c * monomial (φ.forms i j)) := by
    by_cases hc : c ∈ φ.forms i j
    · have h : ¬ ∃ c', e c' = e c ∧ c' ∉ φ.forms i j := fun ⟨c', hc', hn⟩ =>
        hn (e.injective hc' ▸ hc)
      simp only [letterPart, holWord, List.foldr_nil, vary, Sum.elim_inr, dite_eq_right h,
        Pi.zero_apply, zero_smul, θ_mul_monomial_mem hc, map_zero, smul_zero]
    · have h : ∃ c', e c' = e c ∧ c' ∉ φ.forms i j := ⟨c, rfl, hc⟩
      have he : h.choose = c := e.injective h.choose_spec.1
      rw [θ_mul_monomial hc fun i => Finset.mem_insert, map_smul, involute_eq_dilate,
        dilate_monomial, Finset.card_insert_of_notMem hc, smul_smul, smul_smul]
      simp only [letterPart, holWord, List.foldr_nil, vary, Sum.elim_inr, dite_eq_left h, he,
        insertSign]
      congr 1
      ring
  have h4 (j : J) (κ : K) (hκ : κ ∉ Set.range e) :
      (φ.vary e).letterPart i (.inr (j, κ)) [] x = 0 := by
    have h : ¬ ∃ c, e c = κ ∧ c ∉ φ.forms i j := fun ⟨c, hc, _⟩ => hκ ⟨c, hc⟩
    simp only [letterPart, holWord, List.foldr_nil, vary, Sum.elim_inr, dite_eq_right h,
      Pi.zero_apply, zero_smul]
  unfold VariesUnder
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
  · rw [← h1]
    rfl
  · rw [letterPart_d, ← h2]
    simp only [map_sum, sum_tmul, AlgHom.id_apply, map_smul]
    refine (Fintype.sum_of_injective e e.injective _ _ (fun κ hκ => ?_) fun c => ?_).symm
    · rw [h4 j κ hκ, zero_tmul]
    · rw [h3]
      rfl

end TestField

namespace Defect.Intrinsic
open Operator Grassmann TestField Graph.Defect Filter Topology
variable {ι κ σ J : Type} [LinearOrder σ] {h t r s : ℕ}

/-- The two notations for the holomorphic derivatives of a function. -/
theorem letterWord_eq {H T : ℕ} (l : List (Fin H)) (f : Space H T → ℂ) :
    letterWord l f = holWord l.reverse f := by
  have he (a : Fin H) (u : Space H T → ℂ) : (Graph.Defect.holFrame H T).deriv a u = holDir a u := by
    have h1 : (Graph.Defect.holFrame H T).re a = (gaugeFrame H T).re (.inl a) := by
      ext j <;> simp [Graph.Defect.holFrame, gaugeFrame, Pi.single_apply]
    have h2 : (Graph.Defect.holFrame H T).im a = (gaugeFrame H T).im (.inl a) := by
      ext j <;> simp [Graph.Defect.holFrame, gaugeFrame, Pi.single_apply, div_eq_inv_mul]
    funext y
    simp only [holDir, Frame.deriv, h1, h2]
  simp only [letterWord, holWord, List.foldr_reverse, he]

/-- The normal derivatives of the label `b` of a restricted field. -/
def normalWord (h : ℕ) (b : Fin r → ℕ) : List (Fin (h+r)) :=
  ((Normal.indices b).map (Fin.natAdd h)).reverse

/-- A letter restricted to the defect with its normal derivatives. The normal differentials are set
to zero. -/
theorem restrict_letterPart {odd : ι → Bool} (φ : TestField odd (h+r) (t+s) σ J) (i : ι)
    (b : Fin r → ℕ) (j : J) (x : Space h t) :
    (restrict odd h t r s φ).letterPart (i, b) j [] x = Grassmann.relabel (Defect.tangent h t r s)
      (φ.letterPart i j (normalWord h b) (pointInclusion h t r s x)) := by
  have hw : Normal.trace b (φ.fn i j ∘ (split h t r s).symm) x =
      holWord (normalWord h b) (φ.fn i j) (pointInclusion h t r s x) := by
    rw [normalWord, ← letterWord_eq]
    exact (congrFun (normal_list (φ.smooth i j) (Normal.indices b)) (x, 0)).symm
  change (if φ.forms i j ∈ Set.range (Finset.map (Defect.tangent h t r s)) then
    Normal.trace b (φ.fn i j ∘ (split h t r s).symm) else 0) x •
      monomial (pull h t r s (φ.forms i j)) = _
  unfold TestField.letterPart
  rw [map_smul]
  by_cases hS : φ.forms i j ∈ Set.range (Finset.map (Defect.tangent h t r s))
  · obtain ⟨S, hS'⟩ := hS
    rw [ite_eq_left ⟨S, hS'⟩, hw, ← hS', pull_map, monomial_map _ tangent_mono, relabel_ext]
  · obtain ⟨c, hc⟩ := normal_witness hS
    have hz : Grassmann.relabel (Defect.tangent h t r s) (θ (normal h t r s c)) = 0 :=
      relabel_θ_of_notMem _ fun a => complementary (ofLex a) c
    rw [ite_eq_right hS, map_monomial_zero _ _ hc hz, Pi.zero_apply, zero_smul, smul_zero]

/-- The directions along the defect in the coordinates of the bulk. -/
theorem inclusion_frame (c : Directions h t) :
    pointInclusion h t r s ((sourceFrame h t).re c) =
        (sourceFrame (h+r) (t+s)).re (Defect.tangent h t r s c) ∧
      pointInclusion h t r s ((sourceFrame h t).im c) =
        (sourceFrame (h+r) (t+s)).im (Defect.tangent h t r s c) := by
  have hr (b : Fin t) (c : ℝ) : pointInclusion h t r s (0, Pi.single b c) =
      (0, Pi.single (Fin.castAdd s b) c) := by
    change (Fin.append 0 0, Fin.append (Pi.single b c) 0) = _
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Pi.single_apply, Fin.ext_iff]
    omega
  revert c
  refine Lex.rec ?_
  rintro (a | b)
  · exact ⟨tangent_direction a _, tangent_direction a _⟩
  · exact ⟨hr b _, map_zero _⟩

variable [Fintype σ] [Fintype J] {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)

/-- **The test fields on the defect**: the restriction of the varied bulk field with its normal
derivatives, and the varied field of the defect. -/
theorem varies_test : Varies (test G.odd A φ ψ) (test G.odd A (varyBulk φ) (varyLine r s ψ)) := by
  rintro (⟨i, b⟩ | i) x
  · have hd (j : J) :
        Form.d (sourceFrame h t) ((restrict G.odd h t r s φ).letterPart (i, b) j []) x =
          Grassmann.relabel (Defect.tangent h t r s) (Form.d (sourceFrame (h+r) (t+s))
            (φ.letterPart i j (normalWord h b)) (pointInclusion h t r s x)) := by
      rw [funext (restrict_letterPart φ i b j)]
      exact Form.d_relabel (sourceFrame h t) (sourceFrame (h+r) (t+s))
        (pointInclusion h t r s).toContinuousLinearMap (Defect.tangent h t r s) inclusion_frame
          (φ.letter_differentiable _ _ _ _) _
    have hb := ((φ.varies_vary (Function.Embedding.refl _)).at i (pointInclusion h t r s x)).word
      (normalWord h b) |>.map (Grassmann.relabel (Defect.tangent h t r s))
    unfold VariesUnder at hb ⊢
    simp only [← show ∀ w, involute (Grassmann.relabel (Defect.tangent h t r s) w) =
      Grassmann.relabel (Defect.tangent h t r s) (involute w) from involute_map _, ← hd,
      ← restrict_letterPart] at hb
    exact hb
  · exact ψ.varies_vary (Defect.tangent h t r s) i x

/-- **The test fields of a mixed graph.** A letter of the bulk may stand at any position, a letter
of the defect at a position on the defect. Near the defect the extension of a field of the defect to
the bulk does not depend on the normal coordinates. -/
theorem variesAt_ambient {i : ι ⊕ κ} {x : Space (h+r) (t+s)} (hx : i.isRight →
      (∀ a, x.1 (Fin.natAdd h a) = 0) ∧ ∀ b, x.2 (Fin.natAdd t b) = 0) :
    VariesAt (ambientTest G A φ ψ) (ambientTest G A (varyBulk φ) (varyLine r s ψ)) i x := by
  rcases i with i | i
  · exact (φ.varies_vary (Function.Embedding.refl _)).at i x
  let L : Space (h+r) (t+s) →L[ℝ] Space h t :=
    (ContinuousLinearMap.fst ℝ _ _).comp (split h t r s).toContinuousLinearMap
  have hn : ∀ᶠ y in 𝓝 x, ∀ u : Space h t → ℂ, (Normal.extend 0 u ∘ split h t r s) y = u (L y) := by
    have h1 : Tendsto (fun y => (split h t r s y).2) (𝓝 x) (𝓝 0) := by
      rw [← show (split h t r s x).2 = 0 from Prod.ext (funext (hx rfl).1) (funext (hx rfl).2)]
      exact (continuous_snd.comp (split h t r s).continuous).tendsto x
    filter_upwards [h1.eventually (Normal.bump r (Fin s → ℝ)).eventuallyEq_one] with y hy u
    simp only [Function.comp_apply, Normal.extend, Normal.term, hy]
    simp [L]
  have hL (c : Directions h t) : L ((sourceFrame (h+r) (t+s)).re (Defect.tangent h t r s c)) =
        (sourceFrame h t).re c ∧
      L ((sourceFrame (h+r) (t+s)).im (Defect.tangent h t r s c)) = (sourceFrame h t).im c := by
    have h1 (v : Space h t) : L (pointInclusion h t r s v) = v :=
      Prod.ext (funext fun a => Fin.append_left _ _ a) (funext fun b => Fin.append_left _ _ b)
    rw [← (inclusion_frame c).1, ← (inclusion_frame c).2, h1, h1]
    exact ⟨rfl, rfl⟩
  have hL0 (c : Directions (h+r) (t+s)) (hc : ∀ a, Defect.tangent h t r s a ≠ c) :
      L ((sourceFrame (h+r) (t+s)).re c) = 0 ∧ L ((sourceFrame (h+r) (t+s)).im c) = 0 := by
    have hne {m n : ℕ} (a : Fin m) (b : Fin n) : Fin.castAdd n a ≠ Fin.natAdd m b := fun he => by
      have := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    have h1 (a : Fin r) (u : ℂ) : L (Pi.single (Fin.natAdd h a) u, 0) = 0 :=
      Prod.ext (funext fun i => Pi.single_eq_of_ne (hne i a) _) rfl
    have h2 (b : Fin s) (u : ℝ) : L (0, Pi.single (Fin.natAdd t b) u) = 0 :=
      Prod.ext rfl (funext fun i => Pi.single_eq_of_ne (hne i b) _)
    rcases split_dir c with ⟨a, ha⟩ | ⟨a | b, rfl⟩
    exacts [absurd ha (hc (toLex a)), ⟨h1 a _, h1 a _⟩, ⟨h2 b _, map_zero _⟩]
  filter_upwards [eventually_eventually_nhds.mpr hn] with y hy
  have hp {σ' J' : Type} [LinearOrder σ'] (φ' : TestField G.odd (h+r) (t+s) σ' J')
      (χ : TestField A.odd h t σ' J') (j : J') : (ambientTest G A φ' χ).letterPart (.inr i) j []
        =ᶠ[𝓝 y] fun z => Grassmann.ext (Defect.tangent h t r s) (χ.letterPart i j [] (L z)) := by
    filter_upwards [hy] with z hz
    change (Normal.extend 0 (χ.fn i j) ∘ split h t r s) z •
      monomial ((χ.forms i j).map (Defect.tangent h t r s)) = _
    rw [hz, monomial_map _ tangent_mono, ← map_smul]
    rfl
  have hd (j : J) :
      Form.d (sourceFrame (h+r) (t+s)) ((ambientTest G A φ ψ).letterPart (.inr i) j []) y =
        Grassmann.ext (Defect.tangent h t r s) (Form.d (sourceFrame h t) (ψ.letterPart i j [])
          (L y)) := (Form.d_congr _ (hp φ ψ j)).trans
            (Form.d_ext _ _ L _ hL hL0 (ψ.letter_differentiable _ _ _ _) _).2
  have h3 := (ψ.varies_vary (Defect.tangent h t r s) i (L y)).map
    (Grassmann.ext (Defect.tangent h t r s))
  unfold VariesUnder at h3 ⊢
  simp only [← show ∀ w, involute (Grassmann.ext (Defect.tangent h t r s) w) =
    Grassmann.ext (Defect.tangent h t r s) (involute w) from involute_map _, ← hd,
    ← (hp φ ψ _).eq_of_nhds, ← (hp (varyBulk φ) (varyLine r s ψ) _).eq_of_nhds] at h3
  exact h3

/-- The map of forms in a mixed graph commutes with the grade involution. -/
theorem involute_pullForm {n : ℕ} (D : Finset (Fin n)) (m h t r s : ℕ)
    (y : Grassmann (PosDir n (h+r) (t+s))) :
    involute (pullForm D m h t r s y) = pullForm D m h t r s (involute y) := by
  rw [pullForm, AlgHom.comp_apply, involute_map, Graph.posEmbed_involute]
  rfl

end Defect.Intrinsic
end Pairing
end HTProof
end

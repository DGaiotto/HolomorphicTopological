module

public import BCOV.DiskMonomials
public import BCOV.SeriesLevels
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# There is no local counterterm for the annulus

An annulus without closed insertions contributes to the coefficient of `u²` a combination of the
local functionals `STr(∂^p A) STr(∂^q A ∂^r A)`, three open fields in two traces. This file proves
that such a combination vanishes if it is invariant under `SL(3)` and has scaling weight `-6`
(`annulus_counterterm_eq_zero`). Consequently, if an invariant series differs from the classical
action by functionals of this kind and by terms of level at least 3, then all the terms have level
at least 3 (`typed_of_annulus`).

The proof has three steps.

* Integration by parts removes the derivatives from the first trace. So the functionals are the
  images of polynomials in the derivatives of the other two letters, and a matrix acts on these
  polynomials by linear substitution.
* A monomial is an eigenvector of the diagonal matrices and of the scaling. An invariant functional
  of scaling weight `-6` is a combination of the monomials with the right eigenvalues. These are the
  monomials of degree 3 in which each of `∂₀`, `∂₁`, `∂₂` occurs once.
* A permutation matrix times the sign of the permutation has determinant 1. The sum of the images of
  such a monomial under these six matrices is a `3 × 3` determinant. Each of its columns is the
  vector of derivatives of one of the two letters, so two columns are equal and the sum is zero.
  On an invariant functional the sum is multiplication by 6.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Eigenvectors -/

/-- If a combination of eigenvectors is an eigenvector with eigenvalue `c`, then it is a combination
of those among them that have eigenvalue `c`. -/
theorem mem_span_eigen {V ι : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V)
    {v : ι → V} {μ : ι → ℂ} (hv : ∀ i, T (v i) = μ i • v i) {S : Set ι} {x : V} {c : ℂ}
    (hx : x ∈ Submodule.span ℂ (v '' S)) (hT : T x = c • x) :
    x ∈ Submodule.span ℂ (v '' {i ∈ S | μ i = c}) := by
  have hS : S = {i ∈ S | μ i = c} ∪ {i ∈ S | μ i ≠ c} := by
    ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  rw [hS, Set.image_union, Submodule.span_union, Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have hy' : y ∈ T.eigenspace c := by
    refine Submodule.span_le.mpr ?_ hy
    rintro _ ⟨i, hi, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (by rw [hv, hi.2])
  have hz' : z ∈ ⨆ d, ⨆ (_ : d ≠ c), T.eigenspace d := by
    refine Submodule.span_le.mpr ?_ hz
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem (μ i) (Submodule.mem_iSup_of_mem hi.2
      (Module.End.mem_eigenspace_iff.mpr (hv i)))
  have hz0 : z = 0 := by
    refine Submodule.disjoint_def.mp (T.eigenspaces_iSupIndep c) z ?_ hz'
    have h := (T.eigenspace c).sub_mem (Module.End.mem_eigenspace_iff.mpr hT) hy'
    rwa [add_sub_cancel_left] at h
  rwa [hz0, add_zero]

/-! ### Functionals of three open fields and two traces -/

/-- The local functional `STr(∂^p A) STr(∂^q A ∂^r A)` as a bilinear function of polynomials: `G` is
a polynomial in the derivatives of the first letter, and the argument is a polynomial in the
derivatives of the other two letters. -/
private def annMap (G : CH 0) : CH 1 →ₗ[ℂ] UnivIn :=
  algToUnivIn.comp ((LinearMap.mulLeft ℂ (polyToUnivTrace 0 G)).comp (polyToUnivTrace 1))

private theorem annMap_apply (G : CH 0) (F : CH 1) :
    annMap G F = algToUnivIn (polyToUnivTrace 0 G * polyToUnivTrace 1 F) := rfl

/-- Integration by parts moves a derivative from the first trace to the second. -/
private theorem annMap_mul_X (G : CH 0) (F : CH 1) (a : Fin 3) :
    annMap (G * MvPolynomial.X (0, a)) F = -annMap G (mulTotalP 1 a F) := by
  have h1 : G * MvPolynomial.X (0, a) = mulTotalP 0 a G := by
    rw [mulTotalP, LinearMap.mulLeft_apply, Fin.sum_univ_one, mul_comm]
  have h2 := algToUnivIn_derivUniv a (polyToUnivTrace 0 G * polyToUnivTrace 1 F)
  rw [derivUniv_mul, map_add] at h2
  rw [annMap_apply, annMap_apply, h1, polyToUnivTrace_mulTotalP, polyToUnivTrace_mulTotalP]
  exact eq_neg_of_add_eq_zero_left h2

/-- After integration by parts the first trace has no derivatives. -/
private theorem annMap_mem_range (G : CH 0) (F : CH 1) :
    annMap G F ∈ LinearMap.range (annMap 1) := by
  induction G using MvPolynomial.induction_on generalizing F with
  | C c =>
    refine ⟨c • F, ?_⟩
    rw [annMap_apply, annMap_apply, MvPolynomial.C_eq_smul_one, map_smul, map_smul,
      smul_mul_assoc, mul_smul_comm]
  | add G G' h h' =>
    have e : annMap (G + G') F = annMap G F + annMap G' F := by
      rw [annMap_apply, map_add, add_mul, map_add]; rfl
    rw [e]
    exact Submodule.add_mem _ (h F) (h' F)
  | mul_X G p h =>
    obtain ⟨i, a⟩ := p
    obtain rfl : i = 0 := Fin.ext (by omega)
    rw [annMap_mul_X]
    exact Submodule.neg_mem _ (h _)

/-- A matrix acts on the polynomials by linear substitution. -/
private theorem univSl3In_annMap (N : Matrix (Fin 3) (Fin 3) ℂ) (F : CH 1) :
    univSl3In N (annMap 1 F) = annMap 1 (glCH 1 N F) := by
  have hc : constant univOdd 0 (polyToUnivTrace 0 1 * polyToUnivTrace 1 F) = 0 := by
    have h1 : (1 : CH 0) = MvPolynomial.monomial 0 1 := rfl
    rw [map_mul, h1, polyToUnivTrace_monomial, map_smul, constant_univTrace, smul_zero, zero_mul]
  rw [annMap_apply, univSl3In_algToUnivIn _ _ hc, map_mul, ← polyToUnivTrace_glCH,
    ← polyToUnivTrace_glCH, map_one, annMap_apply]

private theorem trace_mul_trace_mem_range (p q r : DIdx) :
    algToUnivIn (univTrace [p] * univTrace [q, r]) ∈ LinearMap.range (annMap 1) := by
  have h := annMap_mem_range (tupleToPoly 0 ![p]) (tupleToPoly 1 ![q, r])
  rw [annMap_apply, polyToUnivTrace_tupleToPoly, polyToUnivTrace_tupleToPoly] at h
  simpa using h

/-- Every local functional of three open fields and two traces comes from a polynomial. -/
private theorem typeSpan_le_range : typeSpan 3 0 2 3 ≤ LinearMap.range (annMap 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, hL, hO, hC, hH, -, rfl⟩
  obtain ⟨f, g, rfl⟩ := List.length_eq_two.mp
    ((Mono.nC_add_nH L).symm.trans (by rw [hC, hH, zero_add]))
  cases f with
  | closed I k x => simp [Mono.nC, Fac.nC] at hC
  | trace w =>
    cases g with
    | closed I k x => simp [Mono.nC, Fac.nC] at hC
    | trace w' =>
      have hlen : w.length + w'.length = 3 := by simpa [Mono.nO, Fac.nO] using hO
      have hw := List.length_pos_of_ne_nil (hL (.trace w) (by simp))
      have hw' := List.length_pos_of_ne_nil (hL (.trace w') (by simp))
      have hm : monoIn [.trace w, .trace w'] = algToUnivIn (univTrace w * univTrace w') := by
        simp [monoIn, univMono, univFac]
      rw [SetLike.mem_coe, hm]
      rcases (by omega : (w.length = 1 ∧ w'.length = 2) ∨ (w.length = 2 ∧ w'.length = 1)) with
        ⟨h1, h2⟩ | ⟨h2, h1⟩
      · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp h1
        obtain ⟨q, r, rfl⟩ := List.length_eq_two.mp h2
        exact trace_mul_trace_mem_range p q r
      · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp h1
        obtain ⟨q, r, rfl⟩ := List.length_eq_two.mp h2
        rw [univTrace_comm]
        simpa using trace_mul_trace_mem_range p q r

/-! ### Weights -/

/-- The local functional of a monomial in the derivatives. -/
private def annMono (e : Fin 2 × Fin 3 →₀ ℕ) : UnivIn := annMap 1 (MvPolynomial.monomial e 1)

/-- The number of times that `∂_a` occurs in a monomial. -/
private def wt (e : Fin 2 × Fin 3 →₀ ℕ) (a : Fin 3) : ℕ := e (0, a) + e (1, a)

private theorem range_le_span :
    LinearMap.range (annMap 1) ≤ Submodule.span ℂ (annMono '' Set.univ) := by
  rintro _ ⟨F, rfl⟩
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e _ => ?_
  have h : MvPolynomial.monomial e (F.coeff e) = F.coeff e • MvPolynomial.monomial e (1 : ℂ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, Set.mem_univ e, rfl⟩)

private theorem monomial_eq_prod (e : Fin 2 × Fin 3 →₀ ℕ) :
    (MvPolynomial.monomial e 1 : CH 1) =
      ∏ a : Fin 3, (MvPolynomial.X (0, a) ^ e (0, a) * MvPolynomial.X (1, a) ^ e (1, a)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type_right]
  exact Finset.prod_congr rfl fun a _ => Fin.prod_univ_two _

private theorem glCH_X (N : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 2) (a : Fin 3) :
    glCH 1 N (MvPolynomial.X (i, a)) = ∑ b, N a b • MvPolynomial.X (i, b) := by
  rw [glCH, MvPolynomial.aeval_X]

/-- A monomial is an eigenvector of the diagonal matrices. -/
private theorem glCH_diagonal (d : Fin 3 → ℂ) (e : Fin 2 × Fin 3 →₀ ℕ) :
    glCH 1 (Matrix.diagonal d) (MvPolynomial.monomial e 1) =
      (∏ a, d a ^ wt e a) • MvPolynomial.monomial e 1 := by
  have hX : ∀ (i : Fin 2) (a : Fin 3), glCH 1 (Matrix.diagonal d) (MvPolynomial.X (i, a)) =
      d a • MvPolynomial.X (i, a) := by
    intro i a
    rw [glCH_X, Finset.sum_eq_single a, Matrix.diagonal_apply_eq]
    · intro b _ hb
      rw [Matrix.diagonal_apply_ne _ hb.symm, zero_smul]
    · simp
  rw [monomial_eq_prod, map_prod, ← Finset.prod_smul]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_mul, map_pow, map_pow, hX, hX, smul_pow, smul_pow, smul_mul_smul_comm, wt, pow_add]

private theorem univSl3In_annMono (d : Fin 3 → ℂ) (e : Fin 2 × Fin 3 →₀ ℕ) :
    univSl3In (Matrix.diagonal d) (annMono e) = (∏ a, d a ^ wt e a) • annMono e := by
  rw [annMono, univSl3In_annMap, glCH_diagonal, map_smul]

/-- A monomial is an eigenvector of the scaling. -/
private theorem univScaleIn_annMono (s : ℂˣ) (e : Fin 2 × Fin 3 →₀ ℕ) :
    univScaleIn s (annMono e) = ((s ^ (-2 * ((∑ a, wt e a : ℕ) : ℤ)) : ℂˣ) : ℂ) • annMono e := by
  have h : annMono e = monoIn [.trace [0], .trace [fun a => e (0, a), fun a => e (1, a)]] := by
    have h1 : (1 : CH 0) = MvPolynomial.monomial 0 1 := rfl
    rw [annMono, annMap_apply, h1, polyToUnivTrace_monomial, polyToUnivTrace_monomial, one_smul,
      one_smul]
    simp only [monoIn, univMono, univFac, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rfl
  have h2 : Mono.scaleWt [.trace [0], .trace [fun a => e (0, a), fun a => e (1, a)]] =
      -2 * ((∑ a, wt e a : ℕ) : ℤ) := by
    simp only [Mono.scaleWt, Fac.scaleWt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      jetOrder_zero]
    simp only [jetOrder, wt, Finset.sum_add_distrib]
    push_cast
    ring
  rw [h, univScaleIn_monoIn, h2]

private theorem two_pow_inj {m n : ℕ} (h : (2 : ℂ) ^ m = 2 ^ n) : m = n :=
  Nat.pow_right_injective le_rfl (by exact_mod_cast h)

/-- An invariant functional of scaling weight `-6` is a combination of monomials in which each of
`∂₀`, `∂₁`, `∂₂` occurs once. -/
private theorem mem_span_of_invariant {x : UnivIn} (hx : x ∈ typeSpan 3 0 2 3)
    (hsl : ∀ N : Matrix (Fin 3) (Fin 3) ℂ, N.det = 1 → univSl3In N x = x)
    (hsc : ∀ s : ℂˣ, univScaleIn s x = ((s ^ (-6 : ℤ) : ℂˣ) : ℂ) • x) :
    x ∈ Submodule.span ℂ (annMono '' {e | ∀ a, wt e a = 1}) := by
  have h0 := range_le_span (typeSpan_le_range hx)
  have h1 := mem_span_eigen (univSl3In (Matrix.diagonal ![2, 2⁻¹, 1])) (c := 1)
    (univSl3In_annMono _) h0 ((hsl _ (by simp [Fin.prod_univ_three])).trans (one_smul _ _).symm)
  have h2 := mem_span_eigen (univSl3In (Matrix.diagonal ![1, 2, 2⁻¹])) (c := 1)
    (univSl3In_annMono _) h1 ((hsl _ (by simp [Fin.prod_univ_three])).trans (one_smul _ _).symm)
  have h3 := mem_span_eigen (univScaleIn (Units.mk0 2 two_ne_zero)) (univScaleIn_annMono _) h2
    (hsc _)
  refine Submodule.span_mono (Set.image_mono ?_) h3
  rintro e ⟨⟨⟨-, e1⟩, e2⟩, e3⟩
  have h01 : wt e 0 = wt e 1 := by
    have e1' : (2 : ℂ) ^ wt e 0 * 2⁻¹ ^ wt e 1 * 1 ^ wt e 2 = 1 :=
      (Fin.prod_univ_three _).symm.trans e1
    rw [one_pow, mul_one, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ two_ne_zero)] at e1'
    exact two_pow_inj e1'
  have h12 : wt e 1 = wt e 2 := by
    have e2' : 1 ^ wt e 0 * (2 : ℂ) ^ wt e 1 * 2⁻¹ ^ wt e 2 = 1 :=
      (Fin.prod_univ_three _).symm.trans e2
    rw [one_pow, one_mul, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ two_ne_zero)] at e2'
    exact two_pow_inj e2'
  have h3 : 2 * ∑ a, wt e a = 6 := by
    refine two_pow_inj ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      show -2 * ((∑ a, wt e a : ℕ) : ℤ) = -((2 * ∑ a, wt e a : ℕ) : ℤ) by push_cast; ring,
      show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_neg, inv_inj, zpow_natCast,
      zpow_natCast] at e3
    exact e3
  rw [Fin.sum_univ_three] at h3
  rw [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_two]
  change wt e 0 = 1 ∧ wt e 1 = 1 ∧ wt e 2 = 1
  omega

/-! ### Signed permutations -/

/-- The matrix of a permutation of the coordinates, multiplied by the sign of the permutation. -/
private def signedPerm (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((σ.sign : ℤ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ).submatrix σ id

private theorem sign_mul_sign (σ : Equiv.Perm (Fin 3)) :
    ((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private theorem det_signedPerm (σ : Equiv.Perm (Fin 3)) : (signedPerm σ).det = 1 := by
  rw [signedPerm, Matrix.det_smul, Matrix.det_permute, Matrix.det_one, mul_one, Fintype.card_fin]
  linear_combination (((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) + 1) * sign_mul_sign σ

private theorem glCH_signedPerm_X (σ : Equiv.Perm (Fin 3)) (i : Fin 2) (a : Fin 3) :
    glCH 1 (signedPerm σ) (MvPolynomial.X (i, a)) =
      ((σ.sign : ℤ) : ℂ) • MvPolynomial.X (i, σ a) := by
  have h : ∀ b, signedPerm σ a b = if σ a = b then ((σ.sign : ℤ) : ℂ) else 0 := fun b => by
    rw [signedPerm, Matrix.smul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  simp_rw [glCH_X, h, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- The images of a monomial in which each of `∂₀`, `∂₁`, `∂₂` occurs once add up to a determinant.
Two of its three columns are equal, because the monomial contains only two letters. -/
private theorem sum_signedPerm_eq_zero {e : Fin 2 × Fin 3 →₀ ℕ} (he : ∀ a, wt e a = 1) :
    ∑ σ : Equiv.Perm (Fin 3), univSl3In (signedPerm σ) (annMono e) = 0 := by
  let i : Fin 3 → Fin 2 := fun a => if e (0, a) = 1 then 0 else 1
  have hmon : (MvPolynomial.monomial e 1 : CH 1) = ∏ a, MvPolynomial.X (i a, a) := by
    rw [monomial_eq_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    have h := he a
    rw [wt] at h
    by_cases h0 : e (0, a) = 1
    · have h1 : e (1, a) = 0 := by omega
      simp [i, h0, h1]
    · have h0' : e (0, a) = 0 := by omega
      have h1 : e (1, a) = 1 := by omega
      simp [i, h0', h1]
  obtain ⟨a, b, hab, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
  have hdet : (Matrix.of fun b a => (MvPolynomial.X (i a, b) : CH 1)).det = 0 :=
    Matrix.det_zero_of_column_eq hab fun k => by simp [hi]
  have hsum : ∑ σ : Equiv.Perm (Fin 3), glCH 1 (signedPerm σ) (MvPolynomial.monomial e 1) = 0 := by
    rw [← hdet, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hmon, map_prod]
    simp_rw [glCH_signedPerm_X]
    rw [Finset.prod_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ, pow_two,
      sign_mul_sign, one_mul, Units.smul_def, Int.cast_smul_eq_zsmul]
    rfl
  simp_rw [annMono, univSl3In_annMap]
  rw [← map_sum, hsum, map_zero]

/-- An invariant functional of three open fields and two traces vanishes: there is no local
counterterm for the annulus. -/
theorem annulus_counterterm_eq_zero {x : UnivIn} (hx : x ∈ typeSpan 3 0 2 3)
    (hsl : ∀ N : Matrix (Fin 3) (Fin 3) ℂ, N.det = 1 → univSl3In N x = x)
    (hsc : ∀ s : ℂˣ, univScaleIn s x = ((s ^ (-6 : ℤ) : ℂˣ) : ℂ) • x) : x = 0 := by
  have h1 : (∑ σ : Equiv.Perm (Fin 3), univSl3In (signedPerm σ)) x = (6 : ℂ) • x := by
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun σ _ => hsl _ (det_signedPerm σ),
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      show Nat.factorial 3 = 6 from rfl, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
  have h2 : (∑ σ : Equiv.Perm (Fin 3), univSl3In (signedPerm σ)) x = 0 := by
    refine LinearMap.eqOn_span (g := 0) ?_ (mem_span_of_invariant hx hsl hsc)
    rintro _ ⟨e, he, rfl⟩
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    exact sum_signedPerm_eq_zero he
  exact (smul_eq_zero.mp (h1.symm.trans h2)).resolve_left (by norm_num)

/-! ### The coefficient of `u²` -/

/-- The ghost number of a monomial without closed letters is the number of its open letters. -/
private theorem gh_eq_nO (L : Mono DIdx) (h : L.nC = 0) : L.gh = L.nO := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    have h1 : Mono.nC (f :: L) = Fac.nC f + Mono.nC L := by simp [Mono.nC]
    have h2 : Mono.gh (f :: L) = Fac.gh f + Mono.gh L := by simp [Mono.gh]
    have h3 : Mono.nO (f :: L) = Fac.nO f + Mono.nO L := by simp [Mono.nO]
    cases f with
    | closed I k x => rw [h1, Fac.nC] at h; omega
    | trace w =>
      rw [h2, h3, ih (by omega), Fac.gh, Fac.nO, Nat.cast_add]

/-- The part without closed letters of the coefficient of `u²` is a functional of three open fields
and two traces. -/
private theorem closedDeg_mem_typeSpan {a : ℕ} {x : UnivIn} (hx : x ∈ TL 3 2 a 2) :
    univClosedDegProjIn 0 x ∈ typeSpan 3 0 2 3 := by
  refine TL_map_mem (fun L hL _ ⟨γ, hγ⟩ hgh _ => ?_) hx
  rw [monoIn_closedDeg]
  split_ifs with hC
  · have hO := gh_eq_nO L hC
    have hlen := Mono.nC_add_nH L
    have hne : L.length ≠ 0 := by
      intro h0
      rw [List.length_eq_zero_iff.mp h0] at hO hgh
      simp [Mono.nO] at hO
      omega
    exact Submodule.subset_span ⟨L, hL, by omega, hC, by omega, hgh, rfl⟩
  · exact Submodule.zero_mem _

/-- If an invariant series differs from the classical action by annuli without closed insertions and
by terms of level at least 3, then the annuli are absent. -/
theorem typed_of_annulus {lam : ℂ} {F : USeries} (hF : F.Inv)
    (h : ∀ a b, (F - baseSeries lam) a b ∈ TL 3 (if b = 2 then 2 else 3) a b) :
    (F - baseSeries lam).Typed 3 3 := by
  intro a b
  have hab := h a b
  split_ifs at hab with hb
  · subst hb
    have hy : (F - baseSeries lam) a 2 = F a 2 := by
      change F a 2 - baseSeries lam a 2 = F a 2
      simp [baseSeries]
    rw [hy] at hab ⊢
    have h0 : univClosedDegProjIn 0 (F a 2) = 0 := by
      refine annulus_counterterm_eq_zero ?_ (fun N hN => ?_) fun s => ?_
      · exact closedDeg_mem_typeSpan hab
      · rw [univSl3In_closedDeg, hF.1 a 2 N hN]
      · rw [univScaleIn_closedDeg, hF.2 a 2 s, map_smul]
        norm_num
    have h1 := sub_closedDeg_mem_TL hab
    rwa [Nat.sub_self, h0, sub_zero] at h1
  · exact hab

end BCOV
end

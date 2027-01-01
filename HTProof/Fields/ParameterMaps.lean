module

public import HTProof.Fields.EtaNatural
public import HTProof.Fields.QuantumOddSum
public import HTProof.Fields.Infinitesimals
public import HTProof.Fields.DualConsistency
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Rings of parameters, their quotients, and an additional odd parameter

Layer F.

* `commParameters`: a commutative algebra with a nilpotent ideal and an element `ħ` is a ring of even parameters.
* `quotParameters` is the quotient of such a ring by an ideal, and `quotFactor` is the homomorphism to a further quotient.
* A homomorphism of the rings that commutes with the parities extends to the rings with an additional odd parameter (`extendHom`). The
  products of the elements of this ring are `base_mul_mark`, `mark_mul_base` and `mark_mul_mark`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open OddExtension TensorProduct

section Commutative

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- A commutative algebra with a nilpotent ideal as a ring of even parameters. -/
def commParameters (I : Ideal R) (b : ℕ) (hb : I ^ b = ⊥) (hbar : R) : Parameters R where
  parity := AlgHom.id ℂ R
  invol _ := rfl
  graded {p q x y} hx hy := by
    have hmul : ∀ n : ℕ, ∀ z : R, eigen (AlgHom.id ℂ R) n z → n % 2 = 1 → z = 0 := by
      intro n z hz hodd
      unfold eigen at hz
      simp only [AlgHom.id_apply] at hz
      have hp : (-1 : ℂ) ^ n = -1 := by
        rw [← Nat.div_add_mod n 2, hodd, pow_add, pow_mul]
        norm_num
      rw [hp, neg_one_smul] at hz
      have h2 : (2 : ℂ) • z = 0 := by
        rw [two_smul]
        calc
          z + z = z + -z := by nth_rw 2 [hz]
          _ = 0 := add_neg_cancel z
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    by_cases hp : p % 2 = 1
    · rw [hmul p x hx hp, zero_mul, mul_zero, smul_zero]
    · by_cases hq : q % 2 = 1
      · rw [hmul q y hy hq, mul_zero, zero_mul, smul_zero]
      · have hpe : p % 2 = 0 := by omega
        have hmul_even : (p * q) % 2 = 0 := by
          rw [Nat.mul_mod, hpe, zero_mul, Nat.zero_mod]
        have hsign : Koszul.interchange p q = 1 := by
          unfold Koszul.interchange
          rw [← Nat.div_add_mod (p * q) 2, hmul_even, add_zero, pow_mul]
          norm_num
        rw [hsign, one_smul, mul_comm]
  ideal := I
  stable _ hx := hx
  bound := b
  nil := hb
  hbar := hbar
  central := Commute.all hbar
  even := rfl

@[simp] theorem commParameters_parity (I : Ideal R) (b : ℕ) (hb : I ^ b = ⊥) (hbar : R) :
    (commParameters I b hb hbar).parity = AlgHom.id ℂ R := rfl

@[simp] theorem commParameters_ideal (I : Ideal R) (b : ℕ) (hb : I ^ b = ⊥) (hbar : R) :
    (commParameters I b hb hbar).ideal = I := rfl

@[simp] theorem commParameters_hbar (I : Ideal R) (b : ℕ) (hb : I ^ b = ⊥) (hbar : R) :
    (commParameters I b hb hbar).hbar = hbar := rfl

end Commutative

section QuotientRing

variable {R : Type} [CommRing R]

/-- The image of an ideal `I` in the quotient by `K` is nilpotent if a power of `I` is contained in `K`. -/
theorem ideal_map_mk_pow_eq_bot (I K : Ideal R) (b : ℕ) (hK : I ^ b ≤ K) :
    (Ideal.map (Ideal.Quotient.mk K) I) ^ b = ⊥ := by
  rw [← Ideal.map_pow, eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb => by rw [ha, hb, add_zero])
    (fun r _ _ ha => by rw [ha, smul_zero]) hx
  rintro _ ⟨y, hy, rfl⟩
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hK hy)

/-- A power of the sum of two ideals. -/
theorem ideal_sup_pow_le (I J : Ideal R) :
    ∀ A B : ℕ, (I ⊔ J) ^ (A + B) ≤ I ^ A ⊔ J ^ B := by
  intro A
  induction A with
  | zero =>
    intro B
    simp [Ideal.one_eq_top]
  | succ A ihA =>
    intro B
    induction B with
    | zero =>
      simp [Ideal.one_eq_top]
    | succ B ihB =>
      have hpow : A + 1 + (B + 1) = (A + (B + 1)) + 1 := by omega
      have hpow' : A + (B + 1) = A + 1 + B := by omega
      rw [hpow, pow_succ', Ideal.sup_mul]
      refine sup_le ?_ ?_
      · calc
          I * (I ⊔ J) ^ (A + (B + 1))
            ≤ I * (I ^ A ⊔ J ^ (B + 1)) := Ideal.mul_mono_right (ihA (B + 1))
          _ = I * I ^ A ⊔ I * J ^ (B + 1) := Ideal.mul_sup _ _ _
          _ ≤ I ^ (A + 1) ⊔ J ^ (B + 1) :=
              sup_le_sup (by rw [pow_succ']) Ideal.mul_le_right
      · calc
          J * (I ⊔ J) ^ (A + (B + 1))
            = J * (I ⊔ J) ^ (A + 1 + B) := by rw [hpow']
          _ ≤ J * (I ^ (A + 1) ⊔ J ^ B) := Ideal.mul_mono_right ihB
          _ = J * I ^ (A + 1) ⊔ J * J ^ B := Ideal.mul_sup _ _ _
          _ ≤ I ^ (A + 1) ⊔ J ^ (B + 1) :=
              sup_le_sup Ideal.mul_le_right (by rw [pow_succ'])

variable [Algebra ℂ R]

/-- The quotient by an ideal as a ring of even parameters. -/
def quotParameters (I K : Ideal R) (b : ℕ) (hK : I ^ b ≤ K) (hbar : R) :
    Parameters (R ⧸ K) :=
  commParameters (Ideal.map (Ideal.Quotient.mk K) I) b
    (ideal_map_mk_pow_eq_bot I K b hK) (Ideal.Quotient.mk K hbar)

/-- The homomorphism between two quotients. -/
def quotFactor {K₁ K₂ : Ideal R} (hle : K₁ ≤ K₂) : (R ⧸ K₁) →ₐ[ℂ] (R ⧸ K₂) :=
  Ideal.Quotient.liftₐ K₁ (Ideal.Quotient.mkₐ ℂ K₂) fun _ ha =>
    (Ideal.Quotient.eq_zero_iff_mem).mpr (hle ha)

@[simp] theorem quotFactor_mk {K₁ K₂ : Ideal R} (hle : K₁ ≤ K₂) (x : R) :
    quotFactor hle (Ideal.Quotient.mk K₁ x) = Ideal.Quotient.mk K₂ x := rfl

theorem quotFactor_surjective {K₁ K₂ : Ideal R} (hle : K₁ ≤ K₂) :
    Function.Surjective (quotFactor hle) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk K₁ x, rfl⟩

theorem quotFactor_maps_ideal (I : Ideal R) {K₁ K₂ : Ideal R} (hle : K₁ ≤ K₂) :
    ∀ x ∈ Ideal.map (Ideal.Quotient.mk K₁) I,
      quotFactor hle x ∈ Ideal.map (Ideal.Quotient.mk K₂) I := by
  intro x hx
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r _ _ ha => by rw [Algebra.smul_def, map_mul]; exact Ideal.mul_mem_left _ _ ha) hx
  rintro _ ⟨y, hy, rfl⟩
  rw [quotFactor_mk]
  exact Ideal.mem_map_of_mem _ hy

theorem quotFactor_ker_eq {K₁ K₂ : Ideal R} (hle : K₁ ≤ K₂) :
    RingHom.ker (quotFactor hle).toRingHom = Ideal.map (Ideal.Quotient.mk K₁) K₂ := by
  ext x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, quotFactor_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hr
    exact Ideal.mem_map_of_mem _ hr
  · intro hr
    have hmap : Ideal.map (Ideal.Quotient.mk K₁) K₂ ≤
        Ideal.comap (quotFactor hle).toRingHom ⊥ := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_bot, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, quotFactor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hy
    have h0 := hmap hr
    rw [Ideal.mem_comap, Ideal.mem_bot, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      quotFactor_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact h0

/-- The kernel of this homomorphism as an ideal of square zero. -/
def quotKernelInfinitesimals (I K₁ K₂ : Ideal R) (b : ℕ) (hK : I ^ b ≤ K₁) (hbar : R)
    (hK₂_le : K₂ ≤ I) (hsq : K₂ ^ 2 ≤ K₁) :
    Infinitesimals (quotParameters I K₁ b hK hbar) where
  ideal := Ideal.map (Ideal.Quotient.mk K₁) K₂
  le := Ideal.map_mono hK₂_le
  stable _ hx := hx
  square x hx y hy := by
    have hmem : x * y ∈ (Ideal.map (Ideal.Quotient.mk K₁) K₂) ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul hx hy
    rw [ideal_map_mk_pow_eq_bot K₂ K₁ 2 hsq, Ideal.mem_bot] at hmem
    exact hmem

end QuotientRing

section MvPolynomialRings

open MvPolynomial

/-- The ideal generated by the variables. -/
def augIdeal (σ : Type) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span (Set.range MvPolynomial.X)

theorem X_mem_augIdeal (σ : Type) (s : σ) :
    (MvPolynomial.X s : MvPolynomial σ ℂ) ∈ augIdeal σ :=
  Ideal.subset_span ⟨s, rfl⟩

/-- The ring of truncated polynomials. -/
abbrev MvTrunc (σ : Type) (b : ℕ) := MvPolynomial σ ℂ ⧸ (augIdeal σ) ^ b

def mvTruncParameters (σ : Type) (b : ℕ) (hbar : MvPolynomial σ ℂ) :
    Parameters (MvTrunc σ b) :=
  quotParameters (augIdeal σ) ((augIdeal σ) ^ b) b le_rfl hbar

end MvPolynomialRings

section SignAndAlgebraLemmas

variable {n l H T : ℕ} {ι₁ ι₂ R : Type} [Ring R] [Algebra ℂ R]

/-- The products of elements with and without the additional odd parameter. -/
theorem base_mul_mark (τ : R →ₐ[ℂ] R) (a b : R) :
    base τ a * mark τ b = mark τ (a * b) := by
  apply ext_pair τ
  · rw [body_mul, body_base, body_mark, mul_zero, body_mark]
  · rw [OddExtension.coeff_mul, body_base, coeff_mark, coeff_base, zero_mul, add_zero, coeff_mark]

theorem mark_mul_base (τ : R →ₐ[ℂ] R) (a b : R) :
    mark τ a * base τ b = mark τ (a * τ b) := by
  apply ext_pair τ
  · rw [body_mul, body_mark, zero_mul, body_mark]
  · rw [OddExtension.coeff_mul, body_mark, zero_mul, zero_add, coeff_mark, body_base, coeff_mark]

theorem mark_mul_mark (τ : R →ₐ[ℂ] R) (a b : R) :
    mark τ a * mark τ b = 0 := by
  apply ext_pair τ
  · rw [body_mul, body_mark, zero_mul, map_zero]
  · rw [OddExtension.coeff_mul, body_mark, zero_mul, zero_add, body_mark, map_zero, mul_zero,
      map_zero]

end SignAndAlgebraLemmas

section ExtendHom

variable {R R' : Type} [Ring R] [Algebra ℂ R] [Ring R'] [Algebra ℂ R'] {τ : R →ₐ[ℂ] R}
  {τ' : R' →ₐ[ℂ] R'}

variable (φ : R →ₐ[ℂ] R') (hφ : ∀ r, τ' (φ r) = φ (τ r))

/-- The extension of a homomorphism `φ` that commutes with the parities to the rings with an
additional odd parameter `θ`, with `θ ↦ θ`. -/
def extendHom : Ext τ →ₐ[ℂ] Ext τ' where
  toFun x := pair τ' (φ (body τ x)) (φ (coeff τ x))
  map_zero' := by simp only [map_zero, pair_base]
  map_one' := by simp only [body_one, OddExtension.coeff_one, map_one, map_zero, pair_base]
  map_add' x y := by
    apply ext_pair τ' <;> simp only [map_add, body_pair, coeff_pair]
  map_mul' x y := by
    apply ext_pair τ' <;>
      simp only [body_pair, coeff_pair, body_mul, OddExtension.coeff_mul, map_mul, map_add, hφ]
  commutes' z := by
    rw [← (base τ).commutes, body_base, coeff_base, map_zero, pair_base, AlgHom.commutes,
      AlgHom.commutes]

theorem body_extendHom (x : Ext τ) : body τ' (extendHom φ hφ x) = φ (body τ x) :=
  body_pair τ' _ _

theorem coeff_extendHom (x : Ext τ) : coeff τ' (extendHom φ hφ x) = φ (coeff τ x) :=
  coeff_pair τ' _ _

theorem extendHom_base (r : R) : extendHom φ hφ (base τ r) = base τ' (φ r) := by
  apply ext_pair τ'
  · rw [body_extendHom, body_base, body_base]
  · rw [coeff_extendHom, coeff_base, coeff_base, map_zero]

theorem extendHom_mark (r : R) : extendHom φ hφ (mark τ r) = mark τ' (φ r) := by
  apply ext_pair τ'
  · rw [body_extendHom, body_mark, body_mark, map_zero]
  · rw [coeff_extendHom, coeff_mark, coeff_mark]

theorem parity_extendHom (x : Ext τ) :
    parity τ' (extendHom φ hφ x) = extendHom φ hφ (parity τ x) := by
  apply ext_pair τ'
  · rw [body_parity, body_extendHom, body_extendHom, body_parity, hφ]
  · rw [coeff_parity, coeff_extendHom, coeff_extendHom, coeff_parity, hφ, map_neg]

end ExtendHom

end HTProof.Pairing
end

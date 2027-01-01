module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import BCOV.DiskMonomials

/-!
# The cubic interaction of the closed fields: normal form

By its degrees and its scaling weight, the closed part of the coefficient of `ε² u` in a quantization
is a combination of `μ_∅ μ_∅ μ_{012}`, `μ_∅ μ_a μ_{bᶜ}` and `μ_0 μ_1 μ_2` (`exists_cubicAlg`). There
are no derivatives and no descendants.
-/

@[expose] public section
noncomputable section

namespace BCOV.CubicTerm

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul TracedSuperAlg TensorProduct
open scoped Classical

/-! ### Eigenvectors -/

/-- A combination of eigenvectors which is an eigenvector contains only those with the same
weight. -/
theorem mem_span_eigen {V ι : Type} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V) (v : ι → V)
    (w : ι → ℤ) (hT : ∀ i, T (v i) = (2 : ℂ) ^ w i • v i) (Q : ι → Prop) {x : V}
    (hx : x ∈ Submodule.span ℂ (v '' {i | Q i})) (w₀ : ℤ) (hx' : T x = (2 : ℂ) ^ w₀ • x) :
    x ∈ Submodule.span ℂ (v '' {i | Q i ∧ w i = w₀}) := by
  let E := Submodule.span ℂ (v '' {i | Q i ∧ w i = w₀})
  let E' := ⨆ μ, ⨆ _ : μ ≠ (2 : ℂ) ^ w₀, Module.End.eigenspace T μ
  have h1 : x ∈ E ⊔ E' := by
    refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨i, hi, rfl⟩
    by_cases h : w i = w₀
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, ⟨hi, h⟩, rfl⟩)
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ((2 : ℂ) ^ w i)
        (Submodule.mem_iSup_of_mem (fun h' => h ?_) (Module.End.mem_eigenspace_iff.mpr (hT i))))
      have h2 := congrArg norm h'
      rw [norm_zpow, norm_zpow, Complex.norm_ofNat] at h2
      exact zpow_right_injective₀ (by norm_num) (by norm_num) h2
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h1
  have hy' : T y = (2 : ℂ) ^ w₀ • y := by
    have h2 : E ≤ Module.End.eigenspace T ((2 : ℂ) ^ w₀) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr (by rw [hT, hi.2])
    exact Module.End.mem_eigenspace_iff.mp (h2 hy)
  have hz' : z ∈ Module.End.eigenspace T ((2 : ℂ) ^ w₀) := by
    rw [Module.End.mem_eigenspace_iff]
    rw [map_add, smul_add, hy', add_right_inj] at hx'
    exact hx'
  have h3 := (Module.End.eigenspaces_iSupIndep T ((2 : ℂ) ^ w₀)).le_bot ⟨hz', hz⟩
  rw [Submodule.mem_bot] at h3
  rw [h3, add_zero]
  exact hy

/-! ### The monomials -/

/-- The letter `μ_{I,0}`. -/
def letterC (I : Finset (Fin 3)) : UnivAlg := univGen (.closed I 0 0)

/-- **The normal form of the cubic interaction.** -/
def cubicAlg : (ℂ × (Fin 3 → Fin 3 → ℂ) × ℂ) →ₗ[ℂ] UnivAlg where
  toFun c := c.1 • (letterC ∅ * (letterC ∅ * letterC Finset.univ)) +
    ∑ a, ∑ b, c.2.1 a b • (letterC ∅ * (letterC {a} * letterC {b}ᶜ)) +
      c.2.2 • (letterC {0} * (letterC {1} * letterC {2}))
  map_add' c c' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' z c := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add,
      Finset.smul_sum, RingHom.id_apply]

/-- The closed letters commute up to a sign. -/
theorem letterC_comm (I J : Finset (Fin 3)) :
    ∃ s : ℂ, letterC I * letterC J = s • (letterC J * letterC I) :=
  ⟨_, commute univOdd _ _ _ _⟩

theorem letterC_sq {I : Finset (Fin 3)} (hI : I.card = 1) : letterC I * letterC I = 0 := by
  have h : letterC I * letterC I = (-1 : ℂ) • (letterC I * letterC I) := by
    refine (commute univOdd _ _ _ _).trans (congrArg (· • _) ?_)
    simp [exchange, univOdd, hI]
  have h2 : (2 : ℂ) • (letterC I * letterC I) = 0 := by
    rw [two_smul]
    nth_rw 1 [h]
    rw [neg_one_smul, neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Products of three letters in the normal form. -/
def InForm (I J K : Finset (Fin 3)) : Prop :=
  letterC I * (letterC J * letterC K) ∈ LinearMap.range cubicAlg

theorem InForm.swap_left {I J K : Finset (Fin 3)} (h : InForm I J K) : InForm J I K := by
  obtain ⟨s, hs⟩ := letterC_comm J I
  unfold InForm at h ⊢
  rw [← mul_assoc, hs, smul_mul_assoc, mul_assoc]
  exact Submodule.smul_mem _ _ h

theorem InForm.swap_right {I J K : Finset (Fin 3)} (h : InForm I J K) : InForm I K J := by
  obtain ⟨s, hs⟩ := letterC_comm K J
  unfold InForm at h ⊢
  rw [hs, mul_smul_comm]
  exact Submodule.smul_mem _ _ h

theorem inForm_zero : InForm ∅ ∅ Finset.univ := ⟨(1, 0, 0), by simp [cubicAlg]⟩

theorem inForm_one (a b : Fin 3) : InForm ∅ {a} {b}ᶜ := by
  refine ⟨(0, Pi.single a (Pi.single b 1), 0), ?_⟩
  have h : ∑ a', ∑ b', (Pi.single a (Pi.single b (1 : ℂ)) : Fin 3 → Fin 3 → ℂ) a' b' •
      (letterC ∅ * (letterC {a'} * letterC {b'}ᶜ)) = letterC ∅ * (letterC {a} * letterC {b}ᶜ) := by
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · rw [Pi.single_eq_same, Pi.single_eq_same, one_smul]
    · intro b' _ hb
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hb, zero_smul]
    · exact fun h => (h (Finset.mem_univ _)).elim
    · intro a' _ ha
      rw [Pi.single_eq_of_ne ha]
      exact Finset.sum_eq_zero fun _ _ => zero_smul _ _
    · exact fun h => (h (Finset.mem_univ _)).elim
  simp only [cubicAlg, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, add_zero, zero_add]
  exact h

theorem inForm_three (a b c : Fin 3) : InForm {a} {b} {c} := by
  have h : InForm {0} {1} {2} := ⟨(0, 0, 1), by simp [cubicAlg]⟩
  have hz (a c : Fin 3) : InForm {a} {a} {c} := by
    unfold InForm
    rw [← mul_assoc, letterC_sq (Finset.card_singleton a), zero_mul]
    exact Submodule.zero_mem _
  have hz' (a c : Fin 3) : InForm {c} {a} {a} := by
    unfold InForm
    rw [letterC_sq (Finset.card_singleton a), mul_zero]
    exact Submodule.zero_mem _
  fin_cases a <;> fin_cases b <;> fin_cases c <;> first
    | exact h
    | exact h.swap_left
    | exact h.swap_right
    | exact h.swap_left.swap_right
    | exact h.swap_right.swap_left
    | exact h.swap_left.swap_right.swap_left
    | exact hz _ _
    | exact hz' _ _
    | exact (hz _ _).swap_right

/-- **All products of three letters with three indices** have the normal form. -/
theorem inForm_of_card {I J K : Finset (Fin 3)} (h : I.card + J.card + K.card = 3) :
    InForm I J K := by
  have h2 {I : Finset (Fin 3)} (hI : I.card = 2) : ∃ b, I = {b}ᶜ := by
    have h3 : Iᶜ.card = 1 := by rw [Finset.card_compl, hI, Fintype.card_fin]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h3
    exact ⟨b, by rw [← hb, compl_compl]⟩
  have h3 {I : Finset (Fin 3)} (hI : I.card = 3) : I = Finset.univ :=
    Finset.eq_univ_of_card I (hI.trans (Fintype.card_fin 3).symm)
  have h1 {I : Finset (Fin 3)} (hI : I.card = 1) : ∃ a, I = {a} := Finset.card_eq_one.mp hI
  have h0 {I : Finset (Fin 3)} (hI : I.card = 0) : I = ∅ := Finset.card_eq_zero.mp hI
  have hI : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
  have hJ : J.card = 0 ∨ J.card = 1 ∨ J.card = 2 ∨ J.card = 3 := by omega
  rcases hI with hI | hI | hI | hI <;> rcases hJ with hJ | hJ | hJ | hJ <;>
    rw [hI, hJ] at h
  · rw [h0 hI, h0 hJ, h3 (by omega : K.card = 3)]
    exact inForm_zero
  · obtain ⟨a, rfl⟩ := h1 hJ
    obtain ⟨b, rfl⟩ := h2 (by omega : K.card = 2)
    rw [h0 hI]
    exact inForm_one a b
  · obtain ⟨a, rfl⟩ := h1 (by omega : K.card = 1)
    obtain ⟨b, rfl⟩ := h2 hJ
    rw [h0 hI]
    exact (inForm_one a b).swap_right
  · rw [h0 hI, h3 hJ, h0 (by omega : K.card = 0)]
    exact inForm_zero.swap_right
  · obtain ⟨a, rfl⟩ := h1 hI
    obtain ⟨b, rfl⟩ := h2 (by omega : K.card = 2)
    rw [h0 hJ]
    exact (inForm_one a b).swap_left
  · obtain ⟨a, rfl⟩ := h1 hI
    obtain ⟨b, rfl⟩ := h1 hJ
    obtain ⟨c, rfl⟩ := h1 (by omega : K.card = 1)
    exact inForm_three a b c
  · obtain ⟨a, rfl⟩ := h1 hI
    obtain ⟨b, rfl⟩ := h2 hJ
    rw [h0 (by omega : K.card = 0)]
    exact (inForm_one a b).swap_left.swap_right
  · omega
  · obtain ⟨a, rfl⟩ := h1 (by omega : K.card = 1)
    obtain ⟨b, rfl⟩ := h2 hI
    rw [h0 hJ]
    exact (inForm_one a b).swap_right.swap_left
  · obtain ⟨a, rfl⟩ := h1 hJ
    obtain ⟨b, rfl⟩ := h2 hI
    rw [h0 (by omega : K.card = 0)]
    exact (inForm_one a b).swap_left.swap_right.swap_left
  · omega
  · omega
  · rw [h3 hI, h0 hJ, h0 (by omega : K.card = 0)]
    exact inForm_zero.swap_right.swap_left
  · omega
  · omega
  · omega

/-- **The cubic interaction has the normal form**: functionals of level at least 3 which come with
`ε² u` and have the scaling weight of a quantization. -/
theorem exists_cubicAlg {u : UnivIn} (hu : u ∈ TL 3 3 2 1)
    (hw : ∀ s : ℂˣ, univScaleIn s u = ((s ^ (-3 : ℤ) : ℂˣ) : ℂ) • u) :
    ∃ c, u = algToUnivIn (cubicAlg c) := by
  let two : ℂˣ := Units.mk0 2 two_ne_zero
  have hz (n : ℤ) : ((two ^ n : ℂˣ) : ℂ) = (2 : ℂ) ^ n := by simp [two]
  have h1 : u ∈ Submodule.span ℂ (monoIn '' {L | L.Good ∧ L.nO + L.nC + 1 = 4 ∧
      (∃ γ : ℕ, 3 = 4 * γ + 2 * L.nH + L.nC) ∧ L.gh = 3 ∧ 3 ≤ 1 + L.nC}) := by
    refine Submodule.span_mono ?_ hu
    rintro _ ⟨L, h1, h2, h3, h4, h5, rfl⟩
    exact ⟨L, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
  have h2 := mem_span_eigen (univScaleIn two) monoIn Mono.scaleWt
    (fun L => by rw [univScaleIn_monoIn, hz]) _ h1 (-3) (by rw [hw, hz])
  have h3 : u ∈ (LinearMap.range cubicAlg).map algToUnivIn := by
    refine Submodule.span_le.mpr ?_ h2
    rintro _ ⟨L, ⟨⟨hL, h3, ⟨γ, h4⟩, h5, h6⟩, h7⟩, rfl⟩
    have hC : L.nC = 3 := by omega
    have hO : L.nO = 0 := by omega
    refine ⟨univMono id L, ?_, rfl⟩
    clear h1 h2 h3 h4 h6
    -- there are only closed letters
    have hclosed : ∀ f ∈ L, ∃ I k p, f = Fac.closed I k p := by
      intro f hf
      cases f with
      | closed I k p => exact ⟨I, k, p, rfl⟩
      | trace w =>
        have h8 : (Fac.trace w).nO ≤ L.nO := List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map_of_mem hf)
        have h9 : 0 < w.length := List.length_pos_iff.mpr (hL _ hf)
        change w.length ≤ L.nO at h8
        omega
    have hlen : L.length = 3 := by
      rw [← hC]
      clear hC hO h5 h7 hL
      induction L with
      | nil => rfl
      | cons f L ih =>
        obtain ⟨I, k, p, rfl⟩ := hclosed f List.mem_cons_self
        have h8 := ih fun f hf => hclosed f (List.mem_cons_of_mem _ hf)
        rw [List.length_cons, h8]
        simp [Mono.nC, Fac.nC, add_comm]
    obtain ⟨f₁, f₂, f₃, rfl⟩ := List.length_eq_three.mp hlen
    obtain ⟨I, k, p, rfl⟩ := hclosed f₁ (by simp)
    obtain ⟨J, l, q, rfl⟩ := hclosed f₂ (by simp)
    obtain ⟨K, m, r, rfl⟩ := hclosed f₃ (by simp)
    simp only [Mono.gh, Fac.gh, Mono.scaleWt, Fac.scaleWt, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h5 h7
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    have hm : m = 0 := by omega
    have hp : jetOrder p = 0 := by omega
    have hq : jetOrder q = 0 := by omega
    have hr : jetOrder r = 0 := by omega
    have hord {p : Fin 3 → ℕ} (hp : jetOrder p = 0) : p = 0 := by
      funext a
      exact Nat.le_zero.mp (hp ▸ Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a))
    rw [hk, hl, hm, hord hp, hord hq, hord hr]
    have h8 := inForm_of_card (I := I) (J := J) (K := K) (by omega)
    unfold InForm at h8
    simpa [univMono, univFac, letterC, mul_assoc] using h8
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := h3
  exact ⟨c, hc.symm⟩

end BCOV.CubicTerm
end

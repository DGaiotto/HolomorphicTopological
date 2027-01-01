module

public import BCOV.Towers
public import BCOV.CriticalCoupling
public import BCOV.Homotopy

/-!
# Quantization of open-closed BCOV theory on flat `ℂ³`

These are Theorems A and B of Costello and Li, *Quantization of open-closed BCOV theory, I*
(arXiv:1505.06703), for `ℂ³` and the gauge algebras `gl(K|K)`, all `K` at once. For a
given coupling `lam` to the disk two quantizations are joined by a homotopy, and homotopies between
homotopies are not treated. The guide to this library lists the other differences
from the paper.

The closed fields are the polyvector components `μ_{I,k}` of BCOV theory with their descendants, and
the open field is that of holomorphic Chern-Simons theory for `gl(K|K)`. The master equation is
`etaTot g = D_{t∂} g + eta g = 0`, where `eta` is the sum of the integrals of all Laman
graphs (`PairingData.eta`), for couplings `g` with coefficients in `ℂ[ε, u] / (ε^B, u^k)` and loop parameter `ħ = u²`. It is
equivalent to the quantum master equation for the effective actions of `g`, as a sum over graphs, see `EffectiveAction.lean`.

A series `F` has coefficients `F a b`, multi-trace local functionals that do not depend on the
rank. At every rank and every truncation it presents a coupling `∑ F a b ε^a u^b`. A functional of a
surface of genus `γ` with `h` boundaries, `c` closed and `o` open insertions comes with

  `a = 4γ + 2h + 2c + o - 4` and `b = 4γ + 2h + c - 2`.

Its *level* is `b + c = 4γ + 2(h + c) - 2`. The Chern-Simons action has level 0. The coupling of one
closed field to the disk has level 2, and so has an annulus without closed insertions.

* `IsQuantization lam F`: up to level 2, and up to annuli without closed insertions, the series `F`
  is the classical action with disk coupling `lam`. It is invariant, and it solves the master
  equation at every rank and to all orders.
* `exists_quantization_iff`: there is a quantization if and only if `lam = 1` or `lam = -1`.
* `quantization_unique`: any two quantizations with the same `lam` are homotopic.
* `exists_quantization_tower`: a quantization gives families of solutions that are compatible with
  the restriction of the rank and with the reduction of the order in `u`.
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator TracedSuperAlg
open scoped Classical

/-- A quantization solves the master equation at every rank `K`, modulo every `ε^B` and `u^k`. -/
theorem IsQuantization.etaTot_eq_zero {lam : ℂ} {F : USeries} (h : IsQuantization lam F)
    {K B k : ℕ} {g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0)}
    (hg : F.Presents g) : (glKKBCOVMCSystem K).etaTot (openClosedParameters B k) g = 0 := by
  apply Subtype.ext
  have h1 := h.defect K B k g hg
  rw [USeries.Presents, USeries.trunc_zero, map_zero] at h1
  exact h1

/-- A quantization presents a coupling at every rank and every truncation. -/
theorem IsQuantization.exists_coupling {lam : ℂ} {F : USeries} (h : IsQuantization lam F)
    (K B k : ℕ) :
    ∃ g : (doubledPairing (glSuper K)).SpaceAt (openClosedParameters B k) (3 + 0), F.Presents g :=
  coupling_exists F (typed_of_sub h.ext).1 (typed_of_sub h.ext).2 K B k

/-- **Existence.** There is a quantization with disk coupling `lam` if and only if `lam = 1` or
`lam = -1`. -/
theorem exists_quantization_iff (lam : ℂ) :
    (∃ F : USeries, IsQuantization lam F) ↔ lam = 1 ∨ lam = -1 := by
  rw [← sq_eq_one_iff, ← criticalCouplingSq_eq_one]
  constructor
  · rintro ⟨F, hF⟩
    exact critical_of_solution hF.ext hF.defect
  · exact exists_solution

/-- The disk coupling of a quantization is not zero. -/
theorem IsQuantization.lam_ne_zero {lam : ℂ} {F : USeries} (h : IsQuantization lam F) :
    lam ≠ 0 := by
  rintro rfl
  have h1 : (0 : ℂ) ^ 2 = criticalCouplingSq := critical_of_solution h.ext h.defect
  exact criticalCouplingSq_ne_zero (by rw [← h1]; norm_num)

/-- **Uniqueness.** Two quantizations with the same disk coupling are joined by a family of
quantizations, polynomial in a parameter `t` coefficient by coefficient, that moves by infinitesimal
gauge transformations. -/
theorem quantization_unique {lam : ℂ} {F F' : USeries} (h : IsQuantization lam F)
    (h' : IsQuantization lam F') : Nonempty (Homotopy lam F F') :=
  homotopy_exists lam h.lam_ne_zero F F' h h'

/-- A quantization gives, for every `B` and `k₀`, families of solutions of the master equation over
`ℂ[ε, u] / (ε^B, u^(k₀ + n))` for all `n` and all ranks. They are compatible with the restriction
from rank `K + m` to rank `K` and with the reduction from `n + 1` to `n`. -/
theorem exists_quantization_tower {lam : ℂ} {F : USeries} (h : IsQuantization lam F) (B k₀ : ℕ) :
    ∃ T : AdmissibleQuantizationTower B k₀, ∀ n K, F.Presents ((T.atLevel n).atRank K) :=
  ⟨F.tower h.exists_coupling (fun _ _ _ _ hg => h.etaTot_eq_zero hg) B k₀,
    fun n K => F.family_presents h.exists_coupling B (k₀ + n) K⟩

end BCOV
end

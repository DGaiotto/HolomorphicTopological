module

public import HTProof.Analysis.Grassmann
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Alternating maps of the top degree and determinants

Layer A. A linear change of the arguments of an alternating map of the top degree multiplies its value
by the determinant (`AlternatingMap.map_matrix`, `AlternatingMap.map_comp_det`).
-/

@[expose] public section

namespace HTProof

variable {κ V : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup V] [Module ℂ V]

/-- **Linear combinations of the arguments** of an alternating map: the value is multiplied by the
determinant of the coefficients. -/
theorem _root_.AlternatingMap.map_matrix (g : V [⋀^κ]→ₗ[ℂ] ℂ) (B : Matrix κ κ ℂ) (w : κ → V) :
    g (fun i => ∑ j, B i j • w j) = B.det * g w := by
  let Φ : (κ → ℂ) →ₗ[ℂ] V := Fintype.linearCombination ℂ w
  have h1 := DFunLike.congr_fun ((g.compLinearMap Φ).eq_smul_basis_det (Pi.basisFun ℂ κ))
    (fun i j => B i j)
  have h2 : (g.compLinearMap Φ) (Pi.basisFun ℂ κ) = g w := by
    rw [AlternatingMap.compLinearMap_apply]
    refine congrArg g (funext fun i => ?_)
    simp [Φ, Fintype.linearCombination_apply, Pi.single_apply]
  have h3 : (Pi.basisFun ℂ κ).det (fun i j => B i j) = B.det := Pi.basisFun_det_apply B
  rw [_root_.smul_apply, h2, h3, smul_eq_mul, mul_comm] at h1
  refine Eq.trans ?_ h1
  rw [AlternatingMap.compLinearMap_apply]
  exact congrArg g (funext fun i => (Fintype.linearCombination_apply ℂ w _).symm)

/-- **A linear map of the arguments** of an alternating map of the top degree: the value is
multiplied by its determinant. -/
theorem _root_.AlternatingMap.map_comp_det (g : V [⋀^κ]→ₗ[ℂ] ℂ) (b : Module.Basis κ ℂ V)
    (L : V →ₗ[ℂ] V) (v : κ → V) : g (L ∘ v) = LinearMap.det L * g v := by
  rw [g.eq_smul_basis_det b, _root_.smul_apply, _root_.smul_apply, b.det_comp,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The product of the one-forms `v i`, in the order of a list which contains each index once, as an
alternating map of the one-forms. -/
noncomputable def listProduct (l : List κ) (hl : l.Nodup) (hm : ∀ i, i ∈ l)
    (φ : ExteriorAlgebra ℂ V →ₗ[ℂ] ℂ) : V [⋀^κ]→ₗ[ℂ] ℂ :=
  (φ.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ l.length)).domDomCongr
    (hl.getEquivOfForallMemList l hm)

omit [Fintype κ] in
/-- Its value. -/
theorem listProduct_apply (l : List κ) (hl : l.Nodup) (hm : ∀ i, i ∈ l)
    (φ : ExteriorAlgebra ℂ V →ₗ[ℂ] ℂ) (v : κ → V) :
    listProduct l hl hm φ v = φ (l.map fun i => ExteriorAlgebra.ι ℂ (v i)).prod := by
  rw [listProduct, AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
    ExteriorAlgebra.ιMulti_apply]
  refine congrArg (fun l => φ (List.prod l)) ?_
  conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
  rfl

end HTProof

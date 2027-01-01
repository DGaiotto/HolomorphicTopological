module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Polynomial paths in vector spaces

Layer A. A polynomial path in a complex vector space `E` is a function `t ↦ ∑_j t^(e_j) a_j` of a number `t`, with finitely
many vectors `a_j` (`IsPolynomialPath`). There is no topology on `E`: the derivative of a path is defined by all linear
functions on `E` (`HasPathDeriv`). Polynomial paths have antiderivatives (`IsPolynomialPath.exists_antiderivative`), and a path
with the derivative zero is constant (`HasPathDeriv.eq_zero_path`). Multilinear maps of polynomial paths are polynomial paths
(`IsPolynomialPath.multilinear`), with the derivative of Leibniz (`HasPathDeriv.multilinear`).
-/

@[expose] public section

namespace HTProof

open scoped Classical

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- **Polynomial functions** of a complex number with values in a vector space. -/
def IsPolynomialPath (f : ℂ → E) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J → ℕ) (a : J → E), ∀ t, f t = ∑ j, t ^ e j • a j

/-- **The derivative of a path** in a vector space, defined by the linear functions. -/
def HasPathDeriv (f f' : ℂ → E) : Prop :=
  ∀ (ℓ : E →ₗ[ℂ] ℂ) (t : ℂ), HasDerivAt (fun t => ℓ (f t)) (ℓ (f' t)) t

namespace IsPolynomialPath

theorem const (a : E) : IsPolynomialPath fun _ => a :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => a, fun t => by simp⟩

theorem add {f g : ℂ → E} (hf : IsPolynomialPath f) (hg : IsPolynomialPath g) : IsPolynomialPath fun t => f t + g t := by
  obtain ⟨J, _, e, a, h⟩ := hf
  obtain ⟨J', _, e', a', h'⟩ := hg
  exact ⟨J ⊕ J', inferInstance, Sum.elim e e', Sum.elim a a', fun t => by
    beta_reduce; rw [h, h', Fintype.sum_sum_type]; rfl⟩

theorem linear {f : ℂ → E} (hf : IsPolynomialPath f) (T : E →ₗ[ℂ] F) : IsPolynomialPath fun t => T (f t) := by
  obtain ⟨J, _, e, a, h⟩ := hf
  exact ⟨J, inferInstance, e, fun j => T (a j), fun t => by beta_reduce; rw [h, map_sum]; simp only [map_smul]⟩

theorem smul {f : ℂ → E} (hf : IsPolynomialPath f) (z : ℂ) : IsPolynomialPath fun t => z • f t :=
  hf.linear (z • LinearMap.id)

/-- The product with a power of the parameter. -/
theorem pow_smul {f : ℂ → E} (hf : IsPolynomialPath f) (m : ℕ) : IsPolynomialPath fun t => t ^ m • f t := by
  obtain ⟨J, _, e, a, h⟩ := hf
  exact ⟨J, inferInstance, fun j => m + e j, a, fun t => by beta_reduce; rw [h, Finset.smul_sum]; simp only [smul_smul, pow_add]⟩

theorem neg {f : ℂ → E} (hf : IsPolynomialPath f) : IsPolynomialPath fun t => -f t :=
  hf.linear (-LinearMap.id)

theorem sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → E} (h : ∀ i ∈ S, IsPolynomialPath (f i)) :
    IsPolynomialPath fun t => ∑ i ∈ S, f i t := by
  induction S using Finset.induction_on with
  | empty => simpa using const (0 : E)
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Polynomial paths in a subspace.** -/
theorem codRestrict {f : ℂ → E} (hf : IsPolynomialPath f) {S : Submodule ℂ E} (h : ∀ t, f t ∈ S) :
    IsPolynomialPath fun t => (⟨f t, h t⟩ : S) := by
  obtain ⟨π, hπ⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  exact (congrArg IsPolynomialPath (funext fun t => LinearMap.congr_fun hπ ⟨f t, h t⟩)).mp (hf.linear π)

/-- **Polynomial paths have derivatives**, which are polynomial paths. -/
theorem exists_deriv {f : ℂ → E} (hf : IsPolynomialPath f) : ∃ f', IsPolynomialPath f' ∧ HasPathDeriv f f' := by
  obtain ⟨J, _, e, a, h⟩ := hf
  refine ⟨fun t => ∑ j, t ^ (e j - 1) • ((e j : ℂ) • a j), ⟨J, inferInstance, _, _, fun t => rfl⟩, fun ℓ t => ?_⟩
  have h1 : (fun t => ℓ (f t)) = fun t => ∑ j, t ^ e j * ℓ (a j) := funext fun t => by
    rw [h, map_sum]; simp only [map_smul, smul_eq_mul]
  rw [h1, map_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h2 := (hasDerivAt_pow (e j) t).mul_const (ℓ (a j))
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  convert h2 using 1
  ring

/-- **Polynomial paths have antiderivatives.** -/
theorem exists_antiderivative {f : ℂ → E} (hf : IsPolynomialPath f) :
    ∃ g, IsPolynomialPath g ∧ g 0 = 0 ∧ HasPathDeriv g f := by
  obtain ⟨J, _, e, a, h⟩ := hf
  refine ⟨fun t => ∑ j, t ^ (e j + 1) • (((e j + 1 : ℕ) : ℂ)⁻¹ • a j), ⟨J, inferInstance, _, _, fun t => rfl⟩, ?_, fun ℓ t => ?_⟩
  · exact Finset.sum_eq_zero fun j _ => by rw [zero_pow (Nat.succ_ne_zero _), zero_smul]
  have h1 : (fun t => ℓ (∑ j, t ^ (e j + 1) • (((e j + 1 : ℕ) : ℂ)⁻¹ • a j))) =
      fun t => ∑ j, t ^ (e j + 1) * (((e j + 1 : ℕ) : ℂ)⁻¹ * ℓ (a j)) := funext fun t => by
    rw [map_sum]; simp only [map_smul, smul_eq_mul]
  rw [h1, h, map_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h2 := (hasDerivAt_pow (e j + 1) t).mul_const (((e j + 1 : ℕ) : ℂ)⁻¹ * ℓ (a j))
  have h3 : ((e j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [map_smul, smul_eq_mul]
  convert h2 using 1
  rw [Nat.add_sub_cancel]
  field_simp

end IsPolynomialPath

/-! ### Derivatives -/

namespace HasPathDeriv

theorem const (a : E) : HasPathDeriv (fun _ => a) fun _ => 0 := fun ℓ t => by
  rw [map_zero]
  exact hasDerivAt_const t (ℓ a)

theorem add {f f' g g' : ℂ → E} (hf : HasPathDeriv f f') (hg : HasPathDeriv g g') :
    HasPathDeriv (fun t => f t + g t) fun t => f' t + g' t := fun ℓ t => by
  simp only [map_add]
  exact (hf ℓ t).add (hg ℓ t)

theorem linear {f f' : ℂ → E} (hf : HasPathDeriv f f') (T : E →ₗ[ℂ] F) : HasPathDeriv (fun t => T (f t)) fun t => T (f' t) :=
  fun ℓ t => hf (ℓ ∘ₗ T) t

theorem sum {ι : Type*} (S : Finset ι) {f f' : ι → ℂ → E} (h : ∀ i ∈ S, HasPathDeriv (f i) (f' i)) :
    HasPathDeriv (fun t => ∑ i ∈ S, f i t) fun t => ∑ i ∈ S, f' i t := fun ℓ t => by
  simp only [map_sum]
  exact HasDerivAt.fun_sum fun i hi => h i hi ℓ t

/-- The derivative of paths in a subspace. -/
theorem codRestrict {f f' : ℂ → E} (hf : HasPathDeriv f f') {S : Submodule ℂ E} (h : ∀ t, f t ∈ S) (h' : ∀ t, f' t ∈ S) :
    HasPathDeriv (fun t => (⟨f t, h t⟩ : S)) fun t => ⟨f' t, h' t⟩ := by
  obtain ⟨π, hπ⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have h1 := hf.linear π
  rwa [show (fun t => π (f t)) = fun t => (⟨f t, h t⟩ : S) from funext fun t => LinearMap.congr_fun hπ ⟨f t, h t⟩,
    show (fun t => π (f' t)) = fun t => (⟨f' t, h' t⟩ : S) from funext fun t => LinearMap.congr_fun hπ ⟨f' t, h' t⟩] at h1

/-- **The derivative is unique.** -/
theorem unique {f f' f'' : ℂ → E} (h' : HasPathDeriv f f') (h'' : HasPathDeriv f f'') (t : ℂ) : f' t = f'' t :=
  sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => by
    rw [map_sub, (h' ℓ t).unique (h'' ℓ t), sub_self])

/-- **A path with the derivative zero is constant.** -/
theorem eq_zero_path {f : ℂ → E} (h : HasPathDeriv f fun _ => 0) (t : ℂ) : f t = f 0 :=
  sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => by
    have h1 (t : ℂ) : HasDerivAt (fun t => ℓ (f t)) 0 t := by
      have h2 := h ℓ t
      rwa [map_zero] at h2
    rw [map_sub, sub_eq_zero]
    exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0)

end HasPathDeriv

/-! ### Multilinear maps -/

section Multilinear

variable {ι : Type} [Fintype ι] {V : ι → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  (M : MultilinearMap (RingHom.id ℂ) V F) {f : ∀ v, ℂ → V v}
include M

/-- **Multilinear maps of polynomial paths** are polynomial paths. -/
theorem IsPolynomialPath.multilinear (hf : ∀ v, IsPolynomialPath (f v)) : IsPolynomialPath fun t => M fun v => f v t := by
  choose J hJ e a h using hf
  refine ⟨∀ v, J v, inferInstance, fun r => ∑ v, e v (r v), fun r => M fun v => a v (r v), fun t => ?_⟩
  simp only [h]
  rw [M.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [M.map_smul_univ]
  simp only [RingHom.id_apply]
  rw [Finset.prod_pow_eq_pow_sum]

/-- **The rule of Leibniz** for multilinear maps of polynomial paths. -/
theorem HasPathDeriv.multilinear [DecidableEq ι] (hf : ∀ v, IsPolynomialPath (f v)) {f' : ∀ v, ℂ → V v}
    (hf' : ∀ v, HasPathDeriv (f v) (f' v)) :
    HasPathDeriv (fun t => M fun v => f v t) fun t => ∑ v, M (Function.update (fun w => f w t) v (f' v t)) := by
  choose J hJ e a h using hf
  -- the derivatives of the paths
  have h1 (v : ι) (t : ℂ) : f' v t = ∑ j, ((e v j : ℂ) * t ^ (e v j - 1)) • a v j := by
    refine (hf' v).unique (f'' := fun t => ∑ j, ((e v j : ℂ) * t ^ (e v j - 1)) • a v j) (fun ℓ t => ?_) t
    have h2 : (fun t => ℓ (f v t)) = fun t => ∑ j, t ^ e v j * ℓ (a v j) := funext fun t => by
      rw [h, map_sum]; simp only [map_smul, smul_eq_mul]
    rw [h2, map_sum]
    refine HasDerivAt.fun_sum fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    exact (hasDerivAt_pow (e v j) t).mul_const (ℓ (a v j))
  intro ℓ t
  have h2 : (fun t => ℓ (M fun v => f v t)) = fun t => ∑ r : ∀ v, J v, (∏ v, t ^ e v (r v)) * ℓ (M fun v => a v (r v)) :=
    funext fun t => by
      simp only [h]
      rw [M.map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [M.map_smul_univ, map_smulₛₗ]
      rfl
  have h3 (v : ι) : ℓ (M (Function.update (fun w => f w t) v (f' v t))) = ∑ r : ∀ v, J v,
      ((∏ w ∈ Finset.univ.erase v, t ^ e w (r w)) * ((e v (r v) : ℂ) * t ^ (e v (r v) - 1))) * ℓ (M fun v => a v (r v)) := by
    let z (w : ι) (j : J w) : ℂ := if w = v then (e w j : ℂ) * t ^ (e w j - 1) else t ^ e w j
    have h4 : Function.update (fun w => f w t) v (f' v t) = fun w => ∑ j, z w j • a w j := funext fun w => by
      by_cases hw : w = v
      · subst hw
        rw [Function.update_self, h1]
        exact Finset.sum_congr rfl fun j _ => by simp only [z, ite_true]
      · rw [Function.update_of_ne hw, h]
        exact Finset.sum_congr rfl fun j _ => by simp only [z, ite_eq_right hw]
    rw [h4, M.map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [M.map_smul_univ, map_smulₛₗ]
    change (∏ w, z w (r w)) * _ = _
    refine congrArg (· * _) ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w hw =>
      ite_eq_right (Finset.ne_of_mem_erase hw)) (ite_eq_left rfl)
  rw [h2, map_sum, Finset.sum_congr rfl fun v _ => h3 v, Finset.sum_comm]
  refine HasDerivAt.fun_sum fun r _ => ?_
  rw [← Finset.sum_mul]
  refine HasDerivAt.mul_const ?_ _
  have h4 := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := t) fun v _ => hasDerivAt_pow (e v (r v)) t
  simpa only [smul_eq_mul] using h4

end Multilinear

end HTProof

module

public import HTProof.Analysis.UniformProducts
public import HTProof.Analysis.SmoothExhaustion
public import HTProof.Universal.TestData

/-!
# Sequences of smooth functions which are eventually constant near every point

Layer U, for statement D13 of `SPEC.md`. No graph and no field appears here. `LocalLimit f g` says
that the functions `f k` are smooth, that all their derivatives are bounded uniformly in `k`, and
that near every point `f k` is equal to `g` for large `k`. Then `f k` tends to `g`, also with all
derivatives. An example is a smooth function times cut-off functions which are one on larger and
larger balls. The notion is stable under products, sums, derivatives and linear maps of the
variables.
-/

@[expose] public section
noncomputable section

namespace HTProof
open Filter Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-- The functions `f k` are smooth with uniformly bounded derivatives, and near every point they are
eventually equal to `g`. -/
structure LocalLimit (f : ℕ → E → ℂ) (g : E → ℂ) : Prop where
  uniform : UniformTests (fun _ => 1) f
  near : ∀ x, ∀ᶠ k in atTop, f k =ᶠ[𝓝 x] g

/-! ### Functions with bounded derivatives -/

/-- The product of two functions with bounded derivatives. -/
theorem BoundedDerivs.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ}
    (hf : BoundedDerivs f) (hg : BoundedDerivs g) : BoundedDerivs fun x => f x * g x := by
  have h := hf.enveloped.mul hg.enveloped
  simp only [mul_one] at h
  exact h.boundedDerivs

theorem BoundedDerivs.const (c : ℂ) : BoundedDerivs fun _ : E => c := by
  refine ⟨contDiff_const, fun k => ?_⟩
  cases k with
  | zero => exact ⟨‖c‖, fun _ => by simp⟩
  | succ k => exact ⟨0, fun _ => by simp [iteratedFDeriv_succ_const]⟩

/-! ### Convergence -/

namespace LocalLimit

variable {f u : ℕ → E → ℂ} {g v : E → ℂ}

theorem each (h : LocalLimit f g) (k : ℕ) : BoundedDerivs (f k) :=
  (h.uniform.each k).boundedDerivs

theorem family (h : LocalLimit f g) : SmoothFamily.Family f :=
  ⟨h.uniform.1, by simpa only [mul_one] using h.uniform.2⟩

/-- The limit is smooth with bounded derivatives too. -/
theorem last (h : LocalLimit f g) : BoundedDerivs g := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun n => ?_⟩
  · obtain ⟨k, hk⟩ := (h.near x).exists
    exact (h.uniform.1 k).contDiffAt.congr_of_eventuallyEq hk.symm
  · obtain ⟨C, -, hC⟩ := h.uniform.2 n
    refine ⟨C, fun x => ?_⟩
    obtain ⟨k, hk⟩ := (h.near x).exists
    rw [← (hk.iteratedFDeriv ℝ n).eq_of_nhds]
    simpa only [mul_one] using hC k x

theorem tendsto (h : LocalLimit f g) (x : E) : Tendsto (fun k => f k x) atTop (𝓝 (g x)) :=
  tendsto_const_nhds.congr' ((h.near x).mono fun _ hk => hk.eq_of_nhds.symm)

theorem const (hg : BoundedDerivs g) : LocalLimit (fun _ => g) g :=
  ⟨UniformTests.constant_family (fun _ => zero_le_one) hg.enveloped, fun _ =>
    .of_forall fun _ => .rfl⟩

theorem add (h : LocalLimit f g) (h' : LocalLimit u v) :
    LocalLimit (fun k x => f k x + u k x) fun x => g x + v x :=
  ⟨h.uniform.add h'.uniform, fun x => ((h.near x).and (h'.near x)).mono fun _ hk => hk.1.add hk.2⟩

theorem const_mul (h : LocalLimit f g) (c : ℂ) :
    LocalLimit (fun k x => c * f k x) fun x => c * g x :=
  ⟨h.uniform.const_mul c, fun x => (h.near x).mono fun _ hk => hk.fun_comp (c * ·)⟩

theorem mul (h : LocalLimit f g) (h' : LocalLimit u v) :
    LocalLimit (fun k x => f k x * u k x) fun x => g x * v x := by
  refine ⟨?_, fun x => ((h.near x).and (h'.near x)).mono fun _ hk => hk.1.mul hk.2⟩
  simpa only [mul_one] using h.uniform.mul h'.uniform

theorem sum {ι : Type} (s : Finset ι) {F : ι → ℕ → E → ℂ} {G : ι → E → ℂ}
    (h : ∀ i ∈ s, LocalLimit (F i) (G i)) :
    LocalLimit (fun k x => ∑ i ∈ s, F i k x) fun x => ∑ i ∈ s, G i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (BoundedDerivs.const (E := E) 0)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type} (s : Finset ι) {F : ι → ℕ → E → ℂ} {G : ι → E → ℂ}
    (h : ∀ i ∈ s, LocalLimit (F i) (G i)) :
    LocalLimit (fun k x => ∏ i ∈ s, F i k x) fun x => ∏ i ∈ s, G i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (BoundedDerivs.const (E := E) 1)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem comp_linear (h : LocalLimit f g) (A : X →L[ℝ] E) :
    LocalLimit (fun k x => f k (A x)) fun x => g (A x) :=
  ⟨h.uniform.comp_linear A, fun x => (h.near (A x)).mono fun _ hk =>
    hk.comp_tendsto A.continuous.continuousAt⟩

theorem deriv (h : LocalLimit f g) (w : E) :
    LocalLimit (fun k x => fderiv ℝ (f k) x w) fun x => fderiv ℝ g x w :=
  ⟨h.uniform.deriv w, fun x => (h.near x).mono fun _ hk =>
    (hk.fderiv (𝕜 := ℝ)).fun_comp fun A : E →L[ℝ] ℂ => A w⟩

/-- The derivatives along the directions of a frame converge too. -/
theorem frameDeriv {J : Type} (h : LocalLimit f g) (F : Frame E J) (j : J) :
    LocalLimit (fun k => F.deriv j (f k)) (F.deriv j g) :=
  (h.deriv (F.re j)).add ((h.deriv (F.im j)).const_mul Complex.I)

theorem congr {f' : ℕ → E → ℂ} {g' : E → ℂ} (h : LocalLimit f g) (hf : ∀ k x, f' k x = f k x)
    (hg : ∀ x, g' x = g x) : LocalLimit f' g' := by
  obtain rfl : f' = f := funext fun k => funext (hf k)
  obtain rfl : g' = g := funext hg
  exact h

end LocalLimit
end HTProof
end

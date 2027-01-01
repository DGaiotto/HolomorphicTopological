module

public import HTProof.Fields.VariedLetters
public import HTProof.Fields.WickUpper
public import HTProof.Universal.AmplitudeParity
public import HTProof.Universal.FaceMajorants
public import HTProof.Universal.IntrinsicWickAmplitude

/-!
# The kinetic term as a variation of the test field

Layer D, for statement D8 of `SPEC.md`, section 7, in particular for D1. The kinetic part of the
anomaly of a theory without a defect is the sum over the connected graphs in which the test form `a`
is replaced by its differential `da`. Let the test field `Φ` vary `φ` along its differential
(`TestField.Varies`), for example `Φ = φ + θ dφ`. Then

* the kinetic part for `φ`, with the signs `masterOrder`, is minus the coefficient of `θ` in the
  effective action for `Φ`, with the signs `wickOrder` (`value_kinetic`, `kinetic_wickAction`),
* the kinetic part for `Φ` has no term with `θ`, for any signs (`value_kinetic_varied`).

The coefficient of `θ` is written on the left of the other parameters.

The two sums are compared word by word. Let `a` be the test form of a word of letters for `φ`. The
coefficient of `θ` in the test form for `Φ` is the grade involution of `da`, since `θ` is moved past
the differentials (`remainder_firstCoeff`). Let the graph have `n` vertices and `m` edges, and let
`d = H+T`. The amplitude `W_Γ` depends only on the component of the form of degree
`d n - (d-1) m`, so the involution gives the sign `(-1)^(d n + (d+1) m)` (`Graph.WL_involute`). The
kinetic term of the graph is `(-1)^(d n) W_Γ[da]`, and the signs agree (`masterOrder_kinetic`):

  `masterOrder d m (-1)^(d n) = - wickOrder d m (-1)^(d n + (d+1) m)`.

The second statement holds since the second variation of a word is zero (`remainder_second`), that
is, since `d d = 0`.

The last section applies this to a theory with a defect, to the sum over the graphs with bulk
vertices only and to the sum over the graphs with defect vertices only. These are the first two
summands of `wickKinetic`. What is left of the two statements for `wickKinetic` is the sum over the
graphs with both kinds of vertices (`wickKinetic_of_mixed`, `firstPart_wickKinetic`).
-/

@[expose] public section
noncomputable section

namespace HTProof
open Grassmann MeasureTheory TensorProduct
open scoped Classical

namespace Graph
variable {n m H T k : ℕ} {G : Graph n m}

/-- The sum of the amplitudes of finitely many test forms `A i`, with coefficients `c i` in a vector
space, depends only on `∑ i, A i ⊗ c i`. -/
theorem Connected.WL_tensor (hg : G.Connected) (hd : 0 < H+T) {I V : Type} [Fintype I]
    [AddCommGroup V] [Module ℂ V] {A : I → TestForm n H T} (hA : ∀ i, IsTestData (A i)) (c : I → V)
    (p : Module.Dual ℂ V) (q : Fin k → Fin m × Fin H) {L : ℝ} (hL : 0 < L) :
    p (∑ i, G.WL (A i) q L • c i) =
      G.WL (fun x => Pairing.parameterCoeff p (∑ i, A i x ⊗ₜ[ℂ] c i)) q L := by
  have h1 : (fun x => Pairing.parameterCoeff p (∑ i, A i x ⊗ₜ[ℂ] c i)) = ∑ i, p (c i) • A i := by
    funext x
    simp only [map_sum, Pairing.parameterCoeff_tmul, Finset.sum_apply, Pi.smul_apply]
  rw [h1, Decay.WL_finsetSum G _ _ (fun i _ => (hg.decay (hA i)).smul _) q hd hL]
  simp only [map_sum, map_smul, G.WL_scale, smul_eq_mul, mul_comm]

end Graph

/-- The sign of the kinetic term is minus the sign of the amplitude times that of the grade
involution. -/
theorem masterOrder_kinetic (d n m : ℕ) :
    masterOrder d m * (-1 : ℂ) ^ (d*n) = -(wickOrder d m * (-1) ^ (d*n + (d+1)*m)) := by
  have h1 : m * (m+1) / 2 = m * (m-1) / 2 + m := by
    have h2 : m * (m+1) = m * (m-1) + 2 * m := by
      cases m with
      | zero => rfl
      | succ m => rw [Nat.add_sub_cancel]; ring
    omega
  rw [masterOrder, wickOrder, h1, mul_add, pow_add, pow_add]
  ring

namespace Pairing
open Operator IntegralSum TestIntegral

namespace TestField

variable {ι σ J J' R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype J'] [Ring R]
  [Algebra ℂ R] {odd : ι → Bool} {H T n m k u : ℕ} {φ : TestField odd H T σ J}
  {Φ : TestField odd H T (Unit ⊕ₗ σ) J'} (h : Varies φ Φ) (hd : 0 < H+T) {L : ℝ} (hL : 0 < L)
include h hd hL

section Amplitudes
variable (a : Fin k → ι) (hk : 0 < k) (ρ : Fin k → Fin n) (l : List (Fin k × Fin H)) {B : Graph n m}
  (hB : B.Connected) (q : Fin u → Fin m × Fin H)
include hk hB

/-- The coefficient of `θ` in the amplitudes of a word of letters. -/
theorem WL_firstCoeff :
    ∑ j, B.WL (Φ.remainderForm a j ρ l) q L • firstCoeff σ (Φ.coefficient a j) =
      (-1 : ℂ) ^ ((H+T)*n + (H+T+1)*m) •
        ∑ j, B.WL (Form.d (posFrame n H T) (φ.remainderForm a j ρ l)) q L • φ.coefficient a j := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun p => ?_)
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul,
    hB.WL_tensor hd (fun j => Φ.remainder_test a j hk ρ l) _ p q hL,
    hB.WL_tensor hd (fun j => (φ.remainder_test a j hk ρ l).d) _ p q hL, ← B.WL_involute]
  refine congrArg (fun b => B.WL b q L) (funext fun x => ?_)
  rw [remainder_firstCoeff a ρ l x fun i => h.at _ _]
  simp only [map_sum, parameterCoeff_tmul, map_smul]

/-- The amplitudes of the differentials of the test forms of `Φ` have no term with `θ`. -/
theorem WL_second : ∑ j, B.WL (Form.d (posFrame n H T) (Φ.remainderForm a j ρ l)) q L •
    firstCoeff σ (Φ.coefficient a j) = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun p => ?_
  rw [hB.WL_tensor hd (fun j => (Φ.remainder_test a j hk ρ l).d) _ p q hL]
  simp only [remainder_second a ρ l _ (fun i => h.at _ _) hk, map_zero]
  exact B.WL_zero_test q L

end Amplitudes

section Words
variable (r : R)

/-- The kinetic term of the graph with one vertex, for a word of letters. -/
theorem vertexWord_kinetic (x : JetWord ι H) (l : List (Fin x.len × Fin H)) :
    masterOrder (H+T) 0 • value (kinetic L) (φ.vertexWord r x l) =
      -(wickOrder (H+T) 0 • firstPart σ R (value (effective L) (Φ.vertexWord r x l))) := by
  have h1 := congrArg (· ⊗ₜ[ℂ] r)
    (WL_firstCoeff h hd hL x.label x.pos (fun _ => 0) l point_connected Fin.elim0)
  have h2 := masterOrder_kinetic (H+T) 1 0
  simp only [sum_tmul, ← smul_tmul', Graph.WL_single] at h1
  rw [mul_one] at h1 h2
  simp only [vertexWord, map_sum, value_single, kinetic, effective, map_smul,
    LinearMap.rTensor_tmul, mul_smul, ← Finset.smul_sum, h1]
  rw [smul_smul, smul_smul, h2, neg_smul]

/-- The kinetic term for `Φ` of the graph with one vertex has no term with `θ`. -/
theorem vertexWord_second (x : JetWord ι H) (l : List (Fin x.len × Fin H)) :
    firstPart σ R (value (kinetic L) (Φ.vertexWord r x l)) = 0 := by
  have h1 := congrArg (· ⊗ₜ[ℂ] r)
    (WL_second h hd hL x.label x.pos (fun _ => 0) l point_connected Fin.elim0)
  simp only [sum_tmul, ← smul_tmul', zero_tmul, Graph.WL_single] at h1
  simp only [vertexWord, map_sum, value_single, kinetic, map_smul, LinearMap.rTensor_tmul, mul_smul,
    ← Finset.smul_sum, h1, smul_zero]

variable (a : Fin k → ι) (hk : 0 < k) (ρ : Fin k → Fin (n+1)) {B : Graph (n+1) m} (hB : B.Connected)
  (q : List (Fin m × Fin H)) (l : List (Fin k × Fin H))

/-- The kinetic term of a graph with `m` edges, for a word of letters. -/
theorem edgeWord_kinetic : masterOrder (H+T) m • value (kinetic L) (φ.edgeWord a ρ r B hB hk q l) =
    -(wickOrder (H+T) m • firstPart σ R (value (effective L) (Φ.edgeWord a ρ r B hB hk q l))) := by
  cases m with
  | zero =>
    change _ • value (kinetic L) (0 : Expansion H T σ R) =
      -(_ • firstPart σ R (value (effective L) (0 : Expansion H T _ R)))
    simp only [map_zero, smul_zero, neg_zero]
  | succ m =>
    have h1 := congrArg (· ⊗ₜ[ℂ] r) (WL_firstCoeff h hd hL a hk ρ l hB q.get)
    simp only [sum_tmul, ← smul_tmul'] at h1
    simp only [edgeWord, map_sum, value_single, kinetic, effective, map_smul,
      LinearMap.rTensor_tmul, mul_smul, ← Finset.smul_sum, h1]
    rw [smul_smul, smul_smul, masterOrder_kinetic, neg_smul]

/-- The kinetic term for `Φ` of a graph with edges has no term with `θ`. -/
theorem edgeWord_second :
    firstPart σ R (value (kinetic L) (Φ.edgeWord a ρ r B hB hk q l)) = 0 := by
  cases m with
  | zero =>
    change firstPart σ R (value (kinetic L) (0 : Expansion H T _ R)) = 0
    simp only [map_zero]
  | succ m =>
    have h1 := congrArg (· ⊗ₜ[ℂ] r) (WL_second h hd hL a hk ρ l hB q.get)
    simp only [sum_tmul, ← smul_tmul', zero_tmul] at h1
    simp only [edgeWord, map_sum, value_single, kinetic, map_smul, LinearMap.rTensor_tmul, mul_smul,
      ← Finset.smul_sum, h1, smul_zero]

end Words

end TestField

namespace Operator.PairingData
open Koszul Graph

section Transfer
variable {ι σ σ' J J' R β V : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [LinearOrder σ']
  [Fintype σ'] [Fintype J'] [Fintype β] [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]
  {H T : ℕ} (G : PairingData ι H T) (φ : TestField G.odd H T σ J) (Φ : TestField G.odd H T σ' J')

/-- Two linear functions `f` and `f'` of the sums over graphs, with weights `s` and `s'`, agree on
the sums for the test fields `φ` and `Φ` if they agree on every word of letters. -/
theorem weightedExpansion_transfer {f : Expansion H T σ R →ₗ[ℂ] V}
    {f' : Expansion H T σ' R →ₗ[ℂ] V} {s s' : ℕ → ℂ}
    (h0 : ∀ r (x : JetWord ι H) l, s 0 • f (φ.vertexWord r x l) = s' 0 • f' (Φ.vertexWord r x l))
    (h1 : ∀ {n m k : ℕ} (a : Fin k → ι) (ρ : Fin k → Fin (n+1)) (r : R) (B : Graph (n+1) m)
      (hB : B.Connected) (hk : 0 < k) q l,
      s m • f (φ.edgeWord a ρ r B hB hk q l) = s' m • f' (Φ.edgeWord a ρ r B hB hk q l))
    (hbar : R) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R) (b : ℕ) :
    f (G.weightedExpansion φ hbar X v c s b) = f' (G.weightedExpansion Φ hbar X v c s' b) := by
  have h2 {n : ℕ} (x : Fin (n+1) → JetWord ι H) (t : Fin (n+1) → ℕ) (r : Fin (n+1) → R) p :
      s p.val.card • f (G.connectedTerm φ hbar x t r p) =
        s' p.val.card • f' (G.connectedTerm Φ hbar x t r p) := by
    unfold connectedTerm
    split_ifs with hp
    · rw [map_smul, map_smul, smul_comm (s _), smul_comm (s' _)]
      congr 1
      generalize differences _ _ _ (arrange p (tensorJets (JetWord.jets x))) = Q
      induction Q using MvPolynomial.induction_on' with
      | add Q Q' hQ hQ' => rw [map_add, map_add, map_add, map_add, smul_add, smul_add, hQ, hQ']
      | monomial u z =>
        rw [TestField.edgePolynomial_monomial, TestField.edgePolynomial_monomial, map_smul,
          map_smul, smul_comm (s _), smul_comm (s' _), h1]
    · rw [map_zero, map_zero, smul_zero, smul_zero]
  simp only [weightedExpansion, TestField.vertexTerm, map_add, map_sum, map_smul, h2,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
  rw [smul_comm (s 0), smul_comm (s' 0), h0]

end Transfer

variable {ι σ J J' R β : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Fintype J'] [Fintype β]
  [Ring R] [Algebra ℂ R] {H T : ℕ} (G : PairingData ι H T) {φ : TestField G.odd H T σ J}
  {Φ : TestField G.odd H T (Unit ⊕ₗ σ) J'} (h : TestField.Varies φ Φ) (hd : 0 < H+T) {L : ℝ}
  (hL : 0 < L) (X : β → JetWord ι H) (v : β → ℕ) (c : β → R)
include h hd hL

/-- **The kinetic part of the anomaly** is minus the coefficient of `θ` in the sum over graphs for
the varied test field. -/
theorem value_kinetic (hbar : R) (b : ℕ) :
    value (kinetic L) (G.weightedExpansion φ hbar X v c (masterOrder (H+T)) b) =
      -firstPart σ R (value (effective L)
        (G.weightedExpansion Φ hbar X v c (wickOrder (H+T)) b)) := by
  refine G.weightedExpansion_transfer φ Φ (f := value (kinetic L))
    (f' := -(firstPart σ R ∘ₗ value (effective L))) (fun r x l => ?_)
    (fun a ρ r B hB hk q l => ?_) hbar X v c b
  · exact (TestField.vertexWord_kinetic h hd hL r x l).trans (smul_neg _ _).symm
  · exact (TestField.edgeWord_kinetic h hd hL r a hk ρ hB q l).trans (smul_neg _ _).symm

/-- **The second variation along the differential is zero**: the kinetic part for the varied test
field has no term with `θ`. The weights `s` are arbitrary. -/
theorem value_kinetic_varied (hbar : R) (s : ℕ → ℂ) (b : ℕ) :
    firstPart σ R (value (kinetic L) (G.weightedExpansion Φ hbar X v c s b)) = 0 := by
  refine (G.weightedExpansion_transfer φ Φ (f := 0) (f' := firstPart σ R ∘ₗ value (kinetic L))
    (s := s) (fun r x l => ?_) (fun a ρ r B hB hk q l => ?_) hbar X v c b).symm
  · exact (congrArg _ (TestField.vertexWord_second h hd hL r x l).symm)
  · exact (congrArg _ (TestField.edgeWord_second h hd hL r a hk ρ hB q l).symm)

/-- The kinetic part of the anomaly in terms of the effective action of a coupling. -/
theorem kinetic_wickAction (P : Parameters R) (g : G.SpaceAt P (H+T)) (hG : G.fields.Compatible)
    {b : ℕ} (hb : P.ideal ^ b = ⊥)
    (hp : ∀ i, (-1 : ℂ) ^ (JetWord.degree G.odd (X i) + v i) = (-1 : ℂ) ^ (H+T))
    (hc : ∀ i, c i ∈ P.ideal) (ht : ∀ i, P.parity (c i) = (-1 : ℂ) ^ v i • c i)
    (hx : G.present X c = g.val) :
    value (kinetic L) (G.weightedExpansion φ P.hbar X v c (masterOrder (H+T)) b) =
      -firstPart σ R (G.wickAction Φ P g hG hd L) := by
  rw [G.wickAction_eq Φ P g hG hd X v c hb hp hc ht hx hL, G.value_kinetic h hd hL]

end Operator.PairingData

namespace Defect.Intrinsic
open Graph.Defect.Intrinsic (Series)

variable {ι κ σ J R : Type} [LinearOrder σ] [Fintype σ] [Fintype J] [Ring R] [Algebra ℂ R]
  {h t r s : ℕ} {P : Parameters R} {G : PairingData ι (h+r) (t+s)} {A : PairingData κ h t}
  {g : G.SpaceAt P (h+r+(t+s))} {δ : Coupling G.odd A P r}
  (φ : TestField G.odd (h+r) (t+s) σ J) (ψ : TestField A.odd h t σ J)
  (B : Presentation G P (h+r+(t+s)) g) (Y : Presentation (theory G.odd A r) P (h+t) δ)
  (hG : G.fields.Compatible) (hA : A.fields.Compatible) (hd : 0 < h+t) (hc : 0 < r+s) {b : ℕ}
  {L : ℝ} (hL : 0 < L)

include hL

/-- **The kinetic part, graphs with bulk vertices only**: minus the variation of the action of the
bulk theory. -/
theorem wickKinetic_bulk (hb : P.ideal ^ b = ⊥) :
    value (kinetic L) (G.weightedExpansion φ P.hbar B.word B.parity B.coeff
        (masterOrder (h+r+(t+s))) b) =
      -firstPart σ R (G.wickAction (varyBulk φ) P g hG (dim_pos hc) L) :=
  G.kinetic_wickAction (φ.varies_vary _) (dim_pos hc) hL B.word B.parity B.coeff P g hG hb
    B.degree_eq B.mem B.homogeneous B.presents

/-- **The kinetic part, graphs with defect vertices only**: minus the variation of the action of the
theory of the letters on the defect. -/
theorem wickKinetic_line (hb : P.ideal ^ b = ⊥) :
    value (kinetic L) ((theory G.odd A r).weightedExpansion (test G.odd A φ ψ) P.hbar Y.word
        Y.parity Y.coeff (masterOrder (h+t)) b) =
      -firstPart σ R ((theory G.odd A r).wickAction (test G.odd A (varyBulk φ) (varyLine r s ψ))
        P δ (compatible G.odd A hA r) hd L) :=
  (theory G.odd A r).kinetic_wickAction (varies_test φ ψ) hd hL Y.word Y.parity Y.coeff P δ
    (compatible G.odd A hA r) hb Y.degree_eq Y.mem Y.homogeneous Y.presents

variable (b)

include hc in
/-- The second variation, graphs with bulk vertices only. -/
theorem wickKinetic_bulk_varied :
    firstPart σ R (value (kinetic L) (G.weightedExpansion (varyBulk φ) P.hbar B.word B.parity
      B.coeff (masterOrder (h+r+(t+s))) b)) = 0 :=
  G.value_kinetic_varied (φ.varies_vary _) (dim_pos hc) hL _ _ _ _ _ b

include hd in
/-- The second variation, graphs with defect vertices only. -/
theorem wickKinetic_line_varied :
    firstPart σ R (value (kinetic L) ((theory G.odd A r).weightedExpansion
      (test G.odd A (varyBulk φ) (varyLine r s ψ)) P.hbar Y.word Y.parity Y.coeff
        (masterOrder (h+t)) b)) = 0 :=
  (theory G.odd A r).value_kinetic_varied (varies_test φ ψ) hd hL _ _ _ _ _ b

variable {b}

/-- The whole kinetic part is minus the variation of the action if this holds for the sum over the
graphs with both kinds of vertices. -/
theorem wickKinetic_of_mixed (hb : P.ideal ^ b = ⊥)
    (hm : Series.eval (fun d => d.kineticSum L) (expansion φ ψ B Y (masterOrientation h t r s) b) =
      -firstPart σ R ((expansion (varyBulk φ) (varyLine r s ψ) B Y (wickOrientation h t r s)
        P.bound).effective L)) :
    wickKinetic φ ψ B Y b L =
      -firstPart σ R (wickAction (varyBulk φ) (varyLine r s ψ) B Y hG hA hd hc L) := by
  rw [wickKinetic, wickAction, wickKinetic_bulk φ B hG hc hL hb,
    wickKinetic_line φ ψ Y hA hd hL hb, hm, map_add, map_add, neg_add, neg_add]

variable (b)

include hd hc in
/-- The second variation of the kinetic part is that of the sum over the graphs with both kinds of
vertices. -/
theorem firstPart_wickKinetic : firstPart σ R (wickKinetic (varyBulk φ) (varyLine r s ψ) B Y b L) =
    firstPart σ R (Series.eval (fun d => d.kineticSum L)
      (expansion (varyBulk φ) (varyLine r s ψ) B Y (masterOrientation h t r s) b)) := by
  rw [wickKinetic, map_add, map_add, wickKinetic_bulk_varied φ B hc b hL,
    wickKinetic_line_varied φ ψ Y hd b hL, zero_add, zero_add]

end Defect.Intrinsic
end Pairing
end HTProof
end

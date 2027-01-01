module

public import HTProof.Fields.Embeddings.DerivedBrackets
public import HTProof.Fields.Embeddings.MaurerCartan
public import HTProof.Fields.ParameterMaps

/-!
# Theories with a linear differential

Layer D. Let `E` be a linear map from the fields of one theory to derivatives of the fields of a theory `G`, with a left inverse which preserves
the parity. Let `D` be an odd derivation with `D² = 0` which annihilates the polynomial propagator at both ends. Then

  `D (η g) + d_g (D g) = 0`

for all couplings `g` of the embedded theory (`JetEmbedding.D_eta_compat`). So the embedded theory with the differential `D` has the
Maurer–Cartan equation `D g + η g = 0` of `HTProof.Fields.Embeddings.MaurerCartan` (`JetEmbedding.toShiftedMCSystem`).

*Proof.* The value of `η` at `g + θ D g`, with an odd parameter `θ`, is computed in two ways. The terms with the factor `θ` are the sums over the
letters in `HTProof.Fields.Embeddings.DerivedBrackets`.
-/

@[expose] public section
noncomputable section

namespace HTProof.Pairing

open Operator Operator.JetWord Koszul LoopPolynomial OddExtension Graph MvPolynomial TensorProduct

open scoped Classical

section AnnihilationAndCompat

variable {ι₁ ι₂ R : Type} [Ring R] [Algebra ℂ R] {odd₁ : ι₁ → Bool} {n l H T : ℕ}

private theorem smul_add_sub {M : Type} [AddCommGroup M] [Module ℂ M] (c : ℂ) (x y z : M) :
    c • x + (c • y - c • z) = c • (x + (y - z)) := by rw [smul_add, smul_sub]

/-- A product with two factors which have the additional odd parameter is zero. -/
private theorem list_prod_two_marks_zero (τ : R →ₐ[ℂ] R) {n : ℕ}
    (L : List (Fin n)) (u : Fin n → Ext τ) (i j : Fin n) (hij : i ≠ j)
    (hiL : i ∈ L) (hjL : j ∈ L) (hnd : L.Nodup)
    (hi : ∃ a, u i = mark τ a) (hj : ∃ b, u j = mark τ b) :
    (L.map u).prod = 0 := by
  have hmem_mark : ∀ (M : List (Fin n)) (k : Fin n), k ∈ M → (∃ a, u k = mark τ a) →
      ∃ c, (M.map u).prod = mark τ c := by
    intro M k hk ⟨a, ha⟩
    induction M with
    | nil => cases hk
    | cons x M ih =>
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hk with rfl | hM
      · rw [ha]
        refine ⟨a * τ (body τ (M.map u).prod), ?_⟩
        apply ext_pair τ
        · rw [body_mul, body_mark, zero_mul, body_mark]
        · rw [OddExtension.coeff_mul, body_mark, zero_mul, zero_add, coeff_mark, coeff_mark]
      · obtain ⟨c, hc⟩ := ih hM
        rw [hc]
        refine ⟨body τ (u x) * c, ?_⟩
        apply ext_pair τ
        · rw [body_mul, body_mark, mul_zero, body_mark]
        · rw [OddExtension.coeff_mul, coeff_mark, body_mark, map_zero, mul_zero, add_zero, coeff_mark]
  induction L with
  | nil => cases hiL
  | cons x L ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hiL with rfl | hiL'
    · have hjL' : j ∈ L := (List.mem_cons.mp hjL).resolve_left hij.symm
      obtain ⟨a, ha⟩ := hi
      obtain ⟨c, hc⟩ := hmem_mark L j hjL' hj
      rw [ha, hc, mark_mul_mark]
    · rcases List.mem_cons.mp hjL with rfl | hjL'
      · obtain ⟨b, hb⟩ := hj
        obtain ⟨c, hc⟩ := hmem_mark L i hiL' hi
        rw [hb, hc, mark_mul_mark]
      · rw [ih hiL' hjL' hnd.2, mul_zero]

/-- The bracket is linear in the coefficient of each word. -/
private theorem effWordBracket_update_smul (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H) {n : ℕ}
    (x : Fin (n + 1) → JetWord ι₁ H) (t : Fin (n + 1) → ℕ) (r : Fin (n + 1) → R)
    (h : R) (v₀ : Fin (n + 1)) (s : ℂ) (rv : R) :
    E.effWordBracket G x t (Function.update r v₀ (s • rv)) h =
      s • E.effWordBracket G x t (Function.update r v₀ rv) h := by
  have hcoll : collect (degree odd₁ ∘ x) t (Function.update r v₀ (s • rv)) Finset.univ =
      s • collect (degree odd₁ ∘ x) t (Function.update r v₀ rv) Finset.univ := by
    unfold collect
    rw [smul_comm]
    refine congrArg (_ • ·) ?_
    have hlist : ∀ (L : List (Fin (n + 1))), L.Nodup → v₀ ∈ L →
        (L.map (Function.update r v₀ (s • rv))).prod =
        s • (L.map (Function.update r v₀ rv)).prod := by
      intro L hnd hmem
      induction L with
      | nil => cases hmem
      | cons a L ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
        rcases List.mem_cons.mp hmem with rfl | hL
        · have heqL : L.map (Function.update r v₀ (s • rv)) =
              L.map (Function.update r v₀ rv) := by
            refine List.map_congr_left fun b hb => ?_
            have hne : b ≠ v₀ := fun h => hnd.1 (h ▸ hb)
            simp [Function.update_of_ne hne]
          rw [Function.update_self, Function.update_self, heqL, smul_mul_assoc]
        · have hne : a ≠ v₀ := fun h => hnd.1 (h ▸ hL)
          rw [Function.update_of_ne hne, Function.update_of_ne hne, ih hnd.2 hL, mul_smul_comm]
    exact hlist _ (indices_nodup _) ((mem_indices _ _).mpr (Finset.mem_univ v₀))
  unfold JetEmbedding.effWordBracket
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hcoll, mul_smul_comm, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']

/-- The sum of the brackets in which one word belongs to the second family. -/
private theorem effWordBracket_card_one_sum (G : PairingData ι₂ H T)
    (E : JetEmbedding odd₁ G.odd H)
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (P : Parameters R) {β : Type} [Fintype β]
    (X : β → JetWord ι₁ H) (v : β → ℕ) (c : β → R) (k : ℕ) :
    let γ := (i : β) × (pos : Fin (X i).len) × (d ((X i).label pos)).support
    let X' : β ⊕ γ → JetWord ι₁ H :=
      Sum.elim X (fun s => derivWord d (X s.1) s.2.1 s.2.2)
    let v' : β ⊕ γ → ℕ := Sum.elim v (fun s => v s.1 + 1)
    let c' : β ⊕ γ → Ext P.parity :=
      Sum.elim (base P.parity ∘ c)
        (fun s => wordPrefixSign odd₁ (X s.1).label s.2.1 • mark P.parity (c s.1))
    ∑ e ∈ Finset.univ.filter (fun e : Fin (k + 2) → β ⊕ γ =>
        (Finset.univ.filter fun j => (e j).isRight).card = 1),
      E.effWordBracket G (X' ∘ e) (v' ∘ e) (c' ∘ e) P.extend.hbar =
    ∑ e : Fin (k + 2) → β, ∑ v₀ : Fin (k + 2),
      ∑ s : (pos : Fin (X (e v₀)).len) × (d ((X (e v₀)).label pos)).support,
        wordPrefixSign odd₁ (X (e v₀)).label s.1 •
          E.effWordBracket G
            (Function.update (X ∘ e) v₀ (derivWord d (X (e v₀)) s.1 s.2))
            (Function.update (v ∘ e) v₀ (v (e v₀) + 1))
            (Function.update (base P.parity ∘ (c ∘ e)) v₀ (mark P.parity (c (e v₀))))
            (base P.parity P.hbar) := by
  intro γ X' v' c'
  let inrSet (e : Fin (k + 2) → β ⊕ γ) : Finset (Fin (k + 2)) :=
    Finset.univ.filter fun j => (e j).isRight
  have heff_congr : ∀ {x₁ x₂ : Fin (k + 2) → JetWord ι₁ H} {t₁ t₂ : Fin (k + 2) → ℕ}
      {r₁ r₂ : Fin (k + 2) → Ext P.parity} {h₁ h₂ : Ext P.parity},
      x₁ = x₂ → t₁ = t₂ → r₁ = r₂ → h₁ = h₂ →
      E.effWordBracket G x₁ t₁ r₁ h₁ =
        E.effWordBracket G x₂ t₂ r₂ h₂ := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  symm
  trans ∑ q : (e : Fin (k + 2) → β) × (v₀ : Fin (k + 2)) ×
        (pos : Fin (X (e v₀)).len) × (d ((X (e v₀)).label pos)).support,
      wordPrefixSign odd₁ (X (q.1 q.2.1)).label q.2.2.1 •
        E.effWordBracket G
          (Function.update (X ∘ q.1) q.2.1 (derivWord d (X (q.1 q.2.1)) q.2.2.1 q.2.2.2))
          (Function.update (v ∘ q.1) q.2.1 (v (q.1 q.2.1) + 1))
          (Function.update (base P.parity ∘ (c ∘ q.1)) q.2.1 (mark P.parity (c (q.1 q.2.1))))
          (base P.parity P.hbar)
  · symm
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_sigma]
  refine Finset.sum_bij
    (fun (q : (e : Fin (k + 2) → β) × (v₀ : Fin (k + 2)) ×
        (pos : Fin (X (e v₀)).len) × (d ((X (e v₀)).label pos)).support) _ =>
      Function.update (Sum.inl ∘ q.1) q.2.1 (Sum.inr ⟨q.1 q.2.1, q.2.2.1, q.2.2.2⟩))
    ?_ ?_ ?_ ?_
  · intro ⟨e, v₀, pos, k'⟩ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hset : inrSet (Function.update (Sum.inl ∘ e) v₀ (Sum.inr ⟨e v₀, pos, k'⟩)) = {v₀} := by
      ext j
      by_cases hj : j = v₀
      · subst hj; simp [inrSet]
      · simp [inrSet, hj]
    exact congrArg Finset.card hset |>.trans (Finset.card_singleton v₀)
  · intro ⟨e₁, v₁, pos₁, k₁⟩ _ ⟨e₂, v₂, pos₂, k₂⟩ _ heq
    have hv : v₁ = v₂ := by
      have h1 := congrFun heq v₁
      by_contra hne
      simp [Function.update_of_ne hne] at h1
    subst v₂
    have he : e₁ = e₂ := by
      funext j
      by_cases hj : j = v₁
      · subst j
        have h1 := congrFun heq v₁
        simp only [Function.update_self, Sum.inr.injEq] at h1
        exact congrArg Sigma.fst h1
      · have h1 := congrFun heq j
        simp [Function.update_of_ne hj] at h1
        exact h1
    subst e₂
    have h1 := congrFun heq v₁
    simp only [Function.update_self, Sum.inr.injEq] at h1
    have h2 : (⟨pos₁, k₁⟩ : (pos : Fin (X (e₁ v₁)).len) × (d ((X (e₁ v₁)).label pos)).support) =
        ⟨pos₂, k₂⟩ := eq_of_heq (Sigma.mk.inj h1).2
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq h2)))
  · intro e he
    have hc1 := (Finset.mem_filter.mp he).2
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hc1
    have hv0_mem : v₀ ∈ Finset.univ.filter (fun j => (e j).isRight = true) := by
      rw [hv₀]; exact Finset.mem_singleton_self v₀
    have hv0R : (e v₀).isRight := (Finset.mem_filter.mp hv0_mem).2
    cases hrv : e v₀ with
    | inl _ => simp [hrv] at hv0R
    | inr s =>
      let e₀ : Fin (k + 2) → β := fun j =>
        if j = v₀ then s.1 else match e j with | .inl i => i | .inr s' => s'.1
      have he₀v : e₀ v₀ = s.1 := by simp [e₀]
      have hbuild : ∀ (b : β) (hb : b = s.1),
          ∃ (s' : (pos : Fin (X b).len) × (d ((X b).label pos)).support),
            (⟨b, s'⟩ : γ) = s := by
        rintro _ rfl; exact ⟨s.2, rfl⟩
      obtain ⟨⟨pos', k'⟩, hs'⟩ := hbuild (e₀ v₀) he₀v
      refine ⟨⟨e₀, v₀, pos', k'⟩, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j = v₀
      · subst hj
        rw [Function.update_self, hrv]
        exact congrArg Sum.inr hs'
      · rw [Function.update_of_ne hj, Function.comp_apply]
        have hnot : j ∉ Finset.univ.filter (fun j => (e j).isRight = true) := by
          rw [hv₀]; simp [hj]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        cases hej : e j with
        | inl i => simp [e₀, hj, hej]
        | inr s' => simp [hej] at hnot
  · intro ⟨e, v₀, pos, k'⟩ _
    have hX : X' ∘ Function.update (Sum.inl ∘ e) v₀ (Sum.inr ⟨e v₀, pos, k'⟩) =
        Function.update (X ∘ e) v₀ (derivWord d (X (e v₀)) pos k') := by
      funext j; by_cases hj : j = v₀ <;> simp [X', hj]
    have hv' : v' ∘ Function.update (Sum.inl ∘ e) v₀ (Sum.inr ⟨e v₀, pos, k'⟩) =
        Function.update (v ∘ e) v₀ (v (e v₀) + 1) := by
      funext j; by_cases hj : j = v₀ <;> simp [v', hj]
    have hc' : c' ∘ Function.update (Sum.inl ∘ e) v₀ (Sum.inr ⟨e v₀, pos, k'⟩) =
        Function.update (base P.parity ∘ (c ∘ e)) v₀
          (wordPrefixSign odd₁ (X (e v₀)).label pos • mark P.parity (c (e v₀))) := by
      funext j; by_cases hj : j = v₀ <;> simp [c', hj]
    rw [heff_congr (h₁ := P.extend.hbar) (h₂ := base P.parity P.hbar) hX hv' hc' rfl,
      effWordBracket_update_smul]

/-- **The differential is a derivation of the brackets**: `D (η g) + d_g (D g) = 0`. -/
theorem JetEmbedding.D_eta_compat (G : PairingData ι₂ H T) (E : JetEmbedding odd₁ G.odd H)
    (hd : 0 < H + T) (hG : G.fields.Compatible)
    (projIn : In G.odd H →ₗ[ℂ] In odd₁ H)
    (hproj_left : ∀ x, projIn (E.inMap x) = x)
    (hproj_refl : ∀ x, reflectIn odd₁ H (projIn x) = projIn (reflectIn G.odd H x))
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    (hannih : E.AnnihilatesEffPair G rfl d)
    (P : Parameters R) (g : G.SpaceAt P (H + T))
    (hg : g.val ∈ LinearMap.range (E.inMap.rTensor R)) :
    let Dl : In G.odd H →ₗ[ℂ] In G.odd H :=
      E.inMap.comp ((OddJetDeriv.ofCoeff d hflip).toIn.comp projIn)
    (Dl.rTensor R) (G.eta hd hG P g).val +
      G.differential hd hG g ((Dl.rTensor R) g.val) = 0 := by
  intro Dl
  let D := OddJetDeriv.ofCoeff d hflip
  obtain ⟨g₁, hg₁⟩ := hg
  have hproj_comp : projIn.comp E.inMap = LinearMap.id := LinearMap.ext hproj_left
  have hg₁_eq : (projIn.rTensor R) g.val = g₁ := by
    rw [← hg₁, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hproj_comp,
      LinearMap.rTensor_id, LinearMap.id_apply]
  have hDl_on_E : ∀ z : In odd₁ H ⊗[ℂ] R,
      (Dl.rTensor R) ((E.inMap.rTensor R) z) =
        (E.inMap.rTensor R) ((D.toIn.rTensor R) z) := by
    intro z
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have hcomp : Dl.comp E.inMap = E.inMap.comp D.toIn := by
      apply LinearMap.ext; intro x
      simp [Dl, D, hproj_left]
    rw [hcomp, LinearMap.rTensor_comp, LinearMap.comp_apply]
  -- Present `g₁` homogeneously as `present₁ X c`
  have hg₁_mem : g₁ ∈ couplings P.parity odd₁ H P.ideal (H + T) := by
    rw [← hg₁_eq]
    have hgp := g.prop
    unfold couplings at hgp ⊢
    rw [Submodule.mem_inf] at hgp ⊢
    constructor
    · obtain ⟨y, hy⟩ := hgp.1
      refine ⟨(projIn.rTensor _) y, ?_⟩
      rw [← hy]; clear hy
      induction y using TensorProduct.inductionOn with
      | tmul a r => simp
      | add x y hx hy => simp [map_add, hx, hy]
    · have hpar := hgp.2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
        LinearMap.id_apply] at hpar ⊢
      have hcomm : ∀ z : In G.odd H ⊗[ℂ] R,
          TensorProduct.map (reflectIn odd₁ H) P.parity.toLinearMap ((projIn.rTensor R) z) =
            (projIn.rTensor R) (TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a r => simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, hproj_refl]
        | add x y hx hy => simp [map_add, hx, hy]
      rw [hcomm, hpar, map_smul]
  obtain ⟨β, _, X, v, c, hp, hc, ht, hpres⟩ :=
    (trivialPairing odd₁ H T).coupling_presentation P.parity P.ideal (H + T) P.invol P.stable hg₁_mem
  have hpres_g : (E.inMap.rTensor R) ((trivialPairing odd₁ H T).present X c) = g.val := by
    rw [hpres, hg₁]
  -- `h := (Dl.rTensor R) g.val` has total parity `H + T + 1`.
  let h : In G.odd H ⊗[ℂ] R := (Dl.rTensor R) g.val
  have hDl_anticomm : ∀ x : In G.odd H, reflectIn G.odd H (Dl x) = -(Dl (reflectIn G.odd H x)) := by
    intro x
    simp only [Dl, LinearMap.comp_apply]
    rw [E.inMap_reflect, D.toIn_reflect, hproj_refl, map_neg]
  have hh_hom : G.homogeneous P (H + T + 1) h := by
    have hpar : TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap g.val =
        (-1 : ℂ) ^ (H + T) • g.val := sub_eq_zero.mp g.prop.2
    have hcomm : ∀ z : In G.odd H ⊗[ℂ] R,
        TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap ((Dl.rTensor R) z) =
          -((Dl.rTensor R) (TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a r =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, hDl_anticomm,
          TensorProduct.neg_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, neg_add]
    change TensorProduct.map (reflectIn G.odd H) P.parity.toLinearMap h =
      (-1 : ℂ) ^ (H + T + 1) • h
    rw [hcomm, hpar, map_smul, pow_succ, mul_neg_one]
    exact (neg_smul _ _).symm
  -- Build presentation of `oddPerturb P g h hh_hom` over `Ext P.parity` indexed by `β ⊕ γ`.
  let γ := (i : β) × (pos : Fin (X i).len) × (d ((X i).label pos)).support
  let X' : β ⊕ γ → JetWord ι₁ H :=
    Sum.elim X (fun s => derivWord d (X s.1) s.2.1 s.2.2)
  let v' : β ⊕ γ → ℕ :=
    Sum.elim v (fun s => v s.1 + 1)
  let c' : β ⊕ γ → Ext P.parity :=
    Sum.elim (base P.parity ∘ c)
      (fun s => wordPrefixSign odd₁ (X s.1).label s.2.1 • mark P.parity (c s.1))
  have hpres_odd :
      (E.inMap.rTensor (Ext P.parity)) ((trivialPairing odd₁ H T).present X' c') =
        (G.oddPerturb P g h hh_hom).val := by
    rw [G.oddPerturb_val P g h hh_hom, G.over_val, ← hpres_g]
    have h_eq : h = (E.inMap.rTensor R) ((D.toIn.rTensor R) ((trivialPairing odd₁ H T).present X c)) := by
      change (Dl.rTensor R) g.val = _
      rw [← hpres_g, hDl_on_E]
    rw [h_eq]
    have hlcomp : ∀ (f : R →ₗ[ℂ] Ext P.parity) (z : In odd₁ H ⊗[ℂ] R),
        f.lTensor (In G.odd H) ((E.inMap.rTensor R) z) =
          (E.inMap.rTensor (Ext P.parity)) (f.lTensor (In odd₁ H) z) := by
      intro f z
      induction z using TensorProduct.inductionOn with
      | tmul a r => simp
      | add x y hx hy => simp [map_add, hx, hy]
    rw [hlcomp, hlcomp, ← map_add]
    congr 1
    rw [PairingData.present, Fintype.sum_sum_type]
    congr 1
    · rw [PairingData.present, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.lTensor_tmul]; rfl
    · rw [PairingData.present, map_sum, map_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      change ∑ s : (pos : Fin (X i).len) × (d ((X i).label pos)).support,
          (trivialPairing odd₁ H T).wordClass (derivWord d (X i) s.1 s.2) ⊗ₜ[ℂ]
            (wordPrefixSign odd₁ (X i).label s.1 • mark P.parity (c i)) =
        D.toIn ((trivialPairing odd₁ H T).wordClass (X i)) ⊗ₜ[ℂ] mark P.parity (c i)
      rw [OddJetDeriv.ofCoeff_toIn_wordClass (T := T) d hflip (X i), TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hp' : ∀ s : β ⊕ γ, (-1 : ℂ) ^ (degree odd₁ (X' s) + v' s) = (-1 : ℂ) ^ (H + T) := by
    rintro (i | ⟨i, pos, k⟩)
    · exact hp i
    · dsimp only [X', v', Sum.elim_inr]
      rw [← add_assoc, pow_succ, pow_add, derivWord_degree_pow d hflip (X i) pos k]
      have := hp i
      rw [pow_add] at this
      linear_combination this
  have hc' : ∀ s : β ⊕ γ, c' s ∈ P.extend.ideal := by
    rintro (i | ⟨i, pos, k⟩)
    · change body P.parity (base P.parity (c i)) ∈ P.ideal
      rw [body_base]; exact hc i
    · change body P.parity (wordPrefixSign odd₁ (X i).label pos • mark P.parity (c i)) ∈ P.ideal
      rw [map_smul, body_mark, smul_zero]; exact zero_mem _
  have ht' : ∀ s : β ⊕ γ, P.extend.parity (c' s) = (-1 : ℂ) ^ v' s • c' s := by
    rintro (i | ⟨i, pos, k⟩)
    · change OddExtension.parity P.parity (base P.parity (c i)) = (-1 : ℂ) ^ v i • base P.parity (c i)
      rw [parity_base, ht i, map_smul]
    · change OddExtension.parity P.parity
          (wordPrefixSign odd₁ (X i).label pos • mark P.parity (c i)) =
        (-1 : ℂ) ^ (v i + 1) • (wordPrefixSign odd₁ (X i).label pos • mark P.parity (c i))
      rw [map_smul]
      have hpm : OddExtension.parity P.parity (mark P.parity (c i)) =
          (-1 : ℂ) ^ (v i + 1) • mark P.parity (c i) := by
        apply ext_pair P.parity
        · rw [body_parity, body_mark, map_zero, map_smul, body_mark, smul_zero]
        · rw [coeff_parity, coeff_mark, ht i, map_smul, coeff_mark, pow_succ, mul_neg_one,
            neg_smul]
      rw [hpm, smul_comm]
  -- Evaluate `G.eta P.extend (oddPerturb)` in two ways.
  have heta_pert := G.eta_oddPerturb hd hG P g h hh_hom
  have heta_eff := E.eta_embedded_eq G hd hG P.extend (G.oddPerturb P g h hh_hom)
    X' v' c' hp' hc' ht' hpres_odd
  have heta_base := E.eta_embedded_eq G hd hG P g X v c hp hc ht hpres_g
  -- Prove `(mark P.parity).lTensor _ ((Dl.rTensor R) (eta g) + G.differential g h) = 0`.
  have hmark_zero :
      (mark P.parity).lTensor (In G.odd H)
        ((Dl.rTensor R) (G.eta hd hG P g).val + G.differential hd hG g h) = 0 := by
    rw [map_add]
    have hdiff : (mark P.parity).lTensor (In G.odd H) (G.differential hd hG g h) =
        (E.inMap.rTensor (Ext P.parity)) (E.effFiniteEta G X' v' c' P.extend.hbar P.extend.bound) -
        (G.over (G.eta hd hG P g)).val := by
      rw [← heta_eff, heta_pert, add_sub_cancel_left]
    rw [hdiff, heta_base, hDl_on_E, G.over_val, heta_base]
    have hlcomp : ∀ (f : R →ₗ[ℂ] Ext P.parity) (z : In odd₁ H ⊗[ℂ] R),
        f.lTensor (In G.odd H) ((E.inMap.rTensor R) z) =
          (E.inMap.rTensor (Ext P.parity)) (f.lTensor (In odd₁ H) z) := by
      intro f z
      induction z using TensorProduct.inductionOn with
      | tmul a r => simp
      | add x y hx hy => simp [map_add, hx, hy]
    rw [hlcomp, hlcomp, ← map_sub, ← map_add]
    suffices hphys :
        (mark P.parity).lTensor (In odd₁ H)
            ((D.toIn.rTensor R) (E.effFiniteEta G X v c P.hbar P.bound)) +
          (E.effFiniteEta G X' v' c' P.extend.hbar P.extend.bound -
            (base P.parity).toLinearMap.lTensor (In odd₁ H)
              (E.effFiniteEta G X v c P.hbar P.bound)) = 0 by
      rw [hphys, map_zero]
    have hextra_zero : ∀ k, P.bound ≤ k + 2 →
        E.effEtaOrder G X' v' c' P.extend.hbar k = 0 := by
      intro k hk
      unfold JetEmbedding.effEtaOrder
      refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun e _ => ?_))
      unfold JetEmbedding.effWordBracket
      refine Finset.sum_eq_zero fun p _ => ?_
      have hcoll0 : collect (degree odd₁ ∘ (X' ∘ e)) (v' ∘ e) (c' ∘ e) Finset.univ = 0 := by
        unfold collect
        suffices hprod0 : ((indices (Finset.univ : Finset (Fin (k + 2)))).map (c' ∘ e)).prod = 0 by
          rw [hprod0, smul_zero]
        have hmul_left_pow : ∀ (m : ℕ) {x y : R}, x ∈ P.ideal → y ∈ P.ideal ^ (m + 1) →
            x * y ∈ P.ideal ^ (m + 2) := by
          intro m
          induction m with
          | zero =>
            intro x y hx hy
            rw [zero_add, Submodule.pow_one] at hy
            rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
            exact Ideal.mul_mem_mul hx hy
          | succ m ihm =>
            intro x y hx hy
            rw [Submodule.pow_succ] at hy ⊢
            refine Submodule.mul_induction_on hy ?_ ?_
            · intro u hu v hv
              rw [← mul_assoc]
              exact Ideal.mul_mem_mul (ihm hx hu) hv
            · intro u v hu hv
              rw [mul_add]
              exact add_mem hu hv
        have hpar_pow : ∀ (m : ℕ) (z : R), z ∈ P.ideal ^ m → P.parity z ∈ P.ideal ^ m := by
          intro m
          induction m with
          | zero => intro z _; simp [Submodule.pow_zero, Ideal.one_eq_top]
          | succ m ihm =>
            intro z hz
            rw [Submodule.pow_succ] at hz ⊢
            refine Submodule.mul_induction_on hz ?_ ?_
            · intro x hx y hy; rw [map_mul]; exact Ideal.mul_mem_mul (ihm x hx) (P.stable y hy)
            · intro x y hx hy; rw [map_add]; exact add_mem hx hy
        have hmem_pow : ∀ (L : List (Fin (k + 2))),
            L ≠ [] →
            body P.parity (L.map (c' ∘ e)).prod ∈ P.ideal ^ L.length ∧
            OddExtension.coeff P.parity (L.map (c' ∘ e)).prod ∈ P.ideal ^ L.length := by
          intro L hne
          induction L with
          | nil => exact (hne rfl).elim
          | cons a L ih =>
            have hca : body P.parity (c' (e a)) ∈ P.ideal ∧
                OddExtension.coeff P.parity (c' (e a)) ∈ P.ideal := by
              cases he' : e a with
              | inl i =>
                simp only [c', Sum.elim_inl, Function.comp_apply, body_base, coeff_base]
                exact ⟨hc i, zero_mem _⟩
              | inr s =>
                simp only [c', Sum.elim_inr, map_smul, body_mark, coeff_mark, smul_zero]
                exact ⟨zero_mem _, by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hc s.1)⟩
            cases L with
            | nil =>
              simpa [Submodule.pow_one] using hca
            | cons b L' =>
              have ih' := ih (List.cons_ne_nil b L')
              simp only [List.length_cons] at ih' ⊢
              rw [List.map_cons, List.prod_cons, body_mul, OddExtension.coeff_mul]
              refine ⟨hmul_left_pow L'.length hca.1 ih'.1,
                add_mem (hmul_left_pow L'.length hca.1 ih'.2)
                  (hmul_left_pow L'.length hca.2 (hpar_pow _ _ ih'.1))⟩
        have hlen : (indices (Finset.univ : Finset (Fin (k + 2)))).length = k + 2 := by
          rw [indices_univ, List.length_ofFn]
        have hne_idx : indices (Finset.univ : Finset (Fin (k + 2))) ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          rw [hlen, List.length_nil] at this
          omega
        have hm := hmem_pow (indices Finset.univ) hne_idx
        rw [hlen] at hm
        have hle : P.ideal ^ (k + 2) ≤ P.ideal ^ P.bound := Ideal.pow_le_pow_right hk
        have hb0 : body P.parity ((indices Finset.univ).map (c' ∘ e)).prod = 0 := by
          have := hle hm.1; rwa [P.nil, Ideal.mem_bot] at this
        have hc0 : OddExtension.coeff P.parity ((indices Finset.univ).map (c' ∘ e)).prod = 0 := by
          have := hle hm.2; rwa [P.nil, Ideal.mem_bot] at this
        exact ext_pair P.parity (by rw [hb0, map_zero]) (by rw [hc0, map_zero])
      rw [hcoll0, mul_zero, TensorProduct.tmul_zero]
    -- Reduce `effFiniteEta` at `P.extend.bound` to `Finset.range (P.bound - 2)`.
    have hfin_cut : E.effFiniteEta G X' v' c' P.extend.hbar P.extend.bound =
        ∑ k ∈ Finset.range (P.bound - 2), E.effEtaOrder G X' v' c' P.extend.hbar k := by
      unfold JetEmbedding.effFiniteEta
      symm
      refine Finset.sum_subset (Finset.range_mono (by change P.bound - 2 ≤ P.bound + 1 - 2; omega)) ?_
      intro k hk hnot
      rw [Finset.mem_range] at hk hnot
      have hge : P.bound ≤ k + 2 := by omega
      exact hextra_zero k hge
    rw [hfin_cut]
    unfold JetEmbedding.effFiniteEta
    simp only [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold JetEmbedding.effEtaOrder
    simp only [map_smul]
    suffices hord :
        (mark P.parity).lTensor (In odd₁ H)
            ((D.toIn.rTensor R) (∑ e : Fin (k + 2) → β, E.effWordBracket G (X ∘ e) (v ∘ e) (c ∘ e) P.hbar)) +
          ((∑ e : Fin (k + 2) → β ⊕ γ, E.effWordBracket G (X' ∘ e) (v' ∘ e) (c' ∘ e) P.extend.hbar) -
            (base P.parity).toLinearMap.lTensor (In odd₁ H)
              (∑ e : Fin (k + 2) → β, E.effWordBracket G (X ∘ e) (v ∘ e) (c ∘ e) P.hbar)) = 0 by
      refine (smul_add_sub _ _ _ _).trans ?_
      rw [hord, smul_zero]
    let inrSet (e : Fin (k + 2) → β ⊕ γ) : Finset (Fin (k + 2)) :=
      Finset.univ.filter fun j => (e j).isRight
    have hsplit_e :
        ∑ e : Fin (k + 2) → β ⊕ γ, E.effWordBracket G (X' ∘ e) (v' ∘ e) (c' ∘ e) P.extend.hbar =
        (∑ e ∈ Finset.univ.filter (fun e => (inrSet e).card = 0),
          E.effWordBracket G (X' ∘ e) (v' ∘ e) (c' ∘ e) P.extend.hbar) +
        (∑ e ∈ Finset.univ.filter (fun e => (inrSet e).card = 1),
          E.effWordBracket G (X' ∘ e) (v' ∘ e) (c' ∘ e) P.extend.hbar) := by
      have hge2 : ∀ e : Fin (k + 2) → β ⊕ γ, 2 ≤ (inrSet e).card →
          E.effWordBracket G (X' ∘ e) (v' ∘ e) (c' ∘ e) P.extend.hbar = 0 := by
        intro e h2
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (inrSet e).card)
        have hiR : (e i).isRight := (Finset.mem_filter.mp hi).2
        have hjR : (e j).isRight := (Finset.mem_filter.mp hj).2
        have hmark_of_right : ∀ q : Fin (k + 2), (e q).isRight →
            ∃ a : R, c' (e q) = mark P.parity a := by
          intro q hq
          cases heq : e q with
          | inl _ => simp [heq] at hq
          | inr s =>
            refine ⟨wordPrefixSign odd₁ (X s.1).label s.2.1 • c s.1, ?_⟩
            simp [c', map_smul]
        unfold JetEmbedding.effWordBracket
        refine Finset.sum_eq_zero fun p _ => ?_
        have hcoll0 : collect (degree odd₁ ∘ (X' ∘ e)) (v' ∘ e) (c' ∘ e) Finset.univ = 0 := by
          unfold collect
          rw [list_prod_two_marks_zero P.parity (indices Finset.univ) (c' ∘ e) i j hij
            ((mem_indices _ _).mpr (Finset.mem_univ i))
            ((mem_indices _ _).mpr (Finset.mem_univ j))
            (indices_nodup _) (hmark_of_right i hiR) (hmark_of_right j hjR), smul_zero]
        rw [hcoll0, mul_zero, TensorProduct.tmul_zero]
      have hunion : (Finset.univ.filter fun e : Fin (k + 2) → β ⊕ γ => (inrSet e).card = 0) ∪
          (Finset.univ.filter fun e : Fin (k + 2) → β ⊕ γ => (inrSet e).card = 1) =
          Finset.univ.filter fun e : Fin (k + 2) → β ⊕ γ => (inrSet e).card < 2 := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro h <;> omega
      have hdisj : Disjoint
          (Finset.univ.filter fun e : Fin (k + 2) → β ⊕ γ => (inrSet e).card = 0)
          (Finset.univ.filter fun e : Fin (k + 2) → β ⊕ γ => (inrSet e).card = 1) := by
        rw [Finset.disjoint_left]; intro e h0 h1
        simp only [Finset.mem_filter] at h0 h1; omega
      rw [← Finset.sum_union hdisj, hunion]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hge2 e hnot
    -- Card = 0 part equals `(base P.parity).lTensor _ (∑ e : Fin (k+2) → β, ...)`.
    have hcard0 :
        ∑ e ∈ Finset.univ.filter (fun e => (inrSet e).card = 0),
          E.effWordBracket G (X' ∘ e) (v' ∘ e) (c' ∘ e) P.extend.hbar =
        (base P.parity).toLinearMap.lTensor (In odd₁ H)
          (∑ e : Fin (k + 2) → β, E.effWordBracket G (X ∘ e) (v ∘ e) (c ∘ e) P.hbar) := by
      rw [map_sum]
      refine Finset.sum_bij (fun e _ => fun j => match e j with | .inl i => i | .inr s => s.1)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ heq
        have h01 : ∀ j, (e₁ j).isLeft := fun j => by
          have h0 := (Finset.mem_filter.mp he₁).2
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
          have hnr := h0 (Finset.mem_univ j)
          cases h1 : e₁ j <;> simp [h1] at hnr ⊢
        have h02 : ∀ j, (e₂ j).isLeft := fun j => by
          have h0 := (Finset.mem_filter.mp he₂).2
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
          have hnr := h0 (Finset.mem_univ j)
          cases h2 : e₂ j <;> simp [h2] at hnr ⊢
        funext j
        have hj := congrFun heq j
        cases h1j : e₁ j <;> cases h2j : e₂ j
        · simp [h1j, h2j] at hj; rw [hj]
        · have := h02 j; simp [h2j] at this
        · have := h01 j; simp [h1j] at this
        · have := h01 j; simp [h1j] at this
      · intro e _
        refine ⟨Sum.inl ∘ e, ?_, by funext j; rfl⟩
        simp [inrSet]
      · intro e he
        have h0 : ∀ j, ∃ i, e j = .inl i := fun j => by
          have hc0 := (Finset.mem_filter.mp he).2
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc0
          have hnr := hc0 (Finset.mem_univ j)
          cases hj : e j with
          | inl i => exact ⟨i, rfl⟩
          | inr s => simp [hj] at hnr
        let e₀ : Fin (k + 2) → β := fun j => match e j with | .inl i => i | .inr s => s.1
        have he_eq : e = Sum.inl ∘ e₀ := by
          funext j
          obtain ⟨i, hi⟩ := h0 j
          simp [e₀, hi]
        rw [he_eq]
        unfold JetEmbedding.effWordBracket
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [LinearMap.lTensor_tmul]
        refine congrArg (_ ⊗ₜ[ℂ] ·) ?_
        change (base P.parity P.hbar) ^ loops (k + 2) p.val.card *
            collect (degree odd₁ ∘ (X ∘ e₀)) (v ∘ e₀) (base P.parity ∘ (c ∘ e₀)) Finset.univ =
          base P.parity (P.hbar ^ loops (k + 2) p.val.card *
            collect (degree odd₁ ∘ (X ∘ e₀)) (v ∘ e₀) (c ∘ e₀) Finset.univ)
        rw [map_mul, map_pow, collect_map]
    have hcard1 := effWordBracket_card_one_sum G E d P X v c k
    rw [hsplit_e, hcard0, add_sub_cancel_left, hcard1, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e _ => ?_
    exact effWordBracket_deriv_cancel G E hd d hflip hannih P (X ∘ e) (v ∘ e) (c ∘ e)
      (fun j => hp (e j)) (fun j => ht (e j))
  -- Recover the desired equation by applying `(OddExtension.coeff P.parity).lTensor _`.
  have hrec := congrArg ((OddExtension.coeff P.parity).lTensor (In G.odd H)) hmark_zero
  simpa only [coeff_mark_tensor, map_zero] using hrec

/-- **The theory with this differential** as a `ShiftedMCSystem`. -/
def JetEmbedding.toShiftedMCSystem (G : PairingData ι₂ H T) (hd : 0 < H + T)
    (hG : G.fields.Compatible) (E : JetEmbedding odd₁ G.odd H)
    (projIn : In G.odd H →ₗ[ℂ] In odd₁ H)
    (hproj_left : ∀ x, projIn (E.inMap x) = x)
    (hproj_refl : ∀ x, reflectIn odd₁ H (projIn x) = projIn (reflectIn G.odd H x))
    (d : ι₁ → ι₁ →₀ MvPolynomial (Fin H) ℂ)
    (hflip : ∀ i j, d i j ≠ 0 → odd₁ j = !odd₁ i)
    (hsq : ∀ x : In odd₁ H,
      (OddJetDeriv.ofCoeff d hflip).toIn ((OddJetDeriv.ofCoeff d hflip).toIn x) = 0)
    (hannih : E.AnnihilatesEffPair G rfl d) :
    ShiftedMCSystem G hd hG where
  subspace := LinearMap.range E.inMap
  reflect_stable := by
    rintro _ ⟨x, rfl⟩
    exact ⟨reflectIn odd₁ H x, (E.inMap_reflect x).symm⟩
  D := E.inMap.comp ((OddJetDeriv.ofCoeff d hflip).toIn.comp projIn)
  D_stable := by
    rintro x _
    exact ⟨(OddJetDeriv.ofCoeff d hflip).toIn (projIn x), rfl⟩
  D_reflect := by
    intro x
    simp only [LinearMap.comp_apply]
    rw [E.inMap_reflect, (OddJetDeriv.ofCoeff d hflip).toIn_reflect, hproj_refl, map_neg]
  D_sq := by
    intro x _
    simp only [LinearMap.comp_apply, hproj_left, hsq, map_zero]
  eta_closed := by
    intro R _ _ P g hg
    have hrange : ∀ z : In G.odd H ⊗[ℂ] R,
        z ∈ LinearMap.range ((LinearMap.range E.inMap).subtype.rTensor R) ↔
          z ∈ LinearMap.range (E.inMap.rTensor R) := by
      intro z
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨((projIn.comp (LinearMap.range E.inMap).subtype).rTensor R) w, ?_⟩
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        exact LinearMap.congr_fun
          (congrArg (LinearMap.rTensor R)
            (LinearMap.ext fun ⟨_, ⟨y, rfl⟩⟩ => by simp [hproj_left])) w
      · rintro ⟨w, rfl⟩
        refine ⟨((E.inMap.rangeRestrict).rTensor R) w, ?_⟩
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        rfl
    exact (hrange _).mpr (E.eta_mem_range G hd hG projIn hproj_left hproj_refl P g ((hrange _).mp hg))
  D_eta_compat := by
    intro R _ _ P g hg
    have hg' : g.val ∈ LinearMap.range (E.inMap.rTensor R) := by
      obtain ⟨w, hw⟩ := hg
      refine ⟨((projIn.comp (LinearMap.range E.inMap).subtype).rTensor R) w, ?_⟩
      rw [← hw, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      exact LinearMap.congr_fun
        (congrArg (LinearMap.rTensor R)
          (LinearMap.ext fun ⟨_, ⟨y, rfl⟩⟩ => by simp [hproj_left])) w
    exact E.D_eta_compat G hd hG projIn hproj_left hproj_refl d hflip hannih P g hg'

end AnnihilationAndCompat

end HTProof.Pairing
end

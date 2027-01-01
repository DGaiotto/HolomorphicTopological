module

public import BCOV.DiskCoupling
public import BCOV.OpenProjection
public import BCOV.SquareGraph

/-!
# The anomaly of the annulus

Let `S` be the sum of the Chern–Simons action and of `lam` times the couplings of one closed field to the disk. It solves the master
equation at the order zero in `ħ = u²` (`bcov_etaTot_disk1Action3_mod_u2`). At the first order in `ħ` the part without closed fields of the
left side consists of two terms: the loop with four Chern–Simons vertices, and two disks with the exchange of a closed field. Both are
multiples of the same functional of the annulus (`bcov_etaTot_disk1Action3_openProj`):

  `(lam² - 6 w) • closedTreeAnnulusExchange (glSuper K) ⊗ ε⁴ u²`,

where `w` is the weight of the square graph. So they cancel for `lam² = 6 w` (`criticalCouplingSq`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Operator.JetWord
  HTProof.Pairing.Koszul HTProof.Graph MvPolynomial TensorProduct

open scoped Classical

/-! ### The action and the first order -/

section AnnulusAnomaly

variable (A : TracedSuperAlg)

/-- The reduction `ℂ[ε, u] / (ε^B, u³) → ℂ[ε, u] / (ε^B, u²)`. -/
def openClosedQuot32 (B_eps : ℕ) :
    OpenClosedRing B_eps 3 →ₐ[ℂ] OpenClosedRing B_eps 2 :=
  quotFactor (openClosedIdeal_le_succ B_eps 2)

/-- The sum of the couplings of one closed field to the disk, with their powers of `ε` and `u`. -/
def disk1FullPhys3 (B_eps : ℕ) : In (bcovOdd A) 3 ⊗[ℂ] OpenClosedRing B_eps 3 :=
  let R := OpenClosedRing B_eps 3
  let ε : R := Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 0)
  let u : R := Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 1)
  ∑ r : Fin 4, ∑ k ∈ Finset.range B_eps,
    disk1Term A r k ⊗ₜ[ℂ] (ε ^ (2 * k + r.val + 1) * u)

theorem disk1FullPhys3_mem_u_couplings (B_eps : ℕ) (lam : ℂ) :
    lam • disk1FullPhys3 A B_eps ∈
      couplings (AlgHom.id ℂ (OpenClosedRing B_eps 3)) (bcovOdd A) 3
        (Ideal.span {Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 1)}) (3 + 0) := by
  let R := OpenClosedRing B_eps 3
  let ε : R := Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 0)
  let u : R := Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 1)
  refine Submodule.smul_mem _ lam (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun k _ => ?_)
  rw [couplings, Submodule.mem_inf]
  constructor
  · have hmem : ε ^ (2 * k + r.val + 1) * u ∈ Ideal.span {u} :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    exact ⟨disk1Term A r k ⊗ₜ[ℂ] ⟨ε ^ (2 * k + r.val + 1) * u, hmem⟩, rfl⟩
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
      LinearMap.id_apply, TensorProduct.map_tmul, reflectIn_disk1Term, AlgHom.toLinearMap_apply,
      AlgHom.id_apply, TensorProduct.neg_tmul]
    norm_num

/-- **The classical action**: the Chern–Simons action and `lam` times the couplings of one closed field to the disk, with coefficients in
`ℂ[ε, u] / (ε^B, u³)`. -/
def disk1Action3 (B_eps : ℕ) (lam : ℂ) :
    (doubledPairing A).SpaceAt (openClosedParameters B_eps 3) (3 + 0) :=
  let R := OpenClosedRing B_eps 3
  let ε : R := Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 0)
  let u : R := Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 1)
  ⟨((bcovEmb A).inMap.rTensor R) (hcsIn A ⊗ₜ[ℂ] ε + lam • disk1FullPhys3 A B_eps), by
    have hcs_mem : hcsIn A ⊗ₜ[ℂ] ε ∈
        couplings (openClosedParameters B_eps 3).parity (bcovOdd A) 3
          (openClosedParameters B_eps 3).ideal (3 + 0) := by
      rw [couplings, Submodule.mem_inf]
      constructor
      · have hε_mem : ε ∈ (openClosedParameters B_eps 3).ideal :=
          Ideal.mem_map_of_mem _ (X_mem_augIdeal (Fin 2) 0)
        exact ⟨hcsIn A ⊗ₜ[ℂ] ⟨ε, hε_mem⟩, rfl⟩
      · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
          LinearMap.id_apply, TensorProduct.map_tmul, reflectIn_hcsIn, AlgHom.toLinearMap_apply]
        change (-hcsIn A) ⊗ₜ[ℂ] ε = ((-1 : ℂ) ^ 3) • (hcsIn A ⊗ₜ[ℂ] ε)
        rw [TensorProduct.neg_tmul]; norm_num
    have hd_mem : lam • disk1FullPhys3 A B_eps ∈
        couplings (openClosedParameters B_eps 3).parity (bcovOdd A) 3
          (openClosedParameters B_eps 3).ideal (3 + 0) := by
      have h0 := disk1FullPhys3_mem_u_couplings A B_eps lam
      rw [couplings, Submodule.mem_inf] at h0 ⊢
      refine ⟨?_, h0.2⟩
      have hu_mem : u ∈ (openClosedParameters B_eps 3).ideal :=
        Ideal.mem_map_of_mem _ (X_mem_augIdeal (Fin 2) 1)
      have hle : Ideal.span {u} ≤ (openClosedParameters B_eps 3).ideal :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
      obtain ⟨y, hy⟩ := h0.1
      rw [← hy]; clear hy
      induction y using TensorProduct.inductionOn with
      | tmul a r => exact ⟨a ⊗ₜ[ℂ] ⟨r.val, hle r.prop⟩, rfl⟩
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    exact (bcovEmb A).inMap_mem_couplings (openClosedParameters B_eps 3)
      (Submodule.add_mem _ hcs_mem hd_mem)⟩

theorem openClosedQuot32_ideal (B_eps : ℕ) :
    ∀ r ∈ (openClosedParameters B_eps 3).ideal,
      openClosedQuot32 B_eps r ∈ (openClosedParameters B_eps 2).ideal := by
  intro r hr
  have hmem : r ∈ Ideal.map (Ideal.Quotient.mk (openClosedIdeal B_eps 3)) (augIdeal (Fin 2)) := hr
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy)
    (fun c x _ hx => by rw [Algebra.smul_def, map_mul]; exact Ideal.mul_mem_left _ _ hx) hmem
  rintro _ ⟨p, hp, rfl⟩
  have hq : openClosedQuot32 B_eps (Ideal.Quotient.mk (openClosedIdeal B_eps 3) p) =
      Ideal.Quotient.mk (openClosedIdeal B_eps 2) p := rfl
  rw [hq]
  exact Ideal.mem_map_of_mem _ hp

theorem openClosedQuot32_hbar (B_eps : ℕ) :
    openClosedQuot32 B_eps (openClosedParameters B_eps 3).hbar =
      (openClosedParameters B_eps 2).hbar := rfl

/-- **The classical master equation**: modulo `u²` the classical action solves the master equation for every `lam`. -/
theorem bcov_etaTot_disk1Action3_mod_u2 (B_eps : ℕ) (lam : ℂ) :
    (doubledPairing A).mapCoupling
      (openClosedParameters B_eps 3) (openClosedParameters B_eps 2)
      (openClosedQuot32 B_eps) (openClosedQuot32_ideal B_eps) (fun _ => rfl)
      ((bcovMCSystem A).etaTot (openClosedParameters B_eps 3) (disk1Action3 A B_eps lam)) = 0 := by
  rw [bcov_etaTot_natural A (openClosedParameters B_eps 3) (openClosedParameters B_eps 2)
    (openClosedQuot32 B_eps) (openClosedQuot32_ideal B_eps) (fun _ => rfl)
    (openClosedQuot32_hbar B_eps)]
  have hmap : (doubledPairing A).mapCoupling
      (openClosedParameters B_eps 3) (openClosedParameters B_eps 2)
      (openClosedQuot32 B_eps) (openClosedQuot32_ideal B_eps) (fun _ => rfl)
      (disk1Action3 A B_eps lam) = disk1FullAction A B_eps lam := by
    apply Subtype.ext
    change ((openClosedQuot32 B_eps).toLinearMap.lTensor _)
        (((bcovEmb A).inMap.rTensor (OpenClosedRing B_eps 3))
          (hcsIn A ⊗ₜ[ℂ] Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 0) +
            lam • disk1FullPhys3 A B_eps)) =
      ((bcovEmb A).inMap.rTensor (OpenClosedRing B_eps 2))
        (hcsIn A ⊗ₜ[ℂ] Ideal.Quotient.mk (openClosedIdeal B_eps 2) (MvPolynomial.X 0) +
          lam • disk1FullPhys A B_eps)
    unfold disk1FullPhys3 disk1FullPhys
    simp only [map_add, map_smul, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, map_mul, map_pow]
    rfl
  rw [hmap]
  exact disk1Full_satisfies_CME A B_eps lam

/-! ### Brackets with coefficients in `ℂ[ε, u] / (ε^B, u³)` -/

private theorem collect_zero_parity {R : Type} [CommRing R] [Algebra ℂ R]
    {m : ℕ} (f : Fin m → ℕ) (r : Fin m → R) :
    Koszul.collect f (fun _ => 0) r Finset.univ = ∏ i : Fin m, r i := by
  unfold Koszul.collect
  have hkp : koszulPairs (fun (_ : Fin m) (j : Fin m) => interchange 0 (f j))
      (Koszul.indices (Finset.univ : Finset (Fin m))) = 1 := by
    have h1 : ∀ (L : List (Fin m)),
        koszulPairs (fun (_ : Fin m) (j : Fin m) => interchange 0 (f j)) L = 1 := by
      intro L
      induction L with
      | nil => rfl
      | cons a l ih =>
        rw [koszulPairs, ih, mul_one]
        have hp : ∀ (l' : List (Fin m)), (l'.map fun j => interchange 0 (f j)).prod = 1 := by
          intro l'
          induction l' with
          | nil => rfl
          | cons b l'' ih' => simp [interchange]
        exact hp l
    exact h1 _
  rw [hkp, one_smul, Koszul.indices_univ, List.map_ofFn]
  have hof : ∀ {k : ℕ} (g : Fin k → R), (List.ofFn g).prod = ∏ i : Fin k, g i := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih => intro g; rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]
  exact hof (fun i => r i)

private theorem openClosed3_u_pow_three (B_eps : ℕ) :
    (Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) ^ 3 = 0 := by
  have hmem : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ 3 ∈ openClosedIdeal B_eps 3 :=
    Ideal.subset_span (by simp)
  simpa using (Ideal.Quotient.eq_zero_iff_mem).mpr hmem

private theorem openClosed3_hbar_pow_ge_two (B_eps : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    ((openClosedParameters B_eps 3).hbar) ^ L = 0 := by
  let u : OpenClosedRing B_eps 3 := Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 1)
  have hhb : (openClosedParameters B_eps 3).hbar = u ^ 2 := by
    change Ideal.Quotient.mk (openClosedIdeal B_eps 3) ((MvPolynomial.X 1) ^ 2) = u ^ 2
    rw [map_pow]
  rw [hhb, ← pow_mul]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ 2 * L by omega)
  rw [hd, pow_add, openClosed3_u_pow_three, zero_mul]

private theorem openClosed3_hbar_mul_u (B_eps : ℕ) {r : OpenClosedRing B_eps 3}
    (hr : r ∈ Ideal.span {Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 1)}) :
    (openClosedParameters B_eps 3).hbar * r = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hr
  let u : OpenClosedRing B_eps 3 := Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 1)
  have hhb : (openClosedParameters B_eps 3).hbar = u ^ 2 := by
    change Ideal.Quotient.mk (openClosedIdeal B_eps 3) ((MvPolynomial.X 1) ^ 2) = u ^ 2
    rw [map_pow]
  rw [hhb, ← mul_assoc, ← pow_succ, openClosed3_u_pow_three, zero_mul]

private theorem effWordBracket_openClosed3_zero (B_eps : ℕ)
    (x : Fin 2 → JetWord (BCOVField A) 3) (r : Fin 2 → OpenClosedRing B_eps 3) :
    (bcovEmb A).effWordBracket (doubledPairing A) x (fun _ => 0) r
        (openClosedParameters B_eps 3).hbar =
      (bcovEmb A).effBinaryContraction (doubledPairing A) (x 0) (x 1) ⊗ₜ[ℂ] (r 0 * r 1) := by
  have hzero : (bcovEmb A).effWordBracket (doubledPairing A) x (fun _ => 0) r
      (openClosedParameters B_eps 3).hbar =
      (bcovEmb A).effWordBracket (doubledPairing A) x (fun _ => 0) r 0 := by
    unfold JetEmbedding.effWordBracket
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hok : p.val.Nonempty ∧ (graph p).Laman 3 0 ∧ (unused p).Nonempty
    · have hconn : (graph p).Connected := hok.2.1.connected bcov_dim_pos (Finset.card_pos.mpr hok.1)
      have hloop0 : loops 2 p.val.card = 0 := by
        have hvert := (graph p).laman_vertex_eq_of_connected bcov_dim_pos hconn hok.2.1.1
        change 1 = 1 + (3 + 0 - 1) * loops 2 p.val.card at hvert
        omega
      rw [hloop0, pow_zero, pow_zero]
    · unfold JetEmbedding.effOutputPoly
      rw [ite_eq_right hok, map_zero, map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
  rw [hzero, (bcovEmb A).effWordBracket_binary_classical (doubledPairing A) bcov_dim_pos,
    collect_zero_parity, Fin.prod_univ_two]

private theorem effWordBracket_openClosed3_two (B_eps : ℕ)
    (x : Fin 4 → JetWord (BCOVField A) 3) (r : Fin 4 → OpenClosedRing B_eps 3) :
    (bcovEmb A).effWordBracket (doubledPairing A) x (fun _ => 0) r
        (openClosedParameters B_eps 3).hbar =
      (∑ p : Matching (JetWord.owner x) with loops 4 p.val.card = 1,
        (trivialPairing (bcovOdd A) 3 0).realizeClass (labels x ∘ freeLabel p)
          (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A) (labels x) p
            (tensorJets (jets x))))) ⊗ₜ[ℂ]
        ((openClosedParameters B_eps 3).hbar * (r 0 * r 1 * r 2 * r 3)) := by
  unfold JetEmbedding.effWordBracket
  rw [collect_zero_parity, Fin.prod_univ_four, TensorProduct.sum_tmul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hl : loops 4 p.val.card = 1
  · rw [ite_eq_left hl]
    change _ ⊗ₜ[ℂ] ((openClosedParameters B_eps 3).hbar ^ loops 4 p.val.card * _) = _
    rw [hl, pow_one]
  · rw [ite_eq_right hl]
    by_cases hl0 : loops 4 p.val.card = 0
    · have hnot : ¬(p.val.Nonempty ∧ (graph p).Laman 3 0 ∧ (unused p).Nonempty) := by
        intro hok
        have hconn := hok.2.1.connected bcov_dim_pos (Finset.card_pos.mpr hok.1)
        have h1 := (laman_tree (graph p) bcov_dim_pos hconn hok.2.1 hl0).1
        omega
      unfold JetEmbedding.effOutputPoly
      rw [ite_eq_right hnot, map_zero, map_zero, TensorProduct.zero_tmul]
    · have hge : 2 ≤ loops 4 p.val.card := by omega
      change _ ⊗ₜ[ℂ] ((openClosedParameters B_eps 3).hbar ^ loops 4 p.val.card * _) = 0
      rw [openClosed3_hbar_pow_ge_two B_eps hge, zero_mul, TensorProduct.tmul_zero]

private theorem effWordBracket_openClosed3_other (B_eps : ℕ) {k : ℕ}
    (hk0 : k ≠ 0) (hk2 : k ≠ 2)
    (x : Fin (k + 2) → JetWord (BCOVField A) 3) (r : Fin (k + 2) → OpenClosedRing B_eps 3) :
    (bcovEmb A).effWordBracket (doubledPairing A) x (fun _ => 0) r
        (openClosedParameters B_eps 3).hbar = 0 := by
  unfold JetEmbedding.effWordBracket
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hok : p.val.Nonempty ∧ (graph p).Laman 3 0 ∧ (unused p).Nonempty
  · have hconn := hok.2.1.connected bcov_dim_pos (Finset.card_pos.mpr hok.1)
    have hvert := (graph p).laman_vertex_eq_of_connected bcov_dim_pos hconn hok.2.1.1
    change k + 1 = 1 + (3 + 0 - 1) * loops (k + 2) p.val.card at hvert
    have hge : 2 ≤ loops (k + 2) p.val.card := by omega
    rw [openClosed3_hbar_pow_ge_two B_eps hge, zero_mul, TensorProduct.tmul_zero]
  · unfold JetEmbedding.effOutputPoly
    rw [ite_eq_right hok, map_zero, map_zero, TensorProduct.zero_tmul]

/-! ### Words with closed fields which have no propagator -/

theorem bcov_effPair_closed_zero_eq_zero_of_card (I J : Finset (Fin 3))
    (hcard : I.card + J.card ≠ 2) :
    (bcovEmb A).effPair (doubledPairing A) rfl (.closed I 0) (.closed J 0) = 0 := by
  change (bcovEmbedding A).effPair (doubledPairing A) rfl (.closed I 0) (.closed J 0) = 0
  rw [bcov_effPair_closed_zero A I J, neg_eq_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : a ∈ J
  · simp [insertSign, ha]
  · have hsh : shuffleSign I (insert a J) = 0 := by
      unfold shuffleSign
      have hne : I.card + (insert a J).card ≠ 3 := by
        rw [Finset.card_insert_of_notMem ha]; omega
      have hnot : ¬(Disjoint I (insert a J) ∧ I ∪ insert a J = Finset.univ) := by
        intro ⟨hd, hu⟩
        have hc := Finset.card_union_of_disjoint hd
        rw [hu, Finset.card_univ, Fintype.card_fin] at hc
        omega
      rw [ite_eq_right hnot]
    simp [hsh]

private theorem closedChannelContraction_oneClosed_zero_of_card
    (y₀ y₁ : JetWord (BCOVField A) 3) (I J : Finset (Fin 3))
    (h0c : y₀.label ⟨0, y₀.pos⟩ = .closed I 0)
    (h0o : ∀ r : Fin y₀.len, r ≠ ⟨0, y₀.pos⟩ → isClosedField A (y₀.label r) = false)
    (h1c : y₁.label ⟨0, y₁.pos⟩ = .closed J 0)
    (h1o : ∀ r : Fin y₁.len, r ≠ ⟨0, y₁.pos⟩ → isClosedField A (y₁.label r) = false)
    (hcard : I.card + J.card ≠ 2) :
    closedChannelContraction A y₀ y₁ = 0 := by
  unfold closedChannelContraction
  split_ifs with hlen
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hc
    · have hi : i = ⟨0, y₀.pos⟩ := by
        by_contra hne; have := h0o i hne; rw [this] at hc; exact Bool.false_ne_true hc.1
      have hj : j = ⟨0, y₁.pos⟩ := by
        by_contra hne; have := h1o j hne; rw [this] at hc; exact Bool.false_ne_true hc.2
      subst hi; subst hj
      rw [h0c, h1c, bcov_effPair_closed_zero_eq_zero_of_card A I J hcard, zero_mul, map_zero,
        zero_mul, map_zero, LinearMap.zero_apply, zero_mul, map_zero, smul_zero]
    · rfl
  · rfl

private theorem disk20Word_degree_odd (p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index)
    (hp : pairSign p.1 p.2.1 ≠ 0) (hc : A.cubic p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≠ 0) :
    (-1 : ℂ) ^ degree (bcovOdd A) (disk20Word A p) = -1 := by
  have hcard : ({p.1, p.2.1} : Finset (Fin 3)).card = 2 := card_pair_of_pairSign_ne_zero hp
  have heven : bcovOdd A (.closed {p.1, p.2.1} 0) = false := by
    simp [bcovOdd, hcard]
  have hdeg : degree (bcovOdd A) (disk20Word A p) =
      degree (bcovOdd A) (hcsWord A (p.2.2.1, p.2.2.2.1, p.2.2.2.2)) := by
    unfold degree oddPlaces
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_three]
    change (if bcovOdd A (.closed {p.1, p.2.1} 0) = true then 1 else 0) +
        (if bcovOdd A (.openF p.2.2.1) = true then 1 else 0) +
        (if bcovOdd A (.openF p.2.2.2.1) = true then 1 else 0) +
        (if bcovOdd A (.openF p.2.2.2.2) = true then 1 else 0) =
      (if bcovOdd A (.openF p.2.2.1) = true then 1 else 0) +
        (if bcovOdd A (.openF p.2.2.2.1) = true then 1 else 0) +
        (if bcovOdd A (.openF p.2.2.2.2) = true then 1 else 0)
    simp [heven]
  rw [hdeg]
  exact hcsWord_degree_odd A hc

private def IsDeadClosedIn (z : In (bcovOdd A) 3) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (Y : β → JetWord (BCOVField A) 3) (α : β → ℂ),
    (∀ i, isDeadClosed A ((Y i).label ⟨0, (Y i).pos⟩) = true) ∧
    (∀ i, (-1 : ℂ) ^ degree (bcovOdd A) (Y i) = -1) ∧
    z = ∑ i : β, α i • (trivialPairing (bcovOdd A) 3 0).wordClass (Y i)

private theorem isDeadClosedIn_zero : IsDeadClosedIn A 0 :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, by simp⟩

private theorem isDeadClosedIn_smul (c : ℂ) {z : In (bcovOdd A) 3} (hz : IsDeadClosedIn A z) :
    IsDeadClosedIn A (c • z) := by
  obtain ⟨β, hβ, Y, α, hd, ho, rfl⟩ := hz
  exact ⟨β, hβ, Y, fun i => c * α i, hd, ho, by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]⟩

private theorem isDeadClosedIn_add {z₁ z₂ : In (bcovOdd A) 3}
    (h1 : IsDeadClosedIn A z₁) (h2 : IsDeadClosedIn A z₂) : IsDeadClosedIn A (z₁ + z₂) := by
  obtain ⟨β₁, _, Y₁, α₁, hd₁, ho₁, rfl⟩ := h1
  obtain ⟨β₂, _, Y₂, α₂, hd₂, ho₂, rfl⟩ := h2
  refine ⟨β₁ ⊕ β₂, inferInstance, Sum.elim Y₁ Y₂, Sum.elim α₁ α₂, ?_, ?_, ?_⟩
  · intro i; rcases i with i | i; exacts [hd₁ i, hd₂ i]
  · intro i; rcases i with i | i; exacts [ho₁ i, ho₂ i]
  · rw [Fintype.sum_sum_type]; rfl

private theorem isDeadClosedIn_sum {ι : Type*} (s : Finset ι) (f : ι → In (bcovOdd A) 3)
    (hf : ∀ i ∈ s, IsDeadClosedIn A (f i)) : IsDeadClosedIn A (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isDeadClosedIn_zero A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDeadClosedIn_add A (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem isDeadClosedIn_of_closedHead (I : Finset (Fin 3)) (k : ℕ)
    (hdead : isDeadClosed A (.closed I k) = true) (x : Alg (bcovOdd A) 3)
    (hodd : reflectFields (bcovOdd A) 3 (closedJet A I k * x) = -(closedJet A I k * x)) :
    IsDeadClosedIn A (algToIn (bcovOdd A) 3 (closedJet A I k * x)) := by
  obtain ⟨β, hβ, Y, α, hlab, ho, heq⟩ := exists_closedHead_word_presentation A I k x hodd
  exact ⟨β, hβ, Y, α, fun i => by rw [hlab i]; exact hdead, ho, heq⟩

private theorem isDeadClosedIn_disk1R0_succ (k : ℕ) : IsDeadClosedIn A (disk1R0 A (k + 1)) := by
  unfold disk1R0
  refine isDeadClosedIn_smul A _ (isDeadClosedIn_of_closedHead A ∅ (k + 1) (by simp [isDeadClosed]) _ ?_)
  rw [map_mul, reflect_closedJet, Finset.card_empty, pow_zero, one_smul,
    matStr_reflect A (matPow_homog_even A (k + 1))]
  simp

private theorem isDeadClosedIn_disk1R1_succ (k : ℕ) : IsDeadClosedIn A (disk1R1 A (k + 1)) := by
  unfold disk1R1
  refine isDeadClosedIn_smul A _ (isDeadClosedIn_sum A _ _ fun a _ =>
    isDeadClosedIn_of_closedHead A {a} (k + 1) (by simp [isDeadClosed]) _ ?_)
  have hhom : MatHomog A false (matPowMul A (2 * (k + 1) + 1) (derivA A a)) := by
    simpa using matPowMul_homog_odd A (derivA_homog A a) (k + 1)
  rw [map_mul, reflect_closedJet, Finset.card_singleton, pow_one, neg_one_smul, matStr_reflect A hhom]
  simp

private theorem isDeadClosedIn_disk1R2_succ (k : ℕ) : IsDeadClosedIn A (disk1R2 A (k + 1)) := by
  unfold disk1R2
  refine isDeadClosedIn_smul A _ (isDeadClosedIn_sum A _ _ fun s _ =>
    isDeadClosedIn_smul A _ (isDeadClosedIn_sum A _ _ fun a _ =>
      isDeadClosedIn_sum A _ _ fun b _ => ?_))
  by_cases hab : pairSign a b = 0
  · rw [hab, zero_smul]; exact isDeadClosedIn_zero A
  · refine isDeadClosedIn_smul A _ (isDeadClosedIn_of_closedHead A {a, b} (k + 1)
      (by simp [isDeadClosed]) _ ?_)
    have hcard := card_pair_of_pairSign_ne_zero hab
    have h1 := matPowMul_homog_even A (derivA_homog A b) s.val
    have h2 : MatHomog A false (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b))) := by
      simpa using matMul_homog A (derivA_homog A a) h1
    have h3 : MatHomog A true (matPowMul A (2 * (k + 1 - s.val) + 1)
        (matMul A (derivA A a) (matPowMul A (2 * s.val) (derivA A b)))) := by
      simpa using matPowMul_homog_odd A h2 (k + 1 - s.val)
    rw [map_mul, reflect_closedJet, hcard, matStr_reflect A h3]
    simp

private theorem isDeadClosedIn_disk1R3 (k : ℕ) : IsDeadClosedIn A (disk1R3 A k) := by
  unfold disk1R3
  refine isDeadClosedIn_smul A _ (isDeadClosedIn_sum A _ _ fun p _ =>
    isDeadClosedIn_smul A _ (isDeadClosedIn_sum A _ _ fun a _ =>
      isDeadClosedIn_sum A _ _ fun b _ =>
        isDeadClosedIn_sum A _ _ fun c _ =>
          isDeadClosedIn_smul A _ (isDeadClosedIn_of_closedHead A Finset.univ k
            (by simp [isDeadClosed]) _ ?_)))
  have h1 : MatHomog A false (matPowMul A (2 * p.val.2.2.val + 1) (derivA A c)) := by
    simpa using matPowMul_homog_odd A (derivA_homog A c) p.val.2.2.val
  have h2 : MatHomog A true (matMul A (derivA A b) (matPowMul A (2 * p.val.2.2.val + 1) (derivA A c))) := by
    simpa using matMul_homog A (derivA_homog A b) h1
  have h3 := matPowMul_homog_even A h2 p.val.2.1.val
  have h4 : MatHomog A false (matMul A (derivA A a)
      (matPowMul A (2 * p.val.2.1.val)
        (matMul A (derivA A b) (matPowMul A (2 * p.val.2.2.val + 1) (derivA A c))))) := by
    simpa using matMul_homog A (derivA_homog A a) h3
  have h5 := matPowMul_homog_even A h4 p.val.1.val
  rw [map_mul, reflect_closedJet, Finset.card_univ, Fintype.card_fin, matStr_reflect A h5]
  simp only [show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_smul, Bool.false_eq_true, ↓reduceIte,
    one_smul, neg_mul]

private theorem isDeadClosedIn_disk1Term_succ (r : Fin 4) (k : ℕ) :
    IsDeadClosedIn A (disk1Term A r (k + 1)) := by
  fin_cases r
  · exact isDeadClosedIn_disk1R0_succ A k
  · exact isDeadClosedIn_disk1R1_succ A k
  · exact isDeadClosedIn_disk1R2_succ A k
  · exact isDeadClosedIn_disk1R3 A (k + 1)

private def IsDeadClosedTensor {R : Type} [CommRing R] [Algebra ℂ R]
    (J : Ideal R) (z : In (bcovOdd A) 3 ⊗[ℂ] R) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (Y : β → JetWord (BCOVField A) 3) (c : β → R),
    (∀ i, isDeadClosed A ((Y i).label ⟨0, (Y i).pos⟩) = true) ∧
    (∀ i, (-1 : ℂ) ^ degree (bcovOdd A) (Y i) = -1) ∧
    (∀ i, c i ∈ J) ∧
    z = ∑ i : β, (trivialPairing (bcovOdd A) 3 0).wordClass (Y i) ⊗ₜ[ℂ] c i

private theorem isDeadClosedTensor_zero {R : Type} [CommRing R] [Algebra ℂ R] (J : Ideal R) :
    IsDeadClosedTensor A J 0 :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    by simp⟩

private theorem isDeadClosedTensor_add {R : Type} [CommRing R] [Algebra ℂ R] {J : Ideal R}
    {z₁ z₂ : In (bcovOdd A) 3 ⊗[ℂ] R}
    (h1 : IsDeadClosedTensor A J z₁) (h2 : IsDeadClosedTensor A J z₂) :
    IsDeadClosedTensor A J (z₁ + z₂) := by
  obtain ⟨β₁, _, Y₁, c₁, hd₁, ho₁, hm₁, rfl⟩ := h1
  obtain ⟨β₂, _, Y₂, c₂, hd₂, ho₂, hm₂, rfl⟩ := h2
  refine ⟨β₁ ⊕ β₂, inferInstance, Sum.elim Y₁ Y₂, Sum.elim c₁ c₂, ?_, ?_, ?_, ?_⟩
  · intro i; rcases i with i | i; exacts [hd₁ i, hd₂ i]
  · intro i; rcases i with i | i; exacts [ho₁ i, ho₂ i]
  · intro i; rcases i with i | i; exacts [hm₁ i, hm₂ i]
  · rw [Fintype.sum_sum_type]; rfl

private theorem isDeadClosedTensor_sum {R : Type} [CommRing R] [Algebra ℂ R] {J : Ideal R}
    {ι : Type*} (s : Finset ι) (f : ι → In (bcovOdd A) 3 ⊗[ℂ] R)
    (hf : ∀ i ∈ s, IsDeadClosedTensor A J (f i)) :
    IsDeadClosedTensor A J (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isDeadClosedTensor_zero A J
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDeadClosedTensor_add A (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem isDeadClosedTensor_tmul {R : Type} [CommRing R] [Algebra ℂ R] {J : Ideal R}
    {z : In (bcovOdd A) 3} (hz : IsDeadClosedIn A z) {r : R} (hr : r ∈ J) :
    IsDeadClosedTensor A J (z ⊗ₜ[ℂ] r) := by
  obtain ⟨β, hβ, Y, α, hd, ho, rfl⟩ := hz
  refine ⟨β, hβ, Y, fun i => α i • r, hd, ho, fun i => ?_, ?_⟩
  · dsimp only; rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hr
  · rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => TensorProduct.smul_tmul _ _ _

/-- Setting the closed fields to zero commutes with the parity of fields. -/
theorem openProjAlg_reflect (x : Alg (bcovOdd A) 3) :
    openProjAlg A (reflectFields (bcovOdd A) 3 x) =
      reflectFields (bcovOdd A) 3 (openProjAlg A x) := by
  induction x using Operator.induction (bcovOdd A) with
  | c c => simp
  | j i p =>
    cases i with
    | closed I k => simp [reflect_jet]
    | openF a => simp [reflect_jet]
  | add x y hx hy => simp [map_add, hx, hy]
  | mul x y hx hy => simp [map_mul, hx, hy]

private theorem openProjAlg_matMul_open (X Y : MatAlg A)
    (hX : ∀ a, openProjAlg A (X a) = X a) (hY : ∀ a, openProjAlg A (Y a) = Y a) (a : A.Index) :
    openProjAlg A (matMul A X Y a) = matMul A X Y a := by
  unfold matMul
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, map_mul (openProjAlg A), hY c]
  congr 2
  unfold matAct
  split_ifs
  · rw [openProjAlg_reflect, hX b]
  · exact hX b

private theorem openProjAlg_matSuperAd_open (K : ℕ) (p : Bool)
    (X Y : MatAlg (TracedSuperAlg.glSuper K))
    (hX : ∀ a, openProjAlg (TracedSuperAlg.glSuper K) (X a) = X a)
    (hY : ∀ a, openProjAlg (TracedSuperAlg.glSuper K) (Y a) = Y a)
    (a : (TracedSuperAlg.glSuper K).Index) :
    openProjAlg (TracedSuperAlg.glSuper K) (matSuperAd K p X Y a) = matSuperAd K p X Y a := by
  unfold matSuperAd
  rw [map_sub, map_smul, openProjAlg_matMul_open _ X Y hX hY a,
    openProjAlg_matMul_open _ Y X hY hX a]

private theorem openProjIn_openOneLoop4GonAnomaly (K : ℕ) :
    openProjIn (TracedSuperAlg.glSuper K) (openOneLoop4GonAnomaly K) =
      openOneLoop4GonAnomaly K := by
  let A := TracedSuperAlg.glSuper K
  have hF : ∀ a : A.Index, openProjAlg A (fieldA A a) = fieldA A a :=
    fun a => openProjAlg_jet_open A a 0
  have hD : ∀ (i : Fin 3) (a : A.Index), openProjAlg A (derivA A i a) = derivA A i a := fun i a => by
    unfold derivA openDerivJet openJet
    rw [openProjAlg_deriv, openProjAlg_jet_open]
  have hU : ∀ (m n : Fin K ⊕ Fin K) (a : A.Index),
      openProjAlg A (glUnitMat K m n a) = glUnitMat K m n a := fun m n a => by
    unfold glUnitMat; split_ifs <;> simp
  unfold openOneLoop4GonAnomaly
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, openProjIn_algToIn]
  congr 2
  unfold adjQuadTrace
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul]
  congr 1
  have h1 := openProjAlg_matSuperAd_open K (TracedSuperAlg.glIsOdd K (m, n))
    (derivA A k) (glUnitMat K m n) (hD k) (hU m n)
  have h2 := openProjAlg_matSuperAd_open K (!(TracedSuperAlg.glIsOdd K (m, n)))
    (derivA A j) _ (hD j) h1
  have h3 := openProjAlg_matSuperAd_open K (TracedSuperAlg.glIsOdd K (m, n))
    (derivA A i) _ (hD i) h2
  exact openProjAlg_matSuperAd_open K (!(TracedSuperAlg.glIsOdd K (m, n)))
    (fieldA A) _ hF h3 (m, n)

/-! ### The bracket of two disks and the loop -/

private abbrev AnnulusIdx (A : TracedSuperAlg) (βDead : Type) : Type :=
  {p : A.Index × A.Index × A.Index // A.cubic p.1 p.2.1 p.2.2 ≠ 0} ⊕
    (({a : A.Index // A.str (A.basis a) ≠ 0} ⊕
      {p : Fin 3 × A.Index × A.Index // A.metric p.2.1 p.2.2 ≠ 0}) ⊕
     ({p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index //
        pairSign p.1 p.2.1 ≠ 0 ∧ A.cubic p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≠ 0} ⊕ βDead))

private def annulusWord (A : TracedSuperAlg) {βDead : Type}
    (YDead : βDead → JetWord (BCOVField A) 3) : AnnulusIdx A βDead → JetWord (BCOVField A) 3 :=
  Sum.elim (fun p => hcsWord A p.val)
    (Sum.elim (Sum.elim (fun a => disk0Word A a.val) (fun p => disk10Word A p.val))
      (Sum.elim (fun p => disk20Word A p.val) YDead))

private def annulusCoeff (A : TracedSuperAlg) (B : ℕ) (lam : ℂ) {βDead : Type}
    (cDead : βDead → OpenClosedRing (B + 1) 3) :
    AnnulusIdx A βDead → OpenClosedRing (B + 1) 3 :=
  let ε : OpenClosedRing (B + 1) 3 := Ideal.Quotient.mk (openClosedIdeal (B + 1) 3) (MvPolynomial.X 0)
  let u : OpenClosedRing (B + 1) 3 := Ideal.Quotient.mk (openClosedIdeal (B + 1) 3) (MvPolynomial.X 1)
  Sum.elim (fun p => ((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2) • ε)
    (Sum.elim
      (Sum.elim (fun a => (lam * A.str (A.basis a.val)) • (ε * u))
        (fun p => (-(2 : ℂ)⁻¹ * lam * A.metric p.val.2.1 p.val.2.2) • (ε ^ 2 * u)))
      (Sum.elim
        (fun p => (-(6 : ℂ)⁻¹ * lam * pairSign p.val.1 p.val.2.1 *
          superCubic A p.val.2.2.1 p.val.2.2.2.1 p.val.2.2.2.2) • (ε ^ 3 * u))
        cDead))

private theorem openProj_annulus_tree_eq (B : ℕ) (lam : ℂ)
    {βDead : Type} [Fintype βDead] (YDead : βDead → JetWord (BCOVField A) 3)
    (cDead : βDead → OpenClosedRing (B + 1) 3)
    (hDead_head : ∀ i, isDeadClosed A ((YDead i).label ⟨0, (YDead i).pos⟩) = true) :
    let R := OpenClosedRing (B + 1) 3
    let ε : R := Ideal.Quotient.mk (openClosedIdeal (B + 1) 3) (MvPolynomial.X 0)
    let u : R := Ideal.Quotient.mk (openClosedIdeal (B + 1) 3) (MvPolynomial.X 1)
    ((openProjIn A).rTensor R)
      ((bcovEmb A).effEtaOrder (doubledPairing A) (annulusWord A YDead) (fun _ => 0)
        (annulusCoeff A B lam cDead) (openClosedParameters (B + 1) 3).hbar 0) =
      ((lam ^ 2) • closedTreeAnnulusExchange A) ⊗ₜ[ℂ] (ε ^ 4 * u ^ 2) := by
  intro R ε u
  let βC := {p : A.Index × A.Index × A.Index // A.cubic p.1 p.2.1 p.2.2 ≠ 0}
  let β0 := {a : A.Index // A.str (A.basis a) ≠ 0}
  let β10 := {p : Fin 3 × A.Index × A.Index // A.metric p.2.1 p.2.2 ≠ 0}
  let β20 := {p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index //
    pairSign p.1 p.2.1 ≠ 0 ∧ A.cubic p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≠ 0}
  let X := annulusWord A YDead
  let c := annulusCoeff A B lam cDead
  unfold JetEmbedding.effEtaOrder
  rw [map_smul, map_sum]
  let pairEquiv : (Fin 2 → AnnulusIdx A βDead) ≃ AnnulusIdx A βDead × AnnulusIdx A βDead :=
    { toFun := fun e => (e 0, e 1)
      invFun := fun q => ![q.1, q.2]
      left_inv := fun e => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hbin : ∀ e : Fin 2 → AnnulusIdx A βDead,
      ((openProjIn A).rTensor R)
        ((bcovEmb A).effWordBracket (doubledPairing A) (X ∘ e) ((fun _ => 0) ∘ e) (c ∘ e)
          (openClosedParameters (B + 1) 3).hbar) =
      openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A) (X (e 0)) (X (e 1))) ⊗ₜ[ℂ]
        (c (e 0) * c (e 1)) := fun e => by
    change ((openProjIn A).rTensor R)
        ((bcovEmb A).effWordBracket (doubledPairing A) (X ∘ e) (fun _ => 0) (c ∘ e)
          (openClosedParameters (B + 1) 3).hbar) = _
    rw [effWordBracket_openClosed3_zero A (B + 1), LinearMap.rTensor_tmul]; rfl
  rw [Finset.sum_congr rfl fun e _ => hbin e]
  rw [Fintype.sum_equiv pairEquiv
    (fun e : Fin 2 → AnnulusIdx A βDead => openProjIn A
      ((bcovEmb A).effBinaryContraction (doubledPairing A) (X (e 0)) (X (e 1))) ⊗ₜ[ℂ]
        (c (e 0) * c (e 1)))
    (fun q : AnnulusIdx A βDead × AnnulusIdx A βDead => openProjIn A
      ((bcovEmb A).effBinaryContraction (doubledPairing A) (X q.1) (X q.2)) ⊗ₜ[ℂ]
        (c q.1 * c q.2)) (fun _ => rfl),
    Fintype.sum_prod_type]
  have hopen_C : ∀ (p : βC) (r : Fin (hcsWord A p.val).len),
      isClosedField A ((hcsWord A p.val).label r) = false := fun p r => by fin_cases r <;> rfl
  have hclosed_D : ∀ z : (β0 ⊕ β10) ⊕ (β20 ⊕ βDead),
      isClosedField A ((X (.inr z)).label ⟨0, (X (.inr z)).pos⟩) = true := by
    intro z
    rcases z with (a | p) | (p | j)
    · rfl
    · rfl
    · rfl
    · have hd := hDead_head j
      cases h : (YDead j).label ⟨0, (YDead j).pos⟩ with
      | openF _ => rw [h] at hd; simp [isDeadClosed] at hd
      | closed _ _ => dsimp only [X, annulusWord, Sum.elim_inr]; rw [h]; rfl
  have hCC : ∑ p : βC, ∑ q : βC,
      openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
        (hcsWord A p.val) (hcsWord A q.val)) ⊗ₜ[ℂ] (c (.inl p) * c (.inl q)) = 0 := by
    let sC : Finset (A.Index × A.Index × A.Index) :=
      Finset.univ.filter fun p => A.cubic p.1 p.2.1 p.2.2 ≠ 0
    have hpull : ∀ (p q : βC),
        openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
          (hcsWord A p.val) (hcsWord A q.val)) ⊗ₜ[ℂ] (c (.inl p) * c (.inl q)) =
        openProjIn A (((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2 *
          ((3 : ℂ)⁻¹ * superCubic A q.val.1 q.val.2.1 q.val.2.2)) •
          (bcovEmb A).effBinaryContraction (doubledPairing A)
            (hcsWord A p.val) (hcsWord A q.val)) ⊗ₜ[ℂ] (ε * ε) := fun p q => by
      dsimp only [c, annulusCoeff, Sum.elim_inl]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← TensorProduct.smul_tmul, map_smul]
    simp_rw [hpull, ← TensorProduct.sum_tmul]
    have hzero_in : ∑ p : βC, ∑ q : βC,
        openProjIn A (((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2 *
          ((3 : ℂ)⁻¹ * superCubic A q.val.1 q.val.2.1 q.val.2.2)) •
          (bcovEmb A).effBinaryContraction (doubledPairing A)
            (hcsWord A p.val) (hcsWord A q.val)) = 0 := by
      have hinner : ∀ p : βC,
          ∑ q : βC,
            ((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2 *
              ((3 : ℂ)⁻¹ * superCubic A q.val.1 q.val.2.1 q.val.2.2)) •
            (bcovEmb A).effBinaryContraction (doubledPairing A)
              (hcsWord A p.val) (hcsWord A q.val) =
          ∑ q : A.Index × A.Index × A.Index,
            ((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2 *
              ((3 : ℂ)⁻¹ * superCubic A q.1 q.2.1 q.2.2)) •
            (bcovEmb A).effBinaryContraction (doubledPairing A)
              (hcsWord A p.val) (hcsWord A q) := fun p => by
        rw [(Finset.sum_subtype sC (fun q => by simp [sC])
          (fun q => ((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2 *
              ((3 : ℂ)⁻¹ * superCubic A q.1 q.2.1 q.2.2)) •
            (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p.val) (hcsWord A q))).symm]
        exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun q _ hq => by
          simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq
          simp [superCubic, hq]
      simp_rw [← map_sum, hinner]
      have houter : ∑ p : βC, ∑ q : A.Index × A.Index × A.Index,
            ((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2 *
              ((3 : ℂ)⁻¹ * superCubic A q.1 q.2.1 q.2.2)) •
            (bcovEmb A).effBinaryContraction (doubledPairing A)
              (hcsWord A p.val) (hcsWord A q) = 0 := by
        rw [(Finset.sum_subtype sC (fun p => by simp [sC])
          (fun p => ∑ q : A.Index × A.Index × A.Index,
            ((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2 *
              ((3 : ℂ)⁻¹ * superCubic A q.1 q.2.1 q.2.2)) •
            (bcovEmb A).effBinaryContraction (doubledPairing A) (hcsWord A p) (hcsWord A q))).symm,
          Finset.sum_subset (Finset.filter_subset _ Finset.univ) (fun p _ hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
            simp [superCubic, hp])]
        exact hcs_binary_self_zero A
      rw [houter, map_zero]
    rw [hzero_in, TensorProduct.zero_tmul]
  have hCD : ∀ (p : βC) (z : (β0 ⊕ β10) ⊕ (β20 ⊕ βDead)),
      openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
        (hcsWord A p.val) (X (.inr z))) = 0 := fun p z =>
    openProjIn_effBinaryContraction_open_closed A _ _ (hopen_C p) (hclosed_D z)
  have hDC : ∀ (z : (β0 ⊕ β10) ⊕ (β20 ⊕ βDead)) (p : βC),
      openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
        (X (.inr z)) (hcsWord A p.val)) = 0 := fun z p =>
    openProjIn_effBinaryContraction_closed_open A _ _ (hclosed_D z) (hopen_C p)
  have hDeadL : ∀ (j : βDead) (y : JetWord (BCOVField A) 3),
      openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A) (YDead j) y) = 0 :=
    fun j y => openProjIn_effBinaryContraction_deadClosed_left A _ y (hDead_head j)
  have hDeadR : ∀ (y : JetWord (BCOVField A) 3) (j : βDead),
      openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A) y (YDead j)) = 0 :=
    fun y j => openProjIn_effBinaryContraction_deadClosed_right A y _ (hDead_head j)
  simp_rw [Fintype.sum_sum_type]
  simp only [X, annulusWord, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_add_distrib, hCC, zero_add]
  have h0CD : ∑ p : βC, (∑ a : β0, openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
        (hcsWord A p.val) (disk0Word A a.val)) ⊗ₜ[ℂ] (c (.inl p) * c (.inr (.inl (.inl a)))) +
      ∑ q : β10, openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
        (hcsWord A p.val) (disk10Word A q.val)) ⊗ₜ[ℂ] (c (.inl p) * c (.inr (.inl (.inr q)))) +
      (∑ q : β20, openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
        (hcsWord A p.val) (disk20Word A q.val)) ⊗ₜ[ℂ] (c (.inl p) * c (.inr (.inr (.inl q)))) +
      ∑ j : βDead, openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
        (hcsWord A p.val) (YDead j)) ⊗ₜ[ℂ] (c (.inl p) * c (.inr (.inr (.inr j)))))) = 0 :=
    Finset.sum_eq_zero fun p _ => by
      have h1 : ∀ a : β0, openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
          (hcsWord A p.val) (disk0Word A a.val)) = 0 := fun a => hCD p (.inl (.inl a))
      have h2 : ∀ q : β10, openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
          (hcsWord A p.val) (disk10Word A q.val)) = 0 := fun q => hCD p (.inl (.inr q))
      have h3 : ∀ q : β20, openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
          (hcsWord A p.val) (disk20Word A q.val)) = 0 := fun q => hCD p (.inr (.inl q))
      have h4 : ∀ j : βDead, openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
          (hcsWord A p.val) (YDead j)) = 0 := fun j => hDeadR _ j
      simp [h1, h2, h3, h4]
  rw [h0CD, zero_add]
  have h0o_d0 : ∀ (a : A.Index) (r : Fin (disk0Word A a).len),
      r ≠ ⟨0, (disk0Word A a).pos⟩ → isClosedField A ((disk0Word A a).label r) = false :=
    fun a r hr => by fin_cases r <;> first | exact (hr rfl).elim | rfl
  have h0o_d10 : ∀ (p : Fin 3 × A.Index × A.Index) (r : Fin (disk10Word A p).len),
      r ≠ ⟨0, (disk10Word A p).pos⟩ → isClosedField A ((disk10Word A p).label r) = false :=
    fun p r hr => by fin_cases r <;> first | exact (hr rfl).elim | rfl
  have h0o_d20 : ∀ (p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index) (r : Fin (disk20Word A p).len),
      r ≠ ⟨0, (disk20Word A p).pos⟩ → isClosedField A ((disk20Word A p).label r) = false :=
    fun p r hr => by fin_cases r <;> first | exact (hr rfl).elim | rfl
  have hz00 : ∀ (a b : β0), openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
      (disk0Word A a.val) (disk0Word A b.val)) = 0 := fun a b => by
    rw [openProjIn_effBinaryContraction_oneClosed_each A _ _ rfl (h0o_d0 a.val) rfl (h0o_d0 b.val)]
    exact closedChannelContraction_oneClosed_zero_of_card A _ _ ∅ ∅ rfl (h0o_d0 a.val) rfl
      (h0o_d0 b.val) (by decide)
  have hz01 : ∀ (a : β0) (q : β10), openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
      (disk0Word A a.val) (disk10Word A q.val)) = 0 := fun a q => by
    rw [openProjIn_effBinaryContraction_oneClosed_each A _ _ rfl (h0o_d0 a.val) rfl (h0o_d10 q.val)]
    exact closedChannelContraction_oneClosed_zero_of_card A _ _ ∅ {q.val.1} rfl (h0o_d0 a.val)
      rfl (h0o_d10 q.val) (by simp)
  have hz10 : ∀ (p : β10) (b : β0), openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
      (disk10Word A p.val) (disk0Word A b.val)) = 0 := fun p b => by
    rw [openProjIn_effBinaryContraction_oneClosed_each A _ _ rfl (h0o_d10 p.val) rfl (h0o_d0 b.val)]
    exact closedChannelContraction_oneClosed_zero_of_card A _ _ {p.val.1} ∅ rfl (h0o_d10 p.val)
      rfl (h0o_d0 b.val) (by simp)
  have hz12 : ∀ (p : β10) (q : β20), openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
      (disk10Word A p.val) (disk20Word A q.val)) = 0 := fun p q => by
    rw [openProjIn_effBinaryContraction_oneClosed_each A _ _ rfl (h0o_d10 p.val) rfl (h0o_d20 q.val)]
    have hc : ({p.val.1} : Finset (Fin 3)).card + ({q.val.1, q.val.2.1} : Finset (Fin 3)).card ≠ 2 := by
      rw [Finset.card_singleton, card_pair_of_pairSign_ne_zero q.prop.1]; decide
    exact closedChannelContraction_oneClosed_zero_of_card A _ _ {p.val.1} {q.val.1, q.val.2.1}
      rfl (h0o_d10 p.val) rfl (h0o_d20 q.val) hc
  have hz21 : ∀ (p : β20) (q : β10), openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
      (disk20Word A p.val) (disk10Word A q.val)) = 0 := fun p q => by
    rw [openProjIn_effBinaryContraction_oneClosed_each A _ _ rfl (h0o_d20 p.val) rfl (h0o_d10 q.val)]
    have hc : ({p.val.1, p.val.2.1} : Finset (Fin 3)).card + ({q.val.1} : Finset (Fin 3)).card ≠ 2 := by
      rw [Finset.card_singleton, card_pair_of_pairSign_ne_zero p.prop.1]; decide
    exact closedChannelContraction_oneClosed_zero_of_card A _ _ {p.val.1, p.val.2.1} {q.val.1}
      rfl (h0o_d20 p.val) rfl (h0o_d10 q.val) hc
  have hz22 : ∀ (p q : β20), openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
      (disk20Word A p.val) (disk20Word A q.val)) = 0 := fun p q => by
    rw [openProjIn_effBinaryContraction_oneClosed_each A _ _ rfl (h0o_d20 p.val) rfl (h0o_d20 q.val)]
    have hc : ({p.val.1, p.val.2.1} : Finset (Fin 3)).card + ({q.val.1, q.val.2.1} : Finset (Fin 3)).card ≠ 2 := by
      rw [card_pair_of_pairSign_ne_zero p.prop.1, card_pair_of_pairSign_ne_zero q.prop.1]; decide
    exact closedChannelContraction_oneClosed_zero_of_card A _ _ {p.val.1, p.val.2.1}
      {q.val.1, q.val.2.1} rfl (h0o_d20 p.val) rfl (h0o_d20 q.val) hc
  have h0C : ∀ a : β0, ∀ p : βC, openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
      (disk0Word A a.val) (hcsWord A p.val)) = 0 := fun a p => hDC (.inl (.inl a)) p
  have h1C : ∀ q : β10, ∀ p : βC, openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
      (disk10Word A q.val) (hcsWord A p.val)) = 0 := fun q p => hDC (.inl (.inr q)) p
  have h2C : ∀ q : β20, ∀ p : βC, openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
      (disk20Word A q.val) (hcsWord A p.val)) = 0 := fun q p => hDC (.inr (.inl q)) p
  simp only [h0C, h1C, h2C, hDeadL, hDeadR, hz00, hz01, hz10, hz12, hz21, hz22,
    TensorProduct.zero_tmul, Finset.sum_const_zero, add_zero, zero_add]
  let s0 : Finset A.Index := Finset.univ.filter fun a => A.str (A.basis a) ≠ 0
  let s10 : Finset (Fin 3 × A.Index × A.Index) :=
    Finset.univ.filter fun p => A.metric p.2.1 p.2.2 ≠ 0
  let s20 : Finset (Fin 3 × Fin 3 × A.Index × A.Index × A.Index) :=
    Finset.univ.filter fun p => pairSign p.1 p.2.1 ≠ 0 ∧ A.cubic p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≠ 0
  have h11 : ∑ p : β10, ∑ q : β10,
        openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
          (disk10Word A p.val) (disk10Word A q.val)) ⊗ₜ[ℂ]
          (c (.inr (.inl (.inr p))) * c (.inr (.inl (.inr q)))) =
      ((lam ^ 2 * (-(2 : ℂ)⁻¹ * -(2 : ℂ)⁻¹)) •
        ∑ p : Fin 3 × A.Index × A.Index, ∑ q : Fin 3 × A.Index × A.Index,
          (A.metric p.2.1 p.2.2 * A.metric q.2.1 q.2.2) •
            closedChannelContraction A (disk10Word A p) (disk10Word A q)) ⊗ₜ[ℂ]
        (ε ^ 4 * u ^ 2) := by
    have ht : ∀ (p q : β10),
        openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
          (disk10Word A p.val) (disk10Word A q.val)) ⊗ₜ[ℂ]
          (c (.inr (.inl (.inr p))) * c (.inr (.inl (.inr q)))) =
        ((lam ^ 2 * (-(2 : ℂ)⁻¹ * -(2 : ℂ)⁻¹)) •
          ((A.metric p.val.2.1 p.val.2.2 * A.metric q.val.2.1 q.val.2.2) •
            closedChannelContraction A (disk10Word A p.val) (disk10Word A q.val))) ⊗ₜ[ℂ]
          (ε ^ 4 * u ^ 2) := fun p q => by
      rw [openProjIn_effBinaryContraction_oneClosed_each A _ _ rfl (h0o_d10 p.val) rfl (h0o_d10 q.val)]
      dsimp only [c, annulusCoeff, Sum.elim_inl, Sum.elim_inr]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul,
        show (ε ^ 2 * u) * (ε ^ 2 * u) = ε ^ 4 * u ^ 2 by ring,
        ← TensorProduct.smul_tmul, smul_smul]
      congr 2; ring
    simp_rw [ht, ← TensorProduct.sum_tmul, ← Finset.smul_sum]
    refine congrArg (· ⊗ₜ[ℂ] _) (congrArg ((lam ^ 2 * (-(2 : ℂ)⁻¹ * -(2 : ℂ)⁻¹)) • ·) ?_)
    have hin : ∀ p : Fin 3 × A.Index × A.Index,
        ∑ q : β10, (A.metric p.2.1 p.2.2 * A.metric q.val.2.1 q.val.2.2) •
            closedChannelContraction A (disk10Word A p) (disk10Word A q.val) =
        ∑ q : Fin 3 × A.Index × A.Index, (A.metric p.2.1 p.2.2 * A.metric q.2.1 q.2.2) •
            closedChannelContraction A (disk10Word A p) (disk10Word A q) := fun p => by
      rw [(Finset.sum_subtype s10 (fun q => by simp [s10])
        (fun q => (A.metric p.2.1 p.2.2 * A.metric q.2.1 q.2.2) •
          closedChannelContraction A (disk10Word A p) (disk10Word A q))).symm]
      exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun q _ hq => by
        simp only [s10, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq
        simp [hq]
    simp_rw [hin]
    rw [(Finset.sum_subtype s10 (fun p => by simp [s10])
      (fun p => ∑ q : Fin 3 × A.Index × A.Index, (A.metric p.2.1 p.2.2 * A.metric q.2.1 q.2.2) •
        closedChannelContraction A (disk10Word A p) (disk10Word A q))).symm]
    exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun p _ hp => by
      simp only [s10, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
      simp [hp]
  have h02 : ∑ a : β0, ∑ p : β20,
        openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
          (disk0Word A a.val) (disk20Word A p.val)) ⊗ₜ[ℂ]
          (c (.inr (.inl (.inl a))) * c (.inr (.inr (.inl p)))) =
      ((lam ^ 2 * ((1 : ℂ) * -(6 : ℂ)⁻¹)) •
        ∑ a : A.Index, ∑ p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index,
          (A.str (A.basis a) * pairSign p.1 p.2.1 *
            superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
            closedChannelContraction A (disk0Word A a) (disk20Word A p)) ⊗ₜ[ℂ]
        (ε ^ 4 * u ^ 2) := by
    have ht : ∀ (a : β0) (p : β20),
        openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
          (disk0Word A a.val) (disk20Word A p.val)) ⊗ₜ[ℂ]
          (c (.inr (.inl (.inl a))) * c (.inr (.inr (.inl p)))) =
        ((lam ^ 2 * ((1 : ℂ) * -(6 : ℂ)⁻¹)) •
          ((A.str (A.basis a.val) * pairSign p.val.1 p.val.2.1 *
            superCubic A p.val.2.2.1 p.val.2.2.2.1 p.val.2.2.2.2) •
            closedChannelContraction A (disk0Word A a.val) (disk20Word A p.val))) ⊗ₜ[ℂ]
          (ε ^ 4 * u ^ 2) := fun a p => by
      rw [openProjIn_effBinaryContraction_oneClosed_each A _ _ rfl (h0o_d0 a.val) rfl (h0o_d20 p.val)]
      dsimp only [c, annulusCoeff, Sum.elim_inl, Sum.elim_inr]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul,
        show (ε * u) * (ε ^ 3 * u) = ε ^ 4 * u ^ 2 by ring,
        ← TensorProduct.smul_tmul, smul_smul]
      congr 2; ring
    simp_rw [ht, ← TensorProduct.sum_tmul, ← Finset.smul_sum]
    refine congrArg (· ⊗ₜ[ℂ] _) (congrArg ((lam ^ 2 * ((1 : ℂ) * -(6 : ℂ)⁻¹)) • ·) ?_)
    have hin : ∀ a : A.Index,
        ∑ p : β20, (A.str (A.basis a) * pairSign p.val.1 p.val.2.1 *
            superCubic A p.val.2.2.1 p.val.2.2.2.1 p.val.2.2.2.2) •
            closedChannelContraction A (disk0Word A a) (disk20Word A p.val) =
        ∑ p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index,
          (A.str (A.basis a) * pairSign p.1 p.2.1 *
            superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
            closedChannelContraction A (disk0Word A a) (disk20Word A p) := fun a => by
      rw [(Finset.sum_subtype s20 (fun p => by simp [s20])
        (fun p => (A.str (A.basis a) * pairSign p.1 p.2.1 *
            superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
          closedChannelContraction A (disk0Word A a) (disk20Word A p))).symm]
      exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun p _ hp => by
        simp only [s20, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hp
        rcases hp with h | h <;> simp [superCubic, h]
    simp_rw [hin]
    rw [(Finset.sum_subtype s0 (fun a => by simp [s0])
      (fun a => ∑ p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index,
        (A.str (A.basis a) * pairSign p.1 p.2.1 *
          superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
        closedChannelContraction A (disk0Word A a) (disk20Word A p))).symm]
    exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun a _ ha => by
      simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
      simp [ha]
  have h20 : ∑ p : β20, ∑ a : β0,
        openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
          (disk20Word A p.val) (disk0Word A a.val)) ⊗ₜ[ℂ]
          (c (.inr (.inr (.inl p))) * c (.inr (.inl (.inl a)))) =
      ((lam ^ 2 * (-(6 : ℂ)⁻¹ * (1 : ℂ))) •
        ∑ p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index, ∑ a : A.Index,
          (pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2 *
            A.str (A.basis a)) •
            closedChannelContraction A (disk20Word A p) (disk0Word A a)) ⊗ₜ[ℂ]
        (ε ^ 4 * u ^ 2) := by
    have ht : ∀ (p : β20) (a : β0),
        openProjIn A ((bcovEmb A).effBinaryContraction (doubledPairing A)
          (disk20Word A p.val) (disk0Word A a.val)) ⊗ₜ[ℂ]
          (c (.inr (.inr (.inl p))) * c (.inr (.inl (.inl a)))) =
        ((lam ^ 2 * (-(6 : ℂ)⁻¹ * (1 : ℂ))) •
          ((pairSign p.val.1 p.val.2.1 *
            superCubic A p.val.2.2.1 p.val.2.2.2.1 p.val.2.2.2.2 *
            A.str (A.basis a.val)) •
            closedChannelContraction A (disk20Word A p.val) (disk0Word A a.val))) ⊗ₜ[ℂ]
          (ε ^ 4 * u ^ 2) := fun p a => by
      rw [openProjIn_effBinaryContraction_oneClosed_each A _ _ rfl (h0o_d20 p.val) rfl (h0o_d0 a.val)]
      dsimp only [c, annulusCoeff, Sum.elim_inl, Sum.elim_inr]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul,
        show (ε ^ 3 * u) * (ε * u) = ε ^ 4 * u ^ 2 by ring,
        ← TensorProduct.smul_tmul, smul_smul]
      congr 2; ring
    simp_rw [ht, ← TensorProduct.sum_tmul, ← Finset.smul_sum]
    refine congrArg (· ⊗ₜ[ℂ] _) (congrArg ((lam ^ 2 * (-(6 : ℂ)⁻¹ * (1 : ℂ))) • ·) ?_)
    have hin : ∀ p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index,
        ∑ a : β0, (pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2 *
            A.str (A.basis a.val)) •
            closedChannelContraction A (disk20Word A p) (disk0Word A a.val) =
        ∑ a : A.Index,
          (pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2 *
            A.str (A.basis a)) •
            closedChannelContraction A (disk20Word A p) (disk0Word A a) := fun p => by
      rw [(Finset.sum_subtype s0 (fun a => by simp [s0])
        (fun a => (pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2 *
            A.str (A.basis a)) •
          closedChannelContraction A (disk20Word A p) (disk0Word A a))).symm]
      exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun a _ ha => by
        simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
        simp [ha]
    simp_rw [hin]
    rw [(Finset.sum_subtype s20 (fun p => by simp [s20])
      (fun p => ∑ a : A.Index,
        (pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2 *
          A.str (A.basis a)) •
        closedChannelContraction A (disk20Word A p) (disk0Word A a))).symm]
    exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun p _ hp => by
      simp only [s20, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hp
      rcases hp with h | h <;> simp [superCubic, h]
  rw [h02, h11, h20, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul']
  refine congrArg (· ⊗ₜ[ℂ] (ε ^ 4 * u ^ 2)) ?_
  unfold closedTreeAnnulusExchange
  have hfac2 : (Nat.factorial (0 + 2) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num [Nat.factorial]
  dsimp only
  rw [hfac2, ← smul_comm (2 : ℂ)⁻¹ (lam ^ 2)]
  congr 1
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  abel

private theorem openProj_annulus_oneLoop_eq (K B : ℕ) (lam : ℂ)
    {βDead : Type} [Fintype βDead] (YDead : βDead → JetWord (BCOVField (TracedSuperAlg.glSuper K)) 3)
    (cDead : βDead → OpenClosedRing (B + 1) 3)
    (hDead_mem : ∀ i, cDead i ∈
      Ideal.span {Ideal.Quotient.mk (openClosedIdeal (B + 1) 3) (MvPolynomial.X 1)}) :
    let A := TracedSuperAlg.glSuper K
    let R := OpenClosedRing (B + 1) 3
    let ε : R := Ideal.Quotient.mk (openClosedIdeal (B + 1) 3) (MvPolynomial.X 0)
    let u : R := Ideal.Quotient.mk (openClosedIdeal (B + 1) 3) (MvPolynomial.X 1)
    ((openProjIn A).rTensor R)
      ((bcovEmb A).effEtaOrder (doubledPairing A) (annulusWord A YDead) (fun _ => 0)
        (annulusCoeff A B lam cDead) (openClosedParameters (B + 1) 3).hbar 2) =
      (-(6 * squareGraphWeight) • closedTreeAnnulusExchange A) ⊗ₜ[ℂ] (ε ^ 4 * u ^ 2) := by
  intro A R ε u
  let P := openClosedParameters (B + 1) 3
  let βC := {p : A.Index × A.Index × A.Index // A.cubic p.1 p.2.1 p.2.2 ≠ 0}
  let X := annulusWord A YDead
  let c := annulusCoeff A B lam cDead
  have hc_u : ∀ z, c (.inr z) ∈ Ideal.span {u} := by
    intro z
    rcases z with (a | p) | (p | j)
    · change (_ • (ε * u)) ∈ Ideal.span {u}
      rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · change (_ • (ε ^ 2 * u)) ∈ Ideal.span {u}
      rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · change (_ • (ε ^ 3 * u)) ∈ Ideal.span {u}
      rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · exact hDead_mem j
  unfold JetEmbedding.effEtaOrder
  rw [map_smul, map_sum]
  have hterm2 : ∀ e : Fin 4 → AnnulusIdx A βDead,
      ((openProjIn A).rTensor R)
        ((bcovEmb A).effWordBracket (doubledPairing A) (X ∘ e) ((fun _ => 0) ∘ e) (c ∘ e) P.hbar) =
      if ∀ v : Fin 4, (e v).isLeft then
        openProjIn A
          (∑ p : Matching (JetWord.owner (X ∘ e)) with loops 4 p.val.card = 1,
            (trivialPairing (bcovOdd A) 3 0).realizeClass (labels (X ∘ e) ∘ freeLabel p)
              (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A) (labels (X ∘ e)) p
                (tensorJets (jets (X ∘ e)))))) ⊗ₜ[ℂ]
          (P.hbar * (c (e 0) * c (e 1) * c (e 2) * c (e 3)))
      else 0 := fun e => by
    change ((openProjIn A).rTensor R)
        ((bcovEmb A).effWordBracket (doubledPairing A) (X ∘ e) (fun _ => 0) (c ∘ e) P.hbar) = _
    rw [effWordBracket_openClosed3_two A (B + 1), LinearMap.rTensor_tmul]
    dsimp only [Function.comp_apply]
    split_ifs with hall
    · rfl
    · push Not at hall
      obtain ⟨v0, hv0⟩ := hall
      have hmem_u : c (e v0) ∈ Ideal.span {u} := by
        cases he : e v0 with
        | inl _ => simp [he] at hv0
        | inr z => exact hc_u z
      have hprod_u : c (e 0) * c (e 1) * c (e 2) * c (e 3) ∈ Ideal.span {u} := by
        fin_cases v0
        · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hmem_u))
        · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hmem_u))
        · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hmem_u)
        · exact Ideal.mul_mem_left _ _ hmem_u
      rw [openClosed3_hbar_mul_u (B + 1) hprod_u, TensorProduct.tmul_zero]
  rw [Finset.sum_congr rfl fun e _ => hterm2 e]
  have hrestrict :
      ∑ e : Fin 4 → AnnulusIdx A βDead,
        (if ∀ v : Fin 4, (e v).isLeft then
          openProjIn A
            (∑ p : Matching (JetWord.owner (X ∘ e)) with loops 4 p.val.card = 1,
              (trivialPairing (bcovOdd A) 3 0).realizeClass (labels (X ∘ e) ∘ freeLabel p)
                (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A) (labels (X ∘ e)) p
                  (tensorJets (jets (X ∘ e)))))) ⊗ₜ[ℂ]
            (P.hbar * (c (e 0) * c (e 1) * c (e 2) * c (e 3)))
        else 0) =
      ∑ q : Fin 4 → βC,
        openProjIn A
          (∑ p : Matching (JetWord.owner (fun v : Fin 4 => hcsWord A (q v).val)) with
              loops 4 p.val.card = 1,
            (trivialPairing (bcovOdd A) 3 0).realizeClass
              (labels (fun v : Fin 4 => hcsWord A (q v).val) ∘ freeLabel p)
              (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A)
                (labels (fun v : Fin 4 => hcsWord A (q v).val)) p
                (tensorJets (jets (fun v : Fin 4 => hcsWord A (q v).val)))))) ⊗ₜ[ℂ]
          (P.hbar * (c (.inl (q 0)) * c (.inl (q 1)) * c (.inl (q 2)) * c (.inl (q 3)))) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (q : Fin 4 → βC) _ => fun v => Sum.inl (q v))
      (fun _ _ => by simp)
      (fun q₁ _ q₂ _ h => by funext v; exact Sum.inl.inj (congrFun h v))
      (fun e he => by
        have hall := (Finset.mem_filter.mp he).2
        refine ⟨fun v => match h : e v with
          | .inl p => p
          | .inr _ => (by have := hall v; simp [h] at this : False).elim, Finset.mem_univ _, ?_⟩
        funext v
        dsimp only
        split
        · rename_i p hp; exact hp.symm
        · rename_i r hr; exfalso; have := hall v; simp [hr] at this)
      (fun _ _ => rfl)
  rw [hrestrict]
  have hhb : P.hbar = u ^ 2 := by
    change Ideal.Quotient.mk (openClosedIdeal (B + 1) 3) ((MvPolynomial.X 1) ^ 2) = u ^ 2
    rw [map_pow]
  have hpull2 : ∀ q : Fin 4 → βC,
      openProjIn A
          (∑ p : Matching (JetWord.owner (fun v : Fin 4 => hcsWord A (q v).val)) with
              loops 4 p.val.card = 1,
            (trivialPairing (bcovOdd A) 3 0).realizeClass
              (labels (fun v : Fin 4 => hcsWord A (q v).val) ∘ freeLabel p)
              (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A)
                (labels (fun v : Fin 4 => hcsWord A (q v).val)) p
                (tensorJets (jets (fun v : Fin 4 => hcsWord A (q v).val)))))) ⊗ₜ[ℂ]
          (P.hbar * (c (.inl (q 0)) * c (.inl (q 1)) * c (.inl (q 2)) * c (.inl (q 3)))) =
      openProjIn A
        ((∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).val.1 (q v).val.2.1 (q v).val.2.2) •
          ∑ p : Matching (JetWord.owner (fun v : Fin 4 => hcsWord A (q v).val)) with
              loops 4 p.val.card = 1,
            (trivialPairing (bcovOdd A) 3 0).realizeClass
              (labels (fun v : Fin 4 => hcsWord A (q v).val) ∘ freeLabel p)
              (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A)
                (labels (fun v : Fin 4 => hcsWord A (q v).val)) p
                (tensorJets (jets (fun v : Fin 4 => hcsWord A (q v).val)))))) ⊗ₜ[ℂ]
        (ε ^ 4 * u ^ 2) := fun q => by
    dsimp only [c, annulusCoeff, Sum.elim_inl]
    rw [hhb]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [show u ^ 2 * (ε * ε * ε * ε) = ε ^ 4 * u ^ 2 by ring,
      ← TensorProduct.smul_tmul, map_smul, Fin.prod_univ_four]
    congr 2; ring
  simp_rw [hpull2]
  rw [← TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
  refine congrArg (· ⊗ₜ[ℂ] (ε ^ 4 * u ^ 2)) ?_
  rw [← map_sum, ← map_smul]
  let s4 : Finset (Fin 4 → A.Index × A.Index × A.Index) :=
    Finset.univ.filter fun q => ∀ v : Fin 4, A.cubic (q v).1 (q v).2.1 (q v).2.2 ≠ 0
  have hexpand :
      ∑ q : Fin 4 → βC,
        (∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).val.1 (q v).val.2.1 (q v).val.2.2) •
          ∑ p : Matching (JetWord.owner (fun v : Fin 4 => hcsWord A (q v).val)) with
              loops 4 p.val.card = 1,
            (trivialPairing (bcovOdd A) 3 0).realizeClass
              (labels (fun v : Fin 4 => hcsWord A (q v).val) ∘ freeLabel p)
              (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A)
                (labels (fun v : Fin 4 => hcsWord A (q v).val)) p
                (tensorJets (jets (fun v : Fin 4 => hcsWord A (q v).val))))) =
      ∑ q : Fin 4 → A.Index × A.Index × A.Index,
        (∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).1 (q v).2.1 (q v).2.2) •
          ∑ p : Matching (JetWord.owner (fun v : Fin 4 => hcsWord A (q v))) with
              loops 4 p.val.card = 1,
            (trivialPairing (bcovOdd A) 3 0).realizeClass
              (labels (fun v : Fin 4 => hcsWord A (q v)) ∘ freeLabel p)
              (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A)
                (labels (fun v : Fin 4 => hcsWord A (q v))) p
                (tensorJets (jets (fun v : Fin 4 => hcsWord A (q v)))))) := by
    have h1 :
        ∑ q : Fin 4 → βC,
          (∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).val.1 (q v).val.2.1 (q v).val.2.2) •
            ∑ p : Matching (JetWord.owner (fun v : Fin 4 => hcsWord A (q v).val)) with
                loops 4 p.val.card = 1,
              (trivialPairing (bcovOdd A) 3 0).realizeClass
                (labels (fun v : Fin 4 => hcsWord A (q v).val) ∘ freeLabel p)
                (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A)
                  (labels (fun v : Fin 4 => hcsWord A (q v).val)) p
                  (tensorJets (jets (fun v : Fin 4 => hcsWord A (q v).val))))) =
        ∑ q ∈ s4,
          (∏ v : Fin 4, (3 : ℂ)⁻¹ * superCubic A (q v).1 (q v).2.1 (q v).2.2) •
            ∑ p : Matching (JetWord.owner (fun v : Fin 4 => hcsWord A (q v))) with
                loops 4 p.val.card = 1,
              (trivialPairing (bcovOdd A) 3 0).realizeClass
                (labels (fun v : Fin 4 => hcsWord A (q v)) ∘ freeLabel p)
                (jetClass _ _ ((bcovEmb A).effOutputPoly (doubledPairing A)
                  (labels (fun v : Fin 4 => hcsWord A (q v))) p
                  (tensorJets (jets (fun v : Fin 4 => hcsWord A (q v)))))) := by
      refine Finset.sum_bij (fun q _ => fun v => (q v).val)
        (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => (q v).prop⟩)
        (fun q₁ _ q₂ _ h => by funext v; exact Subtype.ext (congrFun h v))
        (fun q hq => ⟨fun v => ⟨q v, (Finset.mem_filter.mp hq).2 v⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1]
    exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun q _ hq => by
      simp only [s4, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hq
      obtain ⟨v0, hv0⟩ := hq
      rw [Finset.prod_eq_zero (Finset.mem_univ v0) (by simp [superCubic, hv0]), zero_smul]
  rw [hexpand, hcs_oneLoop_4gon_eq K, map_smul, openProjIn_openOneLoop4GonAnomaly K,
    open_closed_annulus_proportional K, smul_smul]
  congr 1; ring

/-! ### The anomaly -/

/-- **The anomaly of the annulus.** The part without closed fields of the left side of the master equation for the classical action is
`(lam² - 6 w) • closedTreeAnnulusExchange (glSuper K) ⊗ ε⁴ u²`, where `w` is the weight of the square graph. -/
theorem bcov_etaTot_disk1Action3_openProj (K B_eps : ℕ) (lam : ℂ) :
    let A := TracedSuperAlg.glSuper K
    let R := OpenClosedRing B_eps 3
    let ε : R := Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 0)
    let u : R := Ideal.Quotient.mk (openClosedIdeal B_eps 3) (MvPolynomial.X 1)
    (((openProjIn A).comp (bcovProjIn A)).rTensor R)
      (((glKKBCOVMCSystem K).etaTot (openClosedParameters B_eps 3)
        (disk1Action3 A B_eps lam)).val) =
      ((lam ^ 2 - 6 * squareGraphWeight) • closedTreeAnnulusExchange A) ⊗ₜ[ℂ]
        (ε ^ 4 * u ^ 2) := by
  intro A R ε u
  cases B_eps with
  | zero =>
    have h10 : (1 : R) = 0 := by
      have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 0 ∈ openClosedIdeal 0 3 :=
        Ideal.subset_span (by simp)
      rw [pow_zero] at hmem
      simpa [R] using (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    have hsub : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
    have h0 : ∀ x : In (bcovOdd A) 3 ⊗[ℂ] R, x = 0 := fun x => by
      induction x using TensorProduct.inductionOn with
      | tmul a r => rw [Subsingleton.elim r 0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact (h0 _).trans (h0 _).symm
  | succ B =>
    let P := openClosedParameters (B + 1) 3
    let disk1Dead : In (bcovOdd A) 3 ⊗[ℂ] R :=
      lam • (disk1R3 A 0 ⊗ₜ[ℂ] (ε ^ 4 * u) +
        ∑ r : Fin 4, ∑ k ∈ Finset.range B,
          disk1Term A r (k + 1) ⊗ₜ[ℂ] (ε ^ (2 * (k + 1) + r.val + 1) * u))
    have hphys_split : hcsIn A ⊗ₜ[ℂ] ε + lam • disk1FullPhys3 A (B + 1) =
        hcsIn A ⊗ₜ[ℂ] ε +
        disk0In A ⊗ₜ[ℂ] (lam • (ε * u)) +
        disk10In A ⊗ₜ[ℂ] ((-(2 : ℂ)⁻¹ * lam) • (ε ^ 2 * u)) +
        disk20In A ⊗ₜ[ℂ] ((-(6 : ℂ)⁻¹ * lam) • (ε ^ 3 * u)) +
        disk1Dead := by
      have hfull : disk1FullPhys3 A (B + 1) =
          (disk0In A ⊗ₜ[ℂ] (ε * u) +
           (-(2 : ℂ)⁻¹ • disk10In A) ⊗ₜ[ℂ] (ε ^ 2 * u) +
           (-(6 : ℂ)⁻¹ • disk20In A) ⊗ₜ[ℂ] (ε ^ 3 * u)) +
          (disk1R3 A 0 ⊗ₜ[ℂ] (ε ^ 4 * u) +
           ∑ r : Fin 4, ∑ k ∈ Finset.range B,
             disk1Term A r (k + 1) ⊗ₜ[ℂ] (ε ^ (2 * (k + 1) + r.val + 1) * u)) := by
        unfold disk1FullPhys3
        simp_rw [Finset.sum_range_succ', Finset.sum_add_distrib]
        rw [add_comm (∑ x : Fin 4, ∑ x_1 ∈ Finset.range B, _)]
        conv_lhs => arg 1; rw [Fin.sum_univ_four]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_add, pow_one]
        change (disk1R0 A 0 ⊗ₜ[ℂ] (ε * u) + disk1R1 A 0 ⊗ₜ[ℂ] (ε ^ 2 * u) +
            disk1R2 A 0 ⊗ₜ[ℂ] (ε ^ 3 * u) + disk1R3 A 0 ⊗ₜ[ℂ] (ε ^ 4 * u)) + _ = _
        rw [disk1R0_zero, disk1R1_zero, disk1R2_zero]
        abel
      rw [hfull, smul_add, smul_add, smul_add]
      have h0 : lam • (disk0In A ⊗ₜ[ℂ] (ε * u)) = disk0In A ⊗ₜ[ℂ] (lam • (ε * u)) := by
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
      have h1 : lam • ((-(2 : ℂ)⁻¹ • disk10In A) ⊗ₜ[ℂ] (ε ^ 2 * u)) =
          disk10In A ⊗ₜ[ℂ] ((-(2 : ℂ)⁻¹ * lam) • (ε ^ 2 * u)) := by
        rw [TensorProduct.smul_tmul', smul_smul, TensorProduct.smul_tmul, mul_comm]
      have h2 : lam • ((-(6 : ℂ)⁻¹ • disk20In A) ⊗ₜ[ℂ] (ε ^ 3 * u)) =
          disk20In A ⊗ₜ[ℂ] ((-(6 : ℂ)⁻¹ * lam) • (ε ^ 3 * u)) := by
        rw [TensorProduct.smul_tmul', smul_smul, TensorProduct.smul_tmul, mul_comm]
      rw [h0, h1, h2]
      dsimp only [disk1Dead]
      abel
    have hdead_tens : IsDeadClosedTensor A (Ideal.span {u}) disk1Dead := by
      dsimp only [disk1Dead]
      rw [smul_add, Finset.smul_sum]
      refine isDeadClosedTensor_add A ?_ (isDeadClosedTensor_sum A _ _ fun r _ => ?_)
      · rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
        refine isDeadClosedTensor_tmul A (isDeadClosedIn_disk1R3 A 0) ?_
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      · rw [Finset.smul_sum]
        refine isDeadClosedTensor_sum A _ _ fun k _ => ?_
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
        refine isDeadClosedTensor_tmul A (isDeadClosedIn_disk1Term_succ A r k) ?_
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    obtain ⟨βDead, _, YDead, cDead, hDead_head, hDead_deg, hDead_mem, hDead_eq⟩ := hdead_tens
    let X := annulusWord A YDead
    let c := annulusCoeff A B lam cDead
    have hX_deg : ∀ z : AnnulusIdx A βDead, (-1 : ℂ) ^ (degree (bcovOdd A) (X z) + 0) = (-1 : ℂ) ^ (3 + 0) := by
      intro z
      rw [add_zero, show (-1 : ℂ) ^ (3 + 0) = -1 by norm_num]
      rcases z with p | ((a | p) | (p | j))
      · exact hcsWord_degree_odd A p.prop
      · exact disk0Word_degree_odd A a.prop
      · exact disk10Word_degree_odd A p.prop
      · exact disk20Word_degree_odd A p.val p.prop.1 p.prop.2
      · exact hDead_deg j
    have hεI : ε ∈ P.ideal := Ideal.mem_map_of_mem _ (X_mem_augIdeal (Fin 2) 0)
    have huI : u ∈ P.ideal := Ideal.mem_map_of_mem _ (X_mem_augIdeal (Fin 2) 1)
    have hle_uI : Ideal.span {u} ≤ P.ideal := Ideal.span_le.mpr (by simpa using huI)
    have hc_mem : ∀ z : AnnulusIdx A βDead, c z ∈ P.ideal := by
      intro z
      rcases z with p | ((a | p) | (p | j))
      · change (_ • ε) ∈ P.ideal
        rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hεI
      · refine hle_uI ?_
        change (_ • (ε * u)) ∈ Ideal.span {u}
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      · refine hle_uI ?_
        change (_ • (ε ^ 2 * u)) ∈ Ideal.span {u}
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      · refine hle_uI ?_
        change (_ • (ε ^ 3 * u)) ∈ Ideal.span {u}
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      · exact hle_uI (hDead_mem j)
    have hpresC : ∑ p : {p : A.Index × A.Index × A.Index // A.cubic p.1 p.2.1 p.2.2 ≠ 0},
          (trivialPairing (bcovOdd A) 3 0).wordClass (hcsWord A p.val) ⊗ₜ[ℂ]
            (((3 : ℂ)⁻¹ * superCubic A p.val.1 p.val.2.1 p.val.2.2) • ε) = hcsIn A ⊗ₜ[ℂ] ε := by
      let sC : Finset (A.Index × A.Index × A.Index) :=
        Finset.univ.filter fun p => A.cubic p.1 p.2.1 p.2.2 ≠ 0
      rw [(Finset.sum_subtype sC (fun p => by simp [sC])
        (fun p => (trivialPairing (bcovOdd A) 3 0).wordClass (hcsWord A p) ⊗ₜ[ℂ]
          (((3 : ℂ)⁻¹ * superCubic A p.1 p.2.1 p.2.2) • ε))).symm,
        Finset.sum_subset (Finset.filter_subset _ Finset.univ) (fun p _ hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
          simp [superCubic, hp])]
      simp_rw [← TensorProduct.smul_tmul]
      rw [← TensorProduct.sum_tmul]
      refine congrArg (· ⊗ₜ[ℂ] ε) ?_
      unfold hcsIn
      rw [matStr_fieldA_cube, map_sum, Finset.smul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, Finset.smul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c' _ => by rw [hcsWord_wordClass, map_smul, smul_smul]
    have hpres0 : ∑ a : {a : A.Index // A.str (A.basis a) ≠ 0},
          (trivialPairing (bcovOdd A) 3 0).wordClass (disk0Word A a.val) ⊗ₜ[ℂ]
            ((lam * A.str (A.basis a.val)) • (ε * u)) = disk0In A ⊗ₜ[ℂ] (lam • (ε * u)) := by
      let s0 : Finset A.Index := Finset.univ.filter fun a => A.str (A.basis a) ≠ 0
      rw [(Finset.sum_subtype s0 (fun a => by simp [s0])
        (fun a => (trivialPairing (bcovOdd A) 3 0).wordClass (disk0Word A a) ⊗ₜ[ℂ]
          ((lam * A.str (A.basis a)) • (ε * u)))).symm,
        Finset.sum_subset (Finset.filter_subset _ Finset.univ) (fun a _ ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
          simp [ha])]
      have hpull : ∀ a : A.Index,
          (trivialPairing (bcovOdd A) 3 0).wordClass (disk0Word A a) ⊗ₜ[ℂ]
            ((lam * A.str (A.basis a)) • (ε * u)) =
          (A.str (A.basis a) • (trivialPairing (bcovOdd A) 3 0).wordClass (disk0Word A a)) ⊗ₜ[ℂ]
            (lam • (ε * u)) := fun a => by
        rw [TensorProduct.smul_tmul, smul_smul, mul_comm]
      simp_rw [hpull]
      rw [← TensorProduct.sum_tmul]
      refine congrArg (· ⊗ₜ[ℂ] _) ?_
      unfold disk0In matStr
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => by
        rw [mul_smul_comm, map_smul, disk0Word_wordClass]; rfl
    have hpres10 : ∑ p : {p : Fin 3 × A.Index × A.Index // A.metric p.2.1 p.2.2 ≠ 0},
          (trivialPairing (bcovOdd A) 3 0).wordClass (disk10Word A p.val) ⊗ₜ[ℂ]
            ((-(2 : ℂ)⁻¹ * lam * A.metric p.val.2.1 p.val.2.2) • (ε ^ 2 * u)) =
        disk10In A ⊗ₜ[ℂ] ((-(2 : ℂ)⁻¹ * lam) • (ε ^ 2 * u)) := by
      let s10 : Finset (Fin 3 × A.Index × A.Index) :=
        Finset.univ.filter fun p => A.metric p.2.1 p.2.2 ≠ 0
      rw [(Finset.sum_subtype s10 (fun p => by simp [s10])
        (fun p => (trivialPairing (bcovOdd A) 3 0).wordClass (disk10Word A p) ⊗ₜ[ℂ]
          ((-(2 : ℂ)⁻¹ * lam * A.metric p.2.1 p.2.2) • (ε ^ 2 * u)))).symm,
        Finset.sum_subset (Finset.filter_subset _ Finset.univ) (fun p _ hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
          simp [hp])]
      have hpull : ∀ p : Fin 3 × A.Index × A.Index,
          (trivialPairing (bcovOdd A) 3 0).wordClass (disk10Word A p) ⊗ₜ[ℂ]
            ((-(2 : ℂ)⁻¹ * lam * A.metric p.2.1 p.2.2) • (ε ^ 2 * u)) =
          (A.metric p.2.1 p.2.2 • (trivialPairing (bcovOdd A) 3 0).wordClass (disk10Word A p)) ⊗ₜ[ℂ]
            ((-(2 : ℂ)⁻¹ * lam) • (ε ^ 2 * u)) := fun p => by
        rw [TensorProduct.smul_tmul, smul_smul, mul_comm]
      simp_rw [hpull]
      rw [← TensorProduct.sum_tmul]
      refine congrArg (· ⊗ₜ[ℂ] _) ?_
      unfold disk10In
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [matStr_fieldA_derivA, Finset.mul_sum, map_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => by
        rw [mul_smul_comm, map_smul, disk10Word_wordClass, mul_assoc]
    have hpres20 : ∑ p : {p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index //
            pairSign p.1 p.2.1 ≠ 0 ∧ A.cubic p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≠ 0},
          (trivialPairing (bcovOdd A) 3 0).wordClass (disk20Word A p.val) ⊗ₜ[ℂ]
            ((-(6 : ℂ)⁻¹ * lam * pairSign p.val.1 p.val.2.1 *
              superCubic A p.val.2.2.1 p.val.2.2.2.1 p.val.2.2.2.2) • (ε ^ 3 * u)) =
        disk20In A ⊗ₜ[ℂ] ((-(6 : ℂ)⁻¹ * lam) • (ε ^ 3 * u)) := by
      let s20 : Finset (Fin 3 × Fin 3 × A.Index × A.Index × A.Index) :=
        Finset.univ.filter fun p => pairSign p.1 p.2.1 ≠ 0 ∧ A.cubic p.2.2.1 p.2.2.2.1 p.2.2.2.2 ≠ 0
      rw [(Finset.sum_subtype s20 (fun p => by simp [s20])
        (fun p => (trivialPairing (bcovOdd A) 3 0).wordClass (disk20Word A p) ⊗ₜ[ℂ]
          ((-(6 : ℂ)⁻¹ * lam * pairSign p.1 p.2.1 *
            superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) • (ε ^ 3 * u)))).symm,
        Finset.sum_subset (Finset.filter_subset _ Finset.univ) (fun p _ hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hp
          rcases hp with h | h <;> simp [superCubic, h])]
      have hpull : ∀ p : Fin 3 × Fin 3 × A.Index × A.Index × A.Index,
          (trivialPairing (bcovOdd A) 3 0).wordClass (disk20Word A p) ⊗ₜ[ℂ]
            ((-(6 : ℂ)⁻¹ * lam * pairSign p.1 p.2.1 *
              superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) • (ε ^ 3 * u)) =
          ((pairSign p.1 p.2.1 * superCubic A p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
            (trivialPairing (bcovOdd A) 3 0).wordClass (disk20Word A p)) ⊗ₜ[ℂ]
            ((-(6 : ℂ)⁻¹ * lam) • (ε ^ 3 * u)) := fun p => by
        rw [TensorProduct.smul_tmul, smul_smul]; congr 2; ring
      simp_rw [hpull]
      rw [← TensorProduct.sum_tmul]
      refine congrArg (· ⊗ₜ[ℂ] _) ?_
      unfold disk20In
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [matStr_fieldA_derivA_derivA, Finset.mul_sum, map_sum, Finset.smul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, map_sum, Finset.smul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c' _ => by
        rw [mul_smul_comm, map_smul, smul_smul, disk20Word_wordClass]
        simp only [mul_assoc]
    have hpres_eq : (trivialPairing (bcovOdd A) 3 0).present X c =
        hcsIn A ⊗ₜ[ℂ] ε + lam • disk1FullPhys3 A (B + 1) := by
      rw [hphys_split]
      change ∑ z : AnnulusIdx A βDead, (trivialPairing (bcovOdd A) 3 0).wordClass (X z) ⊗ₜ[ℂ] c z = _
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      dsimp only [X, c, annulusWord, annulusCoeff, Sum.elim_inl, Sum.elim_inr]
      rw [hpresC, hpres0, hpres10, hpres20, ← hDead_eq]
      abel
    -- Step 2: Expand `etaTot` using `JetEmbedding.eta_embedded_eq` and project with `openProjIn ∘ bcovProjIn`.
    let projAll : In (doubledPairing A).odd 3 →ₗ[ℂ] In (bcovOdd A) 3 :=
      (openProjIn A).comp (bcovProjIn A)
    have hproj_comp : ∀ z : In (bcovOdd A) 3 ⊗[ℂ] R,
        (projAll.rTensor R) (((bcovEmb A).inMap.rTensor R) z) = ((openProjIn A).rTensor R) z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x r =>
        simp only [LinearMap.rTensor_tmul, projAll]
        exact congrArg (· ⊗ₜ[ℂ] r) (congrArg (openProjIn A) (bcovProjIn_comp_inMap A x))
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    have hD_zero : (projAll.rTensor R)
        ((bcovMCSystem A).DR R (disk1Action3 A (B + 1) lam).val) = 0 := by
      have hDR : (bcovMCSystem A).DR R (disk1Action3 A (B + 1) lam).val =
          ((bcovEmb A).inMap.rTensor R) (((tDivIn A).rTensor R)
            (hcsIn A ⊗ₜ[ℂ] ε + lam • disk1FullPhys3 A (B + 1))) := by
        let w : In (bcovOdd A) 3 ⊗[ℂ] R := hcsIn A ⊗ₜ[ℂ] ε + lam • disk1FullPhys3 A (B + 1)
        change ((bcovMCSystem A).D.rTensor R) (((bcovEmb A).inMap.rTensor R) w) =
          ((bcovEmb A).inMap.rTensor R) (((tDivIn A).rTensor R) w)
        induction w using TensorProduct.inductionOn with
        | tmul x r =>
          simp only [LinearMap.rTensor_tmul]
          exact congrArg (· ⊗ₜ[ℂ] r) (bcovMCSystem_D_inMap A x)
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [hDR, hproj_comp]
      let w : In (bcovOdd A) 3 ⊗[ℂ] R := hcsIn A ⊗ₜ[ℂ] ε + lam • disk1FullPhys3 A (B + 1)
      change ((openProjIn A).rTensor R) (((tDivIn A).rTensor R) w) = 0
      induction w using TensorProduct.inductionOn with
      | tmul x r =>
        simp only [LinearMap.rTensor_tmul, openProjIn_tDivIn, TensorProduct.zero_tmul]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    have heta_emb : ((doubledPairing A).eta bcov_dim_pos (doubledPairing_compatible A) P
          (disk1Action3 A (B + 1) lam)).val =
        ((bcovEmb A).inMap.rTensor R)
          ((bcovEmb A).effFiniteEta (doubledPairing A) X (fun _ => 0) c P.hbar P.bound) := by
      exact (bcovEmb A).eta_embedded_eq (doubledPairing A) bcov_dim_pos
        (doubledPairing_compatible A) P (disk1Action3 A (B + 1) lam) X (fun _ => 0) c
        hX_deg hc_mem (fun _ => by simp [P, openClosedParameters, quotParameters])
        (by rw [hpres_eq]; rfl)
    change (projAll.rTensor R)
        ((bcovMCSystem A).DR R (disk1Action3 A (B + 1) lam).val +
          ((doubledPairing A).eta bcov_dim_pos (doubledPairing_compatible A) P
            (disk1Action3 A (B + 1) lam)).val) = _
    rw [map_add, hD_zero, zero_add, heta_emb, hproj_comp]
    by_cases hB : B = 0
    · have hε_pow : ε ^ (B + 1) = 0 := by
        have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ (B + 1) ∈
            openClosedIdeal (B + 1) 3 := Ideal.subset_span (by simp)
        simpa [ε] using (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
      have hε_zero : ε = 0 := by
        have hpow : ε ^ (1 : ℕ) = ε ^ (B + 1) := congrArg (ε ^ ·) (by omega)
        rw [pow_one] at hpow
        exact hpow.trans hε_pow
      have hpb : P.bound - 2 = 2 := by change (B + 1) + 3 - 2 = 2; omega
      have hsplit0 : (bcovEmb A).effFiniteEta (doubledPairing A) X (fun _ => 0) c P.hbar P.bound =
          (bcovEmb A).effEtaOrder (doubledPairing A) X (fun _ => 0) c P.hbar 0 := by
        unfold JetEmbedding.effFiniteEta
        rw [hpb, Finset.sum_range_succ, Finset.sum_range_one]
        have hk1 : (bcovEmb A).effEtaOrder (doubledPairing A) X (fun _ => 0) c P.hbar 1 = 0 := by
          unfold JetEmbedding.effEtaOrder
          have hz : ∀ e : Fin (1 + 2) → AnnulusIdx A βDead,
              (bcovEmb A).effWordBracket (doubledPairing A) (X ∘ e) ((fun _ => 0) ∘ e) (c ∘ e) P.hbar = 0 :=
            fun e => effWordBracket_openClosed3_other A (B + 1) (by decide) (by decide) (X ∘ e) (c ∘ e)
          rw [Finset.sum_eq_zero fun e _ => hz e, smul_zero]
        rw [hk1, add_zero]
      rw [hsplit0, openProj_annulus_tree_eq A B lam YDead cDead hDead_head]
      change ((lam ^ 2) • closedTreeAnnulusExchange A) ⊗ₜ[ℂ] (ε ^ 4 * u ^ 2) =
        ((lam ^ 2 - 6 * squareGraphWeight) • closedTreeAnnulusExchange A) ⊗ₜ[ℂ] (ε ^ 4 * u ^ 2)
      rw [hε_zero, zero_pow (by decide), zero_mul, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    · have hsplit_eta : (bcovEmb A).effFiniteEta (doubledPairing A) X (fun _ => 0) c P.hbar P.bound =
          (bcovEmb A).effEtaOrder (doubledPairing A) X (fun _ => 0) c P.hbar 0 +
          (bcovEmb A).effEtaOrder (doubledPairing A) X (fun _ => 0) c P.hbar 2 := by
        unfold JetEmbedding.effFiniteEta
        have hpb : P.bound = (B + 1) + 3 := rfl
        have hsub : ({0, 2} : Finset ℕ) ⊆ Finset.range (P.bound - 2) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_range, hpb]
          omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by decide)]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          unfold JetEmbedding.effEtaOrder
          have hz : ∀ e : Fin (k + 2) → AnnulusIdx A βDead,
              (bcovEmb A).effWordBracket (doubledPairing A) (X ∘ e) ((fun _ => 0) ∘ e) (c ∘ e) P.hbar = 0 :=
            fun e => effWordBracket_openClosed3_other A (B + 1) hk.1 hk.2 (X ∘ e) (c ∘ e)
          rw [Finset.sum_eq_zero fun e _ => hz e, smul_zero]
      rw [hsplit_eta, map_add,
        openProj_annulus_tree_eq A B lam YDead cDead hDead_head,
        openProj_annulus_oneLoop_eq K B lam YDead cDead hDead_mem,
        ← TensorProduct.add_tmul, ← add_smul, ← sub_eq_add_neg]

/-- The value `6 w` of `lam²` for which the anomaly cancels, where `w` is the weight of the square graph. -/
def criticalCouplingSq : ℂ := 6 * squareGraphWeight

/-- This value is not zero. -/
theorem criticalCouplingSq_ne_zero : criticalCouplingSq ≠ 0 := by
  unfold criticalCouplingSq
  exact mul_ne_zero (by norm_num) squareGraphWeight_ne_zero

end AnnulusAnomaly

end BCOV
end

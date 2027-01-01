module

public import BCOV.MultilinearEvaluation
public import BCOV.UniversalSymmetries

/-!
# The evaluation at a large rank is injective

There are no relations between the supertraces of words for `gl(K|K)` which hold with at most `K` letters: for `p ≤ K` the evaluation of
the universal algebra at the rank `K` is injective on the terms with `p` letters `A` (`lqt_alg_injective`), and so is the evaluation of
local functionals (`lqt_in_injective`). This belongs to the theorem of Loday, Quillen and Tsygan.

*Proof.* The map `projUnivAlg K p` is a left inverse (`projUnivAlg_evalUnivAlg`). Consider the product of the traces along the cycles of a
permutation `τ`, and its `p` derivatives in the test fields of a permutation `σ`. They are zero unless `σ` and `τ` are conjugate, and each
permutation which conjugates one to the other gives one term (`extractTensor_permTraceAlg_testTuple`). The letters are odd, so the terms
have the signs of permutations of lists (`listSign`).

In consequence an identity in the universal algebra holds if it holds at every rank (`evalUnivAlg_eq_zero_of_forall`). For example, the
linear changes of the coordinates also act on local functionals (`univSl3In`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof.Pairing hiding blockSign
open HTProof.Pairing.Operator TracedSuperAlg
open scoped Classical

/-- The sign of a permutation as a complex number. -/
def permSignℂ {p : ℕ} (σ : Equiv.Perm (Fin p)) : ℂ :=
  (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)

theorem permSignℂ_one {p : ℕ} : permSignℂ (1 : Equiv.Perm (Fin p)) = 1 := by
  simp [permSignℂ]

theorem permSignℂ_mul {p : ℕ} (σ τ : Equiv.Perm (Fin p)) :
    permSignℂ (σ * τ) = permSignℂ σ * permSignℂ τ := by
  simp [permSignℂ]

theorem permSignℂ_mul_self {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    permSignℂ σ * permSignℂ σ = 1 := by
  unfold permSignℂ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem permSignℂ_swap {p : ℕ} {x y : Fin p} (h : x ≠ y) :
    permSignℂ (Equiv.swap x y) = -1 := by
  simp [permSignℂ, Equiv.Perm.sign_swap h]

/-- A list without repetitions which contains all `p` elements has the length `p`. -/
theorem list_length_eq_of_nodup_mem {p : ℕ} (L : List (Fin p))
    (hnd : L.Nodup) (hmem : ∀ x : Fin p, x ∈ L) : L.length = p := by
  have h1 := List.toFinset_card_of_nodup hnd
  have h2 : L.toFinset = Finset.univ := by ext x; simp [List.mem_toFinset, hmem x]
  rw [h2, Finset.card_univ, Fintype.card_fin] at h1
  exact h1.symm

/-- The permutation which a list of all elements without repetitions gives. -/
def listPerm {p : ℕ} (L : List (Fin p)) (hnd : L.Nodup) (hmem : ∀ x : Fin p, x ∈ L) :
    Equiv.Perm (Fin p) :=
  Equiv.ofBijective
    (fun k : Fin p => L[k.val]'(by rw [list_length_eq_of_nodup_mem L hnd hmem]; exact k.isLt))
    ⟨fun k₁ k₂ heq => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq),
      fun x => by
        rcases List.getElem_of_mem (hmem x) with ⟨i, hi, rfl⟩
        exact ⟨⟨i, by rw [← list_length_eq_of_nodup_mem L hnd hmem]; exact hi⟩, rfl⟩⟩

theorem listPerm_apply {p : ℕ} (L : List (Fin p)) (hnd : L.Nodup) (hmem : ∀ x : Fin p, x ∈ L)
    (k : Fin p) :
    listPerm L hnd hmem k = L[k.val]'(by rw [list_length_eq_of_nodup_mem L hnd hmem]; exact k.isLt) :=
  rfl

/-- The sign of this permutation. -/
def listSign {p : ℕ} (L : List (Fin p)) (hnd : L.Nodup) (hmem : ∀ x : Fin p, x ∈ L) : ℂ :=
  permSignℂ (listPerm L hnd hmem)

theorem listSign_mul_self {p : ℕ} (L : List (Fin p)) (hnd : L.Nodup) (hmem : ∀ x : Fin p, x ∈ L) :
    listSign L hnd hmem * listSign L hnd hmem = 1 :=
  permSignℂ_mul_self _

theorem listSign_congr {p : ℕ} {L₁ L₂ : List (Fin p)} (h : L₁ = L₂)
    (hnd₁ : L₁.Nodup) (hmem₁ : ∀ x : Fin p, x ∈ L₁)
    (hnd₂ : L₂.Nodup) (hmem₂ : ∀ x : Fin p, x ∈ L₂) :
    listSign L₁ hnd₁ hmem₁ = listSign L₂ hnd₂ hmem₂ := by
  subst h; rfl

theorem listSign_finRange (p : ℕ) :
    listSign (List.finRange p) (List.nodup_finRange p) (fun x => List.mem_finRange x) = 1 := by
  unfold listSign
  have hid : listPerm (List.finRange p) (List.nodup_finRange p) (fun x => List.mem_finRange x) = 1 := by
    ext k; simp [listPerm_apply]
  rw [hid, permSignℂ_one]

theorem listSign_map {p : ℕ} (π : Equiv.Perm (Fin p)) (L : List (Fin p))
    (hnd : L.Nodup) (hmem : ∀ x : Fin p, x ∈ L) :
    listSign (L.map π) (hnd.map π.injective) (fun x => List.mem_map.mpr ⟨π⁻¹ x, hmem _, by simp⟩) =
      permSignℂ π * listSign L hnd hmem := by
  unfold listSign
  have hcomp : listPerm (L.map π) (hnd.map π.injective)
      (fun x => List.mem_map.mpr ⟨π⁻¹ x, hmem _, by simp⟩) = π * listPerm L hnd hmem := by
    ext k
    simp [listPerm_apply]
  rw [hcomp, permSignℂ_mul]

/-- If two neighbours are exchanged, the sign changes. -/
theorem listSign_swap_adj {p : ℕ} (A B : List (Fin p)) (x y : Fin p)
    (hnd₁ : (A ++ [x, y] ++ B).Nodup) (hmem₁ : ∀ z : Fin p, z ∈ A ++ [x, y] ++ B)
    (hnd₂ : (A ++ [y, x] ++ B).Nodup) (hmem₂ : ∀ z : Fin p, z ∈ A ++ [y, x] ++ B) :
    listSign (A ++ [y, x] ++ B) hnd₂ hmem₂ = -listSign (A ++ [x, y] ++ B) hnd₁ hmem₁ := by
  have hlen₁ := list_length_eq_of_nodup_mem _ hnd₁ hmem₁
  have hlenA : A.length + 1 < p := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen₁; omega
  let i : Fin p := ⟨A.length, by omega⟩
  let j : Fin p := ⟨A.length + 1, hlenA⟩
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [i, j] at this; omega
  have hperm_eq : listPerm (A ++ [y, x] ++ B) hnd₂ hmem₂ =
      listPerm (A ++ [x, y] ++ B) hnd₁ hmem₁ * Equiv.swap i j := by
    ext k
    simp only [Equiv.Perm.mul_apply, listPerm_apply]
    have hlt_or : k.val < A.length ∨ k.val = A.length ∨ k.val = A.length + 1 ∨ A.length + 1 < k.val := by
      omega
    rcases hlt_or with hlt | heq0 | heq1 | hgt
    · have hki : k ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [i] at this; omega
      have hkj : k ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [j] at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      simp only [List.append_assoc, List.getElem_append_left hlt]
    · have hki : k = i := Fin.ext heq0
      rw [hki, Equiv.swap_apply_left]
      have hsub1 : A.length + 1 - A.length = 1 := by omega
      simp only [i, j, List.append_assoc, List.getElem_append_right (le_refl A.length),
        List.getElem_append_right (Nat.le_succ A.length), Nat.sub_self, hsub1]
      rfl
    · have hkj : k = j := Fin.ext heq1
      rw [hkj, Equiv.swap_apply_right]
      have hsub1 : A.length + 1 - A.length = 1 := by omega
      simp only [i, j, List.append_assoc, List.getElem_append_right (le_refl A.length),
        List.getElem_append_right (Nat.le_succ A.length), Nat.sub_self, hsub1]
      rfl
    · have hki : k ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [i] at this; omega
      have hkj : k ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [j] at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      have hle2 : A.length + 2 ≤ k.val := by omega
      have h1 : (A ++ [y, x] ++ B)[k.val]'(by rw [list_length_eq_of_nodup_mem _ hnd₂ hmem₂]; exact k.isLt) =
          B[k.val - (A.length + 2)]'(by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen₁; omega) := by
        rw [List.getElem_append_right (by simp; omega)]; simp
      have h2 : (A ++ [x, y] ++ B)[k.val]'(by rw [hlen₁]; exact k.isLt) =
          B[k.val - (A.length + 2)]'(by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen₁; omega) := by
        rw [List.getElem_append_right (by simp; omega)]; simp
      rw [h1, h2]
  unfold listSign
  rw [hperm_eq, permSignℂ_mul, permSignℂ_swap hij, mul_neg_one]

/-- The sign if one element moves across a part `T` of the list. -/
theorem listSign_move_right {p : ℕ} (T : List (Fin p)) :
    ∀ (A B : List (Fin p)) (x : Fin p)
      (hnd₁ : (A ++ (x :: T) ++ B).Nodup) (hmem₁ : ∀ z : Fin p, z ∈ A ++ (x :: T) ++ B)
      (hnd₂ : (A ++ (T ++ [x]) ++ B).Nodup) (hmem₂ : ∀ z : Fin p, z ∈ A ++ (T ++ [x]) ++ B),
      listSign (A ++ (T ++ [x]) ++ B) hnd₂ hmem₂ =
        (if T.length % 2 = 1 then (-1 : ℂ) else 1) * listSign (A ++ (x :: T) ++ B) hnd₁ hmem₁ := by
  induction T with
  | nil =>
    intro A B x hnd₁ hmem₁ hnd₂ hmem₂
    simp only [List.nil_append, List.length_nil, Nat.zero_mod, zero_ne_one, ↓reduceIte, one_mul]
  | cons y T' ih =>
    intro A B x hnd₁ hmem₁ hnd₂ hmem₂
    have heq₁ : A ++ (x :: y :: T') ++ B = A ++ [x, y] ++ (T' ++ B) := by simp [List.append_assoc]
    have hnd_mid : (A ++ [y, x] ++ (T' ++ B)).Nodup := by
      have hp : (A ++ [x, y] ++ (T' ++ B)).Perm (A ++ [y, x] ++ (T' ++ B)) :=
        ((List.Perm.swap y x []).append_left A).append_right (T' ++ B)
      exact (hp.nodup_iff).mp (heq₁ ▸ hnd₁)
    have hmem_mid : ∀ z : Fin p, z ∈ A ++ [y, x] ++ (T' ++ B) := fun z => by
      have hp : (A ++ [x, y] ++ (T' ++ B)).Perm (A ++ [y, x] ++ (T' ++ B)) :=
        ((List.Perm.swap y x []).append_left A).append_right (T' ++ B)
      exact hp.subset (heq₁ ▸ hmem₁ z)
    have hswap := listSign_swap_adj A (T' ++ B) x y (heq₁ ▸ hnd₁) (heq₁ ▸ hmem₁) hnd_mid hmem_mid
    have heq_mid : A ++ [y, x] ++ (T' ++ B) = (A ++ [y]) ++ (x :: T') ++ B := by
      simp [List.append_assoc]
    have heq₂ : A ++ ((y :: T') ++ [x]) ++ B = (A ++ [y]) ++ (T' ++ [x]) ++ B := by
      simp [List.append_assoc]
    have hrec := ih (A ++ [y]) B x (heq_mid ▸ hnd_mid) (heq_mid ▸ hmem_mid)
      (heq₂ ▸ hnd₂) (heq₂ ▸ hmem₂)
    rw [listSign_congr heq₂ hnd₂ hmem₂ (heq₂ ▸ hnd₂) (heq₂ ▸ hmem₂), hrec,
      ← listSign_congr heq_mid hnd_mid hmem_mid (heq_mid ▸ hnd_mid) (heq_mid ▸ hmem_mid),
      hswap, ← listSign_congr heq₁ hnd₁ hmem₁ (heq₁ ▸ hnd₁) (heq₁ ▸ hmem₁)]
    rw [mul_neg, ← neg_mul]
    congr 1
    simp only [List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one T'.length with h | h
    · have h1 : (T'.length + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (T'.length + 1) % 2 = 0 := by omega
      simp [h, h1]

theorem listSign_rotate_block_one {p : ℕ} (A C B : List (Fin p))
    (hnd₁ : (A ++ C ++ B).Nodup) (hmem₁ : ∀ z : Fin p, z ∈ A ++ C ++ B)
    (hnd₂ : (A ++ C.rotate 1 ++ B).Nodup) (hmem₂ : ∀ z : Fin p, z ∈ A ++ C.rotate 1 ++ B) :
    listSign (A ++ C.rotate 1 ++ B) hnd₂ hmem₂ =
      rotSign C.length 1 * listSign (A ++ C ++ B) hnd₁ hmem₁ := by
  cases C with
  | nil =>
    simp only [List.length_nil, rotSign, Nat.zero_sub, zero_mul, Nat.zero_mod,
      zero_ne_one, ↓reduceIte, one_mul]
    exact listSign_congr (by simp) hnd₂ hmem₂ hnd₁ hmem₁
  | cons x T =>
    have hrot : (x :: T).rotate 1 = T ++ [x] := by simp [List.rotate_cons_succ]
    rw [listSign_congr (by rw [hrot]) hnd₂ hmem₂ (by rw [← hrot]; exact hnd₂) (by rw [← hrot]; exact hmem₂)]
    rw [listSign_move_right T A B x hnd₁ hmem₁]
    simp [rotSign]

theorem listSign_swap_blocks {p : ℕ} (C₁ : List (Fin p)) :
    ∀ (A C₂ B : List (Fin p))
      (hnd₁ : (A ++ (C₁ ++ C₂) ++ B).Nodup) (hmem₁ : ∀ z : Fin p, z ∈ A ++ (C₁ ++ C₂) ++ B)
      (hnd₂ : (A ++ (C₂ ++ C₁) ++ B).Nodup) (hmem₂ : ∀ z : Fin p, z ∈ A ++ (C₂ ++ C₁) ++ B),
      listSign (A ++ (C₂ ++ C₁) ++ B) hnd₂ hmem₂ =
        (if C₁.length % 2 = 1 ∧ C₂.length % 2 = 1 then (-1 : ℂ) else 1) *
          listSign (A ++ (C₁ ++ C₂) ++ B) hnd₁ hmem₁ := by
  induction C₁ with
  | nil =>
    intro A C₂ B hnd₁ hmem₁ hnd₂ hmem₂
    simp only [List.length_nil, Nat.zero_mod, zero_ne_one, false_and, ↓reduceIte, one_mul]
    exact listSign_congr (by simp) hnd₂ hmem₂ hnd₁ hmem₁
  | cons x T ih =>
    intro A C₂ B hnd₁ hmem₁ hnd₂ hmem₂
    have heq₁ : A ++ ((x :: T) ++ C₂) ++ B = (A ++ [x]) ++ (T ++ C₂) ++ B := by
      simp [List.append_assoc]
    have hmid_perm : (A ++ ((x :: T) ++ C₂) ++ B).Perm ((A ++ [x]) ++ (C₂ ++ T) ++ B) := by
      rw [heq₁]
      exact (List.perm_append_comm.append_left (A ++ [x])).append_right B
    have hnd_mid : ((A ++ [x]) ++ (C₂ ++ T) ++ B).Nodup := hmid_perm.nodup_iff.mp hnd₁
    have hmem_mid : ∀ z : Fin p, z ∈ (A ++ [x]) ++ (C₂ ++ T) ++ B := fun z =>
      hmid_perm.subset (hmem₁ z)
    have hstep1 := ih (A ++ [x]) C₂ B (heq₁ ▸ hnd₁) (heq₁ ▸ hmem₁) hnd_mid hmem_mid
    have heq_mid : (A ++ [x]) ++ (C₂ ++ T) ++ B = A ++ (x :: C₂) ++ (T ++ B) := by
      simp [List.append_assoc]
    have heq₂ : A ++ (C₂ ++ (x :: T)) ++ B = A ++ (C₂ ++ [x]) ++ (T ++ B) := by
      simp [List.append_assoc]
    have hstep2 := listSign_move_right C₂ A (T ++ B) x (heq_mid ▸ hnd_mid) (heq_mid ▸ hmem_mid)
      (heq₂ ▸ hnd₂) (heq₂ ▸ hmem₂)
    rw [listSign_congr heq₂ hnd₂ hmem₂ (heq₂ ▸ hnd₂) (heq₂ ▸ hmem₂), hstep2,
      ← listSign_congr heq_mid hnd_mid hmem_mid (heq_mid ▸ hnd_mid) (heq_mid ▸ hmem_mid),
      hstep1, ← listSign_congr heq₁ hnd₁ hmem₁ (heq₁ ▸ hnd₁) (heq₁ ▸ hmem₁), ← mul_assoc]
    congr 1
    simp only [List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one T.length with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one C₂.length with h2 | h2
    · have h1' : (T.length + 1) % 2 = 1 := by omega
      simp [h1, h2, h1']
    · have h1' : (T.length + 1) % 2 = 1 := by omega
      simp [h1, h2, h1']
    · have h1' : (T.length + 1) % 2 = 0 := by omega
      simp [h1, h2, h1']
    · have h1' : (T.length + 1) % 2 = 0 := by omega
      simp [h1, h2, h1']

/-- The product of the traces along a list `M` of cycles, with the sign of the list of their elements. -/
def signedCycleProd {p : ℕ} (q : Fin p → (Fin 3 → ℕ)) (M : List (List (Fin p)))
    (hnd : M.flatten.Nodup) (hmem : ∀ x : Fin p, x ∈ M.flatten) : UnivAlg :=
  listSign M.flatten hnd hmem • (M.map fun c => univTrace (c.map q)).prod

theorem signedCycleProd_congr {p : ℕ} (q : Fin p → (Fin 3 → ℕ)) {M₁ M₂ : List (List (Fin p))}
    (h : M₁ = M₂) (hnd₁ : M₁.flatten.Nodup) (hmem₁ : ∀ x : Fin p, x ∈ M₁.flatten)
    (hnd₂ : M₂.flatten.Nodup) (hmem₂ : ∀ x : Fin p, x ∈ M₂.flatten) :
    signedCycleProd q M₁ hnd₁ hmem₁ = signedCycleProd q M₂ hnd₂ hmem₂ := by
  subst h; rfl

/-- The product does not change if one cycle is rotated. -/
theorem signedCycleProd_rotate_at {p : ℕ} (q : Fin p → (Fin 3 → ℕ))
    (P Q : List (List (Fin p))) (c : List (Fin p)) (k : ℕ)
    (hnd₁ : (P ++ [c] ++ Q).flatten.Nodup) (hmem₁ : ∀ x : Fin p, x ∈ (P ++ [c] ++ Q).flatten)
    (hnd₂ : (P ++ [c.rotate k] ++ Q).flatten.Nodup)
    (hmem₂ : ∀ x : Fin p, x ∈ (P ++ [c.rotate k] ++ Q).flatten) :
    signedCycleProd q (P ++ [c.rotate k] ++ Q) hnd₂ hmem₂ =
      signedCycleProd q (P ++ [c] ++ Q) hnd₁ hmem₁ := by
  induction k with
  | zero =>
    exact signedCycleProd_congr q (by simp) hnd₂ hmem₂ hnd₁ hmem₁
  | succ k ih =>
    have hperm_k : (P ++ [c] ++ Q).flatten.Perm (P ++ [c.rotate k] ++ Q).flatten := by
      simp only [List.flatten_append, List.flatten_singleton]
      exact ((List.rotate_perm c k).symm.append_left P.flatten).append_right Q.flatten
    have hnd_k : (P ++ [c.rotate k] ++ Q).flatten.Nodup := hperm_k.nodup_iff.mp hnd₁
    have hmem_k : ∀ x : Fin p, x ∈ (P ++ [c.rotate k] ++ Q).flatten := fun x =>
      hperm_k.subset (hmem₁ x)
    rw [← ih hnd_k hmem_k]
    have hrot_succ : c.rotate (k + 1) = (c.rotate k).rotate 1 := (List.rotate_rotate c k 1).symm
    have hflat1 : (P ++ [c.rotate k] ++ Q).flatten = P.flatten ++ c.rotate k ++ Q.flatten := by
      simp [List.flatten_append]
    have hflat2 : (P ++ [c.rotate (k + 1)] ++ Q).flatten =
        P.flatten ++ (c.rotate k).rotate 1 ++ Q.flatten := by
      rw [hrot_succ]; simp [List.flatten_append]
    unfold signedCycleProd
    rw [listSign_congr hflat2 hnd₂ hmem₂ (hflat2 ▸ hnd₂) (hflat2 ▸ hmem₂),
      listSign_rotate_block_one P.flatten (c.rotate k) Q.flatten (hflat1 ▸ hnd_k) (hflat1 ▸ hmem_k),
      ← listSign_congr hflat1 hnd_k hmem_k (hflat1 ▸ hnd_k) (hflat1 ▸ hmem_k)]
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      hrot_succ, List.map_rotate, univTrace_rotate, List.length_map, List.length_rotate,
      mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    have hsq := rotSign_mul_self c.length 1
    linear_combination listSign (P ++ [c.rotate k] ++ Q).flatten hnd_k hmem_k * rotSign c.length k * hsq

/-- The product does not depend on the order of the cycles. -/
theorem signedCycleProd_perm {p : ℕ} (q : Fin p → (Fin 3 → ℕ)) {M₁ M₂ : List (List (Fin p))}
    (hp : M₁.Perm M₂)
    (hnd₁ : M₁.flatten.Nodup) (hmem₁ : ∀ x : Fin p, x ∈ M₁.flatten)
    (hnd₂ : M₂.flatten.Nodup) (hmem₂ : ∀ x : Fin p, x ∈ M₂.flatten) :
    signedCycleProd q M₁ hnd₁ hmem₁ = signedCycleProd q M₂ hnd₂ hmem₂ := by
  have hgen : ∀ (L₁ L₂ : List (List (Fin p))), L₁.Perm L₂ →
      ∀ (P Q : List (List (Fin p)))
        (hnd₁ : (P ++ L₁ ++ Q).flatten.Nodup) (hmem₁ : ∀ x : Fin p, x ∈ (P ++ L₁ ++ Q).flatten)
        (hnd₂ : (P ++ L₂ ++ Q).flatten.Nodup) (hmem₂ : ∀ x : Fin p, x ∈ (P ++ L₂ ++ Q).flatten),
        signedCycleProd q (P ++ L₁ ++ Q) hnd₁ hmem₁ = signedCycleProd q (P ++ L₂ ++ Q) hnd₂ hmem₂ := by
    intro L₁ L₂ hperm
    induction hperm with
    | nil =>
      intro P Q hnd₁ hmem₁ hnd₂ hmem₂
      exact signedCycleProd_congr q rfl hnd₁ hmem₁ hnd₂ hmem₂
    | @cons c l₁ l₂ _ ih =>
      intro P Q hnd₁ hmem₁ hnd₂ hmem₂
      have heq1 : P ++ (c :: l₁) ++ Q = (P ++ [c]) ++ l₁ ++ Q := by simp [List.append_assoc]
      have heq2 : P ++ (c :: l₂) ++ Q = (P ++ [c]) ++ l₂ ++ Q := by simp [List.append_assoc]
      rw [signedCycleProd_congr q heq1 hnd₁ hmem₁ (heq1 ▸ hnd₁) (heq1 ▸ hmem₁),
        signedCycleProd_congr q heq2 hnd₂ hmem₂ (heq2 ▸ hnd₂) (heq2 ▸ hmem₂)]
      exact ih (P ++ [c]) Q _ _ _ _
    | @swap c₂ c₁ l =>
      intro P Q hnd₁ hmem₁ hnd₂ hmem₂
      have hflat1 : (P ++ (c₁ :: c₂ :: l) ++ Q).flatten =
          P.flatten ++ (c₁ ++ c₂) ++ (l.flatten ++ Q.flatten) := by
        simp [List.flatten_append, List.append_assoc]
      have hflat2 : (P ++ (c₂ :: c₁ :: l) ++ Q).flatten =
          P.flatten ++ (c₂ ++ c₁) ++ (l.flatten ++ Q.flatten) := by
        simp [List.flatten_append, List.append_assoc]
      unfold signedCycleProd
      rw [listSign_congr hflat2 hnd₂ hmem₂ (hflat2 ▸ hnd₂) (hflat2 ▸ hmem₂),
        listSign_swap_blocks c₁ P.flatten c₂ (l.flatten ++ Q.flatten)
          (hflat1 ▸ hnd₁) (hflat1 ▸ hmem₁),
        ← listSign_congr hflat1 hnd₁ hmem₁ (hflat1 ▸ hnd₁) (hflat1 ▸ hmem₁)]
      simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      have hcomm := univTrace_comm (c₂.map q) (c₁.map q)
      simp only [List.length_map] at hcomm
      have hprod : univTrace (c₂.map q) * (univTrace (c₁.map q) * (l.map fun c => univTrace (c.map q)).prod) =
          (if c₂.length % 2 = 1 ∧ c₁.length % 2 = 1 then (-1 : ℂ) else 1) •
            (univTrace (c₁.map q) * (univTrace (c₂.map q) * (l.map fun c => univTrace (c.map q)).prod)) := by
        rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc]
      rw [hprod, mul_smul_comm, smul_mul_assoc, smul_smul]
      congr 1
      have hsq : (if c₁.length % 2 = 1 ∧ c₂.length % 2 = 1 then (-1 : ℂ) else 1) *
          (if c₂.length % 2 = 1 ∧ c₁.length % 2 = 1 then (-1 : ℂ) else 1) = 1 := by
        by_cases h1 : c₁.length % 2 = 1 <;> by_cases h2 : c₂.length % 2 = 1 <;> simp [h1, h2]
      rw [mul_comm _ (listSign _ _ _), mul_assoc, hsq, mul_one]
    | @trans l₁ l₂ l₃ hp₁ hp₂ ih₁ ih₂ =>
      intro P Q hnd₁ hmem₁ hnd₃ hmem₃
      have hfp : (P ++ l₁ ++ Q).flatten.Perm (P ++ l₂ ++ Q).flatten := by
        simp only [List.flatten_append]
        exact (hp₁.flatten.append_left P.flatten).append_right Q.flatten
      have hnd₂ : (P ++ l₂ ++ Q).flatten.Nodup := hfp.nodup_iff.mp hnd₁
      have hmem₂ : ∀ x : Fin p, x ∈ (P ++ l₂ ++ Q).flatten := fun x => hfp.subset (hmem₁ x)
      exact (ih₁ P Q hnd₁ hmem₁ hnd₂ hmem₂).trans (ih₂ P Q hnd₂ hmem₂ hnd₃ hmem₃)
  have heq1 : M₁ = [] ++ M₁ ++ [] := by simp
  have heq2 : M₂ = [] ++ M₂ ++ [] := by simp
  rw [signedCycleProd_congr q heq1 hnd₁ hmem₁ (heq1 ▸ hnd₁) (heq1 ▸ hmem₁),
    signedCycleProd_congr q heq2 hnd₂ hmem₂ (heq2 ▸ hnd₂) (heq2 ▸ hmem₂)]
  exact hgen M₁ M₂ hp [] [] _ _ _ _

/-- The product is the same for all lists of the cycles of a permutation. -/
theorem signedCycleProd_eq_of_orbitCycles {p : ℕ} (σ : Equiv.Perm (Fin p))
    (q : Fin p → (Fin 3 → ℕ)) (M₁ M₂ : List (List (Fin p)))
    (hcyc₁ : ∀ c ∈ M₁, ∃ x : Fin p, c = orbitCycle σ x)
    (hcyc₂ : ∀ c ∈ M₂, ∃ x : Fin p, c = orbitCycle σ x)
    (hnd₁ : M₁.flatten.Nodup) (hmem₁ : ∀ x : Fin p, x ∈ M₁.flatten)
    (hnd₂ : M₂.flatten.Nodup) (hmem₂ : ∀ x : Fin p, x ∈ M₂.flatten) :
    signedCycleProd q M₁ hnd₁ hmem₁ = signedCycleProd q M₂ hnd₂ hmem₂ := by
  -- Helper: if `y ∈ orbitCycle σ x`, then `orbitCycle σ y` is a rotation of `orbitCycle σ x`.
  have horb_rot : ∀ x y : Fin p, y ∈ orbitCycle σ x →
      ∃ k : ℕ, (orbitCycle σ x).rotate k = orbitCycle σ y := by
    intro x y hy
    rcases List.getElem_of_mem hy with ⟨k, hk, hy_eq⟩
    have hy_pow : (σ ^ k) x = y := (orbitCycle_getElem σ x k hk).symm.trans hy_eq
    have hpow_comm : ∀ m : ℕ, (σ ^ m) y = (σ ^ (m + k)) x := fun m => by
      rw [← hy_pow, ← Equiv.Perm.mul_apply, ← pow_add]
    have hlen_eq : orbitLen σ y = orbitLen σ x := by
      have h1 : (σ ^ orbitLen σ x) y = y := by
        rw [hpow_comm, add_comm, pow_add, Equiv.Perm.mul_apply, orbitLen_pow_apply, hy_pow]
      have h2 : (σ ^ orbitLen σ y) x = x := by
        apply (σ ^ k).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm k, pow_add, Equiv.Perm.mul_apply,
          hy_pow, orbitLen_pow_apply]
      have hle1 : orbitLen σ y ≤ orbitLen σ x := by
        by_contra hgt; push Not at hgt
        exact orbitLen_min σ y (orbitLen_pos σ x) hgt h1
      have hle2 : orbitLen σ x ≤ orbitLen σ y := by
        by_contra hgt; push Not at hgt
        exact orbitLen_min σ x (orbitLen_pos σ y) hgt h2
      omega
    refine ⟨k, ?_⟩
    apply List.ext_getElem
    · rw [List.length_rotate, orbitCycle_length, orbitCycle_length, hlen_eq]
    · intro i hi1 hi2
      rw [List.getElem_rotate, orbitCycle_getElem, orbitCycle_getElem, hpow_comm,
        orbitCycle_length]
      have hdiv : i + k = orbitLen σ x * ((i + k) / orbitLen σ x) + (i + k) % orbitLen σ x :=
        (Nat.div_add_mod (i + k) (orbitLen σ x)).symm
      have hper : ∀ n : ℕ, (σ ^ (orbitLen σ x * n)) x = x := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, orbitLen_pow_apply, ihn]
      conv_rhs => rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hper]
  -- Rotate each cycle `c` in a suffix `S` of `M₂` to match the unique cycle of `M₁` containing `c[0]`.
  have hrot_suffix : ∀ (S P : List (List (Fin p))),
      (∀ c ∈ S, ∃ x : Fin p, c = orbitCycle σ x) →
      ∀ (hnd : (P ++ S).flatten.Nodup) (hmem : ∀ x : Fin p, x ∈ (P ++ S).flatten),
      ∃ (S' : List (List (Fin p))) (hnd' : (P ++ S').flatten.Nodup)
        (hmem' : ∀ x : Fin p, x ∈ (P ++ S').flatten),
        (∀ c ∈ S', c ∈ M₁) ∧
        signedCycleProd q (P ++ S) hnd hmem = signedCycleProd q (P ++ S') hnd' hmem' := by
    intro S
    induction S with
    | nil =>
      intro P _ hnd hmem
      exact ⟨[], hnd, hmem, fun _ h => (List.not_mem_nil h).elim, rfl⟩
    | cons c rest ih =>
      intro P hS hnd hmem
      rcases hS c List.mem_cons_self with ⟨x, rfl⟩
      have hx_mem : x ∈ M₁.flatten := hmem₁ x
      rcases List.mem_flatten.mp hx_mem with ⟨c₁, hc₁_M₁, hx_c₁⟩
      rcases hcyc₁ c₁ hc₁_M₁ with ⟨y, rfl⟩
      have hy_mem : y ∈ orbitCycle σ x := by
        rcases horb_rot y x hx_c₁ with ⟨k, hk⟩
        have hy0 : y ∈ orbitCycle σ y := mem_orbitCycle_self σ y
        have hperm := List.rotate_perm (orbitCycle σ y) k
        rw [hk] at hperm
        exact hperm.symm.subset hy0
      rcases horb_rot x y hy_mem with ⟨k, hk⟩
      have hheq1 : P ++ (orbitCycle σ x :: rest) = P ++ [orbitCycle σ x] ++ rest := by simp
      have hfp : (P ++ [orbitCycle σ x] ++ rest).flatten.Perm
          (P ++ [(orbitCycle σ x).rotate k] ++ rest).flatten := by
        simp only [List.flatten_append, List.flatten_singleton]
        exact ((List.rotate_perm _ k).symm.append_left P.flatten).append_right rest.flatten
      have hnd_rot : (P ++ [(orbitCycle σ x).rotate k] ++ rest).flatten.Nodup :=
        hfp.nodup_iff.mp (hheq1 ▸ hnd)
      have hmem_rot : ∀ z : Fin p, z ∈ (P ++ [(orbitCycle σ x).rotate k] ++ rest).flatten :=
        fun z => hfp.subset (hheq1 ▸ hmem z)
      have hstep1 := (signedCycleProd_rotate_at q P rest (orbitCycle σ x) k
        (hheq1 ▸ hnd) (hheq1 ▸ hmem) hnd_rot hmem_rot).symm
      have hheq3 : P ++ [(orbitCycle σ x).rotate k] ++ rest = (P ++ [orbitCycle σ y]) ++ rest := by
        simp [hk, List.append_assoc]
      rcases ih (P ++ [orbitCycle σ y]) (fun c' hc' => hS c' (List.mem_cons_of_mem _ hc'))
          (hheq3 ▸ hnd_rot) (hheq3 ▸ hmem_rot) with ⟨rest', hnd', hmem', hsub', hstep2⟩
      have hheq4 : (P ++ [orbitCycle σ y]) ++ rest' = P ++ (orbitCycle σ y :: rest') := by
        simp [List.append_assoc]
      refine ⟨orbitCycle σ y :: rest', hheq4 ▸ hnd', hheq4 ▸ hmem', ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hmem_r
        · exact hc₁_M₁
        · exact hsub' c' hmem_r
      · calc signedCycleProd q (P ++ (orbitCycle σ x :: rest)) hnd hmem
            = signedCycleProd q (P ++ [orbitCycle σ x] ++ rest) (hheq1 ▸ hnd) (hheq1 ▸ hmem) :=
              signedCycleProd_congr q hheq1 _ _ _ _
          _ = signedCycleProd q (P ++ [(orbitCycle σ x).rotate k] ++ rest) hnd_rot hmem_rot := hstep1
          _ = signedCycleProd q ((P ++ [orbitCycle σ y]) ++ rest) (hheq3 ▸ hnd_rot) (hheq3 ▸ hmem_rot) :=
              signedCycleProd_congr q hheq3 _ _ _ _
          _ = signedCycleProd q ((P ++ [orbitCycle σ y]) ++ rest') hnd' hmem' := hstep2
          _ = signedCycleProd q (P ++ (orbitCycle σ y :: rest')) (hheq4 ▸ hnd') (hheq4 ▸ hmem') :=
              signedCycleProd_congr q hheq4 _ _ _ _
  rcases hrot_suffix M₂ [] hcyc₂ hnd₂ hmem₂ with ⟨M₂', hnd₂', hmem₂', hsub, hrot_eq⟩
  -- Show `M₁.Perm M₂'`. Both have nodup flattenings covering `Fin p`, and `∀ c ∈ M₂', c ∈ M₁`.
  have hnd_list : ∀ L : List (List (Fin p)), (∀ c ∈ L, c ≠ []) → L.flatten.Nodup → L.Nodup := by
    intro L hne hflat
    induction L with
    | nil => exact List.nodup_nil
    | cons c rest ih =>
      rw [List.flatten_cons, List.nodup_append] at hflat
      rw [List.nodup_cons]
      refine ⟨fun hmem_c => ?_, ih (fun c' hc' => hne c' (List.mem_cons_of_mem _ hc')) hflat.2.1⟩
      have hc_ne := hne c List.mem_cons_self
      cases hc_eq : c with
      | nil => exact hc_ne hc_eq
      | cons z _ =>
        exact hflat.2.2 z (hc_eq ▸ List.mem_cons_self) z
          (List.mem_flatten.mpr ⟨c, hmem_c, hc_eq ▸ List.mem_cons_self⟩) rfl
  have hM₁_ne : ∀ c ∈ M₁, c ≠ [] := fun c hc => by
    rcases hcyc₁ c hc with ⟨x, rfl⟩; exact orbitCycle_ne_nil σ x
  have hM₂'_ne : ∀ c ∈ M₂', c ≠ [] := fun c hc => hM₁_ne c (hsub c hc)
  have hperm_M : M₁.Perm M₂' := by
    refine (List.perm_ext_iff_of_nodup (hnd_list M₁ hM₁_ne hnd₁)
      (hnd_list M₂' hM₂'_ne hnd₂')).mpr fun c => ⟨fun hc1 => ?_, fun hc2 => hsub c hc2⟩
    have hc_ne := hM₁_ne c hc1
    cases hc_eq : c with
    | nil => exact (hc_ne hc_eq).elim
    | cons z rest =>
      have hz_mem : z ∈ M₂'.flatten := hmem₂' z
      rcases List.mem_flatten.mp hz_mem with ⟨c', hc'_M₂', hz_c'⟩
      have hc'_M₁ := hsub c' hc'_M₂'
      have hcc' : c = c' := by
        have hget : ∀ L : List (List (Fin p)), L.flatten.Nodup →
            ∀ a ∈ L, ∀ b ∈ L, z ∈ a → z ∈ b → a = b := by
          intro L hfl
          induction L with
          | nil => intro a ha; exact (List.not_mem_nil ha).elim
          | cons u rest ihl =>
            rw [List.flatten_cons, List.nodup_append] at hfl
            intro a ha b hb hza hzb
            rcases List.mem_cons.mp ha with rfl | ha' <;>
              rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact (hfl.2.2 z hza z (List.mem_flatten.mpr ⟨b, hb', hzb⟩) rfl).elim
            · exact (hfl.2.2 z hzb z (List.mem_flatten.mpr ⟨a, ha', hza⟩) rfl).elim
            · exact ihl hfl.2.1 a ha' b hb' hza hzb
        exact hget M₁ hnd₁ c hc1 c' hc'_M₁ (hc_eq ▸ List.mem_cons_self) hz_c'
      rw [← hc_eq, hcc']
      exact hc'_M₂'
  calc signedCycleProd q M₁ hnd₁ hmem₁
      = signedCycleProd q M₂' hnd₂' hmem₂' := signedCycleProd_perm q hperm_M hnd₁ hmem₁ hnd₂' hmem₂'
    _ = signedCycleProd q ([] ++ M₂) hnd₂ hmem₂ := hrot_eq.symm
    _ = signedCycleProd q M₂ hnd₂ hmem₂ := rfl

/-- The product of traces for a conjugate permutation. -/
theorem signedCycleProd_conj {p : ℕ} (τ π : Equiv.Perm (Fin p)) (q : Fin p → (Fin 3 → ℕ)) :
    listSign (cyclesOf (π * τ * π⁻¹)).flatten
        (cyclesOf_spec (π * τ * π⁻¹)).2.1 (cyclesOf_spec (π * τ * π⁻¹)).2.2 •
      univPermTrace p (π * τ * π⁻¹) (q ∘ ⇑π⁻¹) =
    permSignℂ π •
      (listSign (cyclesOf τ).flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2 •
        univPermTrace p τ q) := by
  let σ := π * τ * π⁻¹
  let M₂ := (cyclesOf τ).map (List.map π)
  have hflat₂ : M₂.flatten = (cyclesOf τ).flatten.map π :=
    List.map_flatten.symm
  have hnd₂ : M₂.flatten.Nodup := by
    rw [hflat₂]; exact (cyclesOf_spec τ).2.1.map π.injective
  have hmem₂ : ∀ x : Fin p, x ∈ M₂.flatten := fun x => by
    rw [hflat₂]; exact List.mem_map.mpr ⟨π⁻¹ x, (cyclesOf_spec τ).2.2 _, by simp⟩
  have hpow_conj : ∀ (k : ℕ) (x : Fin p), (σ ^ k) (π x) = π ((τ ^ k) x) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      simp
  have hcyc₂ : ∀ c ∈ M₂, ∃ x : Fin p, c = orbitCycle σ x := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    rcases (cyclesOf_spec τ).1 c₀ hc₀ with ⟨x, rfl⟩
    refine ⟨π x, ?_⟩
    have hlen : orbitLen σ (π x) = orbitLen τ x := by
      have h1 : (σ ^ orbitLen τ x) (π x) = π x := by
        rw [hpow_conj, orbitLen_pow_apply]
      have h2 : (τ ^ orbitLen σ (π x)) x = x := by
        apply π.injective; rw [← hpow_conj, orbitLen_pow_apply]
      have hle1 : orbitLen σ (π x) ≤ orbitLen τ x := by
        by_contra hgt; push Not at hgt
        exact orbitLen_min σ (π x) (orbitLen_pos τ x) hgt h1
      have hle2 : orbitLen τ x ≤ orbitLen σ (π x) := by
        by_contra hgt; push Not at hgt
        exact orbitLen_min τ x (orbitLen_pos σ (π x)) hgt h2
      omega
    apply List.ext_getElem
    · simp [orbitCycle_length, hlen]
    · intro i hi1 hi2
      rw [List.getElem_map, orbitCycle_getElem τ x i (by simpa using hi1),
        orbitCycle_getElem σ (π x) i hi2, hpow_conj]
  have heq := signedCycleProd_eq_of_orbitCycles σ (q ∘ ⇑π⁻¹) (cyclesOf σ) M₂
    (cyclesOf_spec σ).1 hcyc₂ (cyclesOf_spec σ).2.1 (cyclesOf_spec σ).2.2 hnd₂ hmem₂
  change signedCycleProd (q ∘ ⇑π⁻¹) (cyclesOf σ) _ _ = _
  rw [heq]
  unfold signedCycleProd univPermTrace
  rw [listSign_congr hflat₂ hnd₂ hmem₂ (hflat₂ ▸ hnd₂) (hflat₂ ▸ hmem₂),
    listSign_map π (cyclesOf τ).flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2, smul_smul]
  congr 1
  simp only [M₂, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => by simp

/-- The product of the odd test fields of `σ` in the order of the list `L`, with derivatives. -/
def oddTestProd (K p : ℕ) (hKp : p ≤ K) (σ : Equiv.Perm (Fin p))
    (L : List (Fin p)) (f : Fin p → (Fin 3 → ℕ)) : Alg (bcovOdd (glSuper K)) 3 :=
  (L.map fun x => jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ x)) (f x)).prod

theorem oddTestProd_swap_adj (K p : ℕ) (hKp : p ≤ K) (σ : Equiv.Perm (Fin p))
    (f : Fin p → (Fin 3 → ℕ)) (A B : List (Fin p)) (x y : Fin p) :
    oddTestProd K p hKp σ (A ++ [y, x] ++ B) f = -oddTestProd K p hKp σ (A ++ [x, y] ++ B) f := by
  unfold oddTestProd
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  have hcomm := commute (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ y))
    (.openF (testTuple K p hKp σ x)) (f y) (f x)
  have hodd_x := bcovOdd_testTuple K p hKp σ x
  have hodd_y := bcovOdd_testTuple K p hKp σ y
  simp only [exchange, hodd_x, hodd_y, and_self, ↓reduceIte, neg_one_smul] at hcomm
  rw [hcomm, mul_neg, neg_mul]

theorem oddTestProd_move_right (K p : ℕ) (hKp : p ≤ K) (σ : Equiv.Perm (Fin p))
    (f : Fin p → (Fin 3 → ℕ)) (T : List (Fin p)) :
    ∀ (A B : List (Fin p)) (x : Fin p),
      oddTestProd K p hKp σ (A ++ (T ++ [x]) ++ B) f =
        (if T.length % 2 = 1 then (-1 : ℂ) else 1) • oddTestProd K p hKp σ (A ++ (x :: T) ++ B) f := by
  induction T with
  | nil => intro A B x; simp
  | cons y T' ih =>
    intro A B x
    have h1 : A ++ ((y :: T') ++ [x]) ++ B = (A ++ [y]) ++ (T' ++ [x]) ++ B := by
      simp [List.append_assoc]
    have h2 : (A ++ [y]) ++ (x :: T') ++ B = A ++ [y, x] ++ (T' ++ B) := by
      simp [List.append_assoc]
    have h3 : A ++ [x, y] ++ (T' ++ B) = A ++ (x :: y :: T') ++ B := by
      simp [List.append_assoc]
    rw [h1, ih (A ++ [y]) B x, h2, oddTestProd_swap_adj, h3, smul_neg, ← neg_smul]
    congr 1
    simp only [List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one T'.length with h | h
    · have h' : (T'.length + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (T'.length + 1) % 2 = 0 := by omega
      simp [h, h']

/-- If two elements of the list are exchanged, the product changes its sign. -/
theorem oddTestProd_map_swap (K p : ℕ) (hKp : p ≤ K) (σ : Equiv.Perm (Fin p))
    (f : Fin p → (Fin 3 → ℕ)) (L : List (Fin p)) (hnd : L.Nodup) (hmem : ∀ x : Fin p, x ∈ L)
    (a b : Fin p) (hab : a ≠ b) :
    oddTestProd K p hKp σ (L.map (Equiv.swap a b)) f = -oddTestProd K p hKp σ L f := by
  -- Split `L = P ++ [u] ++ Q ++ [v] ++ R` where `{u, v} = {a, b}`.
  have hsplit : ∀ (u v : Fin p) (P Q R : List (Fin p)),
      u ≠ v → u ∉ P → u ∉ Q → u ∉ R → v ∉ P → v ∉ Q → v ∉ R →
      oddTestProd K p hKp σ ((P ++ [u] ++ Q ++ [v] ++ R).map (Equiv.swap u v)) f =
        -oddTestProd K p hKp σ (P ++ [u] ++ Q ++ [v] ++ R) f := by
    intro u v P Q R huv huP huQ huR hvP hvQ hvR
    have hfix : ∀ M : List (Fin p), u ∉ M → v ∉ M → M.map (Equiv.swap u v) = M := by
      intro M huM hvM
      conv_rhs => rw [← List.map_id M]
      refine List.map_congr_left fun z hz => ?_
      have hzu : z ≠ u := fun h => huM (h ▸ hz)
      have hzv : z ≠ v := fun h => hvM (h ▸ hz)
      exact Equiv.swap_apply_of_ne_of_ne hzu hzv
    have hmap : (P ++ [u] ++ Q ++ [v] ++ R).map (Equiv.swap u v) = P ++ [v] ++ Q ++ [u] ++ R := by
      simp only [List.map_append, List.map_singleton, hfix P huP hvP, hfix Q huQ hvQ, hfix R huR hvR,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [hmap]
    -- Move `u` right across `Q`: `P ++ [u] ++ Q ++ [v] ++ R` -> `P ++ Q ++ [u, v] ++ R`
    have hm1 : P ++ [u] ++ Q ++ [v] ++ R = P ++ (u :: Q) ++ ([v] ++ R) := by simp [List.append_assoc]
    have hm2 : P ++ (Q ++ [u]) ++ ([v] ++ R) = (P ++ Q) ++ [u, v] ++ R := by simp [List.append_assoc]
    have hm3 : (P ++ Q) ++ [v, u] ++ R = P ++ (Q ++ [v]) ++ ([u] ++ R) := by simp [List.append_assoc]
    have hm4 : P ++ (v :: Q) ++ ([u] ++ R) = P ++ [v] ++ Q ++ [u] ++ R := by simp [List.append_assoc]
    have hstep1 := oddTestProd_move_right K p hKp σ f Q P ([v] ++ R) u
    have hstep2 := oddTestProd_move_right K p hKp σ f Q P ([u] ++ R) v
    have hstep_sw := oddTestProd_swap_adj K p hKp σ f (P ++ Q) R u v
    -- `hstep2` says `P ++ Q ++ [v] ++ [u] ++ R = s • (P ++ [v] ++ Q ++ [u] ++ R)`.
    -- `hstep1` says `P ++ Q ++ [u] ++ [v] ++ R = s • (P ++ [u] ++ Q ++ [v] ++ R)`.
    rw [← hm4]
    have hs_sq : (if Q.length % 2 = 1 then (-1 : ℂ) else 1) *
        (if Q.length % 2 = 1 then (-1 : ℂ) else 1) = 1 := by split_ifs <;> norm_num
    calc oddTestProd K p hKp σ (P ++ (v :: Q) ++ ([u] ++ R)) f
        = (if Q.length % 2 = 1 then (-1 : ℂ) else 1) •
            oddTestProd K p hKp σ (P ++ (Q ++ [v]) ++ ([u] ++ R)) f := by
          rw [hstep2, smul_smul, hs_sq, one_smul]
      _ = (if Q.length % 2 = 1 then (-1 : ℂ) else 1) •
            (-oddTestProd K p hKp σ ((P ++ Q) ++ [u, v] ++ R) f) := by
          rw [← hm3, hstep_sw]
      _ = -((if Q.length % 2 = 1 then (-1 : ℂ) else 1) •
            oddTestProd K p hKp σ (P ++ (Q ++ [u]) ++ ([v] ++ R)) f) := by
          rw [smul_neg, hm2]
      _ = -oddTestProd K p hKp σ (P ++ [u] ++ Q ++ [v] ++ R) f := by
          rw [hstep1, smul_smul, hs_sq, one_smul, ← hm1]
  rcases List.append_of_mem (hmem a) with ⟨L₁, L₂, rfl⟩
  have hnd_ab := hnd
  rw [List.nodup_append] at hnd_ab
  rcases hnd_ab with ⟨hnd1, hnd2, hdisj12⟩
  rw [List.nodup_cons] at hnd2
  have hb_in : b ∈ L₁ ∨ b ∈ L₂ := by
    have hb := hmem b
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with h1 | h2 | h3
    · exact Or.inl h1
    · exact (hab h2.symm).elim
    · exact Or.inr h3
  rcases hb_in with hb1 | hb2
  · rcases List.append_of_mem hb1 with ⟨P, Q, rfl⟩
    rw [List.nodup_append] at hnd1
    rcases hnd1 with ⟨_, hndQ, hdisjPQ⟩
    rw [List.nodup_cons] at hndQ
    have heq : (P ++ b :: Q) ++ a :: L₂ = P ++ [b] ++ Q ++ [a] ++ L₂ := by simp [List.append_assoc]
    rw [heq, Equiv.swap_comm]
    refine hsplit b a P Q L₂ hab.symm
      (fun h => hdisjPQ b h b List.mem_cons_self rfl)
      hndQ.1
      (fun h => hdisj12 b (List.mem_append_right _ List.mem_cons_self) b (List.mem_cons_of_mem _ h) rfl)
      (fun h => hdisj12 a (List.mem_append_left _ h) a List.mem_cons_self rfl)
      (fun h => hdisj12 a (List.mem_append_right _ (List.mem_cons_of_mem _ h)) a List.mem_cons_self rfl)
      hnd2.1
  · rcases List.append_of_mem hb2 with ⟨Q, R, rfl⟩
    rw [List.nodup_append] at hnd2
    rcases hnd2.2 with ⟨_, hndR, hdisjQR⟩
    rw [List.nodup_cons] at hndR
    have heq : L₁ ++ a :: (Q ++ b :: R) = L₁ ++ [a] ++ Q ++ [b] ++ R := by simp [List.append_assoc]
    rw [heq]
    refine hsplit a b L₁ Q R hab
      (fun h => hdisj12 a h a List.mem_cons_self rfl)
      (fun h => hnd2.1 (List.mem_append_left _ h))
      (fun h => hnd2.1 (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      (fun h => hdisj12 b h b (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) rfl)
      (fun h => hdisjQR b h b List.mem_cons_self rfl)
      hndR.1

theorem oddTestProd_eq_listSign_mul (K p : ℕ) (hKp : p ≤ K) (σ : Equiv.Perm (Fin p))
    (f : Fin p → (Fin 3 → ℕ)) (L : List (Fin p))
    (hnd : L.Nodup) (hmem : ∀ x : Fin p, x ∈ L) :
    oddTestProd K p hKp σ L f = listSign L hnd hmem • oddTestProd K p hKp σ (List.finRange p) f := by
  have hperm_ind : ∀ ρ : Equiv.Perm (Fin p),
      oddTestProd K p hKp σ ((List.finRange p).map ρ) f =
        permSignℂ ρ • oddTestProd K p hKp σ (List.finRange p) f := by
    intro ρ
    induction ρ using Equiv.Perm.swap_induction_on with
    | one => simp [permSignℂ_one]
    | swap_mul ρ' x y hxy ih =>
      have hmap : (List.finRange p).map ⇑(Equiv.swap x y * ρ') =
          ((List.finRange p).map ⇑ρ').map (Equiv.swap x y) := by
        rw [List.map_map]; rfl
      rw [hmap, oddTestProd_map_swap K p hKp σ f ((List.finRange p).map ⇑ρ')
        ((List.nodup_finRange p).map ρ'.injective)
        (fun z => List.mem_map.mpr ⟨ρ'⁻¹ z, List.mem_finRange _, by simp⟩) x y hxy,
        ih, permSignℂ_mul, permSignℂ_swap hxy, neg_one_mul, neg_smul]
  have hL : L = (List.finRange p).map (listPerm L hnd hmem) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, list_length_eq_of_nodup_mem L hnd hmem]
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_finRange]
      rfl
  conv_lhs => rw [hL]
  exact hperm_ind (listPerm L hnd hmem)

/-- The `p`-fold derivative of a product of test fields. -/
theorem diffOpenTuple_oddTestProd (K p : ℕ) (hKp : p ≤ K) (σ : Equiv.Perm (Fin p))
    (L : List (Fin p)) (hnd : L.Nodup) (hmem : ∀ x : Fin p, x ∈ L)
    (f r : Fin p → (Fin 3 → ℕ)) :
    evalOpenZero K (diffOpenTuple K p (testTuple K p hKp σ) r (oddTestProd K p hKp σ L f)) =
      if r = f then algebraMap ℂ ClosedAlg (listSign L hnd hmem) else 0 := by
  have hdiff_zero_of_not : ∀ (M : List (Fin p)) (x : Fin p) (q₀ : Fin 3 → ℕ),
      (∀ y ∈ M, ¬(y = x ∧ f y = q₀)) →
      diffJet (bcovOdd (glSuper K)) 3 (.openF (testTuple K p hKp σ x)) q₀
        (oddTestProd K p hKp σ M f) = 0 := by
    intro M x q₀ hnot
    induction M with
    | nil => exact diffJet_one _ _
    | cons y rest ih =>
      unfold oddTestProd at ih ⊢
      rw [List.map_cons, List.prod_cons, diffJet_mul, diffJet_jet,
        ih (fun z hz => hnot z (List.mem_cons_of_mem _ hz)), mul_zero, add_zero]
      have hne : ¬(testTuple K p hKp σ y = testTuple K p hKp σ x ∧ f y = q₀) := by
        rintro ⟨ha, hq⟩
        exact hnot y List.mem_cons_self ⟨testTuple_injective K p hKp σ ha, hq⟩
      simp [hne]
  by_cases hrf : r = f
  · subst hrf
    simp only [↓reduceIte]
    rw [oddTestProd_eq_listSign_mul K p hKp σ r L hnd hmem, map_smul, map_smul]
    have hbase : ∀ (n : ℕ) (idx : Fin n → Fin p), Function.Injective idx →
        diffOpenTuple K n (fun k => testTuple K p hKp σ (idx k)) (fun k => r (idx k))
          (oddTestProd K p hKp σ ((List.finRange n).map idx) r) = 1 := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro idx hinj
        have hmap : (List.finRange (n + 1)).map idx =
            idx 0 :: (List.finRange n).map (fun k => idx k.succ) := by
          rw [List.finRange_succ, List.map_cons, List.map_map]; rfl
        have hprod : oddTestProd K p hKp σ ((List.finRange (n + 1)).map idx) r =
            jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ (idx 0))) (r (idx 0)) *
              oddTestProd K p hKp σ ((List.finRange n).map fun k => idx k.succ) r := by
          unfold oddTestProd; rw [hmap, List.map_cons, List.prod_cons]
        change diffOpenTuple K n (fun k => testTuple K p hKp σ (idx k.succ)) (fun k => r (idx k.succ))
          (diffJet (bcovOdd (glSuper K)) 3 (.openF (testTuple K p hKp σ (idx 0))) (r (idx 0))
            (oddTestProd K p hKp σ ((List.finRange (n + 1)).map idx) r)) = 1
        rw [hprod, diffJet_mul, diffJet_jet]
        simp only [and_self, ↓reduceIte, one_mul]
        rw [hdiff_zero_of_not _ (idx 0) (r (idx 0)) (by
          intro y hy ⟨hy0, _⟩
          rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
          exact Fin.succ_ne_zero k (hinj hy0)), mul_zero, add_zero]
        exact ih (fun k => idx k.succ) (fun _ _ h => Fin.succ_injective _ (hinj h))
    have h1 := hbase p id Function.injective_id
    simp only [id_eq, List.map_id] at h1
    rw [h1, map_one, Algebra.algebraMap_eq_smul_one]
  · simp only [hrf, ↓reduceIte]
    have hex : ∃ x : Fin p, r x ≠ f x := by
      by_contra hall; push Not at hall; exact hrf (funext hall)
    rcases hex with ⟨x, hx⟩
    rw [diffOpenTuple_eq_zero_of_exists_diffJet_zero K p (testTuple K p hKp σ) r _ x
      (hdiff_zero_of_not L x (r x) (fun y _ ⟨hyx, hfy⟩ => hx (hyx ▸ hfy).symm)), map_zero]

/-- **The** `p`**-fold derivative of a product of traces** along the cycles of `τ` in the test fields of `σ`: a sum over the permutations `π`
with `π τ π⁻¹ = σ`, with signs. -/
theorem extractTensor_permTraceAlg_testTuple (K p : ℕ) (hKp : p ≤ K)
    (σ τ : Equiv.Perm (Fin p)) (q r : Fin p → (Fin 3 → ℕ)) :
    extractTensor K p r (permTraceAlg K p τ q) (testTuple K p hKp σ) =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin p) => π * τ * π⁻¹ = σ),
        if r = q ∘ ⇑π⁻¹ then
          algebraMap ℂ ClosedAlg
            (permSignℂ π * listSign (cyclesOf τ).flatten
              (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2)
        else 0 := by
  -- Step 1: `extractTensor` at `testTuple σ` factors through `evenTestProj K p hKp σ`.
  have hproj : extractTensor K p r (permTraceAlg K p τ q) (testTuple K p hKp σ) =
      evalOpenZero K (diffOpenTuple K p (testTuple K p hKp σ) r
        (evenTestProj K p hKp σ (permTraceAlg K p τ q))) := by
    unfold extractTensor
    have hiter : ∀ (n : ℕ) (idx : Fin n → Fin p) (f' : Fin n → (Fin 3 → ℕ))
        (y : Alg (bcovOdd (glSuper K)) 3),
        diffOpenTuple K n (fun k => testTuple K p hKp σ (idx k)) f' (evenTestProj K p hKp σ y) =
          evenTestProj K p hKp σ (diffOpenTuple K n (fun k => testTuple K p hKp σ (idx k)) f' y) := by
      intro n
      induction n with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro idx f' y
        change diffOpenTuple K n _ _ (diffJet _ 3 (.openF (testTuple K p hKp σ (idx 0))) (f' 0)
            (evenTestProj K p hKp σ y)) = _
        rw [evenTestProj_diffJet K p hKp σ (idx 0) (f' 0) y, ih]
        rfl
    have h1 := hiter p id r (permTraceAlg K p τ q)
    simp only [id_eq] at h1
    rw [h1, evalOpenZero_evenTestProj]
  rw [hproj]
  -- Step 2: Expand `evenTestProj σ (evalTraceAlgFun (cyc.map q))` for each cycle `cyc`.
  let cycleSum (c : List (Fin p)) : Alg (bcovOdd (glSuper K)) 3 :=
    ∑ x ∈ Finset.univ.filter (fun x : Fin p => (σ ^ c.length) x = x),
      ((List.finRange c.length).map fun t =>
        jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ ((σ ^ t.val) x))) (q (c[t]))).prod
  have hev_cycle : ∀ c ∈ cyclesOf τ,
      evenTestProj K p hKp σ (evalTraceAlgFun (glSuper K) (c.map q)) = cycleSum c := by
    intro c hc
    rcases (cyclesOf_spec τ).1 c hc with ⟨y₀, rfl⟩
    have hne : (orbitCycle τ y₀).map q ≠ [] := by
      simp [orbitCycle_ne_nil]
    unfold evalTraceAlgFun
    rw [matStr_glSuper_apply, map_sum]
    have hterm : ∀ i : GlIdx K,
        evenTestProj K p hKp σ (blockSign K i • evalMatWordFun (glSuper K) ((orbitCycle τ y₀).map q) (i, i)) =
          if hi : ∃ x : Fin p, i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩ then
            let x := hi.choose
            if (σ ^ (orbitCycle τ y₀).length) x = x then
              ((List.finRange (orbitCycle τ y₀).length).map fun t =>
                jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ ((σ ^ t.val) x)))
                  (q ((orbitCycle τ y₀)[t]))).prod
            else 0
          else 0 := by
      intro i
      rw [map_smul, evenTestProj_evalMatWordFun K p hKp σ _ hne i i]
      by_cases hi : ∃ x : Fin p, i = Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩
      · simp only [hi, ↓reduceDIte]
        have hx : i = Sum.inl ⟨hi.choose.val, lt_of_lt_of_le hi.choose.isLt hKp⟩ := hi.choose_spec
        have hblk : blockSign K i = 1 := by rw [hx]; rfl
        rw [hblk, one_smul]
        have hiff : (i = Sum.inl ⟨((σ ^ ((orbitCycle τ y₀).map q).length) hi.choose).val,
              lt_of_lt_of_le ((σ ^ ((orbitCycle τ y₀).map q).length) hi.choose).isLt hKp⟩) ↔
            ((σ ^ (orbitCycle τ y₀).length) hi.choose = hi.choose) := by
          constructor
          · intro heq
            have h0 : (⟨hi.choose.val, lt_of_lt_of_le hi.choose.isLt hKp⟩ : Fin K) =
                ⟨((σ ^ ((orbitCycle τ y₀).map q).length) hi.choose).val,
                  lt_of_lt_of_le ((σ ^ ((orbitCycle τ y₀).map q).length) hi.choose).isLt hKp⟩ :=
              Sum.inl.inj (hx.symm.trans heq)
            have h1 : hi.choose.val = ((σ ^ ((orbitCycle τ y₀).map q).length) hi.choose).val :=
              congrArg (Fin.val (n := K)) h0
            rw [List.length_map] at h1
            exact (Fin.ext h1).symm
          · intro heq
            conv_lhs => rw [hx]
            rw [List.length_map, heq]
        by_cases hfix : (σ ^ (orbitCycle τ y₀).length) hi.choose = hi.choose
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hfix)),
            ite_eq_left_of_eq_true _ _ (eq_true hfix)]
          congr 1
          apply List.ext_getElem
          · simp
          · intro t ht1 ht2
            simp only [List.length_map, List.length_finRange] at ht1 ht2
            simp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hfix (hiff.mp h))),
            ite_eq_right_of_eq_false _ _ (eq_false hfix)]
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    -- Reindex from `i : GlIdx K` to `x : Fin p` with `(σ ^ len) x = x`.
    let emb : Fin p → GlIdx K := fun x => Sum.inl ⟨x.val, lt_of_lt_of_le x.isLt hKp⟩
    have hemb_inj : Function.Injective emb := fun x₁ x₂ h => by
      dsimp only [emb] at h
      have h0 : (⟨x₁.val, lt_of_lt_of_le x₁.isLt hKp⟩ : Fin K) =
          ⟨x₂.val, lt_of_lt_of_le x₂.isLt hKp⟩ := Sum.inl.inj h
      exact Fin.ext (congrArg (Fin.val (n := K)) h0)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (by
      intro i _ hnot
      have hno : ¬∃ x : Fin p, i = emb x := fun ⟨x, hx⟩ =>
        hnot (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx.symm⟩)
      simp [emb] at hno; simp [hno])]
    rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    have hsimp : ∀ x : Fin p,
        (if hi : ∃ y : Fin p, emb x = Sum.inl ⟨y.val, lt_of_lt_of_le y.isLt hKp⟩ then
          if (σ ^ (orbitCycle τ y₀).length) hi.choose = hi.choose then
            ((List.finRange (orbitCycle τ y₀).length).map fun t =>
              jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ ((σ ^ t.val) hi.choose)))
                (q ((orbitCycle τ y₀)[t]))).prod
          else 0
        else 0) =
        (if (σ ^ (orbitCycle τ y₀).length) x = x then
          ((List.finRange (orbitCycle τ y₀).length).map fun t =>
            jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ ((σ ^ t.val) x)))
              (q ((orbitCycle τ y₀)[t]))).prod
        else 0) := by
      intro x
      have hex : ∃ y : Fin p, emb x = Sum.inl ⟨y.val, lt_of_lt_of_le y.isLt hKp⟩ := ⟨x, rfl⟩
      have hch : hex.choose = x := hemb_inj hex.choose_spec.symm
      simp only [hex, ↓reduceDIte, hch]
    rw [Finset.sum_congr rfl fun x _ => hsimp x, ← Finset.sum_filter]
  -- Step 3: the product of these sums over `cyclesOf τ` is a sum over the choices `g`.
  let Cs := cyclesOf τ
  let S_g : Finset (Fin Cs.length → Fin p) :=
    Fintype.piFinset fun k : Fin Cs.length => Finset.univ.filter fun x : Fin p => (σ ^ Cs[k].length) x = x
  let termOf (g : Fin Cs.length → Fin p) : Alg (bcovOdd (glSuper K)) 3 :=
    ((List.finRange Cs.length).map fun k =>
      ((List.finRange Cs[k].length).map fun t =>
        jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ ((σ ^ t.val) (g k))))
          (q (Cs[k][t]))).prod).prod
  have hprod_expand : evenTestProj K p hKp σ (permTraceAlg K p τ q) =
      ∑ g ∈ S_g, termOf g := by
    unfold permTraceAlg
    rw [map_list_prod, List.map_map]
    have hmap_cs : (Cs.map (fun c => evenTestProj K p hKp σ (evalTraceAlgFun (glSuper K) (c.map q)))).prod =
        (Cs.map cycleSum).prod := by
      congr 1; exact List.map_congr_left fun c hc => hev_cycle c hc
    change (Cs.map (fun c => evenTestProj K p hKp σ (evalTraceAlgFun (glSuper K) (c.map q)))).prod = _
    rw [hmap_cs]
    -- General expansion of `(L.map cycleSum).prod` for any `L : List (List (Fin p))`.
    have hexp : ∀ (L : List (List (Fin p))),
        (L.map cycleSum).prod =
          ∑ g ∈ Fintype.piFinset (fun k : Fin L.length =>
              Finset.univ.filter fun x : Fin p => (σ ^ L[k].length) x = x),
            ((List.finRange L.length).map fun k =>
              ((List.finRange L[k].length).map fun t =>
                jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ ((σ ^ t.val) (g k))))
                  (q (L[k][t]))).prod).prod := by
      intro L
      induction L with
      | nil =>
        have hpi : Fintype.piFinset (fun k : Fin ([] : List (List (Fin p))).length =>
            Finset.univ.filter fun x : Fin p => (σ ^ ([] : List (List (Fin p)))[k].length) x = x) =
            {Fin.elim0} := by
          ext g; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
          exact ⟨fun _ => funext fun k => k.elim0, fun _ k => k.elim0⟩
        rw [hpi, Finset.sum_singleton]; simp
      | cons c rest ih =>
        rw [List.map_cons, List.prod_cons, ih]
        unfold cycleSum
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun g _ => (g 0, fun k => g k.succ)) ?_ ?_ ?_ ?_
        · intro g hg
          rw [Fintype.mem_piFinset] at hg
          rw [Finset.mem_product, Fintype.mem_piFinset]
          exact ⟨hg 0, fun k => hg k.succ⟩
        · intro g₁ _ g₂ _ h
          funext k; cases k using Fin.cases with
          | zero => exact congrArg Prod.fst h
          | succ k' => exact congrFun (congrArg Prod.snd h) k'
        · intro xg hxg
          rw [Finset.mem_product, Fintype.mem_piFinset] at hxg
          refine ⟨Fin.cons xg.1 xg.2, ?_, Prod.ext (by simp) (by funext k; simp)⟩
          rw [Fintype.mem_piFinset]
          intro k; cases k using Fin.cases with
          | zero => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxg.1).2⟩
          | succ k' => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hxg.2 k')).2⟩
        · intro g _
          have hfr : (List.finRange (c :: rest).length).map (fun k : Fin (c :: rest).length =>
              ((List.finRange (c :: rest)[k].length).map fun t : Fin (c :: rest)[k].length =>
                jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ ((σ ^ t.val) (g k))))
                  (q ((c :: rest)[k][t]))).prod) =
              ((List.finRange c.length).map fun t : Fin c.length =>
                jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ ((σ ^ t.val) (g 0))))
                  (q (c[t]))).prod ::
              (List.finRange rest.length).map (fun k : Fin rest.length =>
                ((List.finRange rest[k].length).map fun t : Fin rest[k].length =>
                  jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ ((σ ^ t.val) (g k.succ))))
                    (q (rest[k][t]))).prod) := by
            change (List.finRange (rest.length + 1)).map _ = _
            rw [List.finRange_succ, List.map_cons, List.map_map]
            rfl
          rw [hfr, List.prod_cons]
    exact hexp Cs
  rw [hprod_expand, map_sum, map_sum]
  -- Step 4: For each `g ∈ S_g`, associate the list `Lg g : List (Fin p)` of length `p`.
  let Lg (g : Fin Cs.length → Fin p) : List (Fin p) :=
    ((List.finRange Cs.length).map fun k =>
      (List.finRange Cs[k].length).map fun t => (σ ^ t.val) (g k)).flatten
  have hLg_len : ∀ g, (Lg g).length = p := fun g => by
    have h1 : (Lg g).length = Cs.flatten.length := by
      simp only [Lg, List.length_flatten, List.map_map, Function.comp_def, List.length_map,
        List.length_finRange]
      congr 1
      apply List.ext_getElem <;> simp
    rw [h1, list_length_eq_of_nodup_mem _ (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2]
  -- If `¬ (Lg g).Nodup`, then some `z : Fin p` is missing from `Lg g`, so `diffOpenTuple` kills `termOf g`.
  have hlt_of_not_nodup : ∀ (L : List (Fin p)), ¬L.Nodup → L.toFinset.card < L.length := by
    intro L; induction L with
    | nil => intro h; exact (h List.nodup_nil).elim
    | cons a tl ih =>
      intro h
      rw [List.nodup_cons, not_and_or, not_not] at h
      rw [List.toFinset_cons, List.length_cons]
      rcases h with ha | htl
      · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)]
        exact Nat.lt_succ_of_le (List.toFinset_card_le tl)
      · exact lt_of_le_of_lt (Finset.card_insert_le _ _) (Nat.add_lt_add_right (ih htl) 1)
  have hkill_not_nodup : ∀ g : Fin Cs.length → Fin p, ¬(Lg g).Nodup →
      evalOpenZero K (diffOpenTuple K p (testTuple K p hKp σ) r (termOf g)) = 0 := by
    intro g hnot
    have hcard_lt : (Lg g).toFinset.card < p :=
      lt_of_lt_of_eq (hlt_of_not_nodup (Lg g) hnot) (hLg_len g)
    have hex_miss : ∃ z : Fin p, z ∉ Lg g := by
      by_contra hall; push Not at hall
      have huniv : (Lg g).toFinset = Finset.univ := by ext z; simp [List.mem_toFinset, hall z]
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard_lt
      omega
    rcases hex_miss with ⟨z, hz⟩
    rw [diffOpenTuple_eq_zero_of_exists_diffJet_zero K p (testTuple K p hKp σ) r (termOf g) z (by
      have hzero_list : ∀ (M : List (List (Fin p × (Fin 3 → ℕ)))),
          (∀ pr ∈ M.flatten, pr.1 ≠ z) →
          diffJet (bcovOdd (glSuper K)) 3 (.openF (testTuple K p hKp σ z)) (r z)
            ((M.map fun blk => (blk.map fun pr =>
              jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ pr.1)) pr.2).prod).prod) = 0 := by
        intro M hM
        induction M with
        | nil => exact diffJet_one _ _
        | cons blk rest ih =>
          rw [List.map_cons, List.prod_cons, diffJet_mul,
            ih (fun pr hpr => hM pr (List.mem_append_right _ hpr)), mul_zero, add_zero]
          have hblk0 : ∀ L' : List (Fin p × (Fin 3 → ℕ)), (∀ pr ∈ L', pr.1 ≠ z) →
              diffJet (bcovOdd (glSuper K)) 3 (.openF (testTuple K p hKp σ z)) (r z)
                ((L'.map fun pr =>
                  jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ pr.1)) pr.2).prod) = 0 := by
            intro L' hL'
            induction L' with
            | nil => exact diffJet_one _ _
            | cons pr tl ihl =>
              rw [List.map_cons, List.prod_cons, diffJet_mul, diffJet_jet,
                ihl (fun pr' h => hL' pr' (List.mem_cons_of_mem _ h)), mul_zero, add_zero]
              have hne : testTuple K p hKp σ pr.1 ≠ testTuple K p hKp σ z := fun h =>
                hL' pr List.mem_cons_self (testTuple_injective K p hKp σ h)
              simp [hne]
          rw [hblk0 blk (fun pr hpr => hM pr (List.mem_append_left _ hpr)), zero_mul]
      let M : List (List (Fin p × (Fin 3 → ℕ))) :=
        (List.finRange Cs.length).map fun k =>
          (List.finRange Cs[k].length).map fun t => ((σ ^ t.val) (g k), q (Cs[k][t]))
      have hterm_eq : termOf g = (M.map fun blk => (blk.map fun pr =>
          jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ pr.1)) pr.2).prod).prod := by
        unfold termOf M
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun k _ => by simp only [List.map_map, Function.comp_def]
      rw [hterm_eq]
      refine hzero_list M fun pr hpr heq => hz ?_
      rcases List.mem_flatten.mp hpr with ⟨blk, hblk, hpr_blk⟩
      rcases List.mem_map.mp hblk with ⟨k, _, rfl⟩
      rcases List.mem_map.mp hpr_blk with ⟨t, _, rfl⟩
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩,
        List.mem_map.mpr ⟨t, List.mem_finRange t, heq⟩⟩), map_zero]
  -- Step 5: Bijection between `{g ∈ S_g | (Lg g).Nodup}` and `{π : Equiv.Perm (Fin p) | π * τ * π⁻¹ = σ}`.
  let conjSet : Finset (Equiv.Perm (Fin p)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin p) => π * τ * π⁻¹ = σ
  have hcyc_pos : ∀ k : Fin Cs.length, 0 < Cs[k].length := fun k => by
    rcases (cyclesOf_spec τ).1 Cs[k] (List.getElem_mem k.isLt) with ⟨x, hx⟩
    rw [hx]; exact List.length_pos_of_ne_nil (orbitCycle_ne_nil τ x)
  have hcyc_get : ∀ (k : Fin Cs.length) (t : ℕ) (ht : t < Cs[k].length),
      Cs[k][t]'ht = (τ ^ t) (Cs[k][0]'(hcyc_pos k)) := by
    intro k t ht
    rcases (cyclesOf_spec τ).1 Cs[k] (List.getElem_mem k.isLt) with ⟨x, hx⟩
    have h0 : Cs[k][0]'(hcyc_pos k) = x := by
      have hg := orbitCycle_getElem τ x 0 (by rw [← hx]; exact hcyc_pos k)
      simpa [hx] using hg
    rw [h0]
    have hg := orbitCycle_getElem τ x t (by rw [← hx]; exact ht)
    simpa [hx] using hg
  let gOf (π : Equiv.Perm (Fin p)) : Fin Cs.length → Fin p := fun k =>
    π (Cs[k][0]'(hcyc_pos k))
  have hgOf_mem : ∀ π ∈ conjSet, gOf π ∈ S_g.filter (fun g => (Lg g).Nodup) := by
    intro π hπ
    have hconj : π * τ * π⁻¹ = σ := (Finset.mem_filter.mp hπ).2
    have hpow_π : ∀ (m : ℕ) (x : Fin p), (σ ^ m) (π x) = π ((τ ^ m) x) := by
      intro m x
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply, ← hconj]
        simp
    have hLg_eq : Lg (gOf π) = Cs.flatten.map π := by
      unfold Lg
      rw [List.map_flatten]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.length_map, List.length_finRange] at hk1
        simp only [List.getElem_map, List.getElem_finRange]
        apply List.ext_getElem
        · simp
        · intro t ht1 ht2
          simp only [List.length_map, List.length_finRange] at ht1
          simp only [List.getElem_map, List.getElem_finRange, gOf]
          let k' : Fin Cs.length := ⟨k, hk1⟩
          have ht1' : t < Cs[k'].length := by simpa [k', List.getElem_finRange] using ht1
          rw [hpow_π]
          simp only [Fin.cast_mk]
          exact congrArg π (hcyc_get k' t ht1').symm
    rw [Finset.mem_filter]
    refine ⟨?_, by rw [hLg_eq]; exact (cyclesOf_spec τ).2.1.map π.injective⟩
    rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases (cyclesOf_spec τ).1 Cs[k] (List.getElem_mem k.isLt) with ⟨x, hx⟩
    have h0 : Cs[k][0]'(hcyc_pos k) = x := by
      have hg := orbitCycle_getElem τ x 0 (by rw [← hx]; exact hcyc_pos k)
      simpa [hx] using hg
    have hlen : Cs[k].length = orbitLen τ x := by rw [hx, orbitCycle_length]
    simp only [gOf, h0, hlen, hpow_π, orbitLen_pow_apply]
  have hterm_of_gOf : ∀ π ∈ conjSet,
      termOf (gOf π) = oddTestProd K p hKp σ (Cs.flatten.map π) (q ∘ ⇑π⁻¹) := by
    intro π hπ
    have hconj : π * τ * π⁻¹ = σ := (Finset.mem_filter.mp hπ).2
    have hpow_π : ∀ (m : ℕ) (x : Fin p), (σ ^ m) (π x) = π ((τ ^ m) x) := by
      intro m x
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply, ← hconj]
        simp
    let F : Fin p → Alg (bcovOdd (glSuper K)) 3 := fun x =>
      jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ x)) ((q ∘ ⇑π⁻¹) x)
    have hstep_blk : ∀ (k : Fin Cs.length),
        ((List.finRange Cs[k].length).map fun t : Fin Cs[k].length =>
          jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ ((σ ^ t.val) (gOf π k))))
            (q (Cs[k][t]))) =
        Cs[k].map (F ∘ ⇑π) := by
      intro k
      apply List.ext_getElem
      · simp only [List.length_map, List.length_finRange]
      · intro t ht1 ht2
        rw [List.length_map] at ht2
        rw [List.getElem_map, List.getElem_finRange, List.getElem_map]
        have hpos_eq : (σ ^ t) (gOf π k) = π (Cs[k][t]'ht2) := by
          dsimp only [gOf]
          rw [hpow_π, ← hcyc_get k t ht2]
        dsimp only [F, Function.comp_apply]
        simp only [Fin.val_cast, Fin.getElem_fin]
        rw [hpos_eq]
        simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        rfl
    have hlists : ((List.finRange Cs.length).map fun k : Fin Cs.length =>
        ((List.finRange Cs[k].length).map fun t : Fin Cs[k].length =>
          jet (bcovOdd (glSuper K)) (.openF (testTuple K p hKp σ ((σ ^ t.val) (gOf π k))))
            (q (Cs[k][t]))).prod) =
        Cs.map (fun c => (c.map (F ∘ ⇑π)).prod) := by
      apply List.ext_getElem
      · simp only [List.length_map, List.length_finRange]
      · intro k hk1 hk2
        rw [List.length_map] at hk2
        rw [List.getElem_map, List.getElem_finRange, List.getElem_map]
        exact congrArg List.prod (hstep_blk ⟨k, hk2⟩)
    calc termOf (gOf π)
        = (Cs.map (fun c => (c.map (F ∘ ⇑π)).prod)).prod := congrArg List.prod hlists
      _ = ((Cs.map (List.map (F ∘ ⇑π))).map List.prod).prod := by rw [List.map_map]; rfl
      _ = ((Cs.map (List.map (F ∘ ⇑π))).flatten).prod := List.prod_flatten.symm
      _ = (Cs.flatten.map (F ∘ ⇑π)).prod := by rw [← List.map_flatten]
      _ = oddTestProd K p hKp σ (Cs.flatten.map π) (q ∘ ⇑π⁻¹) := by
          unfold oddTestProd; rw [List.map_map]
  -- Restrict sum over `S_g` to `S_g.filter (fun g => (Lg g).Nodup)`, then reindex by the conjugating permutations.
  rw [← Finset.sum_subset (Finset.filter_subset (fun g => (Lg g).Nodup) S_g) (by
    intro g hg hnot
    have hnn : ¬(Lg g).Nodup := fun hnd => hnot (Finset.mem_filter.mpr ⟨hg, hnd⟩)
    exact hkill_not_nodup g hnn)]
  symm
  refine Finset.sum_bij (fun π _ => gOf π) hgOf_mem ?_ ?_ ?_
  · -- This map is injective.
    intro π₁ hπ₁ π₂ hπ₂ heq
    have hconj1 : π₁ * τ * π₁⁻¹ = σ := (Finset.mem_filter.mp hπ₁).2
    have hconj2 : π₂ * τ * π₂⁻¹ = σ := (Finset.mem_filter.mp hπ₂).2
    have hpow : ∀ (π : Equiv.Perm (Fin p)), π * τ * π⁻¹ = σ → ∀ (m : ℕ) (x : Fin p),
        (σ ^ m) (π x) = π ((τ ^ m) x) := by
      intro π hc m x; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply, ← hc]; simp
    apply Equiv.ext
    intro y
    rcases List.mem_flatten.mp ((cyclesOf_spec τ).2.2 y) with ⟨c, hc, hy_c⟩
    rcases List.getElem_of_mem hc with ⟨k, hk, rfl⟩
    rcases List.getElem_of_mem hy_c with ⟨t, ht, rfl⟩
    let k' : Fin Cs.length := ⟨k, hk⟩
    have ht_eq := hcyc_get k' t ht
    have hg_eq : π₁ (Cs[k'][0]'(hcyc_pos k')) = π₂ (Cs[k'][0]'(hcyc_pos k')) :=
      congrFun heq k'
    change π₁ (Cs[k'][t]'ht) = π₂ (Cs[k'][t]'ht)
    rw [ht_eq, ← hpow π₁ hconj1, ← hpow π₂ hconj2, hg_eq]
  · -- It is surjective: every `g ∈ S_g` with `(Lg g).Nodup` defines a conjugator `π`.
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hg_S, hnd_g⟩
    rw [Fintype.mem_piFinset] at hg_S
    have hmem_g : ∀ z : Fin p, z ∈ Lg g := fun z => by
      have hcard : (Lg g).toFinset.card = p := by
        rw [List.toFinset_card_of_nodup hnd_g, hLg_len g]
      have huniv : (Lg g).toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
      exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ z)
    let π : Equiv.Perm (Fin p) :=
      listPerm (Lg g) hnd_g hmem_g *
        (listPerm Cs.flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2)⁻¹
    -- Key formula: `π (Cs[k][t]) = (σ ^ t) (g k)`.
    have hπ_apply : ∀ (k : Fin Cs.length) (t : Fin Cs[k].length),
        π (Cs[k][t]) = (σ ^ t.val) (g k) := by
      have hflat_idx : ∀ (L : List (List (Fin p))) (A : Fin L.length → ℕ → Fin p)
          (k : Fin L.length) (t : Fin L[k].length),
          ∃ pos : ℕ, ∃ hpos1 : pos < L.flatten.length,
            ∃ hpos2 : pos < ((List.finRange L.length).map fun k' =>
                (List.finRange L[k'].length).map fun t' => A k' t'.val).flatten.length,
            L.flatten[pos]'hpos1 = L[k][t] ∧
            ((List.finRange L.length).map fun k' =>
              (List.finRange L[k'].length).map fun t' => A k' t'.val).flatten[pos]'hpos2 = A k t.val := by
        intro L
        induction L with
        | nil => intro _ k; exact k.elim0
        | cons c rest ih =>
          intro A k t
          have hsplit : ((List.finRange (c :: rest).length).map fun j =>
              (List.finRange (c :: rest)[j].length).map fun s => A j s.val).flatten =
              ((List.finRange c.length).map fun s => A 0 s.val) ++
              ((List.finRange rest.length).map fun j =>
                (List.finRange rest[j].length).map fun s => A j.succ s.val).flatten := by
            change ((List.finRange (rest.length + 1)).map _).flatten = _
            rw [List.finRange_succ, List.map_cons, List.flatten_cons, List.map_map]
            rfl
          cases k using Fin.cases with
          | zero =>
            have ht_c : t.val < c.length := t.isLt
            refine ⟨t.val, ?_, ?_, ?_, ?_⟩
            · rw [List.flatten_cons, List.length_append]
              exact Nat.lt_of_lt_of_le ht_c (Nat.le_add_right _ _)
            · rw [hsplit, List.length_append, List.length_map, List.length_finRange]
              exact Nat.lt_of_lt_of_le ht_c (Nat.le_add_right _ _)
            · simp only [List.flatten_cons]
              rw [List.getElem_append_left ht_c]
              rfl
            · simp only [hsplit]
              rw [List.getElem_append_left (by rw [List.length_map, List.length_finRange]; exact ht_c),
                List.getElem_map, List.getElem_finRange]
              simp only [Fin.val_cast]
          | succ k' =>
            rcases ih (fun j s => A j.succ s) k' t with ⟨pos, hp1, hp2, h1, h2⟩
            refine ⟨c.length + pos, ?_, ?_, ?_, ?_⟩
            · rw [List.flatten_cons, List.length_append]; omega
            · rw [hsplit, List.length_append, List.length_map, List.length_finRange]; omega
            · simp only [List.flatten_cons]
              rw [List.getElem_append_right (Nat.le_add_right _ _)]
              simpa [Nat.add_sub_cancel_left] using h1
            · simp only [hsplit]
              rw [List.getElem_append_right (by rw [List.length_map, List.length_finRange]; omega)]
              simpa [Nat.add_sub_cancel_left] using h2
      intro k t
      rcases hflat_idx Cs (fun k' t' => (σ ^ t') (g k')) k t with ⟨pos, hp1, hp2, h1, h2⟩
      have hpos_p : pos < p := by
        rw [← list_length_eq_of_nodup_mem _ (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2]; exact hp1
      have hinv : (listPerm Cs.flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2)⁻¹ (Cs[k][t]) =
          ⟨pos, hpos_p⟩ := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        exact h1.symm
      change listPerm (Lg g) hnd_g hmem_g
          ((listPerm Cs.flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2)⁻¹ (Cs[k][t])) = _
      rw [hinv, listPerm_apply]
      exact h2
    have hconj : π * τ * π⁻¹ = σ := by
      have hmul : π * τ = σ * π := by
        apply Equiv.ext
        intro y
        simp only [Equiv.Perm.mul_apply]
        rcases List.mem_flatten.mp ((cyclesOf_spec τ).2.2 y) with ⟨c, hc, hy_c⟩
        rcases List.getElem_of_mem hc with ⟨k, hk, rfl⟩
        rcases List.getElem_of_mem hy_c with ⟨t, ht, rfl⟩
        let k' : Fin Cs.length := ⟨k, hk⟩
        rcases (cyclesOf_spec τ).1 Cs[k'] (List.getElem_mem hk) with ⟨x, hx⟩
        have hlen : Cs[k'].length = orbitLen τ x := by rw [hx, orbitCycle_length]
        have ht' : t < Cs[k'].length := ht
        have h0x : Cs[k'][0]'(hcyc_pos k') = x := by
          have hg := orbitCycle_getElem τ x 0 (by rw [← hx]; exact hcyc_pos k')
          simpa [hx] using hg
        have hτy : τ (Cs[k'][t]'ht') =
            Cs[k'][(t + 1) % Cs[k'].length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht')) := by
          have h1 : Cs[k'][t]'ht' = (τ ^ t) x := by
            rw [hcyc_get k' t ht', h0x]
          have h2 : Cs[k'][(t + 1) % Cs[k'].length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht')) =
              (τ ^ ((t + 1) % orbitLen τ x)) x := by
            rw [hcyc_get k' ((t + 1) % Cs[k'].length) (Nat.mod_lt _ (Nat.zero_lt_of_lt ht')), h0x, hlen]
          rw [h1, h2]
          by_cases hlt : t + 1 < orbitLen τ x
          · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
          · have heq : t + 1 = orbitLen τ x := by omega
            rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply,
              ← pow_succ', heq, orbitLen_pow_apply]
        change π (τ (Cs[k'][t]'ht')) = σ (π (Cs[k'][t]'ht'))
        have hπ1 := hπ_apply k' ⟨(t + 1) % Cs[k'].length, Nat.mod_lt _ (Nat.zero_lt_of_lt ht')⟩
        have hπ2 := hπ_apply k' ⟨t, ht'⟩
        rw [hτy]
        simp only [Fin.getElem_fin] at hπ1 hπ2 ht' ⊢
        rw [hπ1, hπ2]
        have hfix : (σ ^ Cs[k'].length) (g k') = g k' :=
          (Finset.mem_filter.mp (hg_S k')).2
        simp only [Fin.getElem_fin] at hfix
        by_cases hlt : t + 1 < Cs[k'.val].length
        · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
        · have heq : t + 1 = Cs[k'.val].length := by omega
          rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply,
            ← pow_succ', heq, hfix]
      rw [hmul, mul_inv_cancel_right]
    refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconj⟩, ?_⟩
    funext k
    have h0 := hπ_apply k ⟨0, hcyc_pos k⟩
    simpa [gOf] using h0
  · -- Match summands.
    intro π hπ
    rw [hterm_of_gOf π hπ, diffOpenTuple_oddTestProd K p hKp σ (Cs.flatten.map π)
      ((cyclesOf_spec τ).2.1.map π.injective)
      (fun x => List.mem_map.mpr ⟨π⁻¹ x, (cyclesOf_spec τ).2.2 _, by simp⟩)
      (q ∘ ⇑π⁻¹) r, listSign_map]

/-- The number by which `projUnivAlg` is normalized is a sign. -/
theorem permTensor_testTuple_eq_listSign (K p : ℕ) (hKp : p ≤ K) (σ : Equiv.Perm (Fin p)) :
    permTensor K p σ (testTuple K p hKp σ) =
      listSign (cyclesOf σ).flatten (cyclesOf_spec σ).2.1 (cyclesOf_spec σ).2.2 := by
  unfold permTensor
  rw [extractTensor_permTraceAlg_testTuple K p hKp σ σ (qDist p) (qDist p), map_sum]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin p))]
  · simp [permSignℂ_one, AlgHom.commutes]
  · intro π _ hπ1
    have hne : qDist p ≠ qDist p ∘ ⇑π⁻¹ := fun heq => hπ1 (by
      apply Equiv.ext
      intro x
      have h1 : x = π⁻¹ x := qDist_injective p (congrFun heq x)
      rw [Equiv.Perm.inv_def] at h1
      have h2 := (Equiv.symm_apply_eq π).mp h1.symm
      exact h2.symm)
    split_ifs with h
    · exact (hne h).elim
    · exact map_zero _
  · intro hnot
    exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)).elim

/-- The left inverse of a product of traces times a polynomial in the closed fields. -/
theorem projUnivAlg_permTraceAlg_mul_closed (K p : ℕ) (hKp : p ≤ K)
    (τ : Equiv.Perm (Fin p)) (q : Fin p → (Fin 3 → ℕ)) (c : ClosedAlg) :
    projUnivAlg K p hKp (permTraceAlg K p τ q * closedEmbed K c) =
      univPermTrace p τ q * closedToUniv c := by
  have heval_cl : evalOpenZero K (closedEmbed K c) = c := by
    induction c using Operator.induction (bcovOdd (glSuper 0)) with
    | c z => simp [AlgHom.commutes]
    | j i r =>
      cases i with
      | openF b => exact (glSuper_zero_index_empty b).elim
      | closed I k =>
        have h1 : closedEmbed K (jet (bcovOdd (glSuper 0)) (.closed I k) r) =
            jet (bcovOdd (glSuper K)) (.closed I k) r := by
          unfold closedEmbed; exact Operator.lift_jet _ _ _ (BCOVField.closed I k) r
        rw [h1, evalOpenZero_closedJet]
    | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  have hdiff_cl : ∀ (a : (glSuper K).Index) (r₀ : Fin 3 → ℕ),
      diffJet (bcovOdd (glSuper K)) 3 (.openF a) r₀ (closedEmbed K c) = 0 := by
    intro a r₀
    clear heval_cl
    induction c using Operator.induction (bcovOdd (glSuper 0)) with
    | c z => rw [AlgHom.commutes, diffJet_scalar]
    | j i r =>
      cases i with
      | openF b => exact (glSuper_zero_index_empty b).elim
      | closed I k =>
        have h1 : closedEmbed K (jet (bcovOdd (glSuper 0)) (.closed I k) r) =
            jet (bcovOdd (glSuper K)) (.closed I k) r := by
          unfold closedEmbed; exact Operator.lift_jet _ _ _ (BCOVField.closed I k) r
        rw [h1, diffJet_jet]; simp
    | mul u v hu hv => rw [map_mul, diffJet_mul, hu, hv, zero_mul, mul_zero, add_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  have hdiff_mul_cl : ∀ (n : ℕ) (a : Fin n → (glSuper K).Index) (r' : Fin n → (Fin 3 → ℕ))
      (X : Alg (bcovOdd (glSuper K)) 3),
      diffOpenTuple K n a r' (X * closedEmbed K c) = diffOpenTuple K n a r' X * closedEmbed K c := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro a r' X
      change diffOpenTuple K n _ _ (diffJet _ 3 (.openF (a 0)) (r' 0) (X * closedEmbed K c)) = _
      rw [diffJet_mul, hdiff_cl, mul_zero, add_zero, ih]
      rfl
  have hext_mul : ∀ (σ : Equiv.Perm (Fin p)) (r : Fin p → (Fin 3 → ℕ)),
      extractTensor K p r (permTraceAlg K p τ q * closedEmbed K c) (testTuple K p hKp σ) =
        extractTensor K p r (permTraceAlg K p τ q) (testTuple K p hKp σ) * c := by
    intro σ r
    unfold extractTensor
    rw [hdiff_mul_cl, map_mul, heval_cl]
  -- Evaluate `psiAlg p σ (tensorMapAlg K p (permTraceAlg K p τ q * closedEmbed K c) (testTuple σ))`.
  let Q := openDerivSupport K (permTraceAlg K p τ q * closedEmbed K c) ∪ Finset.univ.image q
  have hQ_sub : openDerivSupport K (permTraceAlg K p τ q * closedEmbed K c) ⊆ Q :=
    Finset.subset_union_left
  have hq_in_Q : ∀ (π : Equiv.Perm (Fin p)), (q ∘ ⇑π⁻¹) ∈ Fintype.piFinset (fun _ : Fin p => Q) := by
    intro π
    rw [Fintype.mem_piFinset]
    intro x
    exact Finset.subset_union_right (Finset.mem_image.mpr ⟨π⁻¹ x, Finset.mem_univ _, rfl⟩)
  have hpsi_σ : ∀ σ : Equiv.Perm (Fin p),
      psiAlg p σ (tensorMapAlg K p (permTraceAlg K p τ q * closedEmbed K c) (testTuple K p hKp σ)) =
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin p) => π * τ * π⁻¹ = σ),
          (permSignℂ π * listSign (cyclesOf τ).flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2) •
            (univPermTrace p σ (q ∘ ⇑π⁻¹) * closedToUniv c) := by
    intro σ
    rw [tensorMapAlg_eq_sum K p _ _ hQ_sub, map_sum]
    have hstep : ∀ r ∈ Fintype.piFinset (fun _ : Fin p => Q),
        psiAlg p σ (auxTupleProd p r *
            closedToAux p (extractTensor K p r (permTraceAlg K p τ q * closedEmbed K c)
              (testTuple K p hKp σ))) =
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin p) => π * τ * π⁻¹ = σ),
            if r = q ∘ ⇑π⁻¹ then
              (permSignℂ π * listSign (cyclesOf τ).flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2) •
                (univPermTrace p σ (q ∘ ⇑π⁻¹) * closedToUniv c)
            else 0 := by
      intro r _
      rw [psiAlg_auxTupleProd_mul_closedToAux, hext_mul, extractTensor_permTraceAlg_testTuple,
        Finset.sum_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      split_ifs with hr
      · rw [hr, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, mul_smul_comm]
      · rw [zero_mul, map_zero, mul_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_eq_single (q ∘ ⇑π⁻¹)]
    · split_ifs with h
      · rfl
      · exact (h rfl).elim
    · intro r _ hne
      split_ifs with h
      · exact (hne h).elim
      · rfl
    · intro hnot; exact (hnot (hq_in_Q π)).elim
  -- The value of `projUnivAlg` follows with `permTensor_testTuple_eq_listSign`.
  unfold projUnivAlg
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  have hsum_σ : (∑ σ : Equiv.Perm (Fin p),
      (permTensor K p σ (testTuple K p hKp σ))⁻¹ •
        psiAlg p σ (tensorMapAlg K p (permTraceAlg K p τ q * closedEmbed K c) (testTuple K p hKp σ))) =
      (p.factorial : ℂ) • (univPermTrace p τ q * closedToUniv c) := by
    have hterm : ∀ σ : Equiv.Perm (Fin p),
        (permTensor K p σ (testTuple K p hKp σ))⁻¹ •
          psiAlg p σ (tensorMapAlg K p (permTraceAlg K p τ q * closedEmbed K c) (testTuple K p hKp σ)) =
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin p) => π * τ * π⁻¹ = σ),
          (univPermTrace p τ q * closedToUniv c) := by
      intro σ
      rw [hpsi_σ σ, permTensor_testTuple_eq_listSign K p hKp σ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hσ : π * τ * π⁻¹ = σ := (Finset.mem_filter.mp hπ).2
      subst hσ
      have hinv_ls : (listSign (cyclesOf (π * τ * π⁻¹)).flatten
          (cyclesOf_spec (π * τ * π⁻¹)).2.1 (cyclesOf_spec (π * τ * π⁻¹)).2.2)⁻¹ =
          listSign (cyclesOf (π * τ * π⁻¹)).flatten
            (cyclesOf_spec (π * τ * π⁻¹)).2.1 (cyclesOf_spec (π * τ * π⁻¹)).2.2 := by
        exact inv_eq_of_mul_eq_one_right (listSign_mul_self _ _ _)
      rw [hinv_ls, smul_smul, mul_comm (listSign (cyclesOf (π * τ * π⁻¹)).flatten _ _),
        ← smul_smul, ← smul_mul_assoc, signedCycleProd_conj τ π q,
        smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]
      have hone : permSignℂ π * listSign (cyclesOf τ).flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2 *
          permSignℂ π * listSign (cyclesOf τ).flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2 = 1 := by
        calc _ = (permSignℂ π * permSignℂ π) *
              (listSign (cyclesOf τ).flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2 *
                listSign (cyclesOf τ).flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2) := by ring
          _ = 1 * 1 := by rw [permSignℂ_mul_self, listSign_mul_self]
          _ = 1 := one_mul 1
      rw [hone, one_smul]
    rw [Finset.sum_congr rfl fun σ _ => hterm σ]
    rw [← Finset.sum_biUnion (by
      intro σ₁ _ σ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    have hunion : Finset.univ.biUnion
        (fun σ : Equiv.Perm (Fin p) => Finset.univ.filter fun π : Equiv.Perm (Fin p) => π * τ * π⁻¹ = σ) =
        Finset.univ := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
      exact ⟨π * τ * π⁻¹, rfl⟩
    rw [hunion, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
  have hfac_ne : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  rw [hsum_σ, smul_smul, inv_mul_cancel₀ hfac_ne, one_smul]

/-- The blocks of successive integers whose lengths are those of the necklaces. -/
def necklaceBlocks : List Necklace → ℕ → List (List ℕ)
  | [], _ => []
  | n :: rest, off => (List.range n.word.length).map (fun i => off + i) ::
      necklaceBlocks rest (off + n.word.length)

theorem necklaceBlocks_flatten (L : List Necklace) (off : ℕ) :
    (necklaceBlocks L off).flatten =
      (List.range (L.map fun n => n.word.length).sum).map (off + ·) := by
  induction L generalizing off with
  | nil => simp [necklaceBlocks]
  | cons n rest ih =>
    simp only [necklaceBlocks, List.flatten_cons, List.map_cons, List.sum_cons, ih]
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => by simp only [Function.comp_apply, add_assoc]

theorem necklaceBlocks_length (L : List Necklace) (off : ℕ) :
    (necklaceBlocks L off).length = L.length := by
  induction L generalizing off with
  | nil => rfl
  | cons _ _ ih => simp [necklaceBlocks, ih]

theorem necklaceBlocks_getElem (L : List Necklace) (off k : ℕ) (hk : k < L.length) :
    (necklaceBlocks L off)[k]'(by rw [necklaceBlocks_length]; exact hk) =
      (List.range L[k].word.length).map
        (fun i => off + ((L.take k).map fun n => n.word.length).sum + i) := by
  induction L generalizing off k with
  | nil => simp at hk
  | cons n rest ih =>
    cases k with
    | zero => simp [necklaceBlocks]
    | succ k' =>
      simp only [necklaceBlocks, List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.sum_cons]
      rw [ih (off + n.word.length) k' (Nat.lt_of_succ_lt_succ hk)]
      refine List.map_congr_left fun i _ => by omega

/-- A product of traces of necklaces is, up to a sign, the product of the traces along the cycles of a permutation. -/
theorem necklace_prod_eq_smul_univPermTrace (N : List Necklace) :
    ∃ (ε : ℂ) (τ : Equiv.Perm (Fin (N.map fun n => n.word.length).sum))
      (q : Fin (N.map fun n => n.word.length).sum → (Fin 3 → ℕ)),
      (N.map fun n => univGen (.trace n)).prod =
        ε • univPermTrace (N.map fun n => n.word.length).sum τ q := by
  let p := (N.map fun n => n.word.length).sum
  let rawBlocks := necklaceBlocks N 0
  have hraw_flat : rawBlocks.flatten = List.range p := by
    simpa [rawBlocks, p] using necklaceBlocks_flatten N 0
  have hlt_p : ∀ b ∈ rawBlocks, ∀ i ∈ b, i < p := fun b hb i hi => by
    have hmem : i ∈ rawBlocks.flatten := List.mem_flatten.mpr ⟨b, hb, hi⟩
    rw [hraw_flat, List.mem_range] at hmem
    exact hmem
  -- The blocks as lists `M : List (List (Fin p))`, whose flattening is `List.finRange p`.
  let M : List (List (Fin p)) :=
    (List.finRange N.length).map fun k =>
      (List.finRange N[k].word.length).map fun i =>
        ⟨((N.take k.val).map fun n => n.word.length).sum + i.val, by
          have hb := necklaceBlocks_getElem N 0 k.val k.isLt
          have hmem : ((N.take k.val).map fun n => n.word.length).sum + i.val ∈ rawBlocks[k.val]'(by
              rw [necklaceBlocks_length]; exact k.isLt) := by
            rw [hb]
            exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, by simp⟩
          exact hlt_p _ (List.getElem_mem _) _ hmem⟩
  have hM_flat : M.flatten = List.finRange p := by
    have hval : M.flatten.map Fin.val = List.range p := by
      rw [← hraw_flat, List.map_flatten]
      congr 1
      apply List.ext_getElem
      · simp [M, rawBlocks, necklaceBlocks_length]
      · intro k hk1 hk2
        simp only [List.length_map, List.length_finRange, M] at hk1
        simp only [List.getElem_map, List.getElem_finRange, M, rawBlocks]
        rw [necklaceBlocks_getElem N 0 k hk1, List.map_map]
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.length_map, List.length_finRange] at hi1
          simp
    apply List.ext_getElem
    · have h1 := congrArg List.length hval
      rw [List.length_map, List.length_range] at h1
      rw [List.length_finRange]
      exact h1
    · intro i hi1 hi2
      apply Fin.ext
      have h1 := congrArg (fun L => L[i]?) hval
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hi1),
        List.getElem?_eq_getElem (by rw [List.length_range]; rw [List.length_finRange] at hi2; exact hi2)] at h1
      have h2 := Option.some.inj h1
      rw [List.getElem_map, List.getElem_range] at h2
      rw [List.getElem_finRange]
      exact h2
  -- Define the cyclic-block permutation `τ : Equiv.Perm (Fin p)` and tuple `q : Fin p → (Fin 3 → ℕ)`.
  have hx_block : ∀ x : Fin p, ∃ (k : Fin N.length) (i : Fin N[k].word.length),
      x.val = ((N.take k.val).map fun n => n.word.length).sum + i.val := by
    intro x
    have hx_mem : x ∈ M.flatten := by rw [hM_flat]; exact List.mem_finRange x
    rcases List.mem_flatten.mp hx_mem with ⟨blk, hblk, hx_blk⟩
    rcases List.mem_map.mp hblk with ⟨k, _, rfl⟩
    rcases List.mem_map.mp hx_blk with ⟨i, _, hx_eq⟩
    exact ⟨k, i, congrArg Fin.val hx_eq.symm⟩
  have hblock_unique : ∀ (k₁ k₂ : Fin N.length) (i₁ : Fin N[k₁].word.length) (i₂ : Fin N[k₂].word.length),
      ((N.take k₁.val).map fun n => n.word.length).sum + i₁.val =
        ((N.take k₂.val).map fun n => n.word.length).sum + i₂.val →
      k₁ = k₂ ∧ i₁.val = i₂.val := by
    intro k₁ k₂ i₁ i₂ heq
    have hle_take : ∀ (a b : ℕ) (hab : a < b) (hb : b ≤ N.length),
        ((N.take a).map fun n => n.word.length).sum + (N[a]'(by omega)).word.length ≤
          ((N.take b).map fun n => n.word.length).sum := by
      intro a b hab hb
      have h1 : N.take (a + 1) = N.take a ++ [N[a]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      have h2 : ((N.take (a + 1)).map fun n => n.word.length).sum ≤
          ((N.take b).map fun n => n.word.length).sum := by
        have htake : N.take b = N.take (a + 1) ++ (N.drop (a + 1)).take (b - (a + 1)) := by
          rw [← List.take_add, Nat.add_sub_of_le (by omega)]
        rw [htake, List.map_append, List.sum_append]
        exact Nat.le_add_right _ _
      rw [h1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h2
      exact h2
    have hk_eq : k₁ = k₂ := by
      have hi1 : i₁.val < (N[k₁.val]'k₁.isLt).word.length := i₁.isLt
      have hi2 : i₂.val < (N[k₂.val]'k₂.isLt).word.length := i₂.isLt
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hle_take k₁.val k₂.val hlt (le_of_lt k₂.isLt); omega
      · have := hle_take k₂.val k₁.val hgt (le_of_lt k₁.isLt); omega
    subst hk_eq
    exact ⟨rfl, by omega⟩
  let toFun : Fin p → Fin p := fun x =>
    let k := (hx_block x).choose
    let i := (hx_block x).choose_spec.choose
    let L := N[k].word.length
    ⟨((N.take k.val).map fun n => n.word.length).sum + (i.val + 1) % L, by
      have hmem : ((N.take k.val).map fun n => n.word.length).sum + (i.val + 1) % L ∈
          rawBlocks[k.val]'(by rw [necklaceBlocks_length]; exact k.isLt) := by
        rw [necklaceBlocks_getElem N 0 k.val k.isLt]
        exact List.mem_map.mpr ⟨(i.val + 1) % L, List.mem_range.mpr (Nat.mod_lt _ (N[k].length_pos)), by simp⟩
      exact hlt_p _ (List.getElem_mem _) _ hmem⟩
  let invFun : Fin p → Fin p := fun x =>
    let k := (hx_block x).choose
    let i := (hx_block x).choose_spec.choose
    let L := N[k].word.length
    ⟨((N.take k.val).map fun n => n.word.length).sum + (i.val + L - 1) % L, by
      have hmem : ((N.take k.val).map fun n => n.word.length).sum + (i.val + L - 1) % L ∈
          rawBlocks[k.val]'(by rw [necklaceBlocks_length]; exact k.isLt) := by
        rw [necklaceBlocks_getElem N 0 k.val k.isLt]
        exact List.mem_map.mpr ⟨(i.val + L - 1) % L, List.mem_range.mpr (Nat.mod_lt _ (N[k].length_pos)), by simp⟩
      exact hlt_p _ (List.getElem_mem _) _ hmem⟩
  have htoFun_spec : ∀ (k : Fin N.length) (i : Fin N[k].word.length) (x : Fin p),
      x.val = ((N.take k.val).map fun n => n.word.length).sum + i.val →
      (toFun x).val = ((N.take k.val).map fun n => n.word.length).sum + (i.val + 1) % N[k].word.length := by
    intro k i x hx
    dsimp only [toFun]
    have hu := hblock_unique (hx_block x).choose k (hx_block x).choose_spec.choose i
      ((hx_block x).choose_spec.choose_spec.symm.trans hx)
    rcases hu with ⟨hk, hi⟩
    cases hk; rw [hi]
  have hinvFun_spec : ∀ (k : Fin N.length) (i : Fin N[k].word.length) (x : Fin p),
      x.val = ((N.take k.val).map fun n => n.word.length).sum + i.val →
      (invFun x).val = ((N.take k.val).map fun n => n.word.length).sum +
        (i.val + N[k].word.length - 1) % N[k].word.length := by
    intro k i x hx
    dsimp only [invFun]
    have hu := hblock_unique (hx_block x).choose k (hx_block x).choose_spec.choose i
      ((hx_block x).choose_spec.choose_spec.symm.trans hx)
    rcases hu with ⟨hk, hi⟩
    cases hk; rw [hi]
  have hex_τ : ∃ τ : Equiv.Perm (Fin p),
      ∀ (k : Fin N.length) (i : Fin N[k].word.length) (x : Fin p),
        x.val = ((N.take k.val).map fun n => n.word.length).sum + i.val →
        (τ x).val = ((N.take k.val).map fun n => n.word.length).sum + (i.val + 1) % N[k].word.length := by
    refine ⟨{ toFun := toFun
              invFun := invFun
              left_inv := fun x => by
                rcases hx_block x with ⟨k, i, hx⟩
                apply Fin.ext
                have hpos := N[k].length_pos
                have h1 := htoFun_spec k i x hx
                have h2 := hinvFun_spec k ⟨(i.val + 1) % N[k].word.length, Nat.mod_lt _ hpos⟩ (toFun x) h1
                rw [h2, hx]; congr 1
                dsimp only
                by_cases hlt : i.val + 1 < N[k].word.length
                · have hinner : (i.val + 1) % N[k].word.length = i.val + 1 := Nat.mod_eq_of_lt hlt
                  rw [hinner,
                    show i.val + 1 + N[k].word.length - 1 = i.val + N[k].word.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
                · have heq : i.val + 1 = N[k].word.length := by omega
                  rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
              right_inv := fun x => by
                rcases hx_block x with ⟨k, i, hx⟩
                apply Fin.ext
                have hpos := N[k].length_pos
                have h1 := hinvFun_spec k i x hx
                have h2 := htoFun_spec k ⟨(i.val + N[k].word.length - 1) % N[k].word.length, Nat.mod_lt _ hpos⟩
                  (invFun x) h1
                rw [h2, hx]; congr 1
                dsimp only
                by_cases hi0 : i.val = 0
                · have hinner : (N[k].word.length - 1) % N[k].word.length = N[k].word.length - 1 :=
                    Nat.mod_eq_of_lt (by omega)
                  rw [hi0, zero_add, hinner,
                    show N[k].word.length - 1 + 1 = N[k].word.length by omega, Nat.mod_self]
                · have hsub : i.val + N[k].word.length - 1 = (i.val - 1) + N[k].word.length := by omega
                  have hinner : (i.val - 1) % N[k].word.length = i.val - 1 := Nat.mod_eq_of_lt (by omega)
                  rw [hsub, Nat.add_mod_right, hinner,
                    show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt] },
      fun k i x hx => htoFun_spec k i x hx⟩
  rcases hex_τ with ⟨τ, hτ_spec⟩
  have hex_q : ∃ q : Fin p → (Fin 3 → ℕ),
      ∀ (k : Fin N.length) (i : Fin N[k].word.length) (x : Fin p),
        x.val = ((N.take k.val).map fun n => n.word.length).sum + i.val →
        q x = N[k].word[i] := by
    let q₀ : Fin p → (Fin 3 → ℕ) := fun x =>
      let k := (hx_block x).choose
      let i := (hx_block x).choose_spec.choose
      N[k].word[i]
    refine ⟨q₀, fun k i x hx => ?_⟩
    dsimp only [q₀]
    have hu := hblock_unique (hx_block x).choose k (hx_block x).choose_spec.choose i
      ((hx_block x).choose_spec.choose_spec.symm.trans hx)
    rcases hu with ⟨hk, hi⟩
    cases hk
    congr 1; exact Fin.ext hi
  rcases hex_q with ⟨q, hq_spec⟩
  -- Show each block `M[k]` is an `orbitCycle τ`.
  have hpow_τ : ∀ (k : Fin N.length) (t : ℕ) (x₀ : Fin p),
      x₀.val = ((N.take k.val).map fun n => n.word.length).sum →
      ((τ ^ t) x₀).val = ((N.take k.val).map fun n => n.word.length).sum + t % N[k].word.length := by
    intro k t x₀ hx₀
    induction t with
    | zero => simp [hx₀]
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hpos := N[k].length_pos
      have hstep := hτ_spec k ⟨t % N[k].word.length, Nat.mod_lt _ hpos⟩ ((τ ^ t) x₀) ih
      rw [hstep]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hM_orbits : ∀ c ∈ M, ∃ x : Fin p, c = orbitCycle τ x := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨k, _, rfl⟩
    let x₀ : Fin p := ⟨((N.take k.val).map fun n => n.word.length).sum + 0, by
      have hmem : ((N.take k.val).map fun n => n.word.length).sum + 0 ∈
          rawBlocks[k.val]'(by rw [necklaceBlocks_length]; exact k.isLt) := by
        rw [necklaceBlocks_getElem N 0 k.val k.isLt]
        exact List.mem_map.mpr ⟨0, List.mem_range.mpr (N[k].length_pos), by simp⟩
      exact hlt_p _ (List.getElem_mem _) _ hmem⟩
    have hx₀ : x₀.val = ((N.take k.val).map fun n => n.word.length).sum := by simp [x₀]
    have hlen_orb : orbitLen τ x₀ = N[k].word.length := by
      have h1 : (τ ^ N[k].word.length) x₀ = x₀ := by
        apply Fin.ext; rw [hpow_τ k N[k].word.length x₀ hx₀, Nat.mod_self, add_zero, hx₀]
      have hle : orbitLen τ x₀ ≤ N[k].word.length := by
        by_contra hgt; push Not at hgt
        exact orbitLen_min τ x₀ N[k].length_pos hgt h1
      have hge : N[k].word.length ≤ orbitLen τ x₀ := by
        by_contra hlt; push Not at hlt
        have heq := congrArg Fin.val (orbitLen_pow_apply τ x₀)
        rw [hpow_τ k (orbitLen τ x₀) x₀ hx₀, Nat.mod_eq_of_lt hlt, hx₀] at heq
        have hpos := orbitLen_pos τ x₀
        omega
      omega
    refine ⟨x₀, ?_⟩
    apply List.ext_getElem
    · simp [orbitCycle_length, hlen_orb]
    · intro i hi1 hi2
      simp only [List.length_map, List.length_finRange] at hi1
      rw [List.getElem_map, List.getElem_finRange, orbitCycle_getElem τ x₀ i hi2]
      apply Fin.ext
      dsimp only
      rw [hpow_τ k i x₀ hx₀, Nat.mod_eq_of_lt hi1]
      simp only [Fin.val_cast]
  have hnd_M : M.flatten.Nodup := by rw [hM_flat]; exact List.nodup_finRange p
  have hmem_M : ∀ x : Fin p, x ∈ M.flatten := fun x => by rw [hM_flat]; exact List.mem_finRange x
  have hscp := signedCycleProd_eq_of_orbitCycles τ q M (cyclesOf τ)
    hM_orbits (cyclesOf_spec τ).1 hnd_M hmem_M (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2
  have hM_prod : (M.map fun c => univTrace (c.map q)).prod = (N.map fun n => univGen (.trace n)).prod := by
    have hblk_word : ∀ (k : Fin N.length),
        (((List.finRange N[k].word.length).map fun i =>
            (⟨((N.take k.val).map fun n => n.word.length).sum + i.val, by
              have hb := necklaceBlocks_getElem N 0 k.val k.isLt
              have hmem : ((N.take k.val).map fun n => n.word.length).sum + i.val ∈ rawBlocks[k.val]'(by
                  rw [necklaceBlocks_length]; exact k.isLt) := by
                rw [hb]
                exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, by simp⟩
              exact hlt_p _ (List.getElem_mem _) _ hmem⟩ : Fin p)).map q) = N[k].word := by
      intro k
      apply List.ext_getElem
      · simp only [List.length_map, List.length_finRange]
      · intro i hi1 hi2
        rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
        exact hq_spec k ⟨i, hi2⟩ _ (by simp only [Fin.val_cast])
    have hlist : M.map (fun c => univTrace (c.map q)) = N.map (fun n => univGen (.trace n)) := by
      dsimp only [M]
      rw [List.map_map]
      apply List.ext_getElem
      · simp only [List.length_map, List.length_finRange]
      · intro k hk1 hk2
        rw [List.length_map] at hk2
        rw [List.getElem_map, List.getElem_finRange, List.getElem_map]
        dsimp only [Function.comp_apply]
        conv_rhs => rw [← univTrace_necklace]
        congr 1
        simp only [Fin.cast_mk]
        exact hblk_word ⟨k, hk2⟩
    exact congrArg List.prod hlist
  refine ⟨listSign (cyclesOf τ).flatten (cyclesOf_spec τ).2.1 (cyclesOf_spec τ).2.2, τ, q, ?_⟩
  have hls_M : listSign M.flatten hnd_M hmem_M = 1 := by
    rw [listSign_congr hM_flat hnd_M hmem_M (List.nodup_finRange p) (fun x => List.mem_finRange x),
      listSign_finRange]
  unfold signedCycleProd at hscp
  rw [hls_M, one_smul, hM_prod] at hscp
  exact hscp

/-- **The map** `projUnivAlg K p` **is a left inverse** of the evaluation on the terms with `p ≤ K` letters `A`. -/
theorem projUnivAlg_evalUnivAlg (K p : ℕ) (hKp : p ≤ K) (x : UnivAlg)
    (hx : univOpenDegProj p x = x) :
    projUnivAlg K p hKp (evalUnivAlg K x) = x := by
  -- Helper: any PBW monomial `m` of `UnivAlg` of open degree `p` equals `c₀ • (univPermTrace p τ q * closedToUniv c_cl)`.
  have hmono : ∀ m : SuperMono univOdd 0,
      monoWeight univOdd 0 univOpenDegWeight m = p →
      projUnivAlg K p hKp (evalUnivAlg K (monoToAlg univOdd 0 m)) = monoToAlg univOdd 0 m := by
    intro ⟨e, s⟩ hmw
    let _ := evenJetLinearOrder univOdd 0
    let _ := oddJetLinearOrder univOdd 0
    -- Keep track of parity `b : Bool` of `c_cl` so `closedToUniv c_cl` supercommutes past `univGen (.trace n)`.
    have hmul_fac : ∀ (d₁ d₂ : ℕ) (u₁ u₂ : UnivAlg),
        (∃ (ε₁ : ℂ) (N₁ : List Necklace) (c₁ : ClosedAlg) (b₁ : Bool),
          (N₁.map fun n => n.word.length).sum = d₁ ∧
          reflectFields (bcovOdd (glSuper 0)) 3 c₁ = (if b₁ then (-1 : ℂ) else 1) • c₁ ∧
          u₁ = ε₁ • ((N₁.map fun n => univGen (.trace n)).prod * closedToUniv c₁)) →
        (∃ (ε₂ : ℂ) (N₂ : List Necklace) (c₂ : ClosedAlg) (b₂ : Bool),
          (N₂.map fun n => n.word.length).sum = d₂ ∧
          reflectFields (bcovOdd (glSuper 0)) 3 c₂ = (if b₂ then (-1 : ℂ) else 1) • c₂ ∧
          u₂ = ε₂ • ((N₂.map fun n => univGen (.trace n)).prod * closedToUniv c₂)) →
        ∃ (ε : ℂ) (N : List Necklace) (c : ClosedAlg) (b : Bool),
          (N.map fun n => n.word.length).sum = d₁ + d₂ ∧
          reflectFields (bcovOdd (glSuper 0)) 3 c = (if b then (-1 : ℂ) else 1) • c ∧
          u₁ * u₂ = ε • ((N.map fun n => univGen (.trace n)).prod * closedToUniv c) := by
      rintro d₁ d₂ u₁ u₂ ⟨ε₁, N₁, c₁, b₁, hd₁, hpar₁, rfl⟩ ⟨ε₂, N₂, c₂, b₂, hd₂, hpar₂, rfl⟩
      have hN₂_par : reflectFields univOdd 0 ((N₂.map fun n => univGen (.trace n)).prod) =
          (if decide (d₂ % 2 = 1) = true then (-1 : ℂ) else 1) •
            (N₂.map fun n => univGen (.trace n)).prod := by
        have hlist_par : ∀ L : List Necklace,
            reflectFields univOdd 0 ((L.map fun n => univGen (.trace n)).prod) =
              (if (L.map fun n => n.word.length).sum % 2 = 1 then (-1 : ℂ) else 1) •
                (L.map fun n => univGen (.trace n)).prod := by
          intro L
          induction L with
          | nil => simp
          | cons n rest ih =>
            rw [List.map_cons, List.prod_cons, map_mul, ih, List.map_cons, List.sum_cons]
            rw [← univTrace_necklace, univTrace_reflect, smul_mul_assoc, mul_smul_comm, smul_smul]
            congr 1
            rcases Nat.mod_two_eq_zero_or_one n.word.length with h1 | h1 <;>
              rcases Nat.mod_two_eq_zero_or_one (rest.map fun n => n.word.length).sum with h2 | h2
            · have h12 : (n.word.length + (rest.map fun n => n.word.length).sum) % 2 = 0 := by omega
              simp [h1, h2, h12]
            · have h12 : (n.word.length + (rest.map fun n => n.word.length).sum) % 2 = 1 := by omega
              simp [h1, h2, h12]
            · have h12 : (n.word.length + (rest.map fun n => n.word.length).sum) % 2 = 1 := by omega
              simp [h1, h2, h12]
            · have h12 : (n.word.length + (rest.map fun n => n.word.length).sum) % 2 = 0 := by omega
              simp [h1, h2, h12]
        simpa [hd₂] using hlist_par N₂
      have hc₁_par : reflectFields univOdd 0 (closedToUniv c₁) =
          (if b₁ = true then (-1 : ℂ) else 1) • closedToUniv c₁ := by
        rw [closedToUniv_reflect, hpar₁, map_smul]
      have hcomm := alg_supercommute (odd := univOdd) (H := 0) (a := b₁) (b := decide (d₂ % 2 = 1))
        hc₁_par hN₂_par
      let sgn : ℂ := if b₁ = true ∧ decide (d₂ % 2 = 1) = true then -1 else 1
      refine ⟨ε₂ * ε₁ * sgn, N₁ ++ N₂, c₁ * c₂, xor b₁ b₂, by simp [hd₁, hd₂], ?_, ?_⟩
      · rw [map_mul, hpar₁, hpar₂, smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1; cases b₁ <;> cases b₂ <;> simp
      · simp only [List.map_append, List.prod_append, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
        calc (ε₂ * ε₁) • ((N₁.map fun n => univGen (.trace n)).prod * closedToUniv c₁ *
              ((N₂.map fun n => univGen (.trace n)).prod * closedToUniv c₂))
            = (ε₂ * ε₁) • ((N₁.map fun n => univGen (.trace n)).prod *
                ((closedToUniv c₁ * (N₂.map fun n => univGen (.trace n)).prod) * closedToUniv c₂)) := by
              simp only [mul_assoc]
          _ = (ε₂ * ε₁) • ((N₁.map fun n => univGen (.trace n)).prod *
                ((sgn • ((N₂.map fun n => univGen (.trace n)).prod * closedToUniv c₁)) *
                  closedToUniv c₂)) := by
              rw [hcomm]
          _ = (ε₂ * ε₁ * sgn) • (((N₁.map fun n => univGen (.trace n)).prod *
                (N₂.map fun n => univGen (.trace n)).prod) * (closedToUniv c₁ * closedToUniv c₂)) := by
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    have h1_fac : ∃ (ε : ℂ) (N : List Necklace) (c : ClosedAlg) (b : Bool),
        (N.map fun n => n.word.length).sum = 0 ∧
        reflectFields (bcovOdd (glSuper 0)) 3 c = (if b then (-1 : ℂ) else 1) • c ∧
        (1 : UnivAlg) = ε • ((N.map fun n => univGen (.trace n)).prod * closedToUniv c) :=
      ⟨1, [], 1, false, rfl, by simp, by simp⟩
    have hj_fac : ∀ (g : UnivGen),
        ∃ (ε : ℂ) (N : List Necklace) (c : ClosedAlg) (b : Bool),
          (N.map fun n => n.word.length).sum = univOpenDegWeight (g, Fin.elim0) ∧
          reflectFields (bcovOdd (glSuper 0)) 3 c = (if b then (-1 : ℂ) else 1) • c ∧
          univGen g = ε • ((N.map fun n => univGen (.trace n)).prod * closedToUniv c) := by
      intro g; cases g with
      | closed I k r =>
        refine ⟨1, [], jet (bcovOdd (glSuper 0)) (.closed I k) r, decide (I.card % 2 = 1), rfl, ?_, ?_⟩
        · rw [reflect_jet]; simp [fieldSign, bcovOdd]
        · simp [closedToUniv_jet]
      | trace n =>
        exact ⟨1, [n], 1, false, by simp [univOpenDegWeight], by simp, by simp⟩
    have hpow_fac : ∀ (j : EvenJet univOdd 0) (k : ℕ),
        ∃ (ε : ℂ) (N : List Necklace) (c : ClosedAlg) (b : Bool),
          (N.map fun n => n.word.length).sum = k • univOpenDegWeight j.1 ∧
          reflectFields (bcovOdd (glSuper 0)) 3 c = (if b then (-1 : ℂ) else 1) • c ∧
          jet univOdd j.1.1 j.1.2 ^ k = ε • ((N.map fun n => univGen (.trace n)).prod * closedToUniv c) := by
      intro j k
      have hj : jet univOdd j.1.1 j.1.2 = univGen j.1.1 := by
        rcases j with ⟨⟨g, q⟩, _⟩; have hq : q = Fin.elim0 := Subsingleton.elim _ _; subst hq; rfl
      have hw : univOpenDegWeight j.1 = univOpenDegWeight (j.1.1, Fin.elim0) := by
        rcases j with ⟨⟨g, q⟩, _⟩; have hq : q = Fin.elim0 := Subsingleton.elim _ _; subst hq; rfl
      rw [hj, hw]
      induction k with
      | zero => simpa using h1_fac
      | succ k ih =>
        rw [pow_succ, add_smul, one_smul]
        exact hmul_fac _ _ _ _ ih (hj_fac j.1.1)
    have hev_fac : ∀ L : List (EvenJet univOdd 0),
        ∃ (ε : ℂ) (N : List Necklace) (c : ClosedAlg) (b : Bool),
          (N.map fun n => n.word.length).sum = (L.map fun j => e j • univOpenDegWeight j.1).sum ∧
          reflectFields (bcovOdd (glSuper 0)) 3 c = (if b then (-1 : ℂ) else 1) • c ∧
          (L.map fun j => jet univOdd j.1.1 j.1.2 ^ e j).prod =
            ε • ((N.map fun n => univGen (.trace n)).prod * closedToUniv c) := by
      intro L; induction L with
      | nil => simpa using h1_fac
      | cons j rest ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
        exact hmul_fac _ _ _ _ (hpow_fac j (e j)) ih
    have hodd_fac : ∀ L : List (OddJet univOdd 0),
        ∃ (ε : ℂ) (N : List Necklace) (c : ClosedAlg) (b : Bool),
          (N.map fun n => n.word.length).sum = (L.map fun j => univOpenDegWeight j.1).sum ∧
          reflectFields (bcovOdd (glSuper 0)) 3 c = (if b then (-1 : ℂ) else 1) • c ∧
          (L.map fun j => jet univOdd j.1.1 j.1.2).prod =
            ε • ((N.map fun n => univGen (.trace n)).prod * closedToUniv c) := by
      intro L; induction L with
      | nil => simpa using h1_fac
      | cons j rest ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
        have hj : jet univOdd j.1.1 j.1.2 = univGen j.1.1 := by
          rcases j with ⟨⟨g, q⟩, _⟩; have hq : q = Fin.elim0 := Subsingleton.elim _ _; subst hq; rfl
        have hw : univOpenDegWeight j.1 = univOpenDegWeight (j.1.1, Fin.elim0) := by
          rcases j with ⟨⟨g, q⟩, _⟩; have hq : q = Fin.elim0 := Subsingleton.elim _ _; subst hq; rfl
        rw [hj, hw]
        exact hmul_fac _ _ _ _ (hj_fac j.1.1) ih
    have hlist_sum : ∀ {α : Type} (L : List α) (_ : L.Nodup) (f : α → ℕ),
        (L.map f).sum = ∑ k ∈ L.toFinset, f k := by
      intro α L hnd f; induction L with
      | nil => simp
      | cons b l ih =>
        rcases List.nodup_cons.mp hnd with ⟨hb, hl⟩
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa [List.mem_toFinset] using hb), ih hl]
    have hwe : (List.map (fun j => e j • univOpenDegWeight j.1) (e.support.sort (· ≤ ·))).sum =
        e.sum fun j k => k • univOpenDegWeight j.1 := by
      rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq, Finsupp.sum]
    have hws : (List.map (fun j => univOpenDegWeight j.1) (s.sort (· ≤ ·))).sum =
        ∑ j ∈ s, univOpenDegWeight j.1 := by
      rw [hlist_sum _ (Finset.sort_nodup _ _), SuperSym.sort_toFinset_eq]
    rcases hmul_fac _ _ _ _ (hev_fac (e.support.sort (· ≤ ·))) (hodd_fac (s.sort (· ≤ ·))) with
      ⟨ε₁, N, c_cl, _, hsum_N, _, hm_eq⟩
    rw [hwe, hws] at hsum_N
    have hp_eq : (N.map fun n => n.word.length).sum = p := hsum_N.trans hmw
    rcases necklace_prod_eq_smul_univPermTrace N with ⟨ε₂, τ, q, hN_eq⟩
    have hm_full : monoToAlg univOdd 0 (e, s) =
        (ε₁ * ε₂) • (univPermTrace (N.map fun n => n.word.length).sum τ q * closedToUniv c_cl) := by
      unfold monoToAlg evenAlgProd
      rw [hm_eq, hN_eq, smul_mul_assoc, smul_smul]
    rw [hm_full, map_smul, map_smul]
    congr 1
    generalize (N.map fun n => n.word.length).sum = p' at hp_eq τ q ⊢
    subst hp_eq
    rw [map_mul, evalUnivAlg_univPermTrace, evalUnivAlg_closedToUniv,
      projUnivAlg_permTraceAlg_mul_closed]
  -- Expand `x` in its PBW basis.
  have hx_sum : x = ∑ m ∈ (algToSuperSym univOdd 0 x).toFinsupp.support,
      ((algToSuperSym univOdd 0 x).toFinsupp m) • monoToAlg univOdd 0 m := by
    have hinv := (superSymToAlg_algToSuperSym univOdd 0 x).symm
    simpa only [superSymToAlg, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum] using hinv
  have hsupp : ∀ m ∈ (algToSuperSym univOdd 0 x).toFinsupp.support,
      monoWeight univOdd 0 univOpenDegWeight m = p := by
    intro m hm
    have hc := congrArg (fun z => (algToSuperSym univOdd 0 z).toFinsupp m) hx
    simp only [univOpenDegProj, gradeProjAlg, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      algToSuperSym_superSymToAlg, gradeProjSuperSym, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.filter_apply] at hc
    by_contra hne
    simp only [hne, ↓reduceIte] at hc
    exact Finsupp.mem_support_iff.mp hm hc.symm
  conv_lhs => rw [hx_sum]
  conv_rhs => rw [hx_sum]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun m hm => by rw [hmono m (hsupp m hm)]

/-- **The evaluation is injective** on the terms with `p ≤ K` letters `A`. -/
theorem lqt_alg_injective (K p : ℕ) (hKp : p ≤ K) {x : UnivAlg}
    (hx : univOpenDegProj p x = x) (heval : evalUnivAlg K x = 0) : x = 0 := by
  have h := projUnivAlg_evalUnivAlg K p hKp x hx
  rw [heval, map_zero] at h
  exact h.symm

/-- The left inverse for local functionals. -/
theorem projUnivIn_evalUnivIn (K p : ℕ) (hKp : p ≤ K) (u : UnivIn)
    (hu : univOpenDegProjIn p u = u) :
    projUnivIn K p hKp (evalUnivIn K u) = u := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective u
  have hy_mk : totalsUniv.mkQ y = algToUnivIn y.val := by
    have hrm : remove univOdd 0 y.val = y := by
      apply Subtype.ext
      rw [remove_val, show constant univOdd 0 y.val = 0 from y.prop, map_zero, sub_zero]
    change _ = totalsUniv.mkQ (remove univOdd 0 y.val)
    rw [hrm]
  rw [← hu, hy_mk, univOpenDegProjIn_algToUnivIn, evalUnivIn_algToUnivIn, projUnivIn_algToIn]
  have hidem : univOpenDegProj p (univOpenDegProj p y.val) = univOpenDegProj p y.val :=
    gradeProjAlg_idempotent univOdd 0 univOpenDegWeight p y.val
  rw [projUnivAlg_evalUnivAlg K p hKp _ hidem]

/-- **The evaluation of local functionals is injective** on the terms with `p ≤ K` letters `A`. -/
theorem lqt_in_injective (K p : ℕ) (hKp : p ≤ K) {u : UnivIn}
    (hu : univOpenDegProjIn p u = u) (heval : evalUnivIn K u = 0) : u = 0 := by
  have h := projUnivIn_evalUnivIn K p hKp u hu
  rw [heval, map_zero] at h
  exact h.symm

/-! ### Identities which hold at every rank -/

/-- An element of the universal algebra is zero if its evaluations at all ranks are zero. -/
theorem evalUnivAlg_eq_zero_of_forall {x : UnivAlg} (h : ∀ K : ℕ, evalUnivAlg K x = 0) :
    x = 0 := by
  have hsum := gradeProjAlg_sum_eq univOdd 0 univOpenDegWeight x
  rw [← hsum]
  refine Finset.sum_eq_zero fun p _ => ?_
  change univOpenDegProj p x = 0
  apply lqt_alg_injective p p (le_refl p) (gradeProjAlg_idempotent univOdd 0 univOpenDegWeight p x)
  change evalUnivAlg p (univOpenDegProj p x) = 0
  rw [← evalUnivAlg_univOpenDegProj, h p, map_zero]

/-- The derivatives after a linear change of the coordinates. -/
theorem univSl3Alg_derivUniv (M : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 3) (x : UnivAlg) :
    univSl3Alg M (derivUniv a x) = ∑ b : Fin 3, M a b • derivUniv b (univSl3Alg M x) := by
  apply sub_eq_zero.mp
  apply evalUnivAlg_eq_zero_of_forall
  intro K
  rw [map_sub, map_sum, evalUnivAlg_univSl3Alg, evalUnivAlg_derivUniv, sl3PhysAlg_deriv]
  simp_rw [map_smul, evalUnivAlg_derivUniv, evalUnivAlg_univSl3Alg]
  exact sub_self _

theorem constant_univSl3Alg (M : Matrix (Fin 3) (Fin 3) ℂ) (x : UnivAlg) :
    constant univOdd 0 (univSl3Alg M x) = constant univOdd 0 x := by
  rw [← constant_evalUnivAlg 0, evalUnivAlg_univSl3Alg]
  have h0 : sl3PhysAlg (glSuper 0) M (evalUnivAlg 0 x) =
      glAlg (bcovOdd (glSuper 0)) M ((sl3PhysLabelEmb (glSuper 0) M).algMap (evalUnivAlg 0 x)) := rfl
  rw [h0]
  have hc_gl : ∀ y : Alg (bcovOdd (glSuper 0)) 3,
      constant (bcovOdd (glSuper 0)) 3 (glAlg (bcovOdd (glSuper 0)) M y) =
        constant (bcovOdd (glSuper 0)) 3 y := by
    intro y
    induction y using Operator.induction (bcovOdd (glSuper 0)) with
    | c z => simp [AlgHom.commutes]
    | j i r =>
      rw [glAlg_jet, polyDeriv_glPoly_orders, Finsupp.sum, map_sum, constant_jet]
      exact Finset.sum_eq_zero fun s _ => by rw [map_smul, constant_jet, smul_zero]
    | mul u v hu hv => rw [map_mul, map_mul, map_mul, hu, hv]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  rw [hc_gl, JetEmbedding.algMap_constant, constant_evalUnivAlg]

def univSl3Op (M : Matrix (Fin 3) (Fin 3) ℂ) : UnivOp →ₗ[ℂ] UnivOp :=
  LinearMap.codRestrict (positive univOdd 0)
    ((univSl3Alg M).toLinearMap.comp (positive univOdd 0).subtype)
    (fun x => by
      change constant univOdd 0 (univSl3Alg M x.val) = 0
      rw [constant_univSl3Alg]; exact x.prop)

/-- The linear change `M` of the coordinates on local functionals. -/
def univSl3In (M : Matrix (Fin 3) (Fin 3) ℂ) : UnivIn →ₗ[ℂ] UnivIn :=
  totalsUniv.mapQ totalsUniv (univSl3Op M) (by
    refine iSup_le fun a => ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    have h : univSl3Op M (derivUnivOp a x) = ∑ b : Fin 3, M a b • derivUnivOp b (univSl3Op M x) := by
      apply Subtype.ext
      change univSl3Alg M (derivUniv a x.val) = (∑ b : Fin 3, M a b • derivUnivOp b (univSl3Op M x)).val
      rw [univSl3Alg_derivUniv, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun b _ => rfl
    rw [h]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem b ⟨univSl3Op M x, rfl⟩))

theorem evalUnivIn_univSl3In (K : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) (x : UnivIn) :
    evalUnivIn K (univSl3In M x) = sl3PhysIn (glSuper K) M (evalUnivIn K x) := by
  obtain ⟨y, rfl⟩ := totalsUniv.mkQ_surjective x
  change (totalsOp (bcovOdd (glSuper K)) 3).mkQ (evalUnivOp K (univSl3Op M y)) =
    (totalsOp (bcovOdd (glSuper K)) 3).mkQ
      (glOp (bcovOdd (glSuper K)) M ((sl3PhysLabelEmb (glSuper K) M).opMap (evalUnivOp K y)))
  congr 1; apply Subtype.ext
  exact evalUnivAlg_univSl3Alg K M y.val

theorem univSl3Alg_univTDivAlg (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 1) (x : UnivAlg) :
    univSl3Alg M (univTDivAlg x) = univTDivAlg (univSl3Alg M x) := by
  apply sub_eq_zero.mp
  apply evalUnivAlg_eq_zero_of_forall
  intro K
  rw [map_sub, evalUnivAlg_univSl3Alg, evalUnivAlg_univTDivAlg, evalUnivAlg_univTDivAlg,
    evalUnivAlg_univSl3Alg, sl3PhysAlg_tDivAlg (glSuper K) M hdet, sub_self]

end BCOV
end

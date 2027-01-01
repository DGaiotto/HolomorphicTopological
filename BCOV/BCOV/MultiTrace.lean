module

public import BCOV.AnnulusCancellation
public import BCOV.LargeRank

/-!
# Multi-trace monomials with marked letters

A multi-trace monomial is a list of factors, each a closed letter `∂^x μ_{I,k}` or a supertrace of
open letters `STr(∂^{x₁}A ⋯ ∂^{xₙ}A)`. The letters carry marks in an arbitrary type; a map from
marks to derivative indices turns the monomial into an element of the universal algebra `UnivAlg` or
of the operator algebra at rank `K`.

Four numbers are attached to a monomial: the number `nO` of open letters, the number `nC` of closed
letters, the number `nH` of traces, and the ghost number `gh`. They determine the powers of `ε` and
`u` with which the monomial can occur in the action (`TL`). A formal series of universal local
functionals has its coefficient of `ε^a u^b` in this space (`USeries.Typed`).

The file also defines the contraction of two letters (`edgeOp`) and of all pairs of a matching
(`contractAll`), the universal brackets of monomials (`ubracket`), whose coefficients do not depend
on the rank, and the monomials of the Chern-Simons action and of the disks (`hcsMono`, `diskMono`).

It proves a few basic facts. The numbers of a monomial do not depend on its marks (`Mono.nO_map` and
the lemmas after it). The parity of fields acts on a monomial by the parity of its ghost number
(`univMono_reflect`). An endomorphism of the operator algebra that replaces the derivative indices
of the open letters does the same with supertraces of words (`algHom_evalTraceAlgFun`).
-/

@[expose] public section
noncomputable section

namespace BCOV

open HTProof HTProof.Pairing HTProof.Pairing.Operator HTProof.Pairing.Koszul TracedSuperAlg
  TensorProduct
open scoped Classical

/-- A derivative index `∂₀^{x 0} ∂₁^{x 1} ∂₂^{x 2}`. -/
abbrev DIdx := Fin 3 → ℕ

/-- The kind of a letter: `some (I, k)` is the closed field `μ_{I,k}`, `none` is the open field. -/
abbrev Kind := Option (Finset (Fin 3) × ℕ)

/-- A factor of a multi-trace monomial, with letters marked by `α`. -/
inductive Fac (α : Type) where
  | closed (I : Finset (Fin 3)) (k : ℕ) (x : α)
  | trace (w : List α)

namespace Fac

variable {α β : Type}

/-- Apply `f` to the marks. -/
def map (f : α → β) : Fac α → Fac β
  | closed I k x => closed I k (f x)
  | trace w => trace (w.map f)

/-- The letters of a factor, in order, with their kinds. -/
def letters : Fac α → List (Kind × α)
  | closed I k x => [(some (I, k), x)]
  | trace w => w.map fun x => (none, x)

/-- The number of open letters. -/
def nO : Fac α → ℕ
  | closed _ _ _ => 0
  | trace w => w.length

/-- The number of closed letters. -/
def nC : Fac α → ℕ
  | closed _ _ _ => 1
  | trace _ => 0

/-- The number of traces, that is of boundaries. -/
def nH : Fac α → ℕ
  | closed _ _ _ => 0
  | trace _ => 1

/-- Ghost number: `2 - |I| - 2k` for `μ_{I,k}` and `1` for each open letter. -/
def gh : Fac α → ℤ
  | closed I k _ => 2 - (I.card : ℤ) - 2 * (k : ℤ)
  | trace w => (w.length : ℤ)

/-- Traces are not empty. -/
def Good : Fac α → Prop
  | closed _ _ _ => True
  | trace w => w ≠ []

end Fac

/-- A multi-trace monomial with letters marked by `α`. -/
abbrev Mono (α : Type) := List (Fac α)

namespace Mono

variable {α β : Type}

/-- Apply `f` to the marks. -/
def map (f : α → β) (L : Mono α) : Mono β := List.map (Fac.map f) L

/-- The letters of a monomial, open and closed, in order, with their kinds. -/
def letters (L : Mono α) : List (Kind × α) := L.flatMap Fac.letters

/-- The marks of the letters, in order. -/
def marks (L : Mono α) : List α := L.letters.map Prod.snd

/-- The number of open letters. -/
def nO (L : Mono α) : ℕ := (List.map Fac.nO L).sum

/-- The number of closed letters. -/
def nC (L : Mono α) : ℕ := (List.map Fac.nC L).sum

/-- The number of traces, that is of boundaries. -/
def nH (L : Mono α) : ℕ := (List.map Fac.nH L).sum

/-- The ghost number. -/
def gh (L : Mono α) : ℤ := (List.map Fac.gh L).sum

/-- No trace is empty. -/
def Good (L : Mono α) : Prop := ∀ f ∈ L, Fac.Good f

/-- Every trace of `L` has all its letters in one class of `c`. -/
def TracesIn {V : Type} (c : α → V) (L : Mono α) : Prop :=
  ∀ w, Fac.trace w ∈ L → ∀ x ∈ w, ∀ y ∈ w, c x = c y

end Mono

/-! ### Change of the marks -/

section Map

variable {α β : Type} (f : α → β)

theorem Fac.letters_map (x : Fac α) : (x.map f).letters = x.letters.map (Prod.map id f) := by
  cases x with
  | closed I k x => rfl
  | trace w => simp [Fac.map, Fac.letters]

theorem Fac.nO_map (x : Fac α) : (x.map f).nO = x.nO := by
  cases x <;> simp [Fac.map, Fac.nO]

theorem Fac.nC_map (x : Fac α) : (x.map f).nC = x.nC := by
  cases x <;> simp [Fac.map, Fac.nC]

theorem Fac.nH_map (x : Fac α) : (x.map f).nH = x.nH := by
  cases x <;> simp [Fac.map, Fac.nH]

theorem Fac.gh_map (x : Fac α) : (x.map f).gh = x.gh := by
  cases x <;> simp [Fac.map, Fac.gh]

theorem Fac.good_map (x : Fac α) : (x.map f).Good ↔ x.Good := by
  cases x <;> simp [Fac.map, Fac.Good]

theorem Mono.letters_map (L : Mono α) : (L.map f).letters = L.letters.map (Prod.map id f) := by
  unfold Mono.letters Mono.map
  rw [List.flatMap_map, List.map_flatMap]
  exact congrArg (fun g => List.flatMap g L) (funext fun x => Fac.letters_map f x)

theorem Mono.nO_map (L : Mono α) : (L.map f).nO = L.nO := by
  simp [Mono.nO, Mono.map, Function.comp_def, Fac.nO_map]

theorem Mono.nC_map (L : Mono α) : (L.map f).nC = L.nC := by
  simp [Mono.nC, Mono.map, Function.comp_def, Fac.nC_map]

theorem Mono.nH_map (L : Mono α) : (L.map f).nH = L.nH := by
  simp [Mono.nH, Mono.map, Function.comp_def, Fac.nH_map]

theorem Mono.gh_map (L : Mono α) : (L.map f).gh = L.gh := by
  simp [Mono.gh, Mono.map, Function.comp_def, Fac.gh_map]

theorem Mono.good_map (L : Mono α) : (L.map f).Good ↔ L.Good := by
  simp [Mono.Good, Mono.map, Fac.good_map]

end Map

/-! ### Evaluation -/

/-- A factor at rank `K`, with derivative indices `q`. -/
def evalFac {α : Type} (K : ℕ) (q : α → DIdx) : Fac α → Alg (bcovOdd (glSuper K)) 3
  | .closed I k x => jet (bcovOdd (glSuper K)) (.closed I k) (q x)
  | .trace w => evalTraceAlgFun (glSuper K) (w.map q)

/-- A monomial at rank `K`. -/
def evalMono {α : Type} (K : ℕ) (q : α → DIdx) (L : Mono α) : Alg (bcovOdd (glSuper K)) 3 :=
  (List.map (evalFac K q) L).prod

/-- A factor in the universal algebra. -/
def univFac {α : Type} (q : α → DIdx) : Fac α → UnivAlg
  | .closed I k x => univGen (.closed I k (q x))
  | .trace w => univTrace (w.map q)

/-- A monomial in the universal algebra. -/
def univMono {α : Type} (q : α → DIdx) (L : Mono α) : UnivAlg :=
  (List.map (univFac q) L).prod

/-- The local functional of a monomial whose marks are its derivative indices. -/
def monoIn (L : Mono DIdx) : UnivIn := algToUnivIn (univMono id L)

theorem evalMono_cons {α : Type} (K : ℕ) (q : α → DIdx) (f : Fac α) (L : Mono α) :
    evalMono K q (f :: L) = evalFac K q f * evalMono K q L := by
  simp [evalMono]

theorem univMono_cons {α : Type} (q : α → DIdx) (f : Fac α) (L : Mono α) :
    univMono q (f :: L) = univFac q f * univMono q L := by
  simp [univMono]

theorem univMono_append {α : Type} (q : α → DIdx) (L L' : Mono α) :
    univMono q (L ++ L') = univMono q L * univMono q L' := by
  simp [univMono]

theorem evalUnivAlg_univFac {α : Type} (K : ℕ) (q : α → DIdx) (f : Fac α) :
    evalUnivAlg K (univFac q f) = evalFac K q f := by
  cases f with
  | closed I k x => exact evalUnivAlg_closed K I k (q x)
  | trace w => exact evalUnivAlg_univTrace K (w.map q)

theorem evalUnivAlg_univMono {α : Type} (K : ℕ) (q : α → DIdx) (L : Mono α) :
    evalUnivAlg K (univMono q L) = evalMono K q L := by
  unfold univMono evalMono
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun f _ => evalUnivAlg_univFac K q f

theorem evalUnivIn_monoIn (K : ℕ) (L : Mono DIdx) :
    evalUnivIn K (monoIn L) = algToIn (bcovOdd (glSuper K)) 3 (evalMono K id L) := by
  rw [monoIn, evalUnivIn_algToUnivIn, evalUnivAlg_univMono]

theorem evalMono_map {α β : Type} (K : ℕ) (f : α → β) (q : β → DIdx) (L : Mono α) :
    evalMono K q (L.map f) = evalMono K (q ∘ f) L := by
  unfold evalMono Mono.map
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  cases x with
  | closed I k x => rfl
  | trace w => simp [evalFac, Fac.map]

theorem univMono_map {α β : Type} (f : α → β) (q : β → DIdx) (L : Mono α) :
    univMono q (L.map f) = univMono (q ∘ f) L := by
  unfold univMono Mono.map
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  cases x with
  | closed I k x => rfl
  | trace w => simp [univFac, Fac.map]

/-! ### Parity -/

theorem parity_sign_add (g h : ℤ) :
    (if Even (g + h) then (1 : ℂ) else -1) =
      (if Even g then 1 else -1) * if Even h then 1 else -1 := by
  by_cases hg : Even g <;> by_cases hh : Even h <;> simp [Int.even_add, hg, hh]

/-- The parity of fields acts on a factor by the parity of its ghost number. -/
theorem univFac_reflect {α : Type} (q : α → DIdx) (f : Fac α) :
    reflectFields univOdd 0 (univFac q f) = (if Even f.gh then (1 : ℂ) else -1) • univFac q f := by
  cases f with
  | closed I k x =>
    rw [univFac, univGen, reflect_jet]
    congr 1
    have h : Even (Fac.closed I k x).gh ↔ ¬I.card % 2 = 1 := by
      rw [Fac.gh, Int.even_iff]
      omega
    simp only [fieldSign, univOdd, decide_eq_true_eq, h]
    split_ifs <;> simp_all
  | trace w =>
    rw [univFac, univTrace_reflect, List.length_map]
    congr 1
    have h : Even (Fac.trace w).gh ↔ ¬w.length % 2 = 1 := by
      rw [Fac.gh, Int.even_iff]
      omega
    simp only [h]
    split_ifs <;> simp_all

/-- The parity of fields acts on a monomial by the parity of its ghost number. -/
theorem univMono_reflect {α : Type} (q : α → DIdx) (L : Mono α) :
    reflectFields univOdd 0 (univMono q L) =
      (if Even L.gh then (1 : ℂ) else -1) • univMono q L := by
  induction L with
  | nil => simp [univMono, Mono.gh]
  | cons f L ih =>
    have h : Mono.gh (f :: L) = f.gh + Mono.gh L := by simp [Mono.gh]
    rw [univMono_cons, map_mul, ih, univFac_reflect, h, parity_sign_add, smul_mul_assoc,
      mul_smul_comm, smul_smul]

theorem evalFac_reflect {α : Type} (K : ℕ) (q : α → DIdx) (f : Fac α) :
    reflectFields (bcovOdd (glSuper K)) 3 (evalFac K q f) =
      (if Even f.gh then (1 : ℂ) else -1) • evalFac K q f := by
  rw [← evalUnivAlg_univFac, ← evalUnivAlg_reflect, univFac_reflect, map_smul]

/-- At every rank the parity of fields acts on a monomial by the parity of its ghost number. -/
theorem evalMono_reflect {α : Type} (K : ℕ) (q : α → DIdx) (L : Mono α) :
    reflectFields (bcovOdd (glSuper K)) 3 (evalMono K q L) =
      (if Even L.gh then (1 : ℂ) else -1) • evalMono K q L := by
  rw [← evalUnivAlg_univMono, ← evalUnivAlg_reflect, univMono_reflect, map_smul]

/-! ### Endomorphisms of the operator algebra and supertraces of words

An algebra endomorphism `φ` that commutes with the parity of fields and sends the letter `∂^p A` to
`∂^(f p) A` sends the supertrace of a word to the supertrace of the word with `f` applied to its
derivative indices. -/

section Endomorphism

variable {A : TracedSuperAlg} {φ : Alg (bcovOdd A) 3 →ₐ[ℂ] Alg (bcovOdd A) 3}

theorem algHom_matStr (X : MatAlg A) : φ (matStr A X) = matStr A fun a => φ (X a) := by
  simp only [matStr, map_sum, map_smul]

variable (hφ : ∀ x, φ (reflectFields (bcovOdd A) 3 x) = reflectFields (bcovOdd A) 3 (φ x))
include hφ

theorem algHom_matAct (b : A.Index) (x : Alg (bcovOdd A) 3) :
    φ (matAct A b x) = matAct A b (φ x) := by
  unfold matAct
  split_ifs
  · exact hφ x
  · rfl

theorem algHom_matMul (X Y : MatAlg A) (c : A.Index) :
    φ (matMul A X Y c) = matMul A (fun a => φ (X a)) (fun a => φ (Y a)) c := by
  simp only [matMul, map_sum, map_smul, map_mul, algHom_matAct hφ]

theorem algHom_evalMatWordFun {f : DIdx → DIdx}
    (hj : ∀ a p, φ (jet (bcovOdd A) (.openF a) p) = jet (bcovOdd A) (.openF a) (f p))
    (w : List DIdx) : ∀ a, φ (evalMatWordFun A w a) = evalMatWordFun A (w.map f) a := by
  induction w with
  | nil => exact fun _ => map_zero φ
  | cons p w ih =>
    cases w with
    | nil => exact fun a => hj a p
    | cons q w =>
      intro c
      refine (algHom_matMul hφ _ _ c).trans ?_
      exact congrFun (congrArg₂ (matMul A) (funext fun a => hj a p) (funext ih)) c

theorem algHom_evalTraceAlgFun {f : DIdx → DIdx}
    (hj : ∀ a p, φ (jet (bcovOdd A) (.openF a) p) = jet (bcovOdd A) (.openF a) (f p))
    (w : List DIdx) : φ (evalTraceAlgFun A w) = evalTraceAlgFun A (w.map f) := by
  unfold evalTraceAlgFun
  rw [algHom_matStr]
  exact congrArg (matStr A) (funext (algHom_evalMatWordFun hφ hj w))

end Endomorphism

/-! ### Typed spaces of local functionals -/

/-- The span of the monomials with `o` open letters, `c` closed letters, `h` traces and ghost
number `g`. -/
def typeSpan (o c h : ℕ) (g : ℤ) : Submodule ℂ UnivIn :=
  Submodule.span ℂ {x | ∃ L : Mono DIdx, L.Good ∧ L.nO = o ∧ L.nC = c ∧ L.nH = h ∧ L.gh = g ∧
    x = monoIn L}

/-- The local functionals of ghost number `g` that occur with `ε^a u^b`, at level at least `M`.

A functional of genus `γ` with `h` boundaries, `c` closed and `o` open letters comes with
`a = 4γ + 2h + 2c + o - 4` and `b = 4γ + 2h + c - 2`, so `o + c + b = a + 2`. The level is
`b + c = 4γ + 2(h + c) - 2`. -/
def TL (g : ℤ) (M a b : ℕ) : Submodule ℂ UnivIn :=
  Submodule.span ℂ {x | ∃ L : Mono DIdx, L.Good ∧ L.nO + L.nC + b = a + 2 ∧
    (∃ γ : ℕ, b + 2 = 4 * γ + 2 * L.nH + L.nC) ∧ L.gh = g ∧ M ≤ b + L.nC ∧ x = monoIn L}

/-- A formal series of universal local functionals: `F a b` is the coefficient of `ε^a u^b`. -/
abbrev USeries := ℕ → ℕ → UnivIn

/-- `F` has ghost number `g` and level at least `M`. -/
def USeries.Typed (g : ℤ) (M : ℕ) (F : USeries) : Prop := ∀ a b, F a b ∈ TL g M a b

/-- `F` is `SL(3)`-invariant and the coefficient of `u^b` has scaling weight `-3b`. A derivative has
weight `-2`, the letter `μ_{I,k}` has weight `2|I| - 3`, and `A` has weight 0 (`univScaleExp`). -/
def USeries.Inv (F : USeries) : Prop :=
  (∀ a b (N : Matrix (Fin 3) (Fin 3) ℂ), N.det = 1 → univSl3In N (F a b) = F a b) ∧
  (∀ a b (s : ℂˣ), univScaleIn s (F a b) = ((s ^ (-3 * (b : ℤ)) : ℂˣ) : ℂ) • F a b)

/-! ### Words at rank `K` -/

/-- The labels of a letter of given kind at rank `K`. -/
def labelSet (K : ℕ) : Kind → Finset (BCOVField (glSuper K))
  | some (I, k) => {.closed I k}
  | none => Finset.univ.image .openF

/-- The word of a monomial with its letters labelled by kind only. -/
def kindWord (L : Mono DIdx) (h : 0 < L.letters.length) : JetWord Kind 3 where
  len := L.letters.length
  pos := h
  label i := (L.letters.get i).1
  jet i := orders (L.letters.get i).2

/-- The word of a monomial at rank `K` with labels `a`. -/
def monoWord (K : ℕ) (L : Mono DIdx) (h : 0 < L.letters.length)
    (a : Fin L.letters.length → BCOVField (glSuper K)) : JetWord (BCOVField (glSuper K)) 3 where
  len := L.letters.length
  pos := h
  label := a
  jet i := orders (L.letters.get i).2

/-- The labellings of letters of given kinds at rank `K`. -/
def labellings (K : ℕ) {l : ℕ} (κ : Fin l → Kind) : Finset (Fin l → BCOVField (glSuper K)) :=
  Fintype.piFinset fun i => labelSet K (κ i)

/-- `C` are the coefficients of the ordered expansion of the monomial `L` in its letters, for every
choice of derivative indices. -/
def IsCoeff (K : ℕ) {l : ℕ} (L : Mono (Fin l)) (κ : Fin l → Kind)
    (C : (Fin l → BCOVField (glSuper K)) → ℂ) : Prop :=
  ∀ q : Fin l → DIdx, evalMono K q L =
    ∑ a ∈ labellings K κ, C a • orderedProduct fun i => jet (bcovOdd (glSuper K)) (a i) (q i)

/-- `L` uses every mark in `Fin l` exactly once, and `κ` gives the kinds of its letters. -/
structure Mono.Marked {l : ℕ} (L : Mono (Fin l)) (κ : Fin l → Kind) : Prop where
  nodup : L.marks.Nodup
  all : ∀ i, i ∈ L.marks
  kind : ∀ x ∈ L.letters, κ x.2 = x.1

/-! ### Edges -/

/-- The scalar part of the pairing of two labels. -/
def pairLab (K : ℕ) : BCOVField (glSuper K) → BCOVField (glSuper K) → ℂ
  | .openF a, .openF b => (glSuper K).invMetric a b
  | .closed _ _, .closed _ _ => 1
  | _, _ => 0

/-- Contraction of the letter marked `s` with the letter marked `t`, of kinds `κs` and `κt`. -/
def edgeOp (K : ℕ) (κs κt : Kind) (s t : DIdx) :
    Alg (bcovOdd (glSuper K)) 3 →ₗ[ℂ] Alg (bcovOdd (glSuper K)) 3 :=
  ∑ a ∈ labelSet K κs, ∑ b ∈ labelSet K κt, pairLab K a b •
    (diffJet (bcovOdd (glSuper K)) 3 b t).comp (diffJet (bcovOdd (glSuper K)) 3 a s)

/-- The ghost number of a letter. -/
def kindGh : Kind → ℤ
  | some (I, k) => 2 - (I.card : ℤ) - 2 * (k : ℤ)
  | none => 1

/-! ### Matchings of letters -/

/-- Contract the pairs of a matching one after the other. -/
def contractAll (K : ℕ) {l n : ℕ} {w : Fin l → Fin (n + 1)} (p : Matching w) (κ : Fin l → Kind)
    (q : Fin l → DIdx) (x : Alg (bcovOdd (glSuper K)) 3) : Alg (bcovOdd (glSuper K)) 3 :=
  (List.finRange p.val.card).foldl
    (fun x i => edgeOp K (κ (ofLex (label p i)).1) (κ (ofLex (label p i)).2)
      (q (ofLex (label p i)).1) (q (ofLex (label p i)).2) x) x

/-- Identify the class `v` with the class `u`. -/
def mergeTo {V : Type} (u v x : V) : V := if x = v then u else x

/-- The edges of a matching whose first letter is open. For an unmixed matching these are the edges
between open letters. -/
def openEdges {l n : ℕ} {w : Fin l → Fin (n + 1)} (κ : Fin l → Kind) (p : Matching w) :
    Finset (Edge l) := p.val.filter fun e => κ (ofLex e).1 = none

/-- The edges of a matching whose first letter is closed. For an unmixed matching these are the
edges between closed letters. -/
def closedEdges {l n : ℕ} {w : Fin l → Fin (n + 1)} (κ : Fin l → Kind) (p : Matching w) :
    Finset (Edge l) := p.val.filter fun e => κ (ofLex e).1 ≠ none

/-- Every edge joins two open or two closed letters. -/
def Unmixed {l n : ℕ} {w : Fin l → Fin (n + 1)} (κ : Fin l → Kind) (p : Matching w) : Prop :=
  ∀ e ∈ p.val, κ (ofLex e).1 = none ↔ κ (ofLex e).2 = none

/-- The number of closed letters at the vertex `v`. -/
def closedAt {l n : ℕ} (w : Fin l → Fin (n + 1)) (κ : Fin l → Kind) (v : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun i => w i = v ∧ κ i ≠ none).card

open HTProof.Pairing.Operator.JetWord

/-! ### Brackets of monomials -/

/-- The words of a tuple of monomials, labelled by kinds. -/
def kindWords {n : ℕ} (M : Fin (n + 1) → Mono DIdx) (h : ∀ v, 0 < (M v).letters.length) :
    Fin (n + 1) → JetWord Kind 3 := fun v => kindWord (M v) (h v)

/-- `Z` is the contribution of the matching `p` to the bracket of the monomials `M`, at every
rank, computed with coefficients `C`. -/
def IsBracket {n : ℕ} (M : Fin (n + 1) → Mono DIdx) (h : ∀ v, 0 < (M v).letters.length)
    (C : ∀ K v, (Fin (M v).letters.length → BCOVField (glSuper K)) → ℂ)
    (p : Matching (owner (kindWords M h))) (Z : UnivIn) : Prop :=
  ∀ K, ∑ a ∈ Fintype.piFinset (fun v => labellings K (kindWord (M v) (h v)).label),
    (∏ v, C K v (a v)) •
      (trivialPairing (bcovOdd (glSuper K)) 3 0).realizeClass
        (labels (fun v => monoWord K (M v) (h v) (a v)) ∘ freeLabel p)
        (jetClass _ _ ((bcovEmbedding (glSuper K)).effOutputPoly (doubledPairing (glSuper K))
          (labels fun v => monoWord K (M v) (h v) (a v)) p
          (tensorJets (jets fun v => monoWord K (M v) (h v) (a v))))) = evalUnivIn K Z

/-- Coefficients of a monomial in its own order of letters. -/
def IsMonoCoeff (K : ℕ) (L : Mono DIdx) (C : (Fin L.letters.length → BCOVField (glSuper K)) → ℂ) :
    Prop :=
  ∃ L₀ : Mono (Fin L.letters.length), L₀.marks = List.finRange _ ∧
    L₀.map (fun i => (L.letters.get i).2) = L ∧
    (∀ x ∈ L₀.letters, (L.letters.get x.2).1 = x.1) ∧
    IsCoeff K L₀ (fun i => (L.letters.get i).1) C ∧
    ∀ a, C a ≠ 0 → (-1 : ℂ) ^ (oddPlaces (bcovOdd (glSuper K)) a).card =
      if Even L.gh then 1 else -1

/-- Coefficients of a monomial, chosen once and for all. -/
def monoCoeff (K : ℕ) (L : Mono DIdx) : (Fin L.letters.length → BCOVField (glSuper K)) → ℂ :=
  if h : ∃ C, IsMonoCoeff K L C then Classical.choose h else 0

/-- The contribution of the matching `p` to the universal bracket of the monomials `M`. -/
def bracketAt {n : ℕ} (M : Fin (n + 1) → Mono DIdx) (h : ∀ v, 0 < (M v).letters.length)
    (p : Matching (owner (kindWords M h))) : UnivIn :=
  if H : ∃ Z, IsBracket M h (fun K v => monoCoeff K (M v)) p Z then Classical.choose H else 0

/-- The universal bracket of the monomials `M`. -/
def ubracket {n : ℕ} (M : Fin (n + 1) → Mono DIdx) (h : ∀ v, 0 < (M v).letters.length) : UnivIn :=
  ∑ p, bracketAt M h p

/-- The words of two monomials with letters are not empty. -/
theorem pair_pos {x y : Mono DIdx} (hx : 0 < x.letters.length) (hy : 0 < y.letters.length) :
    ∀ v : Fin (1 + 1), 0 < ((![x, y] : Fin 2 → Mono DIdx) v).letters.length :=
  Fin.forall_fin_two.mpr ⟨hx, hy⟩

/-- The binary bracket of two monomials. -/
def bracket₂ (x y : Mono DIdx) (hx : 0 < x.letters.length) (hy : 0 < y.letters.length) : UnivIn :=
  ubracket (n := 1) ![x, y] (pair_pos hx hy)

/-- The closed contractions in the binary bracket of two monomials. -/
def closedBracket (x y : Mono DIdx) : UnivIn :=
  if h : 0 < x.letters.length ∧ 0 < y.letters.length then
    ∑ p ∈ Finset.univ.filter (fun p =>
        (openEdges (labels (kindWords (n := 1) ![x, y] (pair_pos h.1 h.2))) p).card = 0),
      bracketAt (n := 1) ![x, y] (pair_pos h.1 h.2) p
  else 0

/-! ### Couplings at rank `K` -/

/-- The parity of the ghost number of a monomial. -/
def Mono.par (L : Mono DIdx) : ℕ := if Even L.gh then 0 else 1

/-- A universal functional with coefficients in `R`, as an element of the doubled theory at
rank `K`. -/
def phys (K : ℕ) (R : Type) [Ring R] [Algebra ℂ R] :
    UnivIn ⊗[ℂ] R →ₗ[ℂ] In (doubledPairing (glSuper K)).odd 3 ⊗[ℂ] R :=
  ((bcovEmb (glSuper K)).inMap.comp (evalUnivIn K)).rTensor R

/-! ### The classical action and the disks -/

/-- The monomial `STr(A A A)`. -/
def hcsMono : Mono DIdx := [.trace [0, 0, 0]]

theorem hcsMono_pos : 0 < hcsMono.letters.length := by decide

/-- `r` letters without derivatives. -/
def zeros (r : ℕ) : List DIdx := List.replicate r 0

/-- The coefficients and monomials of the disk coupling to `μ_{I,k}` with `|I| = r`. -/
def diskMono : Fin 4 → ℕ → (Mono DIdx →₀ ℂ)
  | 0, k => Finsupp.single [.closed ∅ k 0, .trace (zeros (2 * k + 1))]
      ((k.factorial : ℂ) / ((2 * k + 1).factorial : ℂ))
  | 1, k => ∑ a : Fin 3, Finsupp.single
      [.closed {a} k 0, .trace (zeros (2 * k + 1) ++ [Pi.single a 1])]
      (-(((k + 1).factorial : ℂ) / ((2 * k + 2).factorial : ℂ)))
  | 2, k => ∑ s : Fin (k + 1), ∑ a : Fin 3, ∑ b : Fin 3, Finsupp.single
      [.closed {a, b} k 0, .trace (zeros (2 * (k - s.val) + 1) ++ [Pi.single a 1] ++
        zeros (2 * s.val) ++ [Pi.single b 1])]
      (-((k.factorial : ℂ) / ((2 * k + 3).factorial : ℂ)) * ((k + 1 - s.val : ℕ) : ℂ) *
        pairSign a b)
  | 3, k => ∑ p : {q : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) //
        q.1.val + q.2.1.val + q.2.2.val = k}, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Finsupp.single [.closed Finset.univ k 0, .trace (zeros (2 * p.val.1.val) ++ [Pi.single a 1] ++
        zeros (2 * p.val.2.1.val) ++ [Pi.single b 1] ++ zeros (2 * p.val.2.2.val + 1) ++
        [Pi.single c 1])]
      (((k.factorial : ℂ) / ((2 * k + 4).factorial : ℂ)) * ((p.val.2.2.val + 1 : ℕ) : ℂ) *
        leviCivita a b c)

/-- The universal local functional of a formal combination of monomials. -/
def combIn (c : Mono DIdx →₀ ℂ) : UnivIn := c.sum fun L z => z • monoIn L

end BCOV
end

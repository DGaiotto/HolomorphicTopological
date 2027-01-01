import Lean
import BCOV

/- Run with `lake env lean BCOV/CheckBCOV.lean` after `lake build BCOV`.
   Inspect the modules of the library BCOV and the axioms on which Lean says that their declarations depend. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`BCOV).isPrefixOf mod do continue
    modules := modules + 1
    for decl in data.constNames do
      if isPrivateName decl || decl.isInternal then continue
      count := count + 1
      for ax in ← collectAxioms decl do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{decl} in {mod} depends on {ax}"
  logInfo m!"Checked {count} public names across {modules} BCOV modules."

open BCOV

/-- There is a quantization if and only if the coupling to the disk is `1` or `-1`. -/
example (lam : ℂ) : (∃ F : USeries, IsQuantization lam F) ↔ lam = 1 ∨ lam = -1 := exists_quantization_iff lam

/-- Two quantizations with the same coupling to the disk are homotopic. -/
example {lam : ℂ} {F F' : USeries} (h : IsQuantization lam F) (h' : IsQuantization lam F') : Nonempty (Homotopy lam F F') :=
  quantization_unique h h'

/-- The limit of the recursion is a quantization, for both values of the coupling to the disk. -/
example : IsQuantization 1 (recursiveSolution one_ne_zero) :=
  recursiveSolution_isQuantization one_ne_zero (by rw [criticalCouplingSq_eq_one, one_pow])

example : IsQuantization (-1) (recursiveSolution (neg_ne_zero.mpr one_ne_zero)) :=
  recursiveSolution_isQuantization _ (by rw [criticalCouplingSq_eq_one, neg_one_sq])

/-- A series with all other properties of a quantization is a quantization if and only if its effective actions satisfy the quantum master
equation with `t∂`, for every rank and to all orders. -/
example {lam : ℂ} {F : USeries} : IsQuantization lam F ↔
    (∀ a b, (F - baseSeries lam) a b ∈ TL 3 (if b = 2 then 2 else 3) a b) ∧ F.Inv ∧
      ∀ (K B k : ℕ) (g : (doubledPairing (TracedSuperAlg.glSuper K)).SpaceAt (HTProof.Pairing.openClosedParameters B k) (3 + 0)),
        F.Presents g → ∃ L > 0, MasterEquation (TracedSuperAlg.glSuper K) (HTProof.Pairing.openClosedParameters B k) g L :=
  isQuantization_iff_masterEquation

/-- The cubic interaction of the closed fields is the one of Kodaira–Spencer theory. -/
example {lam : ℂ} {F : USeries} (h : IsQuantization lam F) :
    (F - baseSeries lam) 2 1 = lam • algToUnivIn kodairaSpencerCubic := h.cubic_eq

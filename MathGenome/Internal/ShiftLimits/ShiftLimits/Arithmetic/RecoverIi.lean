import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.EmbedRows
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.JointPower
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.EqualityChain
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.RecoverIi

import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.EqualityChain
open MeasureTheory

namespace ShiftLimits

open EqualityChainSpec

private theorem degreeOne_residual_marginal (r : ℕ+) (hr : r = 1)
    (L : JointLaw (fun _ : Fin 3 => Circle))
    (hpower : ∀ᵐ x ∂(L : Measure (JointPath (fun _ : Fin 3 => Circle))),
      ∀ h : ℤ, (x h 0 / LiftingSpec.rootSection r (x h 1)) ^ (r : ℕ) = x h 2) :
    firstProcessMarginal (residualRootJoining
      (L.map (EntropySpec.symbolCoding fun x => (x 0, LiftingSpec.rootSection r (x 1))))) =
        processMarginal 2 L := by
  let background : JointPath (fun _ : Fin 3 => Circle) → Path (Circle × Circle) :=
    EntropySpec.symbolCoding fun x => (x 0, LiftingSpec.rootSection r (x 1))
  let divide : Path (Circle × Circle) → Path (Circle × Circle) :=
    EntropySpec.symbolCoding fun p => (p.1 / p.2, p.2)
  let first : Path (Circle × Circle) → Path Circle := fun x h => (x h).1
  have hbackground : Measurable background :=
    Measurable.of_eval fun h =>
      ((measurable_pi_apply 0).comp (measurable_pi_apply h)).prodMk
        ((LiftingSpec.measurable_rootSection r).comp
          ((measurable_pi_apply 1).comp (measurable_pi_apply h)))
  have hdivide : Measurable divide :=
    Measurable.of_eval fun h =>
      (((measurable_pi_apply h).fst).div ((measurable_pi_apply h).snd)).prodMk
        ((measurable_pi_apply h).snd)
  have hfirst : Measurable first :=
    Measurable.of_eval fun h => (measurable_pi_apply h).fst
  apply Subtype.ext
  change (((L : Measure _).map background).map divide).map first =
    (L : Measure _).map (ProcessSpec.componentPath (E := fun _ : Fin 3 => Circle) 2)
  rw [Measure.map_map hfirst hdivide, Measure.map_map (hfirst.comp hdivide) hbackground]
  apply Measure.map_congr
  filter_upwards [hpower] with x hx
  funext h
  change x h 0 / LiftingSpec.rootSection r (x h 1) = x h 2
  simpa only [hr, show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one] using hx h

/-- Apply the positive-power equality chain to the fixed phase embedding of the given rows. -/
theorem recover_ii_conditional
    (positiveChain : EqualityChainSpec.positiveEqualityChainStatement) :
    RecoverIiSpec.statement := by
  intro α hα hBar g N G hg hbounded hG
  obtain ⟨f, d, hone, _, _, _, _, _, hres⟩ := embed_rows g N G hg hbounded hG
  obtain ⟨s, L, hs, hL, hkeep, _⟩ :=
    exists_jointPower_subsequence d id strictMono_id hG.1
  have hLG : processMarginal (2 : Fin 3) L = G := hkeep 2 G hres
  obtain ⟨hpower, _, hchain⟩ := positiveChain α hα hG.1 d s hs L hL
  obtain ⟨_, _, _, _, _, heq⟩ := hchain
  obtain ⟨_, hmarginal, hiid, _⟩ := heq (hBar f N hG.1 (.positive d))
  have hZ := (degreeOne_residual_marginal d.power hone L hpower).trans hLG
  simpa only [hZ, ← hmarginal] using hiid

end ShiftLimits

theorem _root_.«ShiftLimits».«recover_ii» : _root_.«ShiftLimits».«RecoverIiSpec».«statement» :=
  @_root_.«ShiftLimits».«recover_ii_conditional» (@_root_.«ShiftLimits».«positiveEqualityChain»)

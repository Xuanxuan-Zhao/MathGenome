import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Shift
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopCoordinates
import Mathlib.Algebra.BigOperators.Fin

namespace ComplexShiftLimits

noncomputable section

abbrev phaseDifference := TopCoordinatesSpec.phaseDifference
abbrev unitPhaseDifference := TopCoordinatesSpec.unitPhaseDifference
abbrev iteratedPhaseDifference := TopCoordinatesSpec.iteratedPhaseDifference
abbrev IsPhasePolynomial := TopCoordinatesSpec.IsPhasePolynomial
abbrev leadingDifference := TopCoordinatesSpec.leadingDifference
abbrev signedBinomial := TopCoordinatesSpec.signedBinomial
abbrev binomialPhase := @TopCoordinatesSpec.binomialPhase
abbrev topCoefficient := @TopCoordinatesSpec.topCoefficient
abbrev phasePolynomialFiber := TopCoordinatesSpec.phasePolynomialFiber

@[simp] theorem binomialPhaseZero (A : Fin 1 → Circle) :
    binomialPhase (k := 0) A = fun _ => A 0 := by
  funext h
  simp [TopCoordinatesSpec.binomialPhase, TopCoordinatesSpec.signedBinomial]

@[simp] theorem phasePolynomialFiberZero (t : Circle) :
    phasePolynomialFiber 0 t = {fun _ => t} := by
  ext P
  rw [Set.mem_singleton_iff]
  change (∃ A : Fin 1 → Circle, A (Fin.last 0) = t ∧ P = binomialPhase A) ↔
    P = fun _ => t
  constructor
  · rintro ⟨A, ht, rfl⟩
    rw [binomialPhaseZero]
    exact congrArg (fun z : Circle => fun _ : ℤ => z) ht
  · intro hp
    exact ⟨fun _ => t, rfl, hp.trans (binomialPhaseZero (fun _ => t)).symm⟩

end
end ComplexShiftLimits

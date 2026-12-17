import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FrozenData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopCoordinates

open MeasureTheory

namespace ComplexShiftLimits

noncomputable section

abbrev frozenPhasePath := FrozenDataSpec.frozenPhasePath
abbrev frozenPhaseInputLaw := FrozenDataSpec.frozenPhaseInputLaw
abbrev frozenComplexLaw := FrozenDataSpec.frozenComplexLaw
abbrev pointNoise := FrozenDataSpec.pointNoise
abbrev normalizeFrozenPhase := FrozenDataSpec.normalizeFrozenPhase
abbrev frozenCentreCluster := FrozenDataSpec.frozenCentreCluster
abbrev dyadicRotationOrder := FrozenDataSpec.dyadicRotationOrder
abbrev dyadicRotationGroup := FrozenDataSpec.dyadicRotationGroup

theorem frozenPhasePathTop : FrozenDataSpec.frozenPhasePathTopStatement := by
  intro k τ A
  have htop : topCoefficient (Fin.snoc A τ) = τ := by
    simp [TopCoordinatesSpec.topCoefficient]
  exact ⟨htop, Fin.snoc A τ, htop, rfl⟩

@[simp] theorem frozenPhasePathZero (τ : Circle) (A : Fin 0 → Circle) :
    frozenPhasePath 0 τ A = fun _ => τ := by
  change binomialPhase (Fin.snoc A τ) = _
  rw [binomialPhaseZero, Fin.snoc_zero]

private theorem pointNoise_injective : Function.Injective pointNoise := by
  intro u v huv
  exact injective_dirac (congrArg ProbabilityMeasure.toMeasure huv)

theorem normalizeFrozenPhasePoint : FrozenDataSpec.normalizeFrozenPhasePointStatement := by
  intro τ v
  have h : ∃ u, pointNoise v = pointNoise u := ⟨v, rfl⟩
  have hv : h.choose = v := pointNoise_injective h.choose_spec.symm
  unfold FrozenDataSpec.normalizeFrozenPhase
  rw [ite_eq_left rfl, dite_eq_left h, hv]

theorem frozenPointNoiseWord : FrozenDataSpec.frozenPointNoiseWordStatement := by
  intro χ w z τ v A
  change PhaseModelSpec.poweredPhaseWord χ w z (frozenPhasePath 0 τ A) (fun _ => v) =
    PhaseModelSpec.poweredPhaseWord χ w z (frozenPhasePath 0 (τ * v) A) (fun _ => 1)
  rw [frozenPhasePathZero, frozenPhasePathZero]
  funext h
  simp [PhaseModelSpec.poweredPhaseWord, mul_assoc]

theorem memDyadicRotationGroup : FrozenDataSpec.memDyadicRotationGroupStatement := by
  intro q B ζ
  rfl

end
end ComplexShiftLimits

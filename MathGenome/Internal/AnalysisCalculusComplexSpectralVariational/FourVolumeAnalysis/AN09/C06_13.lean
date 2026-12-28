import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_13
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.EulerAndTrotterProducts

open ExpandedFA.Semigroups EulerTrotterSpec EulerAndTrotterProducts

namespace FourVolumeAnalysis.AN09
universe u v

theorem implicitStep_inverse : ProductSpec.positiveStep.{u,v} := by
  intro 𝕜 X _ _ _ _
  exact implicit_euler_inverse

theorem implicitStep_zero : ProductSpec.zeroStep.{u,v} := by
  intro 𝕜 X _ _ _ _ T
  have h : implicitStep (C0SemigroupSpec.generatorValue T) 0 = ContinuousLinearMap.id 𝕜 X := by
    simp [implicitStep]
  refine ⟨h, ?_⟩
  intro n x
  rw [h]
  change ((1 : X →L[𝕜] X) ^ n) x = x
  rw [one_pow]
  rfl

theorem implicitEuler_convergence : ProductSpec.euler.{u,v} := by
  intro 𝕜 X _ _ _ _
  exact implicit_euler_formula

theorem trotter_convergence : ProductSpec.trotter.{u,v} := by
  intro 𝕜 X _ _ _ _
  exact trotter_formula

end FourVolumeAnalysis.AN09

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Covariance
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.HaarIntegration
import Mathlib.Analysis.CStarAlgebra.Spectrum

noncomputable section
namespace IndexGeometry.AN10.Covariance
open scoped CStarAlgebra
universe u v w

abbrev System : Spec.SystemType.{u,v} := Spec.System
abbrev CovariantPair : Spec.CovariantPairType.{u,v,w} := Spec.CovariantPair
abbrev integrated : Spec.integratedType.{u,v,w} := Spec.integrated

theorem integrable : Spec.integrable.{u,v,w} := by
  intro A _ G _ _ _ _ _ α H _ _ _ μ hμ p f ξ
  apply (HaarIntegration.vectorIntegral.{v,w,w} μ hμ
    (fun s => p.val.1 (f s) (p.val.2.val s ξ)) ?_ ?_).1
  · exact ((map_continuous p.val.1).comp f.continuous).clm_apply (p.val.2.property ξ)
  · apply HasCompactSupport.intro f.hasCompactSupport
    intro s hs
    have hz : f s = 0 := by
      by_contra hn
      exact hs (subset_tsupport f hn)
    simp [hz]

end IndexGeometry.AN10.Covariance

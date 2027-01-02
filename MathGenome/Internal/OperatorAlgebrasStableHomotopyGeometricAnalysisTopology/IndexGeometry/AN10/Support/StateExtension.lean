import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StateExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.States
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.CStar.FaithfulGNS

namespace IndexGeometry.AN10.StateExtension
universe u
open scoped ComplexOrder

theorem norm_one_positive (A : Type u) [CStarAlgebra A] (f : A →L[ℂ] ℂ)
    (hn : ‖f‖ = 1) (hu : f 1 = 1) : C03.States.IsPositiveFunctional A f := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  intro a
  have hp := ExpandedFA.CStar.FaithfulGNS.norm_one_positive A f hn hu (star a * a)
    ((ExpandedFA.CStar.PositiveConeSquareRoots.positive_iff_nonneg _).mpr
      (star_mul_self_nonneg a))
  exact Complex.nonneg_iff.mpr ⟨hp.2, hp.1.symm⟩

theorem extend_to_state (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A)
    (f : B →L[ℂ] ℂ) (hn : ‖f‖ = 1) (hu : f 1 = 1) :
    ∃ F : A →L[ℂ] ℂ, C03.States.IsState A F ∧ F 1 = 1 ∧ ∀ b : B, F b = f b := by
  obtain ⟨F, hext, hnorm⟩ := ExpandedFA.P1.C05NormExtension.norm_preserving_extension
    ℂ A B.toSubalgebra.toSubmodule f
  have hunit : F 1 = 1 := (hext ⟨1, B.one_mem⟩).trans hu
  have hone := hnorm.trans hn
  exact ⟨F, ⟨norm_one_positive A F hone hunit, hone⟩, hunit, hext⟩

end IndexGeometry.AN10.StateExtension

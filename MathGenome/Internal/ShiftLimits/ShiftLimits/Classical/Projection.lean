import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Projection
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApProjection
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApNested
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApRiesz
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApConvexProjection

namespace ShiftLimits.Classical.Projection

open OrdinaryV89

theorem nearestPoint : Specs.NearestPoint :=
  ApProjection.uniqueNearestPoint

theorem minimizingSequence : Specs.MinimizingSequence :=
  ApProjection.minimizingSequence

theorem residualOrthogonality : Specs.ResidualOrthogonality :=
  ApProjection.residualOrthogonality

theorem linearity : Specs.Linearity :=
  ApProjection.linearity

theorem pythagoras : Specs.Pythagoras :=
  ApProjection.pythagoras

theorem contractivity : Specs.Contractivity :=
  ApProjection.contractivity

theorem finiteProjectionFormula : Specs.FiniteProjectionFormula :=
  ApProjection.finiteProjectionFormula

theorem bessel : Specs.Bessel :=
  ApProjection.besselInequality

theorem nestedDifference : Specs.NestedDifference := by
  intro 𝕜 E _ _ _ _ V W h x
  have hVW : V.toSubmodule ≤ W.toSubmodule := ClosedSubmodule.toSubmodule_le_toSubmodule.mpr h
  have hproj : V.toSubmodule.starProjection (W.toSubmodule.starProjection x) =
      V.toSubmodule.starProjection x :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hVW) x
  refine ⟨W.toSubmodule.sub_mem (W.toSubmodule.starProjection_apply_mem x)
    (hVW (V.toSubmodule.starProjection_apply_mem x)), ?_, ?_⟩
  · rw [← hproj]
    exact V.toSubmodule.sub_starProjection_mem_orthogonal _
  · have hsq := ApProjection.pythagoras V (W.toSubmodule.starProjection x)
    rw [hproj] at hsq
    linarith only [hsq]

theorem increasingProjectionLimit : Specs.IncreasingProjectionLimit :=
  fun V h => ⟨ApNested.increasingSupCarrier V h, ApNested.increasingProjectionLimit V h⟩

theorem decreasingProjectionLimit : Specs.DecreasingProjectionLimit :=
  fun V h => ⟨ClosedSubmodule.coe_iInf V, ApNested.decreasingProjectionLimit V h⟩

theorem denseGramSchmidt : Specs.DenseGramSchmidt :=
  ApRiesz.denseGramSchmidt

theorem separableBasis : Specs.SeparableBasis :=
  ApRiesz.separableHilbertBasis

theorem parseval : Specs.Parseval :=
  ApRiesz.parseval

theorem kernelProjectionRepresentation : Specs.KernelProjectionRepresentation :=
  ApRiesz.kernelProjectionRepresentation

theorem rieszRepresentation : Specs.RieszRepresentation :=
  ApRiesz.rieszRepresentation

theorem adjoint : Specs.Adjoint :=
  ApRiesz.adjoint

theorem closedConvexProjection : Specs.ClosedConvexProjection :=
  ApConvexProjection.hilbertProjection

theorem simplexProjection : Specs.SimplexProjection :=
  ApConvexProjection.simplexProjection

theorem unitDiscProjection : Specs.UnitDiscProjection :=
  ApConvexProjection.unitDiscProjection

end ShiftLimits.Classical.Projection

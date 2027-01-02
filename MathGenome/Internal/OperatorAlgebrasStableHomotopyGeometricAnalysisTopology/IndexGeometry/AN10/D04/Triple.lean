import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Triple

/-! AN-10, Definition 10.1. The canonical predicates live in the shared Specs
so later statements can use the same domains and spectral calculus. -/
noncomputable section
namespace IndexGeometry.AN10.Triple
universe u v

abbrev BoundedCommutator : Spec.BoundedCommutatorType.{v} := @Spec.BoundedCommutator.{v}
abbrev Smooth : Spec.SmoothType.{v} := @Spec.Smooth.{v}
abbrev CompactResolvent : Spec.CompactResolventType.{v} := @Spec.CompactResolvent.{v}
abbrev SpectralTriple : Spec.SpectralTripleType.{u,v} := @Spec.SpectralTriple.{u,v}
abbrev Grading : Spec.GradingType.{u,v} := @Spec.Grading.{u,v}
abbrev Even : Spec.EvenType.{u,v} := @Spec.Even.{u,v}
abbrev Odd : Spec.OddType.{u,v} := @Spec.Odd.{u,v}
abbrev PSummable : Spec.PSummableType.{u,v} := @Spec.PSummable.{u,v}
abbrev Regular : Spec.RegularType.{u,v} := @Spec.Regular.{u,v}
abbrev B : Spec.BType.{u,v} := @Spec.B.{u,v}

end IndexGeometry.AN10.Triple

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star

noncomputable section
namespace IndexGeometry.AN10.Star
universe u v w

abbrev ForcedUnitization : Spec.ForcedUnitizationType.{u} := Spec.ForcedUnitization
abbrev inclusion : Spec.inclusionType.{u} := Spec.inclusion
abbrev augmentation : Spec.augmentationType.{u} := Spec.augmentation
abbrev unitalSpectrum : Spec.unitalSpectrumType.{u} := Spec.unitalSpectrum
abbrev nonunitalSpectrum : Spec.nonunitalSpectrumType.{u} := Spec.nonunitalSpectrum
abbrev Positive : Spec.PositiveType.{u} := Spec.Positive
abbrev orderRelation : Spec.orderRelationType.{u} := Spec.orderRelation
abbrev ClosedTwoSidedIdeal : Spec.ClosedTwoSidedIdealType.{u} := Spec.ClosedTwoSidedIdeal
abbrev ApproximateUnitOn : Spec.ApproximateUnitOnType.{u,w} := Spec.ApproximateUnitOn
abbrev ApproximateUnit : Spec.ApproximateUnitType.{u,w} := Spec.ApproximateUnit
abbrev Operator : Spec.OperatorType.{v} := Spec.Operator
abbrev adjoint : Spec.adjointType.{v} := Spec.adjoint
abbrev commutant : Spec.commutantType.{v} := Spec.commutant
abbrev Representation : Spec.RepresentationType.{u,v} := Spec.Representation
abbrev Nondegenerate : Spec.NondegenerateType.{u,v} := Spec.Nondegenerate
abbrev Cyclic : Spec.CyclicType.{u,v} := Spec.Cyclic
abbrev Irreducible : Spec.IrreducibleType.{u,v} := Spec.Irreducible

theorem positive_iff_unital (A : Type u) [CStarAlgebra A] (a : A) :
    Positive A a ↔ IsSelfAdjoint a ∧ unitalSpectrum A a ⊆
      {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
  ExpandedFA.CStar.Conventions.positive_unital_identification A a

theorem adjoint_eq (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : Operator H) :
    adjoint H T = ContinuousLinearMap.adjoint T := rfl

end IndexGeometry.AN10.Star

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Expectation

noncomputable section
namespace IndexGeometry.AN10.Expectation
universe u v

abbrev BimoduleProjection : Spec.BimoduleProjectionType.{u} := Spec.BimoduleProjection
abbrev ConditionalExpectation : Spec.ConditionalExpectationType.{u} := Spec.ConditionalExpectation
abbrev Faithful : Spec.FaithfulType.{u} := Spec.Faithful
abbrev CompletelyPositive : Spec.CompletelyPositiveType.{u,v} := Spec.CompletelyPositive
abbrev ultraweak : Spec.ultraweakType.{u,v} := Spec.ultraweak
abbrev StatePreservingExpectation : Spec.StatePreservingExpectationType.{u,v} :=
  Spec.StatePreservingExpectation

variable {A : Type u} [NonUnitalCStarAlgebra A] {S : Set A} {E : A →ₗ[ℂ] A}

theorem BimoduleProjection.idempotent (h : BimoduleProjection A S E) :
    ∀ x, E (E x) = E x :=
  fun x => h.2.1 (E x) (h.1 x)

theorem BimoduleProjection.range_eq (h : BimoduleProjection A S E) :
    Set.range E = S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact h.1 x
  · exact fun x hx => ⟨x, h.2.1 x hx⟩

end IndexGeometry.AN10.Expectation

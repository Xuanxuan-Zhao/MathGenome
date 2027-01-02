import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Real

noncomputable section
namespace IndexGeometry.TOP05.Real

abbrev Action.{u} := @RealSpec.Action.{u}
abbrev Pointed.{u} := @RealSpec.Pointed.{u}
abbrev collapse.{u} := @RealSpec.collapse.{u}
abbrev pairSpace.{u} := @RealSpec.pairSpace.{u}
abbrev sphere.{u} := @RealSpec.sphere.{u}
abbrev smashSpace.{u} := @RealSpec.smashSpace.{u}
abbrev suspended.{u} := @RealSpec.suspended.{u}
abbrev RealBundle.{u} := @RealSpec.RealBundle.{u}
abbrev Iso.{u} := @RealSpec.Iso.{u}
abbrev directSum.{u} := @RealSpec.directSum.{u}
abbrev Relation.{u} := @RealSpec.Relation.{u}
abbrev relations.{u} := @RealSpec.relations.{u}
abbrev KR0.{u} := @RealSpec.KR0.{u}
abbrev ofBundle.{u} := @RealSpec.ofBundle.{u}
abbrev rankAt.{u} := @RealSpec.rankAt.{u}
abbrev reduced.{u} := @RealSpec.reduced.{u}
abbrev graded.{u} := @RealSpec.graded.{u}
abbrev relative.{u} := @RealSpec.relative.{u}
abbrev one.{u} := @RealSpec.one.{u}
abbrev fixedLine := @RealSpec.fixedLine
abbrev reversedLine := @RealSpec.reversedLine
abbrev balancedSphere := @RealSpec.balancedSphere
abbrev Model := @RealSpec.Model
abbrev productModel := @RealSpec.productModel
abbrev conjugation := @RealSpec.conjugation
abbrev domain := @RealSpec.domain
abbrev weight := @RealSpec.weight
abbrev H := @RealSpec.H
abbrev b := @RealSpec.b

open scoped OnePoint ComplexConjugate

/-- In the direction infinity to zero, the coordinate change on the
equator is multiplication by z. -/
theorem clutch (z : ℂ) (hz : ‖z‖ = 1) (v : ℂ) :
    (z : OnePoint ℂ) ∈ H.U ∞ ∩ H.U ((0 : ℂ) : OnePoint ℂ) ∧
    H.get ((0 : ℂ) : OnePoint ℂ) (z : OnePoint ℂ)
      (H.put ∞ (z : OnePoint ℂ) v) = z * v := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · change (z : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ)
    intro e
    have e' := OnePoint.coe_injective e
    simp [e'] at hz
  · change (z : OnePoint ℂ) ≠ ∞
    exact OnePoint.coe_ne_infty _
  · change (1 : ℂ)⁻¹ * (z * v) = z * v
    rw [inv_one,one_mul]

theorem rank_generator {X : Type*} [TopologicalSpace X] (t : Action X) (x : X)
    (E : RealBundle t) :
    rankAt t x (ofBundle t E) = (Module.finrank ℂ (E.F x) : ℤ) :=
  FreeAbelianGroup.lift_apply_of (fun D : RealBundle t =>
    (Module.finrank ℂ (D.F x) : ℤ)) E

theorem degree_zero (Y : Pointed) : graded 0 Y = reduced Y := rfl

end IndexGeometry.TOP05.Real

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Dilation

namespace JointGeometry.DilationSpec

universe u v

/-- Every injective affine point map preserving join directions is onto. -/
def surjectiveOfPreservesJoinDirections : Prop :=
  ∀ (A : AffinePlane.{u, v}) (f : A.Point → A.Point) (hf : Function.Injective f),
    preservesDirectionsValue A f hf → Function.Surjective f

/-- A dilation with two distinct fixed points is the identity. -/
def eqReflOfTwoFixedPoints : Prop :=
  ∀ (A : AffinePlane.{u, v}) (f : A.Point ≃ A.Point) {a b : A.Point},
    dilationValue A f → a ≠ b → f a = a → f b = b → f = Equiv.refl A.Point

end JointGeometry.DilationSpec

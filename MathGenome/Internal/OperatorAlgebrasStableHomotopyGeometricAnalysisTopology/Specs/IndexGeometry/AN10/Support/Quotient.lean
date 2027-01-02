import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star

noncomputable section
namespace IndexGeometry.AN10.Quotient.Spec
universe u v
open ExpandedFA.CStar.Quotient
open IndexGeometry.AN10.Star.Spec (ClosedTwoSidedIdeal)

/-- The projection uses the concrete MathGenome C*-structure on the vector space quotient. -/
def projectionType := ∀ (A : Type u) [NonUnitalCStarAlgebra A] (I : ClosedTwoSidedIdeal A),
  letI := quotientCStarAlgebra I
  A →⋆ₙₐ[ℂ] (A ⧸ I.toSubmodule)

def projection : projectionType.{u} := fun A _ I =>
  letI := quotientCStarAlgebra I
  { toFun := I.toSubmodule.mkQ
    map_zero' := map_zero _
    map_add' := map_add _
    map_smul' := map_smul _
    map_mul' := fun _ _ => rfl
    map_star' := fun _ => rfl }

def Properties : Prop := ∀ (A : Type u) [NonUnitalCStarAlgebra A] (I : ClosedTwoSidedIdeal A),
  letI := quotientCStarAlgebra I
  let q := projection A I
  Function.Surjective q ∧
  (∀ a, q a = I.toSubmodule.mkQ a) ∧
  (∀ a, q a = 0 ↔ a ∈ I) ∧
  (∀ a, ‖q a‖ = sInf ((fun i : A => ‖a - i‖) '' (I : Set A))) ∧
  (∀ a b, q (a * b) = q a * q b) ∧
  (∀ a, q (star a) = star (q a)) ∧
  (∀ x : A ⧸ I.toSubmodule, ‖star x * x‖ = ‖x‖ ^ 2)

def Universal : Prop := ∀ (A : Type u) [NonUnitalCStarAlgebra A] (I : ClosedTwoSidedIdeal A)
    (B : Type v) [NonUnitalCStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B),
  letI := quotientCStarAlgebra I
  (∀ a ∈ I, f a = 0) →
    ∃! g : (A ⧸ I.toSubmodule) →⋆ₙₐ[ℂ] B, ∀ a, g (projection A I a) = f a

end IndexGeometry.AN10.Quotient.Spec

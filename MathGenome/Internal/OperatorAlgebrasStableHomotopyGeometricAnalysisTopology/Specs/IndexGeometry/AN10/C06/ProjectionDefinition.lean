import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Projections

namespace IndexGeometry.AN10.C06.Spec
open Star.Spec Projections.Spec
universe u

def projectionLaws : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)),
    (∀ p, isProjection H M p → equivalent H M p p) ∧
    (∀ p q, equivalent H M p q → equivalent H M q p) ∧
    (∀ p q r, equivalent H M p q → equivalent H M q r → equivalent H M p r) ∧
    (∀ p q v, isProjection H M p → isProjection H M q → v ∈ M →
      star v * v = p → v * star v = q →
      let f := fun x => v * x * star v
      Set.BijOn f (corner H M p) (corner H M q) ∧ f p = q ∧
      (∀ x y, f (x + y) = f x + f y) ∧
      (∀ (c : ℂ) x, f (c • x) = c • f x) ∧
      (∀ x, f (star x) = star (f x)) ∧
      ∀ x ∈ corner H M p, ∀ y ∈ corner H M p, f (x * y) = f x * f y) ∧
    (∀ p q, equivalent H M p q → (isFinite H M p ↔ isFinite H M q)) ∧
    (∀ p q, subprojection H M q p → isFinite H M p → isFinite H M q) ∧
    (∀ p q, equivalent H M p q → (isAbelian H M p ↔ isAbelian H M q)) ∧
    (∀ p q, subprojection H M q p → isAbelian H M p → isAbelian H M q) ∧
    isAbelian H M 0 ∧
    (∀ p, isAbelian H M p → isFinite H M p) ∧
    (C05.Spec.isVonNeumann H M → ∀ p, isMinimal H M p →
      corner H M p = Set.range (fun c : ℂ => c • p))

end IndexGeometry.AN10.C06.Spec

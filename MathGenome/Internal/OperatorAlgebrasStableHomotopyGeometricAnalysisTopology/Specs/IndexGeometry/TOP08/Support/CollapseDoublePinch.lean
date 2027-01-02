import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseRectangleDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseDoubleExcision

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap.Double
open ThomFamily FibreEvaluationSpec SectionModel CollapseDualitySpec
open CellPages JointGeometry.Spectra.Specs P202Specs.CellularChains
open KTheoryFoundations.EquivariantPrismChainsSpec
universe u

def pinchSurjectiveSpec : Prop :=
  ∀ (n k l c : ℕ), 1 ≤ c →
  let D := RectangleSpec.normal.{u} k l c
  let P := referenceDiskPair.{u} n
  ∀ (E : Sectioned pt.{u}) (W : BasedSpace.{u}) (B : C(disk n × D.total,E.total)),
  (∀ x ∈ rim n, ∀ z, B (x,z) = E.sec .unit) →
  (∀ x, B (x,D.sec .unit) = E.sec .unit) →
  (∀ z, z = E.sec .unit ∨ ∃ x y, z = B (x,y)) →
  (∀ {Z : Type u} [TopologicalSpace Z] (b : Z) (a : C(disk n × D.total,Z)),
    (∀ x ∈ rim n, ∀ z, a (x,z) = b) → (∀ x, a (x,D.sec .unit) = b) →
    ∃ g : C(E.total,Z), g (E.sec .unit) = b ∧ ∀ x z, g (B (x,z)) = a (x,z)) →
  ∀ (f : BasedMap W (pointed E)) (h : Maps D D), Track h (ident D) →
  ∀ (w : C(base P × D.total,W)), (∀ x, w (x,D.sec .unit) = W.point) →
  (∀ x z, f (w (side P true x,z)) = B (x,h.map z)) →
  (∀ x z, f (w (side P false x,z)) = E.sec .unit) →
  Function.Surjective (ThomFamily.push f (((n+k+l : ℕ) : ℤ) + c)).hom

end IndexGeometry.TOP08.CollapseCap.Double

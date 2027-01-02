import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Haar

noncomputable section
namespace IndexGeometry.AN10.RegularFaithful.Spec
open MeasureTheory Haar.Spec
universe u
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X

def injective : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ),
    Function.Injective (fun (f : ScalarLp μ 1) (ξ : ScalarLp μ 2) =>
      ∫ t, f t • leftRegular μ hμ t ξ ∂μ)

end IndexGeometry.AN10.RegularFaithful.Spec

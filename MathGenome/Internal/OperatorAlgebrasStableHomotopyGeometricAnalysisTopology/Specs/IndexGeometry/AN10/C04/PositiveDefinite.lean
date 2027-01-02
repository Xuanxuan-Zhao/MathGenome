import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.GroupCstar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.Gns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.PositiveKernel

namespace IndexGeometry.AN10.C04.PositiveDefinite.Spec
open MeasureTheory Haar.Spec GroupCstar PositiveKernel.Spec C03.States.Spec
universe u v w
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X

def cyclicRealization : Prop := realization.{u} ∧ coefficient.{u,v} ∧ uniqueness.{u,v,w}

def states : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∀ m j, Laws μ m j → ∀ (B : Type v) [NonUnitalCStarAlgebra B]
      (i : Inclusion μ m j B), (∀ f, ‖i.emb f‖ = full μ f) →
    ∃ e : {b : G → ℂ // PositiveType b ∧ b 1 = 1} ≃ {ω : B →L[ℂ] ℂ // IsState B ω},
      ∀ b f, (e b).val (i.emb f) = ∫ s, f s * b.val s ∂μ

end IndexGeometry.AN10.C04.PositiveDefinite.Spec

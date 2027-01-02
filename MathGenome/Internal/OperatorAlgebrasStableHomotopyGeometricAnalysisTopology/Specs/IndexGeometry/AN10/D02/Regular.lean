import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Twist
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RegularPair

noncomputable section
namespace IndexGeometry.AN10.D02.Regular.Spec
open MeasureTheory Covariance.Spec Twist.Spec
universe u v w
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

/-- The two operations on the original complex vector space of compactly
supported maps, with their nonunital star algebra laws. -/
def algebra : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (μ : Measure G), Haar.Spec.LeftHaar μ →
    let V := CompactlySupportedContinuousMap G A
    ∃ (m : V → V → V) (j : V → V),
      (∀ f g, ⇑(m f g) = convolution α μ f g) ∧
      (∀ f, ⇑(j f) = involution α μ f) ∧
      (∀ f g h, m (m f g) h = m f (m g h)) ∧
      (∀ f g h, m (f + g) h = m f h + m g h) ∧
      (∀ f g h, m f (g + h) = m f g + m f h) ∧
      (∀ (c : ℂ) f g, m (c • f) g = c • m f g) ∧
      (∀ (c : ℂ) f g, m f (c • g) = c • m f g) ∧
      (∀ f, j (j f) = f) ∧
      (∀ f g, j (m f g) = m (j g) (j f)) ∧
      (∀ f g, j (f + g) = j f + j g) ∧
      (∀ (c : ℂ) f, j (c • f) = star c • j f)

def regular : Prop :=
  algebra.{u,v} ∧ Twist.Spec.integratedRep.{u,v,w} ∧ RegularPair.Spec.regular.{u,v,w}

end IndexGeometry.AN10.D02.Regular.Spec

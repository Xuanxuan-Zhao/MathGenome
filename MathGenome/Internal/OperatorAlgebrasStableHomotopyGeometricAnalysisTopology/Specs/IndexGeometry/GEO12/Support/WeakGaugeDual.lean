import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakGaugeGain

noncomputable section
open MeasureTheory P201Specs P201Specs.Elliptic.LocalW2p
open IndexGeometry.GEO12.GaugeSpaces IndexGeometry.GEO12.Gauge
open IndexGeometry.GEO12.WeakGaugeGain

namespace IndexGeometry.GEO12.WeakGaugeDual

def principal {V : Domain 4} (H : I → I → SmoothCoefficient ℝ V) (f : X → ℝ) :
    Distribution ℝ V :=
  ∑ i, ∑ s, distributionMultiply (H i s)
    (distributionDerivative {s} (distributionDerivative {i} (regularDistribution V f)))

end IndexGeometry.GEO12.WeakGaugeDual

namespace Specs.IndexGeometry.GEO12.WeakGaugeDual
open _root_.IndexGeometry.GEO12.WeakGaugeDual

def coordinates : Prop :=
  ∀ {V : Domain 4} {r n : ℕ} (G : StructureGroup r) (A : I → Coeff V 2 r 1)
    (e : Coordinates r n) (H : I → I → SmoothCoefficient ℝ V)
    {E : Type} [AddCommGroup E] [Module ℝ E] (Q : Distribution ℝ V →ₗ[ℝ] E),
    Connection G A →
    (∀ k, LocallyMemLp V 4 (components e A k)) →
    (∀ i Z, Z ∈ G.lie → Q (principal H (fun x => G.inner (value (A i) x) Z)) = 0) →
    ∀ k, Q (principal H (components e A k)) = 0

end Specs.IndexGeometry.GEO12.WeakGaugeDual

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pullback

open scoped InnerProductSpace
open Set IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
namespace Specs.IndexGeometry.GEO12.StripCorrection

def smooth_correctionType : Prop :=
  ∀ {M : IndexGeometry.GEO12.Manifold} {m : ℕ} {a b : ℝ} {F : ℝ → M → Ambient m}
    {X : ℝ → TangentField M}, a < b → closedMCF (Icc a b) F →
    (∀ t ∈ Icc a b, ∀ x : M, ∀ v : Tangent M x,
      ⟪differential (F t) x v, derivWithin (fun s => F s x) (Icc a b) t +
        differential (F t) x (X t x)⟫_ℝ = 0) →
    Pullback.SmoothFieldOnStrip (Icc a b) X

end Specs.IndexGeometry.GEO12.StripCorrection

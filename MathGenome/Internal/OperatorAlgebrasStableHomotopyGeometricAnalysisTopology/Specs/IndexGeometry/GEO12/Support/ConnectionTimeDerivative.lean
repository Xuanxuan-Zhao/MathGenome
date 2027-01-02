import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
namespace IndexGeometry.GEO12.ConnectionTimeDerivative
variable {M : Manifold}

abbrev Form (M : Manifold) := ∀ x : M, Tangent M x → Tangent M x → ℝ

def cov (g : RiemannianMetric M) (h : Form M) (x : M) (u v w : Tangent M x) :=
  d (fun y => h y (extend x v y) (extend x w y)) x u -
  h x (leviCivita g (extend x v) x u) w - h x v (leviCivita g (extend x w) x u)

def rate (g : RiemannianMetric M) (h : Form M) (x : M) (u v : Tangent M x) :=
  sharp g x fun w => (cov g h x u v w + cov g h x v u w - cov g h x w u v) / 2

end IndexGeometry.GEO12.ConnectionTimeDerivative

namespace Specs.IndexGeometry.GEO12.ConnectionTimeDerivative
open _root_.IndexGeometry.GEO12.ConnectionTimeDerivative

def connectionRate : Prop := ∀ {M : Manifold} {g : ℝ → RiemannianMetric M}
    {I : Set ℝ} {t : ℝ} {h : Form M} {U : Set M} {Y : TangentField M},
    Convex ℝ I → SmoothMetrics g I → t ∈ I →
    (∀ x v w, HasDerivWithinAt (fun s => (g s).g x v w) (h x v w) I t) →
    IsOpen U → VectorFieldOn M U Y → ∀ x ∈ U, ∀ u : Tangent M x,
    HasDerivWithinAt (fun s => leviCivita (g s) Y x u) (rate (g t) h x u (Y x)) I t

def connectionSmooth : Prop := ∀ {M : Manifold} {g : ℝ → RiemannianMetric M}
    {I : Set ℝ} {U : Set M} {X Y : TangentField M},
    Convex ℝ I → SmoothMetrics g I → IsOpen U → VectorFieldOn M U X →
    VectorFieldOn M U Y → ∀ (a : M) (i : Fin M.dim),
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => components a p.2 (nabla (g p.1) X Y p.2) i)
      (I ×ˢ (U ∩ (extChartAt M.model a).source))
end Specs.IndexGeometry.GEO12.ConnectionTimeDerivative

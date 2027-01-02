import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciTimeDerivative

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
namespace IndexGeometry.GEO12.MetricVariation
variable {M : Manifold}

abbrev Two (M : Manifold) := ConnectionTimeDerivative.Form M

/-- Pointwise velocity at a single time, evaluated on fixed tangent vectors. -/
def variation (g : ℝ → RiemannianMetric M) (I : Set ℝ) (t : ℝ) (h : Two M) :=
  ∀ x v w, HasDerivWithinAt (fun s => (g s).g x v w) (h x v w) I t

def entries (h : Two M) (x : M) (b : Frame M x) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun i j => h x (b i) (b j)

variable (g : RiemannianMetric M)

/-- Complete contraction with two inverse metrics. -/
def pair (h k : Two M) (x : M) :=
  traceMetric g x fun a b => traceMetric g x fun c e => h x a c * k x b e

def cov (h : Two M) (x : M) (u v w : Tangent M x) :=
  ConnectionTimeDerivative.cov g h x u v w

/-- Raise the free index after contracting the derivative with the first slot.
For a metric velocity the two tensor slots are symmetric. -/
def divTwo (h : Two M) : TangentField M := RicciTimeDerivative.divTwo g h

def hess (f : M → ℝ) : Two M := fun x u v => g.g x (leviCivita g (gradient g f) x u) v

def symbolRate (h : Two M) (x : M) (u v : Tangent M x) :=
  ConnectionTimeDerivative.rate g h x u v

end IndexGeometry.GEO12.MetricVariation

namespace Specs.IndexGeometry.GEO12.MetricVariation
open _root_.IndexGeometry.GEO12.MetricVariation

def inverse : Prop := ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (I : Set ℝ)
    (t : ℝ) (h : Two M), variation g I t h →
    ∀ (x : M) (b : Frame M x) (i j : Fin M.dim),
    let A := (gram (g t) x b)⁻¹
    HasDerivWithinAt (fun s => (gram (g s) x b)⁻¹ i j)
      (-(A * entries h x b * A) i j) I t

/-- The trace and the volume density are evaluated in the same arbitrary fixed frame. -/
def volume : Prop := ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (I : Set ℝ)
    (t : ℝ) (h : Two M), variation g I t h →
    ∀ (x : M) (b : Frame M x),
    HasDerivWithinAt (fun s => volumeDensity (g s) x b)
      (Matrix.trace ((gram (g t) x b)⁻¹ * entries h x b) / 2 * volumeDensity (g t) x b) I t

def connection : Prop := ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (I : Set ℝ),
    Convex ℝ I → SmoothMetrics g I → ∀ t ∈ I, ∀ h : Two M, variation g I t h →
    ∀ (x : M) (u v : Tangent M x),
    HasDerivWithinAt (fun s => leviCivita (g s) (extend x v) x u)
      (symbolRate (g t) h x u v) I t

def scalarVariation : Prop := ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (I : Set ℝ),
    Convex ℝ I → SmoothMetrics g I → ∀ t ∈ I, ∀ h : Two M, variation g I t h →
    ∀ x : M, HasDerivWithinAt (fun s => scalar (g s) x)
      (-pair (g t) h (ricci (g t)) x + divergence (g t) (divTwo (g t) h) x -
        laplacian (g t) (fun y => traceMetric (g t) y (h y)) x) I t

def scalarFlow : Prop := ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (I : Set ℝ),
    Convex ℝ I → IsFlow g I → ∀ t ∈ I, ∀ x : M,
    HasDerivWithinAt (fun s => scalar (g s) x)
      (laplacian (g t) (scalar (g t)) x + 2 * pair (g t) (ricci (g t)) (ricci (g t)) x) I t

def laplacianFlow : Prop := ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (I : Set ℝ),
    Convex ℝ I → IsFlow g I → ∀ f : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (I ×ˢ Set.univ) →
    ∀ t ∈ I, ∀ ft : M → ℝ, (∀ x, HasDerivWithinAt (fun s => f s x) (ft x) I t) →
    ∀ x : M, HasDerivWithinAt (fun s => laplacian (g s) (f s) x)
      (laplacian (g t) ft x + 2 * pair (g t) (ricci (g t)) (hess (g t) (f t)) x) I t
end Specs.IndexGeometry.GEO12.MetricVariation

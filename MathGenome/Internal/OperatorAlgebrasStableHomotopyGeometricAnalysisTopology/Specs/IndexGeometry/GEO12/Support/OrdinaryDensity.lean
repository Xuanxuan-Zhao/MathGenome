import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthFirst
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupportDistribution

noncomputable section
open scoped Manifold Topology
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.LengthFirst

namespace IndexGeometry.GEO12.OrdinaryDensity
variable {M : Manifold}
local instance (M : Manifold) : MeasurableSpace M := borel M

def chartPull (a : M) (φ : ℝ → M → ℝ) (z : ℝ × Model M) :=
  φ z.1 ((extChartAt M.model a).symm z.2)

def Test (b : ℝ) (p a : M) (φ : ℝ → M → ℝ) : Prop :=
  HasCompactSupport ((region p a b).indicator (chartPull a φ)) ∧
  tsupport ((region p a b).indicator (chartPull a φ)) ⊆ region p a b ∧
  LocallyLipschitzOn (region p a b) (chartPull a φ) ∧
  ∀ z ∈ region p a b, 0 ≤ chartPull a φ z

def weight (g : ℝ → RiemannianMetric M) (a : M) (z : ℝ × Model M) :=
  let x := (extChartAt M.model a).symm z.2
  Real.sqrt (Matrix.of (fun i j => (g z.1).g x (coordField a i x) (coordField a j x))).det

def WeakNonneg (g : ℝ → RiemannianMetric M) (b : ℝ) (p a : M) (F : ℝ → M → ℝ) :=
  let f := fun z => chartPull a F z * weight g a z
  IntegrableOn f (region p a b) ∧ 0 ≤ ∫ z in region p a b, f z

def Trace (g : ℝ → RiemannianMetric M) (b : ℝ) (p : M) (l : ℝ → M → ℝ) :=
  ∀ a φ, Test b p a φ → WeakNonneg g b p a fun t x =>
    (gradSq (g t) (l t) x - scalar (g t) x + (M.dim - l t x) / (b-t)) * φ t x +
      2 * d (φ t) x (gradient (g t) (l t) x)

/-- Forward time sign. Only the spatial Laplacian is integrated by parts. -/
def Subsolution (g : ℝ → RiemannianMetric M) (b : ℝ) (p : M) (v : ℝ → M → ℝ) :=
  ∀ a φ, Test b p a φ → WeakNonneg g b p a fun t x =>
    (deriv (fun s => v s x) t - scalar (g t) x * v t x) * φ t x -
      d (φ t) x (gradient (g t) (v t) x)

def mass (g : ℝ → RiemannianMetric M) (V : ∀ t, Volume (g t)) (b : ℝ) (p : M) (t : ℝ) :=
  ∫ x in connectedComponent p, density (b-t) (ordinary g b p t) x ∂(V t).measure.μ

end IndexGeometry.GEO12.OrdinaryDensity

namespace Specs.IndexGeometry.GEO12.OrdinaryDensity
open _root_.IndexGeometry.GEO12.OrdinaryDensity

def trace : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (b : ℝ) (p : M), b ∈ Ioo 0 T → Trace g b p (ordinary g b p)

def heat : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (b : ℝ) (p : M), b ∈ Ioo 0 T → Subsolution g b p (fun t => density (b-t) (ordinary g b p t))

def monotone : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (b : ℝ) (p : M), b ∈ Ioo 0 T → ∀ V, MonotoneOn (mass g V b p) (Ico 0 b)

def initial : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (b : ℝ) (p : M), b ∈ Ioo 0 T → ∀ V, Tendsto (mass g V b p) (𝓝[<] b) (𝓝 1)

def bound : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (b : ℝ) (p : M), b ∈ Ioo 0 T → ∀ V, ∀ t ∈ Ico 0 b, mass g V b p t ≤ 1

end Specs.IndexGeometry.GEO12.OrdinaryDensity

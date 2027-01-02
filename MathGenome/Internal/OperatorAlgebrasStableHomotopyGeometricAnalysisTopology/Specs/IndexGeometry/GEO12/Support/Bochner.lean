import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.ScalarBochner

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.TensorCalculus
namespace IndexGeometry.GEO12.Bochner
variable {M : Manifold} (g : RiemannianMetric M)

abbrev TwoTensor (M : Manifold) := ∀ x : M, Tangent M x → Tangent M x → ℝ

/-- Covariant derivative evaluated on two chart-constant extensions. -/
def derivTwo (B : TwoTensor M) (x : M) (p u v : Tangent M x) :=
  d (fun y => B y (extend x u y) (extend x v y)) x p -
    B x (leviCivita g (extend x u) x p) v -
    B x u (leviCivita g (extend x v) x p)

def first (X : TangentField M) : TwoTensor M :=
  fun x u v => g.g x (leviCivita g X x u) v

def exterior (α : OneForm M) : TwoTensor M := fun x u v =>
  d (fun y => α y (extend x v y)) x u - d (fun y => α y (extend x u y)) x v

def deltaOne (α : OneForm M) (x : M) := -traceMetric g x (first g (raised g α) x)
def deltaTwo (B : TwoTensor M) (x : M) (w : Tangent M x) :=
  -traceMetric g x (fun u v => derivTwo g B x u v w)

def hodgeOne (α : OneForm M) (x : M) (w : Tangent M x) :=
  d (deltaOne g α) x w + deltaTwo g (exterior α) x w

def roughOne (α : OneForm M) := deltaTwo g (first g (raised g α))

/-- Hilbert-Schmidt square of ∇ grad f, contracting the output with g. -/
def hessianSq (f : M → ℝ) (x : M) :=
  traceMetric g x fun u v =>
    g.g x (leviCivita g (gradient g f) x u) (leviCivita g (gradient g f) x v)
end IndexGeometry.GEO12.Bochner

namespace Specs.IndexGeometry.GEO12.Bochner
open _root_.IndexGeometry.GEO12.Bochner

def weitzenbock : Prop := ∀ (M : Manifold) (g : RiemannianMetric M) (α : OneForm M),
  CovectorFieldOn M Set.univ α → ∀ x (w : Tangent M x),
  hodgeOne g α x w = roughOne g α x w + ricci g x w (raised g α x)

def scalarBochner : Prop := ∀ (M : Manifold) (g : RiemannianMetric M) (f : M → ℝ),
  ScalarOn M Set.univ f → ∀ x,
  let X := gradient g f
  laplacian g (fun y => g.g y (X y) (X y)) x / 2 =
    hessianSq g f x + g.g x (X x) (gradient g (laplacian g f) x) + ricci g x (X x) (X x)

def leviCivitaBochner : Prop := Specs.Geo0702.Curvature.ScalarBochner.Identity.{0}
end Specs.IndexGeometry.GEO12.Bochner

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pullback

noncomputable section
open Set
namespace IndexGeometry.GEO12.Deturck
open Geometry RicciFlow Pullback
variable {M : Manifold}

/-- Trace of the connection difference using the metric being evolved. -/
def W (g h : RiemannianMetric M) : TangentField M := fun x =>
  ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
    (leviCivita g (coordField x j) x (basis x i) -
     leviCivita h (coordField x j) x (basis x i))

def lieMetric (g : RiemannianMetric M) (X : TangentField M)
    (x : M) (v w : Tangent M x) :=
  g.g x (leviCivita g X x v) w + g.g x v (leviCivita g X x w)

def rhs (g h : RiemannianMetric M) (x : M) (v w : Tangent M x) :=
  -2 * ricci g x v w + lieMetric g (W g h) x v w

def Solution (h : RiemannianMetric M) (g : ℝ → RiemannianMetric M) (I : Set ℝ) :=
  SmoothMetrics g I ∧ ∀ t ∈ I, ∀ (x : M) (v w : Tangent M x),
    HasDerivWithinAt (fun u => (g u).g x v w) (rhs (g t) h x v w) I t

def IsPull (f : Auto M) (g k : RiemannianMetric M) : Prop :=
  ∀ (x : M) (v w : Tangent M x), k.g x v w = g.g (f x) (push f x v) (push f x w)

abbrev Ix (M : Manifold) := Fin M.dim
def component (g : RiemannianMetric M) (c : M) (i j : Ix M) (x : M) :=
  g.g x (coordField c i x) (coordField c j x)

def partialC (c : M) (i : Ix M) (f : M → ℝ) (x : M) :=
  d f x (coordField c i x)

def remainder (g h : RiemannianMetric M) (c x : M) (i j : Ix M) :=
  rhs g h x (coordField c i x) (coordField c j x) -
    ∑ a, ∑ b, (Matrix.of (fun k l => component g c k l x))⁻¹ a b *
      partialC c a (partialC c b (component g c i j)) x

/-- Equality modulo order one, tested by arbitrary pairs with matching first jets. -/
def principal : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g k h : RiemannianMetric M) (c x : M),
    x ∈ (Sobolev.chart c).source →
    (∀ i j, component g c i j x = component k c i j x) →
    (∀ a i j, partialC c a (component g c i j) x = partialC c a (component k c i j) x) →
    ∀ i j, remainder g h c x i j = remainder k h c x i j

def shortTime : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ g₀ h : RiemannianMetric M,
    ∃ b : ℝ, 0 < b ∧ ∃ (g : ℝ → RiemannianMetric M) (φ : ℝ → Auto M)
      (k : ℝ → RiemannianMetric M),
      g 0 = g₀ ∧ Solution h g (Icc 0 b) ∧
      Generates (Icc 0 b) (fun t => -W (g t) h) φ ∧ (∀ x : M, φ 0 x = x) ∧
      (∀ t ∈ Icc 0 b, IsPull (φ t) (g t) (k t)) ∧ k 0 = g₀ ∧ IsFlow k (Icc 0 b)

end IndexGeometry.GEO12.Deturck

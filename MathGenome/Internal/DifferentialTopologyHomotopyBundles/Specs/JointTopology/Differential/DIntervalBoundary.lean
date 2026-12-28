import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DIntervalOrientation

noncomputable section
namespace JointTopology.IntervalBoundary
open CategoryTheory SmoothManifolds DetData OrientationData
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
  P202Specs.LocalOrientation
universe u

def value (X : TopCat.{u}) (f : X → ℤ) : Chains ℤ X 0 →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (fun σ => (f (simplexEquiv X 0 σ (Convexity.StdSimplex.single 0))) •
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

def detectionType : Prop :=
  ∀ (W : Type u) [TopologicalSpace W] (P : JointTopology.Manifold 1 .halfSpace W)
    (z : SmoothOrientation P) (U : JointTopology.Manifold 0 .euclidean (JointTopology.boundary P))
    (d : SmoothOrientation U) (w : JointTopology.boundary P → ℤ),
    IsBoundaryOrientation z d →
    (∀ p, (w p = 1 ∨ w p = -1) ∧ IsPositive (d.val p)
      ((exteriorPower.zeroEquiv ℝ (TangentData.TangentSpace U p)).symm (w p : ℝ))) →
    ∀ A : P202Specs.LocalOrientation.Manifold 1 (Interior (JointTopology.boundary P)),
    ∃ o : P202Specs.LocalOrientation.Orientation ℤ A,
    ∀ p : JointTopology.boundary P, ∃ (x : Interior (JointTopology.boundary P))
      (f : W → ℤ) (y : Chains ℤ (TopCat.of W) 1),
      IsLocallyConstant (fun t : (localPair W x.val).subspace => f t.val) ∧
      f p.val = 1 ∧ (∀ q : JointTopology.boundary P, q ≠ p → f q.val = 0) ∧
      IntervalOrientation.Rep (localPair W x.val) y
        ((relativeHomologyFunctor ℤ ℤ 1).map
          (interiorLocalInclusion (JointTopology.boundary P) x) (o.val x)) ∧
      value (TopCat.of W) f (P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of W) 0 y) = w p
end JointTopology.IntervalBoundary

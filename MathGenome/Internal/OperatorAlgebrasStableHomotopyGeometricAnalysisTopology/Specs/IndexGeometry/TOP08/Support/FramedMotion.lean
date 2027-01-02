import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedCollar

noncomputable section
namespace IndexGeometry.TOP08.FramedMotionSpec
open FramedSumSpec Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Unpack the parameter space and both motion laws so the specification
does not depend on the MultiJet implementation. -/
def smallType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    {R : NormalMapSpec.Representative m A} [ConnectedSpace R.M] {b : R.M}
    {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
    {a e : Sheet S R b h} {g : Pi1 R.M b} {neg : Bool},
    Parallel a e g neg →
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (move : V × R.M → R.M), (∀ y, move (0,y) = y) →
      (∀ y, ∀ᶠ z in 𝓝 ((0 : V),y),
        ContMDiffAt (𝓘(ℝ,V).prod R.M.model) R.M.model ∞ move z) →
    ∀ᶠ v in 𝓝 (0 : V), ∃ c : Sheet S R b h, Parallel a c g neg ∧
      (∀ x, baseMap c.lift x = move (v,baseMap e.lift x)) ∧
      (∀ x y, baseMap e.lift x = baseMap e.lift y ↔ baseMap c.lift x = baseMap c.lift y) ∧
      (∀ (l : Pi1 R.M b) x y, prepend l (e.lift y) = e.lift x →
        prepend l (c.lift y) = c.lift x) ∧
      ∃ T : R.M → E R.M.dim →L[ℝ] E R.M.dim,
        (∀ x, derivative c.lift x = (T (baseMap e.lift x)).comp (derivative e.lift x)) ∧
        ∀ i x, c.N i x = T (baseMap e.lift x) (e.N i x)
end IndexGeometry.TOP08.FramedMotionSpec

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Characteristic

namespace JointGeometry.Characteristic.BoundaryExtensionSpecs

noncomputable section

open SmoothManifolds (ModelKind)
open JointGeometry.Smooth (Manifold boundary HasInducedBoundaryCharts)
open JointGeometry.Homology.Specs (HC cohomologyFunctor)
open P202Specs.RelativeFundamentalClass (boundaryPair)
open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂)
open JointGeometry.WhitneySum.Specs (Cohomology)
open JointGeometry.Characteristic.Specs (bundleClass tangentClass)

universe u

/-- The monomial class of the actual ambient tangent bundle. The bordism
has dimension one greater than the weight of the partition. -/
def ambientTangentClass {d : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W]
    (S : Manifold (d + 1) a W) (lam : Nat.Partition d) : Cohomology (TopCat.of W) :=
  let T := P202.MetricData.tangentRealization S
  letI := T.space.topology
  let g := Classical.choice (Geo0702.exists_riemannianMetric S)
  bundleClass
    (Geo0702.Spin.Projectivization.underlyingMetricBundle T.space.bundle g).val lam

/-- Boundary restriction of the degree-d component of the ambient class. -/
def boundaryTangentClass_restriction_type : Prop :=
  ∀ {d : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W] [CompactSpace W]
    (S : Manifold (d + 1) a W) (T : Manifold d .euclidean (boundary S)),
    HasInducedBoundaryCharts (d + 1) S T → ∀ lam : Nat.Partition d,
    tangentClass T lam d = (cohomologyFunctor F₂ (d : ℤ)).map
      (boundaryPair W (boundary S)).inclusion.op (ambientTangentClass S lam d)

/-- The ambient-class existence interface for bordism descent. -/
def boundaryTangentClass_extends_type : Prop :=
  ∀ {d : ℕ} {a : ModelKind} {W : Type u} [TopologicalSpace W] [CompactSpace W]
    (S : Manifold (d + 1) a W) (T : Manifold d .euclidean (boundary S)),
    HasInducedBoundaryCharts (d + 1) S T → ∀ lam : Nat.Partition d,
    ∃ c : HC F₂ (TopCat.of W) (d : ℤ),
      tangentClass T lam d = (cohomologyFunctor F₂ (d : ℤ)).map
        (boundaryPair W (boundary S)).inclusion.op c

end

end JointGeometry.Characteristic.BoundaryExtensionSpecs

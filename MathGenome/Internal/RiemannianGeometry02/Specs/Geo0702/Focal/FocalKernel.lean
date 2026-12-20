import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.NormalDifferential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Focal.FocalKernel

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open P202.MetricData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
  Specs.Geo0702.Focal.NormalDifferential
open Set

universe u

/-- At every positive parameter on the marked normal segment the actual
differential of the normal exponential has kernel linearly equivalent to
the space of normal Jacobi fields that vanish at the parameter. The fields
are compared by their values on the segment. -/
def FocalKernelType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    {D : EmbeddedSubmanifold S T f g h} {b : ℝ}
    (c : NormalSegment D b) (t : Icc (0 : ℝ) b), 0 < t.val →
    letI := (normalBundle D).topology
    let z : NormalVector D := fiberScale D t.val ⟨c.point, c.normal⟩
    z ∈ normalExponentialDomain D ∧
    ∃ A : NormalTangent D z →ₗ[ℝ] TangentSpace T (normalExp D z),
      IsDifferential (normalManifold D) T (normalExp D) z A ∧
      ∃ K : Submodule ℝ c.segment.Field,
        (∀ J, J ∈ K ↔ c.IsNormalJacobi J ∧ J t = 0) ∧
        Nonempty (LinearMap.ker A ≃ₗ[ℝ] K) ∧
        Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker A) ∧
        (¬ Function.Bijective A ↔ c.IsFocalAt t)

end Specs.Geo0702.Focal.FocalKernel

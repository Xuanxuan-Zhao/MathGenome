import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalKernel
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.RauchScalar

set_option autoImplicit false

namespace Specs.Geo0702.Focal.C0413

open SmoothManifolds.AtlasData P202.MetricData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
open Specs.Geo0702.Focal.NormalDifferential Specs.Geo0702.Focal.FocalKernel
open Specs.Geo0702.Focal.FocalTransfer Specs.Geo0702.Focal.RauchLength
open Specs.Geo0702.Focal.RauchScalar

universe u

/-- The normal exponential on its domain, with its differential and smooth
local inverse at the zero section. -/
def NormalExponentialAtZero : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    (D : EmbeddedSubmanifold S T f g h),
    (∀ z : normalExponentialDomain D, normalExponential D z = normalExp D z.val) ∧
    ExpSmooth D ∧ SplittingExists D ∧ ExpZeroDifferential D ∧ ExpZeroLocalDiffeomorphism D

/-- C04.13, including the focal nullity and the scalar comparison estimate.
Focal transfer uses matched inequalities. The length comparison uses
independent unit directions and a hypersurface on the comparison side. -/
def NormalExponentialAndRauch : Prop :=
  NormalExponentialAtZero.{u} ∧
    FocalKernelType.{u} ∧
    NoFocalTransfer.{u} ∧
    RauchLength.{u} ∧ RauchLengthAtZero.{u} ∧
    RauchScalar.{u} ∧ RauchScalarAtZero.{u}

end Specs.Geo0702.Focal.C0413

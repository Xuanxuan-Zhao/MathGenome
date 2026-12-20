import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurveCovariantDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Focal.NormalSplitting

open _root_.SmoothManifolds (differential)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData
open P202.MetricData P202.CurveConnectionData
open Specs.Geo0702.Focal.FocalData
open Set Filter
open scoped Topology

universe u
variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  (D : EmbeddedSubmanifold S T f g h)

local instance : TopologicalSpace (NormalVector D) := (normalBundle D).topology

abbrev normalManifold := (normalBundle D).bundle.totalManifold

abbrev NormalTangent (z : NormalVector D) := TangentSpace (normalManifold D) z

abbrev SplitFiber (z : NormalVector D) :=
  TangentSpace S z.proj × Specs.Geo0702.Immersion.ImmersionData.NormalFiber
    D.immersion D.geometry.ambientMetric z.proj

abbrev Splitting := ∀ z : NormalVector D, NormalTangent D z ≃ₗ[ℝ] SplitFiber D z

def fiberScale (r : ℝ) (z : NormalVector D) : NormalVector D :=
  ⟨z.proj, r • z.snd⟩

def squaredLength (z : NormalVector D) : ℝ :=
  pairing h (f z.proj) z.snd.val z.snd.val

/-- Smoothness of the curve germ in a smooth chart through its marked point. -/
def SmoothGerm (c : ℝ → NormalVector D) (t : ℝ) : Prop :=
  ContinuousAt c t ∧ ∃ e ∈ (normalManifold D).smoothStructure.val,
    c t ∈ e.source ∧ ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (e (c s)).val) t

def BundleCharts : Prop :=
  let B := (normalBundle D).bundle
  ∀ z : NormalVector D, ∃ i e, e ∈ S.smoothStructure.val ∧
    z.proj ∈ B.baseSet i ∧ z.proj ∈ e.source ∧
    let E := bundleChart B.coordinates (B.trivialization i) e
    E ∈ (normalManifold D).smoothStructure.val ∧ z ∈ E.source

/-- The two entries are the actual differential of projection and the
normal covariant derivative, tested on curves with the given velocity. -/
def IsSplitting (L : Splitting D) : Prop :=
  (∀ z v, (L z v).1 = differential (normalManifold D) S _ 
    (normalBundle D).bundle.projection_smooth z v) ∧
  ∀ (c : ℝ → NormalVector D) (t : ℝ) (v : NormalTangent D (c t)),
    HasVelocityWithinAt (normalManifold D) c univ t v →
    HasCovariantDerivativeAt (normalConnection D)
      (fun s => (c s).proj) (fun s => (c s).snd) t (L (c t) v).2

def SplittingExists : Prop := ∃ L : Splitting D, IsSplitting D L

def CurveRealization : Prop :=
  ∀ (L : Splitting D) (z : NormalVector D) (xw : SplitFiber D z),
    ∃ c : ℝ → NormalVector D, ∃ hz : c 0 = z,
      SmoothGerm D c 0 ∧
      HasVelocityWithinAt (normalManifold D) c univ 0
        (hz.symm ▸ (L z).symm xw)

def AmbientDerivative : Prop :=
  ∀ (L : Splitting D), IsSplitting D L →
  ∀ (c : ℝ → NormalVector D) (t : ℝ) (v : NormalTangent D (c t)),
    HasVelocityWithinAt (normalManifold D) c univ t v →
    HasCovariantDerivativeAt D.geometry.ambientLeviCivita
      (fun s => f (c s).proj) (fun s => (c s).snd.val) t
      (-D.immersion.differential (c t).proj
        (D.geometry.shape (c t).proj (c t).snd (L (c t) v).1) + (L (c t) v).2.val)

def UnitConstraint : Prop :=
  ∀ (L : Splitting D), IsSplitting D L →
  (∀ (c : ℝ → NormalVector D) (t : ℝ) (v : NormalTangent D (c t)),
    HasVelocityWithinAt (normalManifold D) c univ t v →
    HasDerivAt (squaredLength D ∘ c)
      (2 * pairing h (f (c t).proj) (c t).snd.val (L (c t) v).2.val) t) ∧
  (∀ (z : NormalVector D), squaredLength D z = 1 → ∀ (v : NormalTangent D z),
    pairing h (f z.proj) z.snd.val (L z v).2.val = 0 ↔
    ∃ c : ℝ → NormalVector D, ∃ hz : c 0 = z,
      SmoothGerm D c 0 ∧ HasVelocityWithinAt (normalManifold D) c univ 0 (hz.symm ▸ v) ∧
      ∀ᶠ s in 𝓝 0, squaredLength D (c s) = 1)

def ScalingDifferential : Prop :=
  ∀ (L : Splitting D), IsSplitting D L → ∀ r : ℝ,
    ∃ hr : SmoothManifolds.MapData.IsSmoothMap (normalManifold D) (normalManifold D) (fiberScale D r),
      ∀ z v, L (fiberScale D r z)
        (differential (normalManifold D) (normalManifold D) (fiberScale D r) hr z v) =
        ((L z v).1, r • (L z v).2)

def BundleChartsType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T},
    ∀ (D : EmbeddedSubmanifold S T f g h), BundleCharts D

def SplittingExistsType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T},
    ∀ (D : EmbeddedSubmanifold S T f g h), SplittingExists D

def CurveRealizationType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T},
    ∀ (D : EmbeddedSubmanifold S T f g h), CurveRealization D

def AmbientDerivativeType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T},
    ∀ (D : EmbeddedSubmanifold S T f g h), AmbientDerivative D

def UnitConstraintType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T},
    ∀ (D : EmbeddedSubmanifold S T f g h), UnitConstraint D

def ScalingDifferentialType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T},
    ∀ (D : EmbeddedSubmanifold S T f g h), ScalingDifferential D

end Specs.Geo0702.Focal.NormalSplitting

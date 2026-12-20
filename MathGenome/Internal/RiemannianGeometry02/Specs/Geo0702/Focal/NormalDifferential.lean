import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.NormalSplitting
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Normal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Focal.NormalDifferential

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.DifferentialData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.MaximalFlowData
open P202.MetricData P202.GeodesicData P202.ExponentialData P202.ExponentialJacobiData P202.JacobiData
  P202.CurveConnectionData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
open Specs.Geo0702.Core.Geodesics
open Set Filter
open scoped Topology

universe u

section
variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  (D : EmbeddedSubmanifold S T f g h)

local instance : TopologicalSpace (NormalVector D) := (normalBundle D).topology

abbrev ambientFamily := maximalGeodesicFamilyValue D.geometry.ambientLeviCivita

/-- A total representative of the normal exponential, used only on its open domain
or as a germ at points of that domain. -/
def normalExp (z : NormalVector D) : N :=
  exponential (ambientFamily D) (normalPhase D z)

def zeroNormal (p : M) : NormalVector D := ⟨p, 0⟩

def ExpSmooth : Prop :=
  IsOpen (normalExponentialDomain D) ∧
  ManifoldSmoothOn (normalManifold D).smoothStructure.val T.smoothStructure.val
    (normalExp D) (normalExponentialDomain D)

def ExpZeroDifferential : Prop :=
  ∀ p, zeroNormal D p ∈ normalExponentialDomain D ∧
    ∃ hp : normalExp D (zeroNormal D p) = f (zeroNormal D p).proj,
    ∀ L : Splitting D, IsSplitting D L →
      ∃ A : NormalTangent D (zeroNormal D p) →ₗ[ℝ]
          TangentSpace T (normalExp D (zeroNormal D p)),
        IsDifferential (normalManifold D) T (normalExp D) (zeroNormal D p) A ∧
        ∀ v, castTangent T hp (A v) =
          D.immersion.differential (zeroNormal D p).proj (L (zeroNormal D p) v).1 +
            (L (zeroNormal D p) v).2.val

def ExpZeroLocalDiffeomorphism : Prop :=
  ∀ p, ∃ e : OpenPartialHomeomorph (NormalVector D) N,
    zeroNormal D p ∈ e.source ∧ e.source ⊆ normalExponentialDomain D ∧
    EqOn e (normalExp D) e.source ∧
    ManifoldSmoothOn (normalManifold D).smoothStructure.val T.smoothStructure.val
      (normalExp D) e.source ∧
    ManifoldSmoothOn T.smoothStructure.val (normalManifold D).smoothStructure.val e.symm e.target

/-- The full scaled differential, including its radial direction. The maximal
geodesic interval is the interval of the original, unscaled unit normal. -/
def ExpJacobiDifferential : Prop :=
  ∀ (L : Splitting D), IsSplitting D L →
  ∀ (z : NormalVector D), squaredLength D z = 1 →
  ∀ (t : ℝ), 0 < t → fiberScale D t z ∈ normalExponentialDomain D →
    let F := ambientFamily D
    let q := F.curve (normalPhase D z)
    let I := (F.interval (normalPhase D z)).carrier
    ∃ (hp : f z.proj = (q 0).1)
      (ht : normalExp D (fiberScale D t z) = (q t).1)
      (A : NormalTangent D z →ₗ[ℝ] TangentSpace T (normalExp D (fiberScale D t z))),
      IsDifferential (normalManifold D) T (normalExp D ∘ fiberScale D t) z A ∧
      ∀ v : NormalTangent D z,
        let x := (L z v).1
        let w := (L z v).2
        ∃ J : (s : ℝ) → TangentSpace T (q s).1,
          IsJacobiField D.geometry.ambientLeviCivita (ambientCurvature D) I q J ∧
          J 0 = castTangent T hp (D.immersion.differential z.proj x) ∧
          HasCovariantDerivativeAt D.geometry.ambientLeviCivita (fun s => (q s).1) J 0
            (castTangent T hp
              (-D.immersion.differential z.proj (D.geometry.shape z.proj z.snd x) + w.val)) ∧
          castTangent T ht (A v) = J t ∧
          (∀ s ∈ I, pairing h (q s).1 (J s) (q s).2 =
            s * pairing h (f z.proj) w.val z.snd.val) ∧
          ((∃ c : ℝ → NormalVector D, ∃ hc : c 0 = z,
              Specs.Geo0702.Focal.NormalSplitting.SmoothGerm D c 0 ∧
              HasVelocityWithinAt (normalManifold D) c univ 0 (hc.symm ▸ v) ∧
              ∀ᶠ s in 𝓝 0, squaredLength D (c s) = 1) →
            ∀ s ∈ I, pairing h (q s).1 (J s) (q s).2 = 0)

end

section Types

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}

def ExpSmoothType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    (D : EmbeddedSubmanifold S T f g h), ExpSmooth D

def ExpZeroDifferentialType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    (D : EmbeddedSubmanifold S T f g h), ExpZeroDifferential D

def ExpZeroLocalDiffeomorphismType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    (D : EmbeddedSubmanifold S T f g h), ExpZeroLocalDiffeomorphism D

def ExpJacobiDifferentialType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    (D : EmbeddedSubmanifold S T f g h), ExpJacobiDifferential D

end Types

end Specs.Geo0702.Focal.NormalDifferential

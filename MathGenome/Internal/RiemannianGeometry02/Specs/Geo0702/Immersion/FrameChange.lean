import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCalculus

set_option autoImplicit false

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open SmoothManifolds.BundleData P202.ConnectionData

namespace Geo0702.FrameChange

universe u v w

variable {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

/-- The inverse images of the standard coordinate vectors form a smooth
local frame. The frame trivialization is given by its basis coordinates.
Parallelness means that each frame section has zero covariant derivative
in every tangent direction. -/
def IsParallelMetricTrivialization (C : Connection B)
    (g : (p : M) → LinearMap.BilinForm ℝ (E p))
    (Q : LinearMap.BilinForm ℝ (Euclidean r)) (b : LocalFrame B U hU) : Prop :=
  (∀ (p : U) (j : Fin r) (v : TangentSpace S p.val),
    pointDerivative C (SmoothManifolds.SectionExtension.totalSection (b.section_ j))
      p.val v = 0) ∧
  ∀ (p : U) (x y : E p.val),
    Q ((b.basis p).equivFun x) ((b.basis p).equivFun y) = g p.val x y

end Geo0702.FrameChange

namespace Specs.Geo0702.Immersion.FrameChange

universe u v w

/-- The map from the first trivialization's coordinates to the second's
is a single linear isomorphism preserving the common model form. -/
def constant_frame_changeType : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (C : Connection B)
    (g : (p : M) → LinearMap.BilinForm ℝ (E p))
    (Q : LinearMap.BilinForm ℝ (Euclidean r)),
    Geo0702.BundleData.IsMetricCompatible C g →
    ∀ {U : Set M} {hU : IsOpen U}, IsPreconnected U →
    ∀ (b c : LocalFrame B U hU),
      Geo0702.FrameChange.IsParallelMetricTrivialization C g Q b →
      Geo0702.FrameChange.IsParallelMetricTrivialization C g Q c →
      ∃ A : Euclidean r ≃ₗ[ℝ] Euclidean r,
        (∀ x y, Q (A x) (A y) = Q x y) ∧
        ∀ (p : U) (z : E p.val), (c.basis p).equivFun z = A ((b.basis p).equivFun z)

end Specs.Geo0702.Immersion.FrameChange

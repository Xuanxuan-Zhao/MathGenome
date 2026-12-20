import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCurvature
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LoopSets
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Matrix.Mul

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.CurvatureSpan

open _root_.Geo0702 (BasedPath)
open _root_.Geo0702.BundleData (BundleConnection IsMetricCompatible)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.TangentData
open Specs.Geo0702.Core.BundleCurvature (Tensor Represents)
open Specs.Geo0702.Core.TransportData (basedTransportValue)
open Specs.Geo0702.Holonomy.LoopSets (fiberOrthogonalGroupValue fullHolonomyValue)

universe u v w

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- The linear endomorphism obtained by transporting curvature back to the initial fibre. -/
def generatorsValue (C : BundleConnection B) (R : Tensor B) (p : M) :
    Set (E p →ₗ[ℝ] E p) :=
  {A | ∃ (q : M) (a b : ℝ) (γ : BasedPath S a b p q)
      (X Y : TangentSpace S q) (P : E p ≃ₗ[ℝ] E q),
    (∀ z, P z = basedTransportValue C γ z) ∧
      A = P.symm.arrowCongr P.symm (R.val q X Y)}

abbrev GeneratorsType := type_of% (@generatorsValue)

/-- The real span in the based fibre's endomorphism space. -/
def spanValue (C : BundleConnection B) (R : Tensor B) (p : M) :
    Submodule ℝ (E p →ₗ[ℝ] E p) :=
  Submodule.span ℝ (generatorsValue C R p)

abbrev SpanType := type_of% (@spanValue)

/-- Every piecewise smooth based path gives an invertible linear transport. -/
def TransportEquiv : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : BundleConnection B)
    {p q : M} {a b : ℝ} (γ : BasedPath S a b p q),
  ∃ P : E p ≃ₗ[ℝ] E q, ∀ z, P z = basedTransportValue C γ z

/-- All elements of the span, including its generators, are skew for the metric. -/
def SpanSkewAdjoint : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (C : BundleConnection B) (R : Tensor B) (g : SmoothFiberMetric B) (p : M),
  Represents C R → IsMetricCompatible C g.form →
    ∀ A ∈ spanValue C R p, ∀ z w,
      g.form p (A z) w + g.form p z (A w) = 0

/-- Every full holonomy element acts on the span by conjugation. -/
def SpanConjInvariant : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} [ConnectedSpace M]
    (C : BundleConnection B) (R : Tensor B) (g : SmoothFiberMetric B)
    (hC : IsMetricCompatible C g.form) (p : M),
  ∀ H : fiberOrthogonalGroupValue (g.form p), H ∈ fullHolonomyValue C g hC p →
    let L : E p ≃ₗ[ℝ] E p := H
    (spanValue C R p).map (L.arrowCongr L).toLinearMap = spanValue C R p

/-- Curvature span written in any orthonormal initial frame, with the standard
coordinate pairing. The coordinate generators use the transported frame. -/
def OrthonormalFrameSpan : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (C : BundleConnection B) (R : Tensor B) (g : SmoothFiberMetric B) (p : M),
  Represents C R → IsMetricCompatible C g.form →
    ∀ (F : Euclidean r ≃ₗ[ℝ] E p),
      (∀ z w, g.form p (F z) (F w) = dotProduct z w) →
      let K := (spanValue C R p).map (F.symm.arrowCongr F.symm).toLinearMap
      K = Submodule.span ℝ
        {A | ∃ (q : M) (a b : ℝ) (γ : BasedPath S a b p q)
            (X Y : TangentSpace S q) (P : E p ≃ₗ[ℝ] E q),
          (∀ z, P z = basedTransportValue C γ z) ∧
            A = (F.trans P).symm.arrowCongr (F.trans P).symm (R.val q X Y)} ∧
        ∀ A ∈ K, ∀ z w, dotProduct (A z) w + dotProduct z (A w) = 0

/-- In initial frame coordinates the full holonomy elements still preserve the span. -/
def OrthonormalFrameInvariant : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} [ConnectedSpace M]
    (C : BundleConnection B) (R : Tensor B) (g : SmoothFiberMetric B)
    (hC : IsMetricCompatible C g.form) (p : M),
  ∀ (F : Euclidean r ≃ₗ[ℝ] E p),
    (∀ z w, g.form p (F z) (F w) = dotProduct z w) →
    ∀ H : fiberOrthogonalGroupValue (g.form p), H ∈ fullHolonomyValue C g hC p →
      let L := F.trans ((H : E p ≃ₗ[ℝ] E p).trans F.symm)
      let K := (spanValue C R p).map (F.symm.arrowCongr F.symm).toLinearMap
      K.map (L.arrowCongr L).toLinearMap = K

end Specs.Geo0702.Holonomy.CurvatureSpan

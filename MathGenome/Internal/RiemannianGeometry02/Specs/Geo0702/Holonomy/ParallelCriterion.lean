import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportData

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.ParallelCriterion

open Set
open _root_.Geo0702 _root_.Geo0702.BundleData
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open P202.ConnectionData
open Specs.Geo0702.Core.TransportData

universe u v w

/-- A smooth section is parallel exactly when its values along each path
are related by parallel transport. -/
def ParallelSectionCriterion : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : _root_.Geo0702.BundleData.BundleConnection B)
    (g : SmoothFiberMetric B) (_ : IsMetricCompatible C g.form) (σ : Section B),
    IsParallelSection C σ ↔
      ∀ {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b),
        transportAtValue C γ s t (σ.val (γ s)) = σ.val (γ t)

/-- A smooth subbundle is parallel exactly when transport maps each fibre
onto the fibre at the other end, viewed inside the ambient bundle. -/
def ParallelSubbundleCriterion : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : _root_.Geo0702.BundleData.BundleConnection B)
    (g : SmoothFiberMetric B) (_ : IsMetricCompatible C g.form)
    {d : ℕ} (D : SmoothSubbundle B d),
    IsParallelSubbundle C D ↔
      ∀ {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b),
        transportAtValue C γ s t '' (D.fiber (γ s) : Set (E (γ s))) =
          (D.fiber (γ t) : Set (E (γ t)))

end Specs.Geo0702.Holonomy.ParallelCriterion

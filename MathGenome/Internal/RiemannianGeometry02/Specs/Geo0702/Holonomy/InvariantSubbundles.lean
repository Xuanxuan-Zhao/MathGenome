import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LoopSets
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ParallelCriterion
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.InvariantSubbundles

open _root_.Geo0702 (BasedPath)
open _root_.Geo0702.BundleData
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open Specs.Geo0702.Core.TransportData (basedTransportValue)
open Specs.Geo0702.Holonomy.LoopSets (fiberOrthogonalGroupValue fullHolonomyValue)

universe u v w

/-- Full holonomy preserves the initial subspace, so its images under transport
give a unique parallel smooth subbundle. Its fibrewise orthogonal complement
is also a parallel smooth subbundle. -/
def InvariantSubbundleExtension : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : BundleConnection B)
    (g : SmoothFiberMetric B) (hC : IsMetricCompatible C g.form)
    (p : M) (V : Submodule ℝ (E p)),
    (∀ A : fiberOrthogonalGroupValue (g.form p), A ∈ fullHolonomyValue C g hC p →
      (A : E p ≃ₗ[ℝ] E p) '' (V : Set (E p)) = (V : Set (E p))) →
    ∃ (d : ℕ) (D : SmoothSubbundle B d) (k : ℕ) (F : SmoothSubbundle B k),
      IsParallelSubbundle C D ∧ D.fiber p = V ∧
      (∀ {a b : ℝ} {q : M} (γ : BasedPath S a b p q),
        basedTransportValue C γ '' (V : Set (E p)) = (D.fiber q : Set (E q))) ∧
      (∀ {d' : ℕ} (D' : SmoothSubbundle B d'),
        IsParallelSubbundle C D' → D'.fiber p = V → D'.fiber = D.fiber) ∧
      IsParallelSubbundle C F ∧
      (∀ q : M, F.fiber q = (g.form q).orthogonal (D.fiber q)) ∧
      F.fiber p = (g.form p).orthogonal V

end Specs.Geo0702.Holonomy.InvariantSubbundles

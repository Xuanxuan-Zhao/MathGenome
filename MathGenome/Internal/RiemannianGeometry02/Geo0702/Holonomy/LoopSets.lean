import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LoopSets

set_option autoImplicit false

namespace Geo0702

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData

universe u v w

/-- Linear fibre automorphisms which preserve the given fibre pairing. -/
def fiberOrthogonalGroup {V : Type w} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) : Subgroup (V ≃ₗ[ℝ] V) :=
  Specs.Geo0702.Holonomy.LoopSets.fiberOrthogonalGroupValue g

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- The fibre isometries obtained by parallel transport along piecewise smooth based loops. -/
def fullHolonomy [ConnectedSpace M] (C : BundleConnection B) (g : EuclideanMetric B)
    (_hC : IsMetricCompatible C g.form) (p : M) :
    Set (fiberOrthogonalGroup (g.form p)) :=
  {A | ∃ (a b : ℝ) (γ : BasedLoop S a b p), ∀ x : E p,
    (A : E p ≃ₗ[ℝ] E p) x = γ.parallelTransport C x}

/-- The fibre isometries obtained by transport along loops continuously contractible
with the base point fixed. -/
def restrictedHolonomy [ConnectedSpace M] (C : BundleConnection B) (g : EuclideanMetric B)
    (_hC : IsMetricCompatible C g.form) (p : M) :
    Set (fiberOrthogonalGroup (g.form p)) :=
  {A | ∃ (a b : ℝ) (γ : BasedLoop S a b p), γ.NullHomotopic ∧
    ∀ x : E p, (A : E p ≃ₗ[ℝ] E p) x = γ.parallelTransport C x}

end Geo0702

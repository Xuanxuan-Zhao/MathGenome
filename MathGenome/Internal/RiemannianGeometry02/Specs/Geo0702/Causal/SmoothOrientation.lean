import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Conventions

set_option autoImplicit false

namespace Specs.Geo0702.Causal.SmoothOrientation

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.MapData
open _root_.P202.MetricData (tangentStructure)
open Specs.Geo0702.Causal.Conventions

universe u

/-- The chosen future timelike components admit a globally smooth section. -/
def SmoothFutureFieldType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (o : TimeOrientation g),
    letI := (tangentStructure S).topology
    ∃ X : (p : M) → TangentSpace S p,
      IsSmoothMap S (tangentStructure S).manifold (fun p => (⟨p, X p⟩ : TotalSpace S)) ∧
      ∀ p, X p ∈ o.future p

end Specs.Geo0702.Causal.SmoothOrientation

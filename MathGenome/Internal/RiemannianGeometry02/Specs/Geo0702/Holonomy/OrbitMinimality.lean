import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.OrbitAtlas
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch08.DistributionTests

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.OrbitMinimality

open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.DistributionData
open OrbitData OrbitAtlas

universe u v

/-- On the intrinsic orbit, any smooth involutive distribution containing the
restricted generators is the full tangent distribution. Generator membership
is expressed via the differential of the orbit inclusion. -/
def Minimality : Prop :=
  ∀ {n : ℕ} {P : Type u} [TopologicalSpace P]
    {S : SmoothManifold n .euclidean P} {ι : Type v} [Countable ι]
    (X : ι → LocalField S) (base : P) (A : Atlas X base),
    letI := A.topology
    ∀ {k : ℕ} {C : CotangentBundle A.manifold} (D : SmoothDistribution C k),
      IsInvolutive D →
      (∀ (i : ι) (q : orbit X base) (hq : q.val ∈ (X i).domain),
        let p : (X i).domain := ⟨q.val, hq⟩
        differential (openManifold S (X i).domain) S Subtype.val
            (openManifold_inclusion S (X i).domain) p ((X i).field.val p) ∈
          Submodule.map (differential A.manifold S Subtype.val A.inclusion_smooth q) (D.fiber q)) →
      ∀ q, D.fiber q = ⊤

end Specs.Geo0702.Holonomy.OrbitMinimality

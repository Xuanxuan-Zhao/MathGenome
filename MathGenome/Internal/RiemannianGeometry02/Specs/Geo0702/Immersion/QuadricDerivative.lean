import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Models
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCalculus

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Immersion.QuadricDerivative

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.SpaceFormData P202.LeviCivitaData P202.HyperboloidData
open Specs.Geo0702.Core.Models

/-- The flat derivative uses the ordinary scalar differential of each
ambient coordinate of the section along the map. -/
def SphericalFormula : Prop :=
  ∀ {n m : ℕ} {c : ℝ} (hc : 0 < c) {A : EuclideanModel (n + 1)}
    (B : SphericalModel n (radiusValue c) A)
    {M : Type} [TopologicalSpace M] {S : SmoothManifold m .euclidean M}
    (f : M → Sphere n (radiusValue c)) (hf : IsSmoothMap S B.manifold f)
    (P : PullbackBundle (tangentBundle B.manifold) S f),
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      P202.PullbackData.IsPullback (tangentBundle B.manifold) B.connection f hf P D →
      ∀ (X : Field S) (s : Section P.space.bundle) (p : M),
        let y := (f p).val
        let J := sphericalDifferentialValue B (f p)
        let u := J (SmoothManifolds.differential S B.manifold f hf p (X.val p))
        let v := J (s.val p)
        let w : E (n + 1) := WithLp.toLp 2
          (fun i => scalarDerivative S (fun q => sphericalDifferentialValue B (f q) (s.val q) i)
            p (X.val p))
        let t := J ((D.cov X s).val p)
        w = t + (-c * inner ℝ u v) • y ∧
          t = w - (c * inner ℝ y w) • y

/-- On the future hyperboloid the same signed formula uses the Lorentz
pairing and the spatial and time components of the flat derivative. -/
def HyperbolicFormula : Prop :=
  ∀ {n m : ℕ} {c : ℝ} (hc : c < 0) (B : HyperboloidModel n (radiusValue c))
    (C : Connection (tangentBundle B.manifold)), IsLeviCivita B.metric C →
    ∀ {M : Type} [TopologicalSpace M] {S : SmoothManifold m .euclidean M}
      (f : M → Hyperboloid n (radiusValue c)) (hf : IsSmoothMap S B.manifold f)
      (P : PullbackBundle (tangentBundle B.manifold) S f),
      letI := P.space.topology
      ∀ (D : Connection P.space.bundle),
        P202.PullbackData.IsPullback (tangentBundle B.manifold) C f hf P D →
        ∀ (X : Field S) (s : Section P.space.bundle) (p : M),
          let y := (f p).val
          let J := hyperboloidDifferentialValue B.manifold (f p)
          let u := J (SmoothManifolds.differential S B.manifold f hf p (X.val p))
          let v := J (s.val p)
          let w : Ambient n :=
            (fun i => scalarDerivative S
                (fun q => (hyperboloidDifferentialValue B.manifold (f q) (s.val q)).1 i)
                p (X.val p),
              scalarDerivative S
                (fun q => (hyperboloidDifferentialValue B.manifold (f q) (s.val q)).2)
                p (X.val p))
          let t := J ((D.cov X s).val p)
          w = t + (-c * lorentz u v) • y ∧
            t = w - (c * lorentz y w) • y

end Specs.Geo0702.Immersion.QuadricDerivative

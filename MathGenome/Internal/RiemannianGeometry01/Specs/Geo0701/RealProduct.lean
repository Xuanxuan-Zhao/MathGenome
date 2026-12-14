import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConnectionForms

set_option autoImplicit false

namespace Geo0701Specs.RealProduct

open SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.ProductData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData

universe u

def standardLineType :=
  (L : SmoothManifold 1 .euclidean ℝ) → RiemannianMetric L → Prop

/-- An identity-coordinate atlas chart and the metric dt ⊗ dt characterize
the real factor used in the splitting. -/
noncomputable def standardLineValue : standardLineType :=
  fun L g =>
    (∃ c ∈ L.smoothStructure.val,
      c.source = Set.univ ∧ c.target = Set.univ ∧ ∀ t : ℝ, (c t).val 0 = t) ∧
    ∀ (t : ℝ) (v w : TangentSpace L t),
      pairing g t v w =
        scalarDerivative L (fun s : ℝ => s) t v * scalarDerivative L (fun s : ℝ => s) t w

def exists_standardLineType : Prop :=
  ∃ (L : SmoothManifold 1 .euclidean ℝ) (g : RiemannianMetric L),
    standardLineValue L g

/-- The two components are the derivative of the scalar real coordinate and
the intrinsic differential of the projection onto the manifold factor. -/
noncomputable def tangentProjections {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold m .euclidean N)
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N))
    (hsnd : IsSmoothMap P S Prod.snd) (p : ℝ × N) :
    TangentSpace P p →ₗ[ℝ] (ℝ × TangentSpace S p.2) :=
  (scalarDerivative P Prod.fst p).prod (SmoothManifolds.differential P S Prod.snd hsnd p)

def realProductType :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold m .euclidean N), RiemannianMetric S →
    (P : SmoothManifold (1 + m) .euclidean (ℝ × N)) → RiemannianMetric P → Prop

/-- The smooth atlas is the maximal extension of the product atlas on the
ordinary product topology. The tangent projections are a linear isomorphism
and identify the metric with the sum of the two summand pairings. -/
noncomputable def realProductValue : realProductType.{u} :=
  fun {m N} _ S g P h =>
    ∃ (L : SmoothManifold 1 .euclidean ℝ) (gL : RiemannianMetric L)
      (C : ProductCoordinates 1 .euclidean m .euclidean .euclidean),
      standardLineValue L gL ∧
      P.smoothStructure.val = maximalExtension ⊤
        (productAtlas C L.smoothStructure.val S.smoothStructure.val) ∧
      IsSmoothMap P L Prod.fst ∧
      ∃ hsnd : IsSmoothMap P S Prod.snd,
        (∀ p : ℝ × N, Function.Bijective (tangentProjections S P hsnd p)) ∧
        ∀ (p : ℝ × N) (v w : TangentSpace P p),
          pairing h p v w =
            (tangentProjections S P hsnd p v).1 * (tangentProjections S P hsnd p w).1 +
            pairing g p.2 (tangentProjections S P hsnd p v).2
              (tangentProjections S P hsnd p w).2

end Geo0701Specs.RealProduct

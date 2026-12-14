import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GeodesicLines
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ProductCurvature
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ProductDistances

set_option autoImplicit false

namespace Geo0701Specs.ProductLine

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.CurvatureData P202.RicciData P202.KillingHopfData

universe u

/-- The converse in D03.13, with the phase's position fixed to the real slice. -/
def sliceLineType : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N] [ConnectedSpace N],
    1 ≤ m →
    ∀ {S : SmoothManifold m .euclidean N} {g : RiemannianMetric S},
      LengthMetricComplete g →
      ∀ {C : Connection (tangentBundle S)} {R : CurvatureTensor S},
        IsLeviCivita g C → RepresentsCurvature C R →
        (∀ (y : N) (w : TangentSpace S y), 0 ≤ ricci R y w w) →
        ∀ {P : SmoothManifold (1 + m) .euclidean (ℝ × N)} {h : RiemannianMetric P},
          RealProduct.realProductValue S g P h →
          ∀ {D : Connection (tangentBundle P)} (hD : IsLeviCivita h D) (y : N),
            ∃ v : (t : ℝ) → TangentSpace P (t, y),
              Specs.Geo0701.GeodesicLines.isUnitLineValue h D hD
                (fun t => ⟨(t, y), v t⟩)

/-- A Riemannian isometry preserves the line with its given parametrization,
taking the actual velocity to its image under the intrinsic differential. -/
def isometryLineType : Prop :=
  ∀ {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold n .euclidean Y}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {e : X ≃ₜ Y} (he : IsRiemannianIsometry g h e)
    {C : Connection (tangentBundle S)} {D : Connection (tangentBundle T)}
    (hC : IsLeviCivita g C) (hD : IsLeviCivita h D) {q : ℝ → Phase S},
    Specs.Geo0701.GeodesicLines.isUnitLineValue g C hC q →
    Specs.Geo0701.GeodesicLines.isUnitLineValue h D hD
      (fun t => ⟨e (q t).1, SmoothManifolds.differential S T e he.1.1.1 (q t).1 (q t).2⟩)

end Geo0701Specs.ProductLine

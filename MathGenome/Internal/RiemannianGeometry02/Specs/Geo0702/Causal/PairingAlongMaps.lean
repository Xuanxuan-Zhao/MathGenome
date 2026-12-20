import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PseudoConnection
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.TorsionAndMetric

set_option autoImplicit false

namespace Specs.Geo0702.Causal.PairingAlongMaps

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleOperationsData
open _root_.P202.ConnectionData _root_.P202.CurveConnectionData
  _root_.P202.GeodesicData _root_.P202.TorsionMetricData
open _root_.Geo0701.PseudoMetricData.Specs (PseudoMetric IsLeviCivita)
open Set

universe u

/-- The pairing rule for arbitrary differentiable fields along a curve,
including derivatives from one side of a smooth piece. -/
def CurvePairingType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ {c : ℝ → M} {V W : (s : ℝ) → TangentSpace S (c s)} {J : Set ℝ} {t : ℝ},
      t ∈ J → UniqueDiffWithinAt ℝ J t →
      ∀ {DV DW : TangentSpace S (c t)},
        HasCovariantDerivativeWithinAt C c V J t DV →
        HasCovariantDerivativeWithinAt C c W J t DW →
        HasDerivWithinAt (fun s => g.form (c s) (V s) (W s))
          (g.form (c t) DV (W t) + g.form (c t) (V t) DW) J t

/-- Directional metric compatibility for the genuine pullback connection.
Taking the source field to be a parameter coordinate direction gives ∂ᵢ. -/
def MapPairingType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {R : SmoothManifold m .euclidean N}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : N → M) (hF : IsSmoothMap R S F) (P : PullbackBundle (tangentBundle S) R F),
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      _root_.P202.PullbackData.IsPullback (tangentBundle S) C F hF P D →
      ∀ (X : Field R) (V W : Section P.space.bundle) (q : N),
        scalarDerivative R (fun z => g.form (F z) (V.val z) (W.val z)) q (X.val q) =
          g.form (F q) ((D.cov X V).val q) (W.val q) +
            g.form (F q) (V.val q) ((D.cov X W).val q)

/-- A full-source chart represents a two-parameter domain with arbitrary open
coordinate image. Both partial fields exist, with no restriction on dF. -/
def MixedPartialsType : Prop :=
  ∀ {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {R : SmoothManifold 2 .euclidean N}
    (e : ModelChart 2 .euclidean N) (he : e ∈ R.smoothStructure.val)
    (hfull : e.source = univ) (g : PseudoMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g C →
    ∀ (F : N → M) (hF : IsSmoothMap R S F) (P : PullbackBundle (tangentBundle S) R F),
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      _root_.P202.PullbackData.IsPullback (tangentBundle S) C F hF P D →
      let ds := fullChartConstantField e he hfull (Pi.single (0 : Fin 2) 1)
      let dt := fullChartConstantField e he hfull (Pi.single (1 : Fin 2) 1)
      ∃ V W : Section P.space.bundle,
        (∀ q, V.val q = _root_.SmoothManifolds.differential R S F hF q (ds.val q)) ∧
        (∀ q, W.val q = _root_.SmoothManifolds.differential R S F hF q (dt.val q)) ∧
        ∀ q, (D.cov ds W).val q = (D.cov dt V).val q

/-- The signed velocity pairing is conserved on the geodesic's time interval. -/
def ConstantPairingType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (I : _root_.D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
      IsGeodesicOn S C I.carrier q →
      ∀ s ∈ I.carrier, ∀ t ∈ I.carrier,
        g.form (q s).1 (q s).2 (q s).2 = g.form (q t).1 (q t).2 (q t).2

end Specs.Geo0702.Causal.PairingAlongMaps

import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.JacobiSegments
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RauchComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConstantCurvaturePolar

set_option autoImplicit false

namespace Specs.Geo0701.C0410

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData
  P202.ExponentialJacobiData P202.GeodesicData P202.JacobiData P202.LeviCivitaData
  P202.MetricData P202.RauchComparisonData P202.ConstantCurvaturePolarData
  P202.NoInteriorConjugateData P202.SecondVariationData
open Specs.Geo0701.JacobiSegments (SegmentJacobiSystem)
open _root_.D13Unified (OpenTimeInterval)
open Set

universe u
variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {Sbar : SmoothManifold n .euclidean N}

/-- No positive time through the terminal endpoint is conjugate to zero. -/
def NoConjugateTime (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    (I : OpenTimeInterval) (q : ℝ → Phase S) (b : ℝ) (h0 : 0 ∈ I.carrier) : Prop :=
  ∀ t ∈ Ioc 0 b, ∀ ht : t ∈ I.carrier,
    ¬ ConjugateAlong S C R I q ⟨0, h0⟩ ⟨t, ht⟩

/-- The conclusion for fields solving the Jacobi equation on the open
geodesic domains. Normality is tested on the comparison segment. -/
def OpenConclusion (g : RiemannianMetric S) (gbar : RiemannianMetric Sbar)
    (C : Connection (tangentBundle S)) (Cbar : Connection (tangentBundle Sbar))
    (R : CurvatureTensor S) (Rbar : CurvatureTensor Sbar)
    (I Ibar : OpenTimeInterval) (q : ℝ → Phase S) (qbar : ℝ → Phase Sbar)
    (b : ℝ) (h0 : 0 ∈ I.carrier) : Prop :=
  NoConjugateTime C R I q b h0 ∧
    ∀ (J : (t : ℝ) → TangentSpace S (q t).1)
      (Jbar : (t : ℝ) → TangentSpace Sbar (qbar t).1),
      IsJacobiField C R I.carrier q J → IsJacobiField Cbar Rbar Ibar.carrier qbar Jbar →
      J 0 = 0 → Jbar 0 = 0 →
      NormalFieldOn g q J (Icc 0 b) → NormalFieldOn gbar qbar Jbar (Icc 0 b) →
    ∀ (w : TangentSpace S (q 0).1) (wbar : TangentSpace Sbar (qbar 0).1),
      HasCovariantDerivativeAt C (fun t => (q t).1) J 0 w →
      HasCovariantDerivativeAt Cbar (fun t => (qbar t).1) Jbar 0 wbar →
      tangentNorm g (q 0).1 w = tangentNorm gbar (qbar 0).1 wbar →
      ∀ t ∈ Icc 0 b, tangentNorm gbar (qbar t).1 (Jbar t) ≤ tangentNorm g (q t).1 (J t)

/-- Both conclusions of C04.10, with (b = 0) allowed. -/
def rauchType : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n .euclidean M) (Sbar : SmoothManifold n .euclidean N)
    (g : RiemannianMetric S) (gbar : RiemannianMetric Sbar)
    (C : Connection (tangentBundle S)) (Cbar : Connection (tangentBundle Sbar)),
    IsLeviCivita g C → IsLeviCivita gbar Cbar →
    ∀ (R : CurvatureTensor S) (Rbar : CurvatureTensor Sbar),
      RepresentsCurvature C R → RepresentsCurvature Cbar Rbar →
    ∀ (I Ibar : OpenTimeInterval) (q : ℝ → Phase S) (qbar : ℝ → Phase Sbar),
      IsGeodesicOn S C I.carrier q → IsGeodesicOn Sbar Cbar Ibar.carrier qbar →
    ∀ (b : ℝ) (hb : 0 ≤ b),
    ∀ (hsub : Icc 0 b ⊆ I.carrier) (hsubbar : Icc 0 b ⊆ Ibar.carrier),
      UnitSpeedOn g q (Icc 0 b) → UnitSpeedOn gbar qbar (Icc 0 b) →
      RadialSectionalBound g gbar R Rbar q qbar (Icc 0 b) →
      NoConjugateTime Cbar Rbar Ibar qbar b (hsubbar ⟨le_rfl, hb⟩) →
      OpenConclusion g gbar C Cbar R Rbar I Ibar q qbar b (hsub ⟨le_rfl, hb⟩)

/-- A scalar bound on all radial sectional curvatures, evaluated on
orthonormal pairs. -/
def RadialCurvaturesSatisfy (g : RiemannianMetric S) (R : CurvatureTensor S)
    (q : ℝ → Phase S) (b : ℝ) (P : ℝ → Prop) : Prop :=
  ∀ t ∈ Icc 0 b, ∀ v : TangentSpace S (q t).1,
    pairing g (q t).1 v (q t).2 = 0 → pairing g (q t).1 v v = 1 →
    P (curvatureForm g R (q t).1 (q t).2 v v (q t).2)

/-- Either manifold may have constant sectional curvature. The other
geodesic then has the corresponding scalar radial curvature bound. -/
def constantCurvatureType : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n .euclidean M) (Sbar : SmoothManifold n .euclidean N)
    (g : RiemannianMetric S) (gbar : RiemannianMetric Sbar)
    (C : Connection (tangentBundle S)) (Cbar : Connection (tangentBundle Sbar)),
    IsLeviCivita g C → IsLeviCivita gbar Cbar →
    ∀ (R : CurvatureTensor S) (Rbar : CurvatureTensor Sbar),
      RepresentsCurvature C R → RepresentsCurvature Cbar Rbar →
    ∀ (I Ibar : OpenTimeInterval) (q : ℝ → Phase S) (qbar : ℝ → Phase Sbar),
      IsGeodesicOn S C I.carrier q → IsGeodesicOn Sbar Cbar Ibar.carrier qbar →
    ∀ (b : ℝ) (hb : 0 ≤ b),
    ∀ (hsub : Icc 0 b ⊆ I.carrier) (hsubbar : Icc 0 b ⊆ Ibar.carrier),
      UnitSpeedOn g q (Icc 0 b) → UnitSpeedOn gbar qbar (Icc 0 b) →
    ∀ k : ℝ,
      ((ConstantSectional g R k ∧ RadialCurvaturesSatisfy gbar Rbar qbar b (k ≤ ·)) ∨
        (ConstantSectional gbar Rbar k ∧ RadialCurvaturesSatisfy g R q b (· ≤ k))) →
      NoConjugateTime Cbar Rbar Ibar qbar b (hsubbar ⟨le_rfl, hb⟩) →
      OpenConclusion g gbar C Cbar R Rbar I Ibar q qbar b (hsub ⟨le_rfl, hb⟩)

/-- Phase of a closed affine segment, using its within-interval velocity. -/
noncomputable def segmentPhase (γ : ℝ → M) (b : ℝ) (t : ℝ) : Phase S :=
  ⟨γ t, segmentTangent S γ 0 b t⟩

/-- Intrinsic closed-segment formulation. Both equations for each field
are required within the segment and the initial derivative is their witness
at zero. Conjugacy uses the restriction to each interval `[0,t]`. -/
def segmentType : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n .euclidean M) (Sbar : SmoothManifold n .euclidean N)
    (g : RiemannianMetric S) (gbar : RiemannianMetric Sbar)
    (C : Connection (tangentBundle S)) (Cbar : Connection (tangentBundle Sbar)),
    IsLeviCivita g C → IsLeviCivita gbar Cbar →
    ∀ (R : CurvatureTensor S) (Rbar : CurvatureTensor Sbar),
      RepresentsCurvature C R → RepresentsCurvature Cbar Rbar →
    ∀ (γ : ℝ → M) (γbar : ℝ → N) (b : ℝ), 0 < b →
      IsAffineGeodesicSegment C γ 0 b → IsAffineGeodesicSegment Cbar γbar 0 b →
      UnitSpeedOn g (segmentPhase γ b) (Icc 0 b) →
      UnitSpeedOn gbar (segmentPhase γbar b) (Icc 0 b) →
      RadialSectionalBound g gbar R Rbar (segmentPhase γ b) (segmentPhase γbar b) (Icc 0 b) →
      (∀ t ∈ Ioc 0 b, ¬ SegmentConjugate Cbar Rbar γbar 0 t) →
      (∀ t ∈ Ioc 0 b, ¬ SegmentConjugate C R γ 0 t) ∧
      ∀ (J D : (t : ℝ) → TangentSpace S (γ t))
        (Jbar Dbar : (t : ℝ) → TangentSpace Sbar (γbar t)),
        SegmentJacobiSystem C R γ 0 b J D → SegmentJacobiSystem Cbar Rbar γbar 0 b Jbar Dbar →
        J 0 = 0 → Jbar 0 = 0 →
        NormalFieldOn g (segmentPhase γ b) J (Icc 0 b) →
        NormalFieldOn gbar (segmentPhase γbar b) Jbar (Icc 0 b) →
        tangentNorm g (γ 0) (D 0) = tangentNorm gbar (γbar 0) (Dbar 0) →
        ∀ t ∈ Icc 0 b, tangentNorm gbar (γbar t) (Jbar t) ≤ tangentNorm g (γ t) (J t)

end Specs.Geo0701.C0410

import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Normal
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.JacobiIVP

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.RadialJacobi

open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.CurveConnectionData P202.CurvatureData
  P202.GeodesicData P202.JacobiData P202.ExponentialJacobiData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Core.Normal

universe u v

/-- Parallel transport from the phase's initial tangent fiber, in both directions,
conjugates the given initial map. The formula is used only on the common domain. -/
noncomputable def transportedMap
    {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    (C : Connection (tangentBundle S)) (D : Connection (tangentBundle T))
    (I K : D13Unified.OpenTimeInterval) (q : ℝ → Phase S) (r : ℝ → Phase T)
    (hq : IsGeodesicOn S C I.carrier q) (hr : IsGeodesicOn T D K.carrier r)
    (hI : 0 ∈ I.carrier) (hK : 0 ∈ K.carrier)
    (A : TangentSpace S (q 0).1 ≃ₗ[ℝ] TangentSpace T (r 0).1)
    (t : ℝ) : TangentSpace S (q t).1 ≃ₗ[ℝ] TangentSpace T (r t).1 :=
  let P := P202.Geometry.JacobiIVP.intervalParallelEquiv C I q hq 0 hI
  let Q := P202.Geometry.JacobiIVP.intervalParallelEquiv D K r hr 0 hK
  ((P t).symm.trans ((P 0).trans A)).trans ((Q 0).symm.trans (Q t))

/-- Full curvature intertwining is required on the closed radial segment.
The differential at time one is compared in the actual exponential fibers. -/
def RadialJacobiIntertwining : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (R : CurvatureTensor S) (U : CurvatureTensor T)
    (_hR : RepresentsCurvature (leviCivitaConnectionValue g) R)
    (_hU : RepresentsCurvature (leviCivitaConnectionValue h) U)
    (p : M) (z : N) (A : TangentSpace S p ≃ₗ[ℝ] TangentSpace T z),
    (∀ a b, pairing h z (A a) (A b) = pairing g p a b) →
    let C := leviCivitaConnectionValue g
    let D := leviCivitaConnectionValue h
    let F := riemannianGeodesicFamilyValue g
    let G := riemannianGeodesicFamilyValue h
    let hF : IsMaximalFamily S C F :=
      Classical.choose_spec (Geo0701.C0105.family_exists S C)
    let hG : IsMaximalFamily T D G :=
      Classical.choose_spec (Geo0701.C0105.family_exists T D)
    ∀ (a : TangentSpace S p)
      (ha : (⟨p, a⟩ : Phase S) ∈ exponentialDomainValue F)
      (hb : (⟨z, A a⟩ : Phase T) ∈ exponentialDomainValue G),
      let q := F.curve ⟨p, a⟩
      let r := G.curve ⟨z, A a⟩
      let I := F.interval ⟨p, a⟩
      let K := G.interval ⟨z, A a⟩
      let e := initialIdentification S C F hF p a
      let f := initialIdentification T D G hG z (A a)
      let L := transportedMap C D I K q r (hF ⟨p, a⟩).2.2.1 (hG ⟨z, A a⟩).2.2.1
        (hF ⟨p, a⟩).1 (hG ⟨z, A a⟩).1 ((e.symm.trans A).trans f)
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y w : TangentSpace S (q t).1,
        L t (R.val (q t).1 x y w) = U.val (r t).1 (L t x) (L t y) (L t w)) →
      ∀ w : TangentSpace S p,
        ∃ (J : (t : ℝ) → TangentSpace S (q t).1)
          (H : (t : ℝ) → TangentSpace T (r t).1),
          IsJacobiField C R I.carrier q J ∧ IsJacobiField D U K.carrier r H ∧
          J 0 = 0 ∧ H 0 = 0 ∧
          HasCovariantDerivativeAt C (fun t => (q t).1) J 0 (e w) ∧
          HasCovariantDerivativeAt D (fun t => (r t).1) H 0 (f (A w)) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, H t = L t (J t)) ∧
          exponentialDifferentialValue G z ⟨A a, hb⟩ (A w) =
            L 1 (exponentialDifferentialValue F p ⟨a, ha⟩ w)

end Specs.Geo0702.Holonomy.RadialJacobi

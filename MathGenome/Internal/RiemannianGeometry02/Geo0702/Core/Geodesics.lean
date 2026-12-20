import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Geodesics
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Metric
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0106
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GeodesicCriticalityCorners
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SecondVariation

set_option autoImplicit false

noncomputable section

namespace Geo0702

open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData
open Specs.Geo0702.Core.Geodesics

universe u

abbrev GeodesicPhase := @phaseValue
abbrev IsAffineGeodesicOn := @isAffineGeodesicOnValue
abbrev affineGeodesicReparam := @affineGeodesicReparamValue
abbrev IsMaximalGeodesicFamily := @isMaximalGeodesicFamilyValue
abbrev leviCivitaConnection := @leviCivitaConnectionValue
abbrev maximalGeodesicFamily := @maximalGeodesicFamilyValue
abbrev riemannianGeodesicFamily := @riemannianGeodesicFamilyValue

abbrev exponentialDomain := @exponentialDomainValue
abbrev exponentialAt := @exponentialAtValue
abbrev IsNormalBall := @isNormalBallValue

abbrev GeodesicSegment := @geodesicSegmentValue

namespace GeodesicSegment

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)} {a b : ℝ}

abbrev restrict := @restrictSegmentValue
abbrev left (γ : GeodesicSegment C a b) := Segment.left γ
abbrev right (γ : GeodesicSegment C a b) := Segment.right γ
abbrev phaseRepresentative (γ : GeodesicSegment C a b) := Segment.phaseRepresentative γ
abbrev Field (γ : GeodesicSegment C a b) := Segment.Field γ
abbrev fieldRepresentative (γ : GeodesicSegment C a b) (J : γ.Field) :=
  Segment.fieldRepresentative γ J
abbrev IsJacobiJet (γ : GeodesicSegment C a b) (R : CurvatureTensor S) (J V : γ.Field) :=
  Segment.IsJacobiJet γ R J V
abbrev IsJacobi (γ : GeodesicSegment C a b) (R : CurvatureTensor S) (J : γ.Field) :=
  Segment.IsJacobi γ R J
abbrev energy (g : RiemannianMetric S) (γ : GeodesicSegment C a b) := Segment.energy g γ

end GeodesicSegment

abbrev IsJacobiField := @isJacobiFieldValue
abbrev curveEnergy := @curveEnergyValue

abbrev BrokenGeodesic := @brokenGeodesicValue
abbrev emptyBrokenGeodesic := @emptyBrokenGeodesicValue

theorem leviCivitaConnection_spec : LeviCivitaConnectionSpec.{u} := by
  intro n M _ S g
  exact Classical.choose_spec (Geo0701.C0103.exists_unique g).exists

theorem maximalGeodesicFamily_spec : MaximalGeodesicFamilySpec.{u} := by
  intro n M _ S C
  exact Classical.choose_spec (Geo0701.C0105.family_exists S C)

theorem maximalGeodesicFamily_unique : MaximalGeodesicFamilyUnique.{u} := by
  intro n M _ S C F G hF hG w
  exact Geo0701.C0105.maximal_unique S C w (F.interval w) (G.interval w)
    (F.curve w) (G.curve w) (hF w) (hG w)

theorem smoothGeodesicSegmentDependence : SmoothGeodesicSegmentDependence.{u} := by
  intro n M _ S C F hF w a b hab
  obtain ⟨hopen, hsmooth⟩ := Geo0701.C0105.domain_open_smooth S C F hF
  have hsubset : Icc a b ×ˢ {w} ⊆ flowDomain F := by
    rintro ⟨t, w'⟩ ⟨ht, hw⟩
    change w' = w at hw
    subst w'
    exact hab ht
  obtain ⟨V, U, hV, hU, htime, hinitial, hsurvive⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsubset
  exact ⟨V, U, hV, hU, htime, hinitial (mem_singleton w), hsurvive,
    fun z hz => hsmooth z (hsurvive hz)⟩

theorem exponentialDomain_open : ExponentialDomainOpen.{u} := by
  intro n M _ S C F hF
  exact Geo0701.C0106.domain_open S C F hF

theorem exponentialAt_radial : ExponentialRadialIdentity.{u} := by
  intro n M _ S C F hF p v t
  obtain ⟨hdom, hradial⟩ := Geo0701.C0106.radial_identity S C F hF p v t
  exact ⟨hdom, fun ht => hradial (hdom.mpr ht)⟩


theorem riemannianGeodesicFamily_spec {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) :
    IsMaximalGeodesicFamily S (leviCivitaConnection g) (riemannianGeodesicFamily g) :=
  maximalGeodesicFamily_spec (leviCivitaConnection g)

open P202.CurveConnectionData P202.CurvatureData P202.CriticalityData
open P202.Geometry.GeodesicCriticalityCorners

namespace GeodesicSegment

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)} {a b : ℝ}

@[simp] theorem phaseRepresentative_on (γ : GeodesicSegment C a b)
    {t : ℝ} (ht : t ∈ Icc a b) : γ.phaseRepresentative t = γ.phase ⟨t, ht⟩ :=
  congrArg γ.phase (projIcc_of_mem γ.ordered.le ht)

abbrev constant (C : Connection (tangentBundle S)) (p : M) (hab : a < b) :
    GeodesicSegment C a b :=
  restrict C D13Unified.OpenTimeInterval.whole (P202.GeodesicData.constantCurve S p)
    (Geo0701.C0105.zero_maximal S C p).2.2.1 hab (subset_univ _)

theorem smoothPosition (γ : GeodesicSegment C a b) :
    SmoothCurveOn S (fun t => (γ.phaseRepresentative t).1) (Icc a b) := by
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  apply smoothCurveOn_congr (geodesic_position_smoothCurveOn C I q hq hsub)
  intro t ht
  exact congrArg Sigma.fst ((γ.phaseRepresentative_on ht).trans (heq ⟨t, ht⟩).symm)

theorem oneSidedVelocity (γ : GeodesicSegment C a b) {t : ℝ} (ht : t ∈ Icc a b) :
    HasVelocityWithinAt S (fun s => (γ.phaseRepresentative s).1) (Icc a b) t
      (γ.phaseRepresentative t).2 := by
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  have hphase : EqOn q γ.phaseRepresentative (Icc a b) :=
    fun s hs => (heq ⟨s, hs⟩).trans (γ.phaseRepresentative_on hs).symm
  have hbase : EqOn (fun s => (q s).1) (fun s => (γ.phaseRepresentative s).1) (Icc a b) :=
    fun _ hs => congrArg Sigma.fst (hphase hs)
  have hvel := (hq t (hsub ht)).1
  obtain ⟨hc, e, he, hp, hd⟩ := hvel
  have hv : HasVelocityWithinAt S (fun s => (q s).1) (Icc a b) t (q t).2 :=
    ⟨hc.mono (subset_univ _), e, he, hp, hd.mono (subset_univ _)⟩
  have hcast : ∀ x y : Phase S, ∀ h : x = y,
      cast (congrArg (TangentSpace S) (congrArg Sigma.fst h)) x.2 = y.2 := by
    rintro x _ rfl
    rfl
  have htransport := hasVelocityWithinAt_congr_eqOn ht hbase hv
  rw [hcast (q t) (γ.phaseRepresentative t) (hphase ht)] at htransport
  exact htransport

/-- The compact phase encoding gives the intrinsic affine segment in the
position-curve convention used by the second-variation library. -/
theorem isAffineSegment (γ : GeodesicSegment C a b) :
    P202.SecondVariationData.IsAffineGeodesicSegment C
      (fun t => (γ.phaseRepresentative t).1) a b := by
  let Q := γ.phaseRepresentative
  let c : ℝ → M := fun t => (Q t).1
  have hsm : P202.FirstVariationData.SmoothVariationOn S
      (fun z : ℝ × ℝ => c z.2) 1 a b :=
    smooth_curve_constant_variation γ.smoothPosition Subset.rfl
  have hT (t : ℝ) (ht : t ∈ Icc a b) :
      P202.SecondVariationData.segmentTangent S c a b t = (Q t).2 :=
    P202.Geometry.CurveCovariantDerivative.velocity_unique ht
      (uniqueDiffOn_Icc γ.ordered t ht)
      (P202.Geometry.FirstVariation.segmentVelocity_spec hsm (by norm_num) ht)
      (γ.oneSidedVelocity ht)
  refine ⟨hsm, ?_⟩
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  have hphase : EqOn q Q (Icc a b) :=
    fun _ ht => (heq ⟨_, ht⟩).trans (γ.phaseRepresentative_on ht).symm
  have hbase : EqOn (fun t => (q t).1) c (Icc a b) :=
    fun _ ht => congrArg Sigma.fst (hphase ht)
  have hvel (t : ℝ) (ht : t ∈ Icc a b) : HEq (q t).2 (Q t).2 :=
    (Sigma.ext_iff.mp (hphase ht)).2
  intro t ht
  have hq' := P202.Geometry.SecondVariation.hasCovariantDerivativeWithinAt_mono C
    (hq t (hsub ht)).2 (subset_univ (Icc a b))
  have hd := hasCovariantDerivativeWithinAt_congr_eqOn C ht hbase hvel hq'
  rw [cast_tangent_zero (hbase ht)] at hd
  exact P202.Geometry.SecondVariation.hasCovariantDerivativeWithinAt_congr_field C ht
    hd hT

/-- Restrict both covariant derivatives of an open Jacobi solution. The
closed-interval derivative relations use the same velocities at the endpoints. -/
theorem restrictJacobi {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
    (hq : IsGeodesicOn S C I.carrier q) (hab : a < b) (hsub : Icc a b ⊆ I.carrier)
    {R : CurvatureTensor S} {J : (t : ℝ) → TangentSpace S (q t).1}
    (hJ : P202.JacobiData.IsJacobiField C R I.carrier q J) :
    (restrict C I q hq hab hsub).IsJacobi R (fun t => J t.val) := by
  obtain ⟨V, hV⟩ := hJ
  let γ := restrict C I q hq hab hsub
  let Q := γ.phaseRepresentative
  let Jr := γ.fieldRepresentative (fun t => J t.val)
  let Vr := γ.fieldRepresentative (fun t => V t.val)
  have htime (t : ℝ) (ht : t ∈ Icc a b) : (projIcc a b hab.le t).val = t :=
    congrArg Subtype.val (projIcc_of_mem hab.le ht)
  have hbase : EqOn (fun s => (q s).1) (fun s => (Q s).1) (Icc a b) :=
    fun s hs => congrArg (fun r => (q r).1) (htime s hs).symm
  have hrestrict (W : (t : ℝ) → TangentSpace S (q t).1) {s t : ℝ} (h : s = t) :
      HEq (W s) (W t) := by
    subst t
    rfl
  have hJr (t : ℝ) (ht : t ∈ Icc a b) : HEq (J t) (Jr t) :=
    hrestrict J (htime t ht).symm
  have hVr (t : ℝ) (ht : t ∈ Icc a b) : HEq (V t) (Vr t) :=
    hrestrict V (htime t ht).symm
  refine ⟨fun t => V t.val, ?_⟩
  intro t ht
  obtain ⟨hdJ, hdV⟩ := hV t (hsub ht)
  have hdJr := hasCovariantDerivativeWithinAt_congr_eqOn C ht hbase hJr
    (P202.Geometry.SecondVariation.hasCovariantDerivativeWithinAt_mono C hdJ (subset_univ _))
  have hdVr := hasCovariantDerivativeWithinAt_congr_eqOn C ht hbase hVr
    (P202.Geometry.SecondVariation.hasCovariantDerivativeWithinAt_mono C hdV (subset_univ _))
  have hcastJ : cast (congrArg (TangentSpace S) (hbase ht)) (V t) = Vr t :=
    eq_of_heq ((cast_heq _ _).trans (hVr t ht))
  have hcastV : cast (congrArg (TangentSpace S) (hbase ht))
      (-(R.val (q t).1 (J t) (q t).2 (q t).2)) =
        -(R.val (Q t).1 (Jr t) (Q t).2 (Q t).2) := by
    apply eq_of_heq
    exact (cast_heq _ _).trans
      (hrestrict (fun s => -(R.val (q s).1 (J s) (q s).2 (q s).2)) (htime t ht).symm)
  change HasCovariantDerivativeWithinAt C (fun s => (Q s).1) Jr (Icc a b) t (Vr t) ∧
    HasCovariantDerivativeWithinAt C (fun s => (Q s).1) Vr (Icc a b) t
      (-(R.val (Q t).1 (Jr t) (Q t).2 (Q t).2))
  exact ⟨hcastJ ▸ hdJr, hcastV ▸ hdVr⟩

end GeodesicSegment

end Geo0702

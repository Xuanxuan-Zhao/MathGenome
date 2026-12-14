import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PrecutSegment
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0206
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0209
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicSegments
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RadialData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MetricGeodesicCompleteness

set_option autoImplicit false

open scoped ENNReal
open Set
open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.SecondVariationData P202.MinimizingIndexData P202.CurvatureData
  P202.ExponentialData P202.ExponentialJacobiData P202.CompletenessData
  P202.CompleteExponentialData P202.NoInteriorConjugateData
open P202.CutTimeData (UnitDirection)
open Geo0701Specs.RadialData
open Specs.Geo0701.PrecutSegment
open P202.Geometry

namespace Geo0701.PrecutSegment

universe u

theorem before_cut_iff : before_cut_iffType.{u} := by
  intro n M _ S g F p v t ht
  constructor
  · intro h
    obtain ⟨_, ⟨s, hs, rfl⟩, hts⟩ := lt_sSup_iff.mp h
    exact ⟨s, hs, (ENNReal.ofReal_lt_ofReal_iff'.mp hts).1⟩
  · rintro ⟨s, hs, hts⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff (ht.trans hts)).mpr hts).trans_le
      (le_sSup ⟨s, hs, rfl⟩)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem radial_representative
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (v : UnitDirection g p) {a b : ℝ} (hab : a < b)
    (ha : a ∈ timeDomain F p v) (hb : b ∈ timeDomain F p v) :
    ∃ γ : PiecewiseC1Curve S a b,
      γ.toFun = (fun r => (F.curve ⟨p, v.val⟩ r).1) ∧
      IsAffineGeodesicSegment C γ a b ∧ length g γ = b - a := by
  let w : Phase S := ⟨p, v.val⟩
  let I := F.interval w
  let q := F.curve w
  have hq : IsGeodesicOn S C I.carrier q := (hF w).2.2.1
  have hdom : Icc a b ⊆ I.carrier := I.ordConnected.out ha hb
  have haff := CutCriterion.affine_segment_of_geodesic C I q hq hab hdom
  obtain ⟨γ, htrace⟩ := GeodesicSegments.piecewise_representative C _ hab haff
  have hγ : IsAffineGeodesicSegment C γ a b := by
    rwa [htrace]
  refine ⟨γ, htrace, hγ, ?_⟩
  have hL := GeodesicSegments.piecewise_length g C hC γ hab hγ a (left_mem_Icc.mpr hab.le)
  have hspeed := C0105.constant_speed S g C hC I q hq a ha 0 (hF w).1
  change _ = tangentNorm g (q 0).1 (q 0).2 at hspeed
  rw [(show q 0 = w from (hF w).2.1)] at hspeed
  change tangentNorm g (q a).1 (q a).2 = tangentNorm g p v.val at hspeed
  rw [v.property] at hspeed
  have hnorm := congrArg
    (fun f : ℝ → M => tangentNorm g (f a) (segmentTangent S f a b a)) htrace
  change tangentNorm g (γ a) (segmentTangent S γ a b a) =
    tangentNorm g (q a).1 (segmentTangent S (fun r => (q r).1) a b a) at hnorm
  rw [IndexLemma.segmentTangent_eq_phase C I q hq hab hdom (left_mem_Icc.mpr hab.le),
    hspeed] at hnorm
  rw [hL, hnorm, mul_one]

private theorem radial_distance_le
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
    (p : M) (v : UnitDirection g p) {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ timeDomain F p v) (hb : b ∈ timeDomain F p v) :
    lengthDistance g (F.curve ⟨p, v.val⟩ a).1 (F.curve ⟨p, v.val⟩ b).1 ≤ b - a := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [CompleteExponentialMinimizers.lengthDistance_self]
  obtain ⟨γ, htrace, _, hL⟩ := radial_representative g C hC F hF p v hab ha hb
  have hd := CompleteExponentialMinimizers.lengthDistance_le_length g γ
  change lengthDistance g (γ.toFun a) (γ.toFun b) ≤ length g γ at hd
  simpa only [htrace, hL] using hd

theorem minimizing_subsegment : minimizing_subsegmentType.{u} := by
  intro n M _ _ S g C hC F hF p v a b s hs ha hab hbs
  let w : Phase S := ⟨p, v.val⟩
  let q := F.curve w
  have h0 : 0 ∈ timeDomain F p v := (hF w).1
  have hsI : s ∈ timeDomain F p v := hs.2.1
  have hdom : Icc 0 s ⊆ timeDomain F p v := (F.interval w).ordConnected.out h0 hsI
  have haI := hdom ⟨ha, hab.le.trans hbs⟩
  have hbI := hdom ⟨ha.trans hab.le, hbs⟩
  have hstart : (q 0).1 = p := congrArg Sigma.fst (hF w).2.1
  have hend : lengthDistance g (q 0).1 (q s).1 = s := by
    rw [hstart]
    exact hs.2.2
  have hdist : lengthDistance g (q a).1 (q b).1 = b - a := by
    refine le_antisymm (radial_distance_le g C hC F hF p v hab.le haI hbI) ?_
    have hleft := radial_distance_le g C hC F hF p v ha h0 haI
    have hright := radial_distance_le g C hC F hF p v hbs hbI hsI
    have htri₁ := CompleteExponentialMinimizers.lengthDistance_triangle g (q 0).1 (q a).1 (q s).1
    have htri₂ := CompleteExponentialMinimizers.lengthDistance_triangle g (q a).1 (q b).1 (q s).1
    change lengthDistance g (q 0).1 (q a).1 ≤ a - 0 at hleft
    change lengthDistance g (q b).1 (q s).1 ≤ s - b at hright
    rw [hend] at htri₁
    linarith
  obtain ⟨γ, htrace, hγ, hL⟩ := radial_representative g C hC F hF p v hab haI hbI
  have hdγ : lengthDistance g (γ a) (γ b) = b - a := by rwa [htrace]
  refine ⟨(F.interval w).ordConnected.out haI hbI, γ, htrace, hγ, ?_, hL, hdγ⟩
  intro l r σ hl hr
  have hσ := CompleteExponentialMinimizers.lengthDistance_le_length g σ
  simpa only [hl, hr, hdγ, hL] using hσ

theorem precut_minimizing : precut_minimizingType.{u} := by
  intro n M _ _ S g C hC F hF p v t ht hc
  obtain ⟨s, hs, hts⟩ := (before_cut_iff g F p v ht).mp hc
  obtain ⟨hdom, γ, htrace, _, _, _, hd⟩ :=
    minimizing_subsegment g C hC F hF p v hs le_rfl ht hts.le
  have hstart : (F.curve ⟨p, v.val⟩ 0).1 = p := congrArg Sigma.fst (hF ⟨p, v.val⟩).2.1
  refine ⟨ht.le, hdom (right_mem_Icc.mpr ht.le), ?_⟩
  change lengthDistance g (γ.toFun 0) (γ.toFun t) = t - 0 at hd
  simpa only [htrace, hstart, sub_zero] using hd

theorem precut_regular : precut_regularType.{u} := by
  intro n M _ _ S g C hC R hR F hF p v t ht hc
  obtain ⟨s, hs, hts⟩ := (before_cut_iff g F p v ht).mp hc
  obtain ⟨hdom, γ, htrace, hγ, hmin, _, _⟩ :=
    minimizing_subsegment g C hC F hF p v hs le_rfl (ht.trans hts) le_rfl
  let w : Phase S := ⟨p, v.val⟩
  let I := F.interval w
  let q := F.curve w
  have htI : t ∈ I.carrier := hdom ⟨ht.le, hts.le⟩
  have hq : IsGeodesicOn S C I.carrier q := (hF w).2.2.1
  have hdomt : Icc 0 t ⊆ I.carrier := I.ordConnected.out (hF w).1 htI
  have hnc : ¬ ConjugateAlong S C R I q ⟨0, (hF w).1⟩ ⟨t, htI⟩ := by
    rintro ⟨J, ⟨hJ, hJ0, hJt⟩, hne⟩
    obtain ⟨K, hK, hKJ⟩ := hJ
    obtain ⟨r, hr, hnonzero⟩ := CutCriterion.jacobi_section_nonzero_on_segment
      g C hC R hR I q hq ht hdomt J ⟨K, hK, hKJ⟩ hne
    have hbad := C0209.no_interior_conjugate g C hC R hR γ hγ hmin t ht hts
    change ¬ SegmentConjugate C R γ.toFun 0 t at hbad
    rw [htrace] at hbad
    exact hbad ⟨K, NoInteriorConjugate.segment_jacobi_of_open C R hq ht hdomt hK,
      (hKJ ⟨0, (hF w).1⟩).trans hJ0, (hKJ ⟨t, htI⟩).trans hJt,
      r, hr, fun he => hnonzero ((hKJ ⟨r, hdomt hr⟩).symm.trans he)⟩
  refine ⟨htI, hnc, ?_⟩
  exact not_not.mp (mt (C0206.conjugacyIffSingular S g C hC R hR F hF p v.val t ht htI).mpr hnc)

theorem cutTime_eq_of_positive_domain : cutTime_eq_of_positive_domainType.{u} := by
  intro n M _ S g C F hF p v hpos
  have times : minimizingTimes g F p v = P202.CutTimeData.minimizingTimes g F p v := by
    ext t
    constructor
    · rintro ⟨ht, htI, hd⟩
      exact ⟨ht, (congrArg (lengthDistance g p) (RadialData.radialIdentity hF p v t htI).2).trans hd⟩
    · rintro ⟨ht, hd⟩
      have htI : t ∈ timeDomain F p v := by
        rcases ht.eq_or_lt with rfl | ht
        · exact (hF ⟨p, v.val⟩).1
        · exact hpos t ht
      exact ⟨ht, htI, (congrArg (lengthDistance g p) (RadialData.radialIdentity hF p v t htI).2).symm.trans hd⟩
  simp only [cutTime, P202.CutTimeData.cutTime, times]

theorem cutTime_eq_of_complete : cutTime_eq_of_completeType.{u} := by
  intro n M _ _ S g hcomplete C hC F hF p v
  have hI := P202.Geometry.MetricGeodesicCompleteness.metric_complete_geodesically_complete
    S g C hC hcomplete ⟨p, v.val⟩ (F.interval ⟨p, v.val⟩) (F.curve ⟨p, v.val⟩) (hF ⟨p, v.val⟩)
  apply cutTime_eq_of_positive_domain g C F hF p v
  intro t _
  change t ∈ (F.interval ⟨p, v.val⟩).carrier
  rw [hI]
  exact mem_univ t

end Geo0701.PrecutSegment

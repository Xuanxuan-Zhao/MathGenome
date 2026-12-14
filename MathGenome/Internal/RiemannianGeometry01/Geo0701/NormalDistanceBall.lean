import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.NormalDistanceBall
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0106
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ModelPolarDomains

set_option autoImplicit false

namespace Geo0701.NormalDistanceBall

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.ExponentialData P202.CompleteExponentialData P202.CutTimeData
open P202.Geometry
open Geo0701Specs.NormalDistanceBall

universe u

theorem smaller_ball : smaller_ballType.{u} := by
  intro n M _ _ S g C hC F hF p R hR hinj ρ hρ hρR
  have hsup : ENNReal.ofReal ρ < Geo0701Specs.InjectivityRadius.injAtValue g F p :=
    ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hρR).trans_le hinj
  unfold Geo0701Specs.InjectivityRadius.injAtValue at hsup
  obtain ⟨_, ⟨r, ⟨hr, hchart⟩, rfl⟩, hltr⟩ := lt_sSup_iff.mp hsup
  have hρr := (ENNReal.ofReal_lt_ofReal_iff hr).mp hltr
  obtain ⟨E, c, hE, hc⟩ := hchart
  refine ⟨⟨r, E, c, hρr, hE, hc⟩, ?_⟩
  have hdist (v : TangentSpace S p) (hv : tangentNorm g p v < r) :
      lengthDistance g p (fiberExponential F p v) = tangentNorm g p v :=
    ModelPolarDomains.normal_chart_distance g C hC F hF p E r c hc v hv
  refine ⟨fun v hv => ⟨(NormalMinimality.normal_chart_exp g F p E r c hc v
    (hv.trans hρr)).1, hdist v (hv.trans hρr)⟩, ?_⟩
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    change tangentNorm g p v < ρ at hv
    change lengthDistance g p (fiberExponential F p v) < ρ
    rw [hdist v (hv.trans hρr)]
    exact hv
  · intro hq
    obtain ⟨a, b, γ, hstart, hend, hlen⟩ :=
      CompleteExponentialMinimizers.short_competitor g p q hq
    have hstay := NormalMinimality.normal_chart_short_curve_stays
      g C hC F hF p E ρ r c hc hρ hρr γ hstart hlen
    have hsource : q ∈ c.source := hend ▸ hstay b ⟨γ.ordered, le_rfl⟩
    obtain ⟨hv, hexp⟩ := NormalMinimality.normal_chart_inverse g F p E r c hc q hsource
    have hnorm := hdist _ hv
    rw [hexp] at hnorm
    exact ⟨_, hnorm.symm.trans_lt hq, hexp⟩

theorem open_ball : open_ballType.{u} := by
  intro n M _ _ S g C hC F hF p R hR hinj
  have hsmaller (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ < R) : OpenBallImage g F p ρ :=
    (smaller_ball g C hC F hF p R hR hinj ρ hρ hρR).2
  have hopen (v : TangentSpace S p) (hv : tangentNorm g p v < R) :
      (⟨p, v⟩ : Phase S) ∈ exponentialDomain F ∧
        lengthDistance g p (fiberExponential F p v) = tangentNorm g p v := by
    obtain ⟨ρ, hρ, hρR⟩ := exists_between (max_lt hR hv)
    exact (hsmaller ρ ((le_max_left _ _).trans_lt hρ) hρR).1 v
      ((le_max_right _ _).trans_lt hρ)
  refine ⟨hopen, ?_⟩
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    change lengthDistance g p (fiberExponential F p v) < R
    rw [(hopen v hv).2]
    exact hv
  · intro hq
    change lengthDistance g p q < R at hq
    obtain ⟨ρ, hρ, hρR⟩ := exists_between (max_lt hR hq)
    have hqρ : q ∈ {x : M | lengthDistance g p x < ρ} :=
      (le_max_right _ _).trans_lt hρ
    rw [← (hsmaller ρ ((le_max_left _ _).trans_lt hρ) hρR).2] at hqρ
    obtain ⟨v, hv, hexp⟩ := hqρ
    exact ⟨v, (show tangentNorm g p v < ρ from hv).trans hρR, hexp⟩

theorem before_cut : before_cutType.{u} := by
  intro n M _ _ S g C hC F hF p R hR hinj v t ht htR
  have hmin (s : ℝ) (hs : 0 < s) (hsR : s < R) :
      s ∈ Geo0701Specs.RadialData.minimizingTimes g F p v := by
    have hnorm : tangentNorm g p (s • v.val) = s := by
      rw [SmoothMetrics.tangentNorm_smul, abs_of_pos hs, v.property, mul_one]
    have ⟨hdom, hdist⟩ := (open_ball g C hC F hF p R hR hinj).1
      (s • v.val) (hnorm.trans_lt hsR)
    have hrad := C0106.radial_identity S C F hF p v.val s
    have htime := hrad.1.mpr hdom
    exact ⟨hs.le, htime, (congrArg (lengthDistance g p) (hrad.2 htime)).symm.trans
      (hdist.trans hnorm)⟩
  obtain ⟨s, hts, hsR⟩ := exists_between htR
  have hs := ht.trans hts
  refine ⟨ht, (hmin t ht htR).2.1, ?_⟩
  apply ((ENNReal.ofReal_lt_ofReal_iff hs).mpr hts).trans_le
  exact le_sSup ⟨s, hmin s hs hsR, rfl⟩

end Geo0701.NormalDistanceBall

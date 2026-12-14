import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PointwiseInjectivity
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RegularExp
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.UnitDirections
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0206

import MathGenome.Internal.RiemannianGeometry01.Geo0701.RegularExp
import MathGenome.Internal.RiemannianGeometry01.Geo0701.UnitDirections
set_option autoImplicit false

namespace Geo0701.PointwiseInjectivity

open Set
open scoped ENNReal
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.ExponentialData P202.ExponentialJacobiData
  P202.CompleteExponentialData P202.CutTimeData P202.CutCriterionData
open P202.Geometry
open Geo0701Specs.InjectivityRadius
open Specs.Geo0701.RegularExp Specs.Geo0701.PointwiseInjectivity

universe u

theorem diffeo_ball_iff_le_cut_time_conditional (hregular : diffeoBallIff.{u}) :
    diffeoBallIffLeCutTime.{u} := by
  intro n M _ _ S g hn hc C hC F hF p r hr
  obtain ⟨R, hR, _⟩ := CurvatureAlgebra.tensor_exists_unique C
  rw [hregular S g C F hC hF p r hr]
  constructor
  · intro hball v
    by_contra! hcut
    have hfin : cutTime g F p v ≠ ⊤ := ne_top_of_lt hcut
    have ht := ((C0210Fixed.minimizing_interval S g hn hc C hC F hF p v).2.2.2.2.1 hfin).2.1
    let t := (cutTime g F p v).toReal
    have htr : t < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp
      ((ENNReal.ofReal_toReal hfin).symm ▸ hcut)
    let w := t • v.val
    have hw : w ∈ fiberBall g p r := by
      change tangentNorm g p (t • v.val) < r
      rwa [SmoothMetrics.tangentNorm_smul, v.property, mul_one, abs_of_pos ht]
    obtain ⟨hmin, hcases⟩ := C0210Fixed.finite_cut S g hn hc C hC R hR F hF p v hfin
    rcases hcases with ⟨hmem, hconj⟩ | ⟨z, hzw, hz⟩
    · exact (C0206.conjugacyIffSingular S g C hC R hR F hF p v.val t ht hmem).mp hconj
        (hball.2.2 w hw)
    · have hzball : z ∈ fiberBall g p r := by
        change tangentNorm g p z < r
        rw [hz.2, ← hmin.2]
        exact hw
      exact hzw (hball.2.1 hzball hw (hz.1.trans hmin.1.symm))
  · intro hcut
    have hfull := HopfRinow.full_exponential_of_geodesicallyComplete C
      ((HopfRinow.hopf_rinow S g C hC).1.mp hc) F hF p
    have hzero : MinimizingInitialVector g F p (fiberExponential F p 0) 0 := by
      refine ⟨rfl, ?_⟩
      rw [(ExponentialNormalCoordinates.zero_section_at C F hF p).2,
        SmoothMetrics.tangentNorm_zero, CompleteExponentialMinimizers.lengthDistance_self]
    have hzero_regular : Function.Bijective (fiberDifferential S F p 0) := by
      obtain ⟨E, hE⟩ := ExponentialNormalCoordinates.orthonormal_coordinates_exist g p
      obtain ⟨ρ, c, hchart⟩ :=
        ExponentialNormalCoordinates.normal_chart_exists_at C F hF g p E hE
      have hb := (hregular S g C F hC hF p ρ hchart.1).mp ⟨E, c, hE, hchart⟩
      exact hb.2.2 0 (by simpa only [fiberBall, mem_ofPred_eq, SmoothMetrics.tangentNorm_zero]
        using hchart.1)
    have hinterior (w : TangentSpace S p) (hw : w ∈ fiberBall g p r) (hw0 : w ≠ 0) :
        MinimizingInitialVector g F p (fiberExponential F p w) w ∧
        (∀ z, MinimizingInitialVector g F p (fiberExponential F p w) z → z = w) ∧
        Function.Bijective (fiberDifferential S F p w) := by
      let t := tangentNorm g p w
      have ht : 0 < t := lt_of_le_of_ne (SmoothMetrics.tangentNorm_nonneg g p w)
        (fun h => hw0 ((SmoothMetrics.tangentNorm_eq_zero_iff g p w).mp h.symm))
      let v := CutPolarDomain.normalizedDirection g p w ht
      have hv : t • v.val = w := CutPolarDomain.norm_smul_normalizedDirection g p w ht
      have hlt : ENNReal.ofReal t < cutTime g F p v :=
        ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hw).trans_le (hcut v)
      obtain ⟨hm, hu, hmem, hnc⟩ := C0210Fixed.interior S g hn hc C hC R hR F hF p v t ht hlt
      have hbij := not_not.mp ((C0206.conjugacyIffSingular S g C hC R hR F hF
        p v.val t ht hmem).not.mp hnc)
      rw [← hv]
      exact ⟨hm, hu, hbij⟩
    have hmin (w : TangentSpace S p) (hw : w ∈ fiberBall g p r) :
        MinimizingInitialVector g F p (fiberExponential F p w) w := by
      by_cases h : w = 0
      · simpa only [h] using hzero
      · exact (hinterior w hw h).1
    refine ⟨fun w _ => hfull w, ?_, ?_⟩
    · intro w hw z hz heq
      by_cases hw0 : w = 0
      · subst w
        have hzmin := hmin z hz
        rw [← heq, (ExponentialNormalCoordinates.zero_section_at C F hF p).2] at hzmin
        have hnorm := hzmin.2.trans (CompleteExponentialMinimizers.lengthDistance_self g p)
        exact ((SmoothMetrics.tangentNorm_eq_zero_iff g p z).mp hnorm).symm
      · have hzmin := hmin z hz
        rw [← heq] at hzmin
        exact ((hinterior w hw hw0).2.1 z hzmin).symm
    · intro w hw
      by_cases h : w = 0
      · subst w
        exact hzero_regular
      · exact (hinterior w hw h).2.2

theorem inj_at_minimum_conditional (hregular : diffeoBallIff.{u})
    (hnonempty : Geo0701Specs.UnitDirections.nonemptyType.{u})
    (hcompact : Geo0701Specs.UnitDirections.compactType.{u}) :
    injAtMinimum.{u} := by
  intro n M _ _ S g hn hc C hC F hF p
  obtain ⟨R, hR, _⟩ := CurvatureAlgebra.tensor_exists_unique C
  obtain ⟨E, _⟩ := ExponentialNormalCoordinates.orthonormal_coordinates_exist g p
  let := Geo0701Specs.UnitTangent.unitDirectionTopologyValue g p E
  let : Nonempty (UnitDirection g p) := hnonempty hn g p
  let : CompactSpace (UnitDirection g p) := hcompact g p E
  have hcont : Continuous (cutTime g F p) :=
    C0210Fixed.cut_time_continuous S g hn hc C hC R hR F hF p E
  obtain ⟨v, _, hvmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hv (w : UnitDirection g p) := hvmin (mem_univ w)
  have hpos := (C0210Fixed.minimizing_interval S g hn hc C hC F hF p v).2.1
  have hball := diffeo_ball_iff_le_cut_time_conditional hregular S g hn hc C hC F hF p
  have heq : injAtValue g F p = cutTime g F p v := by
    change sSup (ENNReal.ofReal '' {r : ℝ | 0 < r ∧ DiffeoBallValue g F p r}) = _
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨r, ⟨hr, hrball⟩, rfl⟩
      exact (hball r hr).mp hrball v
    · by_contra! hlt
      obtain ⟨r, _, hr₁, hr₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
      have hr := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr₁)
      have hrball := (hball r hr).mpr (fun w => hr₂.le.trans (hv w))
      have hle : ENNReal.ofReal r ≤ injAtValue g F p := by
        change ENNReal.ofReal r ≤ sSup (ENNReal.ofReal '' {s : ℝ | 0 < s ∧ DiffeoBallValue g F p s})
        exact le_sSup ⟨r, ⟨hr, hrball⟩, rfl⟩
      exact (not_lt_of_ge hle) hr₁
  exact ⟨heq.symm ▸ hpos, v, heq, hv⟩

theorem diffeo_ball_at_inj_at_conditional (hregular : diffeoBallIff.{u})
    (hnonempty : Geo0701Specs.UnitDirections.nonemptyType.{u})
    (hcompact : Geo0701Specs.UnitDirections.compactType.{u}) :
    diffeoBallAtInjAt.{u} := by
  intro n M _ _ S g hn hc C hC F hF p hfin
  obtain ⟨hpos, v, heq, hv⟩ :=
    inj_at_minimum_conditional hregular hnonempty hcompact S g hn hc C hC F hF p
  apply (diffeo_ball_iff_le_cut_time_conditional hregular S g hn hc C hC F hF p _
    (ENNReal.toReal_pos hpos.ne' hfin)).mpr
  intro w
  rw [ENNReal.ofReal_toReal hfin, heq]
  exact hv w

end Geo0701.PointwiseInjectivity

universe v8_closure_cddf51e351d5fcf6_u0
theorem _root_.«Geo0701».«PointwiseInjectivity».«diffeo_ball_at_inj_at» : _root_.«Specs».«Geo0701».«PointwiseInjectivity».«diffeoBallAtInjAt».{v8_closure_cddf51e351d5fcf6_u0} :=
  @_root_.«Geo0701».«PointwiseInjectivity».«diffeo_ball_at_inj_at_conditional».{v8_closure_cddf51e351d5fcf6_u0} (@_root_.«Geo0701».«RegularExp».«diffeo_ball_iff».{v8_closure_cddf51e351d5fcf6_u0}) (@_root_.«Geo0701».«unitDirection_nonempty».{v8_closure_cddf51e351d5fcf6_u0}) (@_root_.«Geo0701».«unitDirection_compact».{v8_closure_cddf51e351d5fcf6_u0})
theorem _root_.«Geo0701».«PointwiseInjectivity».«diffeo_ball_iff_le_cut_time» : _root_.«Specs».«Geo0701».«PointwiseInjectivity».«diffeoBallIffLeCutTime».{v8_closure_cddf51e351d5fcf6_u0} :=
  @_root_.«Geo0701».«PointwiseInjectivity».«diffeo_ball_iff_le_cut_time_conditional».{v8_closure_cddf51e351d5fcf6_u0} (@_root_.«Geo0701».«RegularExp».«diffeo_ball_iff».{v8_closure_cddf51e351d5fcf6_u0})
theorem _root_.«Geo0701».«PointwiseInjectivity».«inj_at_minimum» : _root_.«Specs».«Geo0701».«PointwiseInjectivity».«injAtMinimum».{v8_closure_cddf51e351d5fcf6_u0} :=
  @_root_.«Geo0701».«PointwiseInjectivity».«inj_at_minimum_conditional».{v8_closure_cddf51e351d5fcf6_u0} (@_root_.«Geo0701».«RegularExp».«diffeo_ball_iff».{v8_closure_cddf51e351d5fcf6_u0}) (@_root_.«Geo0701».«unitDirection_nonempty».{v8_closure_cddf51e351d5fcf6_u0}) (@_root_.«Geo0701».«unitDirection_compact».{v8_closure_cddf51e351d5fcf6_u0})

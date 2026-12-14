import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.JointCutContinuity
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.UnitDirections
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MovingMinimizers
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0206

import MathGenome.Internal.RiemannianGeometry01.Geo0701.MovingMinimizers
import MathGenome.Internal.RiemannianGeometry01.Geo0701.UnitDirections
set_option autoImplicit false

namespace Geo0701

open Set Filter
open scoped ENNReal Topology
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CompletenessData P202.CompleteExponentialData P202.ConvexNormalData
  P202.CutTimeData P202.CutCriterionData P202.ExponentialData P202.ExponentialJacobiData
open P202.Geometry
open Geo0701Specs.UnitTangent Geo0701Specs.JointCutContinuity
open Specs.Geo0701.EndpointInverse

universe u

theorem jointCut_pos_conditional : positiveType.{u} := by
  intro n M _ _ S g hn hc C hC F hF w
  exact (C0210Fixed.minimizing_interval S g hn hc C hC F hF w.val.1
    ⟨w.val.2, w.property⟩).2.1

theorem jointCut_continuous_conditional
    (hscale : Geo0701Specs.UnitDirections.scalingContinuousType.{u})
    (hinverse : Geo0701Specs.MovingMinimizers.localMinimizingInverseType.{u}) :
    continuousType.{u} := by
  intro n M _ _ S g hn hc C hC F hF
  let := unitTangentTopologyValue g
  obtain ⟨R, hR, _⟩ := CurvatureAlgebra.tensor_exists_unique C
  let dir (w : unitTangentValue g) : UnitDirection g w.val.1 := ⟨w.val.2, w.property⟩
  have hInterval (w : unitTangentValue g) (r : ℝ) :=
    (C0210Fixed.minimizing_interval S g hn hc C hC F hF w.val.1 (dir w)).2.2.2.1 r
  have hfull (p : M) : FullExponentialAt F p :=
    HopfRinow.full_exponential_of_geodesicallyComplete C
      ((HopfRinow.hopf_rinow S g C hC).1.mp hc) F hF p
  have hScale (r : ℝ) : Continuous (scaleUnitTangentValue g r) :=
    (hscale g).comp (continuous_const.prodMk continuous_id)
  have hEndpoint : Continuous (endpointMap S F) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (SmoothManifolds.TangentBundle.projection_smooth S (tangentStructure S) z).1.prodMk
      (ExponentialNormalCoordinates.exponential_smooth C F hF z (hfull z.1 z.2)).1
  let pair (r : ℝ) (w : unitTangentValue g) := endpointMap S F (scaleUnitTangentValue g r w)
  have hPair (r : ℝ) : Continuous (pair r) := hEndpoint.comp (hScale r)
  have hNorm (w : unitTangentValue g) (r : ℝ) (hr : 0 ≤ r) :
      tangentNorm g w.val.1 (r • w.val.2) = r := by
    rw [SmoothMetrics.tangentNorm_smul, w.property, mul_one, abs_of_nonneg hr]
  -- A regular minimizing phase stays on the local inverse branch.
  have lower (w : unitTangentValue g) (r : ℝ) (hr : 0 < r)
      (hlt : ENNReal.ofReal r < jointCutValue g F w) :
      ∀ᶠ z in 𝓝 w, ENNReal.ofReal r < jointCutValue g F z := by
    obtain ⟨hmin, huniq, ht, hnot⟩ :=
      C0210Fixed.interior S g hn hc C hC R hR F hF w.val.1 (dir w) r hr hlt
    have hreg : Function.Bijective (fiberDifferential S F w.val.1 (r • w.val.2)) := by
      by_contra hsing
      exact hnot ((C0206.conjugacyIffSingular S g C hC R hR F hF
        w.val.1 w.val.2 r hr ht).mpr hsing)
    have hne : w.val.1 ≠ (pair r w).2 := by
      intro heq
      have hd := hmin.2
      change tangentNorm g w.val.1 (r • w.val.2) =
        lengthDistance g w.val.1 (pair r w).2 at hd
      rw [← heq, CompleteExponentialMinimizers.lengthDistance_self, hNorm w r hr.le] at hd
      exact hr.ne' hd
    obtain ⟨h, U, hw, hinv, hU, hwU, _, hminU⟩ :=
      hinverse S g C F hC hF hc w.val.1 (pair r w).2 (r • w.val.2) hne hmin huniq hreg
    have hSource : ∀ᶠ z in 𝓝 w, scaleUnitTangentValue g r z ∈ h.source :=
      (hScale r).continuousAt (h.open_source.mem_nhds hw)
    have hTarget : ∀ᶠ z in 𝓝 w, pair r z ∈ U :=
      (hPair r).continuousAt (hU.mem_nhds hwU)
    filter_upwards [hSource, hTarget] with z hz hzU
    have hbranch : h.symm (pair r z) = scaleUnitTangentValue g r z :=
      (congrArg h.symm (hinv.2.1 hz)).symm.trans (h.left_inv hz)
    have hm := hminU (pair r z) hzU
    have hminz : MinimizingInitialVector g F z.val.1 (pair r z).2 (r • z.val.2) :=
      (hm _).mpr hbranch.symm
    have hrMem : r ∈ minimizingTimes g F z.val.1 (dir z) :=
      ⟨hr.le, hminz.2.symm.trans (hNorm z r hr.le)⟩
    have hle := ((hInterval z r).mp hrMem).2
    refine lt_of_le_of_ne hle ?_
    intro heq
    change ENNReal.ofReal r = cutTime g F z.val.1 (dir z) at heq
    have hfin : cutTime g F z.val.1 (dir z) ≠ ⊤ := heq ▸ ENNReal.ofReal_ne_top
    have htReal : (cutTime g F z.val.1 (dir z)).toReal = r := by
      rw [← heq, ENNReal.toReal_ofReal hr.le]
    -- The finite cut criterion excludes equality for this regular, unique minimizer.
    have hcut := (C0210Fixed.finite_cut S g hn hc C hC R hR F hF z.val.1 (dir z) hfin).2
    dsimp only [cutPoint] at hcut
    rw [htReal] at hcut
    rcases hcut with ⟨ht', hconj⟩ | ⟨v, hv, hvmin⟩
    · exact ((C0206.conjugacyIffSingular S g C hC R hR F hF
        z.val.1 z.val.2 r hr ht').mp hconj) (hinv.2.2.2.2.1 _ hz)
    · have hvEq := (hm v).mp hvmin
      have hphase := hvEq.trans hbranch
      cases hphase
      exact hv rfl
  -- The strict distance inequality persists at a radius beyond the cut time.
  have upper (w : unitTangentValue g) (r : ℝ) (hr : 0 < r)
      (hlt : jointCutValue g F w < ENNReal.ofReal r) :
      ∀ᶠ z in 𝓝 w, jointCutValue g F z < ENNReal.ofReal r := by
    let d (z : unitTangentValue g) := lengthDistance g (pair r z).1 (pair r z).2
    have hdc : Continuous d :=
      (CompleteExponentialMinimizers.lengthDistance_continuous g).comp (hPair r)
    have hle : d w ≤ r :=
      (CompleteExponentialMinimizers.distance_exponential_le_norm g C hC F hF w.val.1
        (hfull w.val.1) (r • w.val.2)).trans (hNorm w r hr.le).le
    have hlt' : d w < r := lt_of_le_of_ne hle fun heq =>
      hlt.not_ge ((hInterval w r).mp ⟨hr.le, heq⟩).2
    have hev : ∀ᶠ z in 𝓝 w, d z < r :=
      hdc.continuousAt (gt_mem_nhds hlt')
    filter_upwards [hev] with z hz
    exact lt_of_not_ge fun hge =>
      hz.ne ((hInterval z r).mpr ⟨hr.le, hge⟩).2
  -- A threshold strictly between the two extended values is finite and positive.
  apply continuous_iff_continuousAt.mpr
  intro w
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    have hbfin := (hb.trans_le le_top).ne
    have hreal := ENNReal.ofReal_toReal hbfin
    have hr := ENNReal.toReal_pos (bot_le.trans_lt hab).ne' hbfin
    exact (lower w b.toReal hr (by simpa only [hreal] using hb)).mono fun z hz =>
      hab.trans (hreal ▸ hz)
  · intro a ha
    obtain ⟨b, hb, hba⟩ := exists_between ha
    have hbfin := (hba.trans_le le_top).ne
    have hreal := ENNReal.ofReal_toReal hbfin
    have hr := ENNReal.toReal_pos (bot_le.trans_lt hb).ne' hbfin
    exact (upper w b.toReal hr (by simpa only [hreal] using hb)).mono fun z hz =>
      (hreal ▸ hz).trans hba

end Geo0701

universe v8_closure_0901e48bc8adcecf_u0
theorem _root_.«Geo0701».«jointCut_continuous» : _root_.«Geo0701Specs».«JointCutContinuity».«continuousType».{v8_closure_0901e48bc8adcecf_u0} :=
  @_root_.«Geo0701».«jointCut_continuous_conditional».{v8_closure_0901e48bc8adcecf_u0} (@_root_.«Geo0701».«scaleUnitTangent_continuous».{v8_closure_0901e48bc8adcecf_u0}) (@_root_.«Geo0701».«MovingMinimizers».«localMinimizingInverse».{v8_closure_0901e48bc8adcecf_u0})
theorem _root_.«Geo0701».«jointCut_pos» : _root_.«Geo0701Specs».«JointCutContinuity».«positiveType».{v8_closure_0901e48bc8adcecf_u0} :=
  @_root_.«Geo0701».«jointCut_pos_conditional».{v8_closure_0901e48bc8adcecf_u0}

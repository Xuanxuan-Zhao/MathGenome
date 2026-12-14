import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FullRegularBall
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeDensity

set_option autoImplicit false

namespace Geo0701.FullRegularBall

open Set Filter MeasureTheory
open scoped ENNReal
open SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.ExponentialJacobiData P202.MetricData P202.CutTimeData P202.CutPolarData P202.PolarVolumeData
open P202.Geometry
open Specs.Geo0701.FullRegularBall

universe u

theorem sphere_measure_pos : sphere_measure_posType.{u} := by
  intro n M _ S g hn p U hU hUne
  let E := selectedCoordinates S p
  let N : Euclidean n → ℝ := fun x => tangentNorm g p (E.symm x)
  let normalize : Euclidean n → Euclidean n := fun x => (N x)⁻¹ • x
  have hN : Continuous N := (CutCriterion.fiber_norm_compact_coordinates g p E).1
  obtain ⟨V, hV, hpre⟩ :=
    (PolarVolumeDensity.sphere_coordinates_embedding g p E).toIsEmbedding.isInducing.isOpen_iff.mp hU
  have hcone :
      unitCone g p E U = {x | 0 < N x} ∩ ({x | N x < 1} ∩ normalize ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨r, hr, v, hv, rfl⟩
      have hnorm : N (r • E v.val) = r := by
        simp only [N, map_smul, E.symm_apply_apply, SmoothMetrics.tangentNorm_smul,
          v.property, mul_one, abs_of_pos hr.1]
      refine ⟨by simpa only [mem_ofPred_eq, hnorm] using hr.1,
        by simpa only [mem_ofPred_eq, hnorm] using hr.2, ?_⟩
      change (N (r • E v.val))⁻¹ • (r • E v.val) ∈ V
      rw [hnorm, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
      change v ∈ (fun w : UnitDirection g p => E w.val) ⁻¹' V
      rwa [hpre]
    · rintro ⟨hx0, hx1, hxV⟩
      let v := CutPolarDomain.normalizedDirection g p (E.symm x) hx0
      refine ⟨N x, ⟨hx0, hx1⟩, v, ?_, ?_⟩
      · rw [← hpre]
        change E v.val ∈ V
        have hv : E v.val = normalize x := by
          simp only [v, CutPolarDomain.normalizedDirection, map_smul, E.apply_symm_apply,
            normalize, N]
        rwa [hv]
      · rw [← map_smul]
        simpa only [E.apply_symm_apply] using
          congrArg E (CutPolarDomain.norm_smul_normalizedDirection g p (E.symm x) hx0).symm
  have hconeOpen : IsOpen (unitCone g p E U) := by
    rw [hcone]
    have hposOpen : IsOpen {x | 0 < N x} := isOpen_lt continuous_const hN
    refine isOpen_iff_mem_nhds.mpr fun x hx => inter_mem (hposOpen.mem_nhds hx.1)
      (inter_mem ((isOpen_lt hN continuous_const).mem_nhds hx.2.1) ?_)
    have hc : ContinuousAt normalize x :=
      (hN.continuousAt.inv₀ (ne_of_gt hx.1)).smul continuousAt_id
    exact hc (hV.mem_nhds hx.2.2)
  obtain ⟨v, hv⟩ := hUne
  have hconeNe : (unitCone g p E U).Nonempty :=
    ⟨(1 / 2 : ℝ) • E v.val, 1 / 2, by norm_num, v, hv, rfl⟩
  rw [(PolarVolumeDensity.sphere_measure S g hn p).2.2 E U hU.measurableSet]
  exact CanonicallyOrderedAdd.mul_pos.mpr ⟨ENNReal.ofReal_pos.mpr
    (mul_pos (by exact_mod_cast (show 0 < n by omega)) (PolarVolumeDensity.fiberVolume_pos g p E)),
    (hconeOpen.measure_pos volume hconeNe)⟩

theorem full_regular_ball : full_regular_ballType.{u} := by
  intro n M _ _ S g hn hc C hC Rm hRm F hF p k R hR hRb ha
  have : IsFiniteMeasure (sphereMeasure g p) :=
    (PolarVolumeDensity.sphere_measure S g hn p).1
  have : Measure.IsOpenPosMeasure (sphereMeasure g p) :=
    ⟨fun U hU hUne => (sphere_measure_pos S g hn p U hU hUne).ne'⟩
  have hcutCont : Continuous (cutTime g F p) :=
    C0210Fixed.cut_time_continuous S g (by omega) hc C hC Rm hRm F hF p
      (selectedCoordinates S p)
  have hmodelPos (t : ℝ) (ht : t ∈ Ioo 0 R) :
      0 < ModelFunctions.s k t ^ (n - 1) :=
    pow_pos (ModelIdentities.s_pos ((ModelFunctions.mem_comparisonInterval k t).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hRb⟩)) _
  have hcut : ∀ v : UnitDirection g p, ENNReal.ofReal R ≤ cutTime g F p v := by
    intro v
    by_contra! hv
    have hfin : cutTime g F p v ≠ ⊤ := ne_top_of_lt hv
    have hlt : (cutTime g F p v).toReal < R := by
      simpa only [ENNReal.toReal_ofReal hR.le] using
        (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hv
    obtain ⟨t₀, ht₀c, ht₀R⟩ := exists_between hlt
    have ht₀ : 0 < t₀ := ENNReal.toReal_nonneg.trans_lt ht₀c
    let U := {w | cutTime g F p w < ENNReal.ofReal t₀}
    have hvU : v ∈ U := by
      change cutTime g F p v < ENNReal.ofReal t₀
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff ht₀).mpr ht₀c
    have hU : IsOpen U := isOpen_lt hcutCont continuous_const
    have hrect : 0 < ((volume.restrict (Ioo (0 : ℝ) R)).prod (sphereMeasure g p))
        (Ioo t₀ R ×ˢ U) := by
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_left ht₀.le)]
      exact CanonicallyOrderedAdd.mul_pos.mpr ⟨isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr ht₀R),
        (hU.measure_pos _ ⟨v, hvU⟩)⟩
    apply hrect.ne'
    apply measure_mono_null _ (ae_iff.mp ha)
    rintro ⟨t, w⟩ ⟨ht, hw⟩ heq
    have hmem : t ∈ Ioo (0 : ℝ) R := ⟨ht₀.trans ht.1, ht.2⟩
    have hout : (t, w) ∉ polarDomain g F p := fun h =>
      (not_lt_of_ge ((le_of_lt hw).trans (ENNReal.ofReal_le_ofReal ht.1.le))) h.2
    rw [truncatedDensity, indicator_of_notMem hout] at heq
    exact (hmodelPos t hmem).ne' heq.symm
  refine ⟨hcut, ?_⟩
  let B := Ioo (0 : ℝ) R ×ˢ (univ : Set (UnitDirection g p))
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_univ
  have hsub : B ⊆ polarDomain g F p := by
    rintro ⟨t, v⟩ ⟨ht, _⟩
    exact ⟨ht.1, ((ENNReal.ofReal_lt_ofReal_iff hR).mpr ht.2).trans_le (hcut v)⟩
  rw [Measure.restrict_prod_eq_prod_univ] at ha
  have ha' : radialDensity g F p =ᵐ[(volume.prod (sphereMeasure g p)).restrict B]
      (fun tv => ModelFunctions.s k tv.1 ^ (n - 1)) := by
    filter_upwards [ha, ae_restrict_mem hB.measurableSet] with tv heq htv
    rw [truncatedDensity, indicator_of_mem (hsub htv)] at heq
    exact heq
  have hrad := PolarVolumeDensity.radialDensity_continuousOn S g hn hc C hC Rm hRm F hF p
  have hmod : Continuous (fun tv : ℝ × UnitDirection g p =>
      ModelFunctions.s k tv.1 ^ (n - 1)) :=
    ((ModelIdentities.contDiff_s k).continuous.comp continuous_fst).pow _
  intro t ht v
  exact Measure.eqOn_open_of_ae_eq ha' hB (hrad.mono hsub) hmod.continuousOn
    (show (t, v) ∈ B from ⟨ht, mem_univ _⟩)

end Geo0701.FullRegularBall

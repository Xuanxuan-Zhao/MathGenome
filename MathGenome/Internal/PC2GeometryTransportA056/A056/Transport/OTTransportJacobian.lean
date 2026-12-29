import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTInverseTransport
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTResolventDerivatives
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTransportJacobian
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEuclideanArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDensityVersions
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory Set Filter
open scoped ENNReal
namespace A056.OT

theorem transportJacobian : Spec.transportJacobian := by
  intro d m μ _ _ r w S K D hr hm hw hμ hS hmap hD hfull hi hpos
  have hmass : ∀ A ⊆ D, MeasurableSet A → m A = μ (S '' A) := by
    intro A hAD hA
    have him := hA.image_of_continuousOn_injOn hS.continuous.continuousOn (hi.mono hAD)
    rw [← hmap, Measure.map_apply hS.continuous.measurable him]
    apply measure_congr
    filter_upwards [hfull] with z hz
    apply propext
    change z ∈ A ↔ S z ∈ S '' A
    refine ⟨fun ha => ⟨z, ha, rfl⟩, ?_⟩
    rintro ⟨x, hx, he⟩
    exact hi (hAD hx) hz he ▸ hx
  refine ⟨hmass, ?_⟩
  obtain ⟨v, hv, _, hwv, hvμ⟩ := density_version hw hμ
  let J := fun z => LinearMap.det (fderiv ℝ S z).toLinearMap
  let g := fun z => v (S z) * ENNReal.ofReal |J z|
  have hJ : Measurable J :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ S)
  have hg : Measurable g :=
    (hv.comp hS.continuous.measurable).mul (continuous_abs.measurable.comp hJ).ennreal_ofReal
  have he : r =ᵐ[volume.restrict D] g := by
    apply density_unique hr.restrict hg.aemeasurable
    rw [← restrict_withDensity hD, hm, ← restrict_withDensity hD]
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
      hmass _ inter_subset_right (hA.inter hD), ← hvμ,
      withDensity_apply _ ((hA.inter hD).image_of_continuousOn_injOn
        hS.continuous.continuousOn (hi.mono inter_subset_right)),
      withDensity_apply _ (hA.inter hD)]
    exact (OTEuclideanArea.changeOfVariables isOpen_univ
      hS.locallyLipschitz.locallyLipschitzOn (subset_univ _) (hA.inter hD)
      (hi.mono inter_subset_right)).2 hv
  have hac : m ≪ volume := hm ▸ withDensity_absolutelyContinuous volume r
  have hwv' : ∀ᵐ z ∂m, w (S z) = v (S z) := by
    rw [← hmap] at hwv
    exact ae_of_ae_map hS.continuous.measurable.aemeasurable hwv
  filter_upwards [hfull, hac.ae_le (ae_restrict_iff' hD |>.mp he), hwv', hac.ae_le hpos,
    (density_bounds hr hm).2, density_map_bounds hw hμ hS.continuous.measurable.aemeasurable hmap]
    with z hz hez hvz hp hrz hwz
  have eq : r z = w (S z) * ENNReal.ofReal |J z| := by
    rw [hvz]
    exact hez hz
  have hn : J z ≠ 0 := by
    intro h
    exact hrz.1.ne' (by simpa [h] using eq)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hs := (LinearMap.posSemidef_toMatrix_iff b).mpr hp.toLinearMap
  have hd := hs.posDef_iff_det_ne_zero.mpr (by rw [LinearMap.det_toMatrix]; exact hn)
  have hj : 0 < J z := by
    simpa only [LinearMap.det_toMatrix] using hd.det_pos
  rw [abs_of_pos hj] at eq
  exact ⟨hrz.1, hrz.2, hwz.1, hwz.2, hd, hj, eq⟩

/-- Specialize to the two resolvents from the same endpoint plan. -/
theorem interpolationJacobians {d : ℕ} (hd : 1 ≤ d)
    {μ ν : ProbabilityMeasure (E d)} {π : ProbabilityMeasure (E d × E d)}
    (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν)
    {w v : E d → ℝ≥0∞} (hw : AEMeasurable w volume) (ew : volume.withDensity w = μ)
    (hv : AEMeasurable v volume) (ev : volume.withDensity v = ν)
    (ho : IsOptimalPlan (fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)) μ ν π ∨
      IsOptimalPlan (powerCost 2) μ ν π)
    (t : unitInterval) (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) < 1) :
    let m : Measure (E d) := interpolationLaw π t
    ∃ (r : E d → ℝ≥0∞) (S T : E d → E d) (D : Set (E d)),
      Measurable r ∧ volume.withDensity r = m ∧
      m.map (fun z => (S z, T z)) = π ∧ MeasurableSet D ∧ (∀ᵐ z ∂m, z ∈ D) ∧
      (∀ A ⊆ D, MeasurableSet A → m A = (μ : Measure (E d)) (S '' A) ∧
        m A = (ν : Measure (E d)) (T '' A)) ∧
      ∀ᵐ z ∂m, 0 < r z ∧ r z < ∞ ∧ 0 < w (S z) ∧ w (S z) < ∞ ∧
        0 < v (T z) ∧ v (T z) < ∞ ∧
        let L := (fderiv ℝ S z).toLinearMap
        let M := (fderiv ℝ T z).toLinearMap
        let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (L.toMatrix b b).PosDef ∧ (M.toMatrix b b).PosDef ∧
        r z = w (S z) * ENNReal.ofReal (LinearMap.det L) ∧
        r z = v (T z) * ENNReal.ofReal (LinearMap.det M) := by
  intro m
  have ha : (μ : Measure (E d)) ≪ volume := ew ▸ withDensity_absolutelyContinuous volume w
  have hb : (ν : Measure (E d)) ≪ volume := ev ▸ withDensity_absolutelyContinuous volume v
  obtain ⟨hac, u, S, T, _, _, _, hl, _, _, gs, gt, ls, lt, hj, ms, mt,
    F, R, D, _, _, _, _, _, hD, hf, _, _, _, hi, hi', _⟩ :=
    inverseTransport hd hμ hν ha hb ho t ht ht'
  obtain ⟨r, hr, er, _⟩ := density_exists hac
  have hder := OTPotential.resolventDerivatives ht ht' (u := u) hl gs gt ls lt
  obtain ⟨as', es⟩ := transportJacobian hr.aemeasurable er hw ew ls ms hD hf hi
    (hder.mono fun _ h => h.2.2.1)
  obtain ⟨at', et⟩ := transportJacobian hr.aemeasurable er hv ev lt mt hD hf hi'
    (hder.mono fun _ h => h.2.2.2.1)
  refine ⟨r, S, T, D, hr, er, hj, hD, hf, fun A h hA => ⟨as' A h hA, at' A h hA⟩, ?_⟩
  filter_upwards [es, et] with z hs ht₁
  obtain ⟨a, b, c, e, p, _, i⟩ := hs
  obtain ⟨_, _, f, g, q, _, j⟩ := ht₁
  exact ⟨a, b, c, e, f, g, p, q, i, j⟩

end A056.OT

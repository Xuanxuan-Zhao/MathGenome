import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Weak
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Smooth
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcEnergy
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcPass
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.NormalizedCompactness
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open DiskSpec CoefficientSpec QcSpec SmoothSpec QcEnergySpec
  NormalizedCompactnessSpec WeakSpec
open private sphere_chart_quasiMeasurePreserving sphereCoefficientIn_eq norm_coefficientPhase_le
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcPass
open private chart_domain_open smooth_hasW12Derivatives
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Smooth
open private inverse_chart_derivative realLinear_det complexLinearPart complexAntilinearPart
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcEnergy

private theorem finiteEmbedding : MeasurableEmbedding DiskSpec.sphereFinite :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding

private theorem ae_sphericalArea_of_ae_finite {P : S → Prop}
    (h : ∀ᵐ z ∂DiskSpec.planeArea, P (DiskSpec.sphereFinite z)) :
    ∀ᵐ x ∂DiskSpec.sphericalArea, P x := by
  apply finiteEmbedding.ae_map_iff.2
  exact (withDensity_absolutelyContinuous _ _).ae_le h

private theorem finite_sphericalArea : IsFiniteMeasure DiskSpec.sphericalArea := by
  have h : Integrable (fun z : ℂ => DiskSpec.sphericalDensity z ^ 2) DiskSpec.planeArea := by
    have hi := integrable_rpow_neg_one_add_norm_sq
      (μ := (volume : Measure ℂ)) (r := 4) (by rw [Complex.finrank_real_complex]; norm_num)
    have he : (fun z : ℂ => DiskSpec.sphericalDensity z ^ 2) =
        (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2)) := by
      funext z
      rw [show -(4 : ℝ) / 2 = (-2 : ℤ) by norm_num, Real.rpow_intCast]
      simp [DiskSpec.sphericalDensity, inv_pow]
    rw [he]
    exact hi
  have hlt : (∫⁻ z, ENNReal.ofReal (DiskSpec.sphericalDensity z ^ 2) ∂DiskSpec.planeArea) < ⊤ := by
    rw [← lintegral_enorm_of_nonneg (fun z => sq_nonneg (DiskSpec.sphericalDensity z))]
    exact (hasFiniteIntegral_iff_enorm.mp h.2)
  let inst := isFiniteMeasure_withDensity hlt.ne
  unfold DiskSpec.sphericalArea
  exact Measure.isFiniteMeasure_map _ _

private theorem nonnegative_coefficient_bound {β : S → ℂ} {k : ℝ}
    (hb : ∀ᵐ x ∂DiskSpec.sphericalArea, ‖β x‖ ≤ k) : 0 ≤ k := by
  have h : ∀ᵐ z ∂(volume : Measure ℂ), ‖β (DiskSpec.sphereFinite z)‖ ≤ k :=
    (sphere_chart_quasiMeasurePreserving .finite).ae hb
  obtain ⟨z, hz⟩ := h.exists
  exact (norm_nonneg _).trans hz

theorem smooth_coefficient_approximation : smooth_coefficient_approximation_type := by
  intro β k hb _
  have hk := nonnegative_coefficient_bound hb
  have hchart := sphere_chart_quasiMeasurePreserving SphereCoordinate.finite
  have hfinite : ∀ᵐ z ∂DiskSpec.planeArea, ‖β (DiskSpec.sphereFinite z)‖ ≤ k :=
    hchart.ae hb
  have hm : Measurable (fun z => β (DiskSpec.sphereFinite z)) :=
    β.measurable.comp finiteEmbedding.measurable
  obtain ⟨b, hs, ha⟩ := Mollify.approximates_bounded_coefficient hm.aestronglyMeasurable hk hfinite
  have hsph : ∀ᵐ x ∂DiskSpec.sphericalArea,
      Tendsto (fun j => OnePoint.elim x 0 (b j)) atTop (𝓝 (β x)) := by
    apply ae_sphericalArea_of_ae_finite
    exact ha
  refine ⟨b, hs, hsph, fun c => ?_⟩
  filter_upwards [(sphere_chart_quasiMeasurePreserving c).ae hsph] with z hz
  simpa only [sphereCoefficientIn_eq] using hz.mul_const _

private theorem measurable_coefficient_extension {b : ℂ → ℂ} (hb : Measurable b) :
    Measurable (fun x : S => OnePoint.elim x 0 b) := by
  have he := finiteEmbedding.measurable_extend hb (measurable_const (a := (0 : ℂ)))
  convert he using 1
  funext x
  induction x using OnePoint.rec with
  | infty =>
    symm
    apply Function.extend_apply'
    exact OnePoint.infty_notMem_range_coe
  | coe z =>
    symm
    exact finiteEmbedding.injective.extend_apply b (fun _ => 0) z

private def liftedCoefficient (b : ℂ → ℂ) (hb : Measurable b) :
    SphereCoefficient univ :=
  AEEqFun.mk (fun x => OnePoint.elim x 0 b)
    (measurable_coefficient_extension hb).aestronglyMeasurable

private theorem liftedCoefficient_ae (b : ℂ → ℂ) (hb : Measurable b) :
    (liftedCoefficient b hb : S → ℂ) =ᵐ[DiskSpec.sphericalArea] fun x => OnePoint.elim x 0 b := by
  have h := AEEqFun.coeFn_mk (μ := DiskSpec.sphericalArea.restrict univ)
    (fun x => OnePoint.elim x 0 b) (measurable_coefficient_extension hb).aestronglyMeasurable
  exact h.filter_mono (le_of_eq (congrArg ae Measure.restrict_univ).symm)

private theorem lifted_coefficient_bound {b : ℂ → ℂ} (hm : Measurable b)
    {k : ℝ} (hk : 0 ≤ k) (hb : ∀ z, ‖b z‖ ≤ k) :
    ∀ᵐ x ∂DiskSpec.sphericalArea, ‖liftedCoefficient b hm x‖ ≤ k := by
  filter_upwards [liftedCoefficient_ae b hm] with x hx
  rw [hx]
  induction x using OnePoint.rec with
  | infty => simpa using hk
  | coe z => exact hb z

private theorem smooth_weak_equation {b : ℂ → ℂ} (hm : Measurable b) {F : S → S}
    (hF : SmoothSpec.SmoothSphereBeltrami b F) :
    SphereWeakBeltrami univ (liftedCoefficient b hm) F := by
  refine ⟨isOpen_univ, hF.1.1.continuousOn, fun c d => ?_⟩
  obtain ⟨dx, dy, hxy, he⟩ := smoothSphereBeltrami_planeWeak hF c d
  refine ⟨dx, dy, hxy, ?_⟩
  have ha := (sphere_chart_quasiMeasurePreserving c).ae (liftedCoefficient_ae b hm)
  filter_upwards [he, ha.filter_mono ae_restrict_le] with z hz heq
  simpa only [sphereCoefficientIn_eq, heq] using hz

private theorem smooth_sphere_energy_witness {F : S → S} (hF : SmoothSpec.SphereSmooth F) :
    HasSphereDirichletEnergy F (sphericalDirichletEnergy F) :=
  ⟨hF.1, _, _, fun c d => smooth_hasW12Derivatives (chart_domain_open hF.1 c d)
    (hF.2 c d), rfl⟩

private theorem standard_chart_mem {F : S → S} {c d : SphereCoordinate} {x : S}
    (hc : x ∈ (sphereCoordinate c).source) (hd : F x ∈ (sphereCoordinate d).source) :
    sphereCoordinate c x ∈ sphereMapCoordinateDomain univ F c d := by
  refine ⟨⟨(sphereCoordinate c).map_source hc, mem_univ _⟩, ?_⟩
  change F ((sphereCoordinate c).symm (sphereCoordinate c x)) ∈ (sphereCoordinate d).source
  rwa [(sphereCoordinate c).left_inv hc]

private theorem smooth_in_charts {F : S → S} (hF : SmoothSpec.SphereSmooth F) :
    SmoothInSphereCharts F := by
  intro c d x hc hd
  exact (hF.2 c d).contDiffAt ((chart_domain_open hF.1 c d).mem_nhds (standard_chart_mem (F := F) hc hd))

private theorem smooth_beltrami_bound {b : ℂ → ℂ} {F : S → S} {k : ℝ}
    (hF : SmoothSpec.SmoothSphereBeltrami b F) (hk : 0 ≤ k) (hb : ∀ z, ‖b z‖ ≤ k) :
    BeltramiBound k F := by
  intro c d x hc hd
  rw [hF.2 c d _ (standard_chart_mem (F := F) hc hd), norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [sphereCoefficientIn_eq, norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (norm_coefficientPhase_le _ _)).trans
  generalize (sphereCoordinate c).symm (sphereCoordinate c x) = y
  induction y using OnePoint.rec with
  | infty => simpa using hk
  | coe z => exact hb z

private theorem positive_smooth_jacobian {F : S ≃ₜ S} {k : ℝ}
    (hF : SmoothInSphereCharts F) (hG : SmoothInSphereCharts F.symm)
    (hk' : k < 1) (hb : BeltramiBound k F) :
    PositiveInSphereCharts F := by
  intro c d x hc hd
  let L := fderiv ℝ (sphereMapIn F c d) (sphereCoordinate c x)
  have hcomp := inverse_chart_derivative F hF hG c d x hc hd
  have hdet :
      (fderiv ℝ (sphereMapIn F.symm d c) (sphereCoordinate d (F x))).det * L.det = 1 := by
    simpa [L, ContinuousLinearMap.det, LinearMap.det_comp] using
      congrArg ContinuousLinearMap.det hcomp
  have hn : L.det ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hdet
    exact zero_ne_one hdet
  have hle := hb c d x hc hd
  change ‖complexAntilinearPart L‖ ≤ k * ‖complexLinearPart L‖ at hle
  have hnorm := (mul_le_of_le_one_left (norm_nonneg (complexLinearPart L)) hk'.le)
  have hsq := pow_le_pow_left₀ (norm_nonneg (complexAntilinearPart L)) (hle.trans hnorm) 2
  change 0 < L.det
  exact lt_of_le_of_ne (by rw [realLinear_det]; exact sub_nonneg.mpr hsq) hn.symm

private theorem SmoothCoefficientApproximation.subsequence
    {k : ℝ} {β : SphereCoefficient univ} {b : ℕ → ℂ → ℂ}
    (h : SmoothCoefficientApproximation k β b) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    SmoothCoefficientApproximation k β (fun j => b (σ j)) :=
  ⟨fun n => h.1 (σ n), h.2.1.mono (fun _ hx => hx.comp hσ.tendsto_atTop),
    fun c => (h.2.2 c).mono (fun _ hz => hz.comp hσ.tendsto_atTop)⟩

theorem weak_normalized_solution : weak_normalized_solution_type := by
  intro k hk' p q hp hq
  classical
  by_cases hk : 0 ≤ k
  · let inst := finite_sphericalArea
    let E := ENNReal.ofReal ((1 + k) / (1 - k) + 1) * DiskSpec.sphericalArea univ
    have hE : E < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    obtain ⟨R, M, hR, hM, hosc⟩ :=
      normalizedEnergyOscillation p q hp hq E.toReal ENNReal.toReal_nonneg
    have hC : ENNReal.ofReal E.toReal = E := ENNReal.ofReal_toReal hE.ne
    refine ⟨R, M, hR, hM, ?_⟩
    intro β hb
    obtain ⟨b, ha⟩ := smooth_coefficient_approximation β k hb hk'
    have hs (j : ℕ) : ∃ F : S ≃ₜ S, NormalizedOnTriples p q F ∧
        SmoothSpec.SmoothSphereBeltrami (b j) F ∧ SmoothSpec.SphereSmooth F.symm ∧
        OrientationSpec.OrientationPreserving F := by
      obtain ⟨G, N, _, _, _, _, _, hN, hF, hG, hO⟩ :=
        smooth_normalized_solution (b j) k (ha.1 j).1 (ha.1 j).2.1 (ha.1 j).2.2 hk' p q hp hq
      exact ⟨G.trans N, hN, hF, hG, hO⟩
    choose F hNorm hF hG hO using hs
    have hEnergy (j : ℕ) :
        sphericalDirichletEnergy (F j) ≤ E ∧ sphericalDirichletEnergy (F j).symm ≤ E := by
      have h₁ := smooth_in_charts (hF j).1
      have h₂ := smooth_in_charts (hG j)
      have h₃ := smooth_beltrami_bound (hF j) hk (ha.1 j).2.2
      exact (smooth_qc_energy (F j) k hk hk' h₁ h₂
        (positive_smooth_jacobian h₁ h₂ hk' h₃) h₃).2.2
    have hDisk (j : ℕ) :
        HasLogarithmicOscillation R M (F j) ∧ HasLogarithmicOscillation R M (F j).symm :=
      hosc (F j) (hNorm j) (hF j).1.2 (hG j).2
        (hC.symm ▸ (hEnergy j).1) (hC.symm ▸ (hEnergy j).2)
    obtain ⟨σ, H, hσ, hNH, hlim, hlimInv, hoscH, hoscInv⟩ :=
      (compactnessFromLogarithmicOscillation p q F R M hR hM hNorm hDisk).2.2
    have hha := SmoothCoefficientApproximation.subsequence ha hσ
    have hm (j : ℕ) := (hha.1 j).1.continuous.measurable
    let βj (j : ℕ) := liftedCoefficient (b (σ j)) (hm j)
    have hConvergence : TendstoInMeasure DiskSpec.sphericalArea
        (fun j x => βj j x) atTop (fun x => β x) := by
      refine tendstoInMeasure_of_tendsto_ae ?_ ?_
      · intro j
        exact (βj j).aestronglyMeasurable.mono_measure (by rw [Measure.restrict_univ])
      · have heq : ∀ᵐ x ∂DiskSpec.sphericalArea, ∀ j,
            βj j x = OnePoint.elim x 0 (b (σ j)) :=
          ae_all_iff.2 (fun j => liftedCoefficient_ae _ (hm j))
        filter_upwards [heq, hha.2.1] with x hx hlim
        simpa only [hx] using hlim
    obtain ⟨hEq, hEH⟩ := QcPass.sphere_weak_limit
      (fun j => F (σ j)) H (fun j => sphericalDirichletEnergy (F (σ j))) E βj β k hE
      (fun j => smooth_sphere_energy_witness (hF (σ j)).1)
      (fun j => (hEnergy (σ j)).1) hlim hk'
      (fun j => lifted_coefficient_bound (hm j) hk (hha.1 j).2.2)
      hConvergence (fun j => smooth_weak_equation (hm j) (hF (σ j)))
    have hEI := QcPass.sphere_energy_limit
      (fun j => (F (σ j)).symm) H.symm (fun j => sphericalDirichletEnergy (F (σ j)).symm)
      E hE (fun j => smooth_sphere_energy_witness (hG (σ j)))
      (fun j => (hEnergy (σ j)).2) hlimInv
    have hOH := orientationPreserving_of_uniformLimit atTop (fun j => F (σ j)) H
      (Eventually.of_forall fun j => hO (σ j)) hlim
    refine ⟨fun j => b (σ j), fun j => F (σ j), H, hha, fun j => ?_,
      hlim, hlimInv, hNH, hOH, hEq, hEH, hEI, hoscH, hoscInv⟩
    exact ⟨hNorm (σ j), hO (σ j), hF (σ j), hG (σ j), (hEnergy (σ j)).1,
      (hEnergy (σ j)).2, (hDisk (σ j)).1, (hDisk (σ j)).2⟩
  · refine ⟨1, 0, zero_lt_one, le_rfl, fun β hb => ?_⟩
    exact False.elim (hk (nonnegative_coefficient_bound hb))

end YeChenII

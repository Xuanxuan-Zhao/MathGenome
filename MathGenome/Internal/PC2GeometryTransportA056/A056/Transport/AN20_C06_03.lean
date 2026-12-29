import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTActionBound
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTVelocity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTStraightDisplacement
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTTimeKernel

open MeasureTheory ProbabilityTheory Set A056.Transport Filter
open scoped ENNReal
namespace A056.OT.Dynamic
variable {n : ℕ} {a b : ℝ} {μ : Curve n a b} {K : Kernel ℝ (E n)} {v : Velocity n}

private lemma sliceNorm (h : AdmissibleVelocity μ K v) (t : ℝ) :
    rms (K t) (fun x => v (t,x)) = Real.sqrt (energy K v t).toReal := by
  unfold rms energy
  apply congrArg Real.sqrt
  apply integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
  exact ((h.2.1.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable

private lemma represent (h : Continuous (fun t => (μ t).law)) :
    ∃ K, Represents μ K := by
  obtain ⟨K,hK,he⟩ := (OTTimeKernel.extension measurableSet_Icc _ h).2
  exact ⟨K,h,hK,he⟩

theorem dynamic : Spec.dynamic := by
  intro n a b hab μ hc m hm f hf
  obtain ⟨K,hK⟩ := represent hc
  have : IsMarkovKernel K := hK.2.1
  constructor
  · constructor
    · intro ac
      obtain ⟨v,hv,_⟩ := velocity hab μ K hK hm f hf ac
      exact ⟨K,v,hv⟩
    · rintro ⟨L,w,hw⟩
      exact (actionSpeed hw hm f hf).1
  intro ac
  obtain ⟨v,hv,hu⟩ := velocity hab μ K hK hm f hf ac
  have hl := (actionSpeed hv hm f hf).2
  rw [restrict_Ioo_eq_restrict_Icc] at hl
  have he : ∀ᵐ t ∂volume.restrict (Icc a b),
      Real.sqrt (energy K v t).toReal = metricSpeed f (Icc a b) t := by
    filter_upwards [hl,hu] with t ht ht'
    rw [sliceNorm hv] at ht'
    exact le_antisymm ht' ht.2
  have fin := (finiteEnergy K v hv.2.1 hv.2.2.1).2.1
  refine ⟨K,v,hv,?_,?_,?_⟩
  · filter_upwards [hl,he] with t ht et
    exact ⟨ht.1, (sliceNorm hv t).trans et⟩
  · apply lintegral_congr_ae
    filter_upwards [he,fin] with t ht ft
    simp only [← ht, Real.sq_sqrt ENNReal.toReal_nonneg, ft.2]
  intro L w hw
  have : IsMarkovKernel L := hw.1.2.1
  have hb := (actionSpeed hw hm f hf).2
  rw [restrict_Ioo_eq_restrict_Icc] at hb
  obtain ⟨meas,fin',_⟩ := finiteEnergy L w hw.2.1 hw.2.2.1
  have le : energy K v ≤ᵐ[volume.restrict (Icc a b)] energy L w := by
    filter_upwards [he,hb,fin,fin'] with t ht bt ft gt
    exact (ENNReal.toReal_le_toReal ft.1.ne gt.1.ne).mp
      ((Real.sqrt_le_sqrt_iff ENNReal.toReal_nonneg).mp (ht.le.trans bt.2))
  refine ⟨?_, lintegral_mono_ae le, ?_⟩
  · filter_upwards [he,hb] with t ht bt
    rw [sliceNorm hv, sliceNorm hw, ht]
    exact bt.2
  intro hmin
  have eq := ae_eq_of_ae_le_of_lintegral_le le hv.2.2.1.ne meas.aemeasurable hmin
  filter_upwards [eq,he] with t ht et
  rw [sliceNorm hw, ← ht, et]

private lemma lowerAction {γ : unitInterval → Law₂ n} (h : AdmissibleVelocity γ K v) :
    ENNReal.ofReal (Wp (γ 0) (γ 1) ^ 2) ≤ action 0 1 K v := by
  have : IsMarkovKernel K := h.1.2.1
  obtain ⟨hm,hf,_⟩ := finiteEnergy K v h.2.1 h.2.2.1
  have hs := actionSquare h (0 : unitInterval) 1 (by exact zero_le_one)
  change Wp (γ 0) (γ 1) ^ 2 ≤ (1 - 0 : ℝ) * ∫ t in (0 : ℝ)..1, (energy K v t).toReal at hs
  rw [sub_zero, one_mul, intervalIntegral.integral_of_le zero_le_one,
    restrict_Ioc_eq_restrict_Icc, integral_toReal hm.aemeasurable (hf.mono fun _ ht => ht.1)] at hs
  exact (ENNReal.ofReal_le_ofReal hs).trans ENNReal.ofReal_toReal_le

private lemma continuousLaw (π : ProbabilityMeasure (E n × E n)) :
    Continuous (interpolationLaw π) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  have e (t : unitInterval) : (∫ x, g x ∂(interpolationLaw π t : Measure (E n))) =
      ∫ z, g (interpolatePoint t z) ∂(π : Measure (E n × E n)) :=
    MeasureTheory.integral_map (continuous_interpolatePoint t).aemeasurable g.continuous.aestronglyMeasurable
  simp_rw [e]
  apply continuous_of_dominated (bound := fun _ => ‖g‖)
  · exact fun t => (g.continuous.comp (continuous_interpolatePoint _)).aestronglyMeasurable
  · exact fun t => ae_of_all _ fun z => g.norm_coe_le_norm _
  · exact integrable_const _
  · apply ae_of_all
    intro z
    apply g.continuous.comp
    unfold interpolatePoint
    fun_prop

theorem endpointMinimum : Spec.endpointMinimum := by
  intro n μ ν
  constructor
  · rintro γ K v rfl rfl h
    exact lowerAction h
  obtain ⟨π,hπ,hcost⟩ := wp_attained μ ν
  have opt := (isPowerOptimal_iff μ ν π).mpr ⟨hπ,hcost⟩
  obtain ⟨γ,hγ,geo⟩ := straightDisplacement μ ν π opt
  have hc : Continuous (fun t => (γ t).law) := by
    simp_rw [hγ]
    exact continuousLaw π
  let f : ℝ → Law₂ n := fun t => γ (Set.projIcc 0 1 zero_le_one t)
  have hf (t : unitInterval) : f t = γ t := by simp [f]
  have ctrl : IsACControl 2 f 0 1 (fun _ => Wp μ ν) := by
    refine ⟨memLp_const _, ae_of_all _ fun _ => wp_nonneg μ ν, ?_⟩
    intro s hs t ht hst
    change Wp (f (⟨s,hs⟩ : unitInterval)) (f (⟨t,ht⟩ : unitInterval)) ≤ _
    rw [hf,hf,geo.2.2,intervalIntegral.integral_const,smul_eq_mul]
    change |s - t| * Wp μ ν ≤ _
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
  obtain ⟨K,v,hv,he,ha,_⟩ := (dynamic zero_le_one γ hc rfl f hf).2 ⟨_,ctrl⟩
  refine ⟨γ,K,v,⟨π,opt,hγ⟩,geo,hv,le_antisymm ?_ ?_⟩
  · have hb := (metricSpeed_minimal (by norm_num) ctrl).2.2
    rw [restrict_Ioo_eq_restrict_Icc] at hb
    rw [ha]
    calc
      _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal (Wp μ ν ^ 2) := by
        apply lintegral_mono_ae
        filter_upwards [hb,he] with t ht et
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
          (et.2 ▸ (Real.sqrt_nonneg _)) ht 2)
      _ = _ := by simp [Real.volume_Icc]
  · simpa only [geo.1,geo.2.1] using lowerAction hv

end A056.OT.Dynamic

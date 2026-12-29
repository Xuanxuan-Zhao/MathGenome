import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_09
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFisherApproximation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEntropyLSC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D02_08

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
namespace A056.OT

open private normTwo from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWeightedLimit

variable {d : ℕ}

private lemma energyLimit {m : Measure (E d)} [IsFiniteMeasure m]
    {G : E d → E d} (hG : MemLp G 2 m) (u : ℕ → E d → ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n))
    (ht : Tendsto (fun n => eLpNorm (gradient (u n) - G) 2 m) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖gradient (u n) x‖ ^ 2 ∂m) atTop
      (𝓝 (∫ x, ‖G x‖ ^ 2 ∂m)) := by
  have h (n) : MemLp (gradient (u n)) 2 m := by
    let L := (InnerProductSpace.toDual ℝ (E d)).symm
    exact (L.continuous.comp ((hu n).1.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
      (((hu n).2.fderiv ℝ).comp_left (map_zero L))
  have eq (f : E d → E d) (hf : MemLp f 2 m) :
      ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂m := by
    rw [Lp.norm_toLp, normTwo hf, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)]
  have t := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h G hG).mpr ht).norm.pow 2
  simpa only [eq] using t

private lemma entropyLimit {ν : ℕ → Pp (E d) 2 (by norm_num)}
    {μ γ : Pp (E d) 2 (by norm_num)} {B : ℕ → ℝ} {b : ℝ}
    (hw : Tendsto (fun n => Wp (ν n) μ) atTop (𝓝 0))
    (ht : Tendsto B atTop (𝓝 b))
    (hb : ∀ n, relativeEntropy (ν n).law γ.law ≤ (B n : EReal)) :
    relativeEntropy μ.law γ.law ≤ (b : EReal) := by
  have hn := ((wassersteinTopology ν μ 0).1 hw).1
  have hp : Tendsto (fun n => ((ν n).law, γ.law)) atTop (𝓝 (μ.law, γ.law)) :=
    hn.prodMk_nhds tendsto_const_nhds
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  obtain ⟨n,hn',hlt⟩ := ((hp.eventually
    (lowerSemicontinuous_relativeEntropy (μ.law, γ.law) a ha')).and
      ((EReal.tendsto_coe.mpr ht).eventually (gt_mem_nhds ha))).exists
  exact (lt_irrefl a) ((lt_of_lt_of_le hn' (hb n)).trans hlt)

theorem weightedHWI : Spec.weightedHWI := by
  intro d hd K hk V hv hc growth
  obtain ⟨h₀,hf,hm,smooth⟩ := smoothHWI hd hk hv hc
  refine ⟨h₀,hf,hm,?_⟩
  intro γ m g G hw hn hG
  have hg : MemLp g 2 m := by
    have hl : LocallyIntegrable g volume := by
      refine locallyIntegrable_iff.mpr fun s hs => ?_
      letI : IsFiniteMeasure ((volume : Measure (E d)).restrict s) :=
        ⟨by simpa using hs.measure_lt_top (μ := volume)⟩
      exact (hw.1 s hs).1.integrable (by norm_num)
    have ha : AEStronglyMeasurable g m :=
      (hl.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous volume
        (fun x => ENNReal.ofReal (Real.exp (-V x))))).smul_measure (gibbsMass V)⁻¹
    apply (memLp_two_iff_integrable_sq ha).mpr
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hn)
  obtain ⟨u,hu,ht,hs⟩ := weightedDensity hk hv.continuous hc h₀ hf g G hw hg hG
  obtain ⟨ε,μ,ν,ρ,_,_,_,he,tc,hν,_,_,tw⟩ :=
    fisherApproximation hd hk hv hc growth h₀ hf g G hw hn hG u hu ht hs
  refine ⟨μ,he,?_⟩
  intro D A
  constructor
  · have td : Tendsto (fun n => Wp (ν n) γ) atTop (𝓝 D) := by
      obtain ⟨metric,heq⟩ := wp_metric (E d) 2 (by norm_num)
      letI := metric
      have t : Tendsto ν atTop (𝓝 μ) := by
        apply tendsto_iff_dist_tendsto_zero.mpr
        simpa only [heq] using tw
      change Tendsto (fun n => Wp (ν n) γ) atTop (𝓝 (Wp μ γ))
      rw [← heq]
      exact t.dist tendsto_const_nhds
    have ti := ((tendsto_const_nhds (x := (4 : ℝ))).div tc one_ne_zero).mul
      (energyLimit hG u hu hs)
    rw [div_one] at ti
    have tb := (td.mul ti.sqrt).sub ((td.pow 2).const_mul (K / 2))
    have e : D * Real.sqrt (4 * A) = 2 * D * Real.sqrt A := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
      ring
    rw [← e]
    apply entropyLimit tw tb
    intro n
    obtain ⟨_,_,_,hr,⟨C,hC⟩,hv',hρ,_,hi⟩ := hν n
    obtain ⟨_,hb,_⟩ := smooth (ν n) (ρ n) hρ C hC hr.2 hv'
    exact hb.trans (EReal.coe_le_coe_iff.mpr
      (sub_le_sub (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (wp_nonneg _ _)) le_rfl))
  · have ha : 0 ≤ A := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    rw [div_mul_eq_mul_div 2 K A, le_div_iff₀ hk]
    nlinarith only [sq_nonneg (K * D - 2 * Real.sqrt A), Real.sq_sqrt ha]

theorem gaussianWeightedHWI : Spec.gaussianWeightedHWI := by
  intro d hd K hk
  apply weightedHWI hd hk
  · exact contDiff_const.mul (ContDiff.norm_sq (𝕜 := ℝ) (f := fun x : E d => x) contDiff_id)
  · simp only [sub_self]
    exact convexOn_const _ convex_univ
  · refine ⟨K, fun x => ?_⟩
    rw [gradient, LinearIsometryEquiv.norm_map,
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (K / 2)).fderiv,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < K / 2),
      two_smul, ← two_smul ℝ, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      innerSL_apply_norm]
    linarith

end A056.OT

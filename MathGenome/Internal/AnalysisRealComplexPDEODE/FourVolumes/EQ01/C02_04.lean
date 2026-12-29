import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.NormalAgreement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

noncomputable section
open MeasureTheory P201Specs P201Specs.NormalTrace Filter Set
open scoped Topology
namespace FourVolumes.EQ01.C02_04
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem normalTrace : Spec.normalTrace :=
  ⟨P201.NormalTrace.existence, P201.NormalTrace.forEveryTrace⟩

theorem green : Spec.green :=
  ⟨P201.NormalTrace.green, P201.NormalTrace.smoothAgreement,
    NormalAgreement.agreement, P201.NormalTrace.endpoint⟩

private lemma trace_zero {m : ℕ} {Ω : Domain (m+1)} {h : IsBoundedLipschitzOpen Ω}
    (D : TraceData Ω h) (w : H10 ℝ Ω) : D.trace w.val = 0 := by
  change w.val ∈ D.trace.ker
  rw [D.kernel]
  exact w.property

theorem extensions : Spec.extensions := by
  intro m Ω h D f
  obtain ⟨A, ha, _⟩ := exists_extension_norm_eq (hZeroSubmodule ℝ Ω) f
  refine ⟨⟨A, ha⟩, ?_⟩
  intro L hl
  constructor
  · intro g w
    change L w.val + g (D.trace w.val) = _
    rw [trace_zero, map_zero, add_zero, hl]
  · intro v hv
    have hn := norm_ne_zero_iff.mpr hv
    obtain ⟨g, _, hg⟩ := exists_dual_vector ℝ (D.trace v) hn
    refine ⟨g, ?_⟩
    change L v + g (D.trace v) ≠ L v
    rw [hg]
    exact fun he => hn (add_left_cancel (he.trans (add_zero _).symm))

private lemma interior_unique {n : ℕ} (Ω : Domain n) (a b : P201Specs.Lp ℝ Ω 2)
    (he : ∀ w : H10 ℝ Ω, (∫ x in Ω, a x * hUnderlying Ω 1 w.val x) =
      ∫ x in Ω, b x * hUnderlying Ω 1 w.val x) : a = b := by
  apply P102.U4.regularLp_injective Ω 2
  ext φ
  obtain ⟨w, hw⟩ := P201.InteriorTesting.exists_test_class Ω φ
  have hw' : (hUnderlying Ω 1 w.val : Space n → ℝ) =ᵐ[domainMeasure Ω] φ := by
    change (hZeroUnderlying Ω w : Space n → ℝ) =ᵐ[_] _
    rw [hw]
    exact P102.U4.testToDomainLp_ae Ω 2 φ
  have aux (c : P201Specs.Lp ℝ Ω 2) : regularDistribution Ω c φ =
      ∫ x in Ω, c x * hUnderlying Ω 1 w.val x := by
    rw [P102.U4.regular_pairing n ℝ Ω c (P102.U4.domainLp_locallyIntegrable Ω 2 c) φ]
    apply integral_congr_ae
    filter_upwards [hw'] with x hx
    rw [hx, mul_comm]
  exact (aux a).trans ((he w).trans (aux b).symm)

theorem neumann : Spec.neumann := by
  intro m Ω h D F d τ _hd hp f g
  have base (v : H ℝ Ω 1) : (∫ x in Ω, inner ℝ (F x) (hGradient v x)) =
      (∫ x in Ω, (-d) x * hUnderlying Ω 1 v x) + τ (D.trace v) := by
    have neg : (∫ x in Ω, (-d) x * hUnderlying Ω 1 v x) =
        -(∫ x in Ω, d x * hUnderlying Ω 1 v x) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_neg d] with x hx
      rw [hx, Pi.neg_apply, neg_mul]
    have hi : IntegrableOn (fun x => inner ℝ (F x) (hGradient v x)) Ω volume :=
      L2.integrable_inner F (hGradient v)
    have hj : IntegrableOn (fun x => d x * hUnderlying Ω 1 v x) Ω volume :=
      (Lp.memLp d).integrable_mul (Lp.memLp (hUnderlying Ω 1 v))
    rw [hp, integral_add hi hj, neg]
    abel
  constructor
  · rintro ⟨rfl,rfl⟩
    exact base
  · intro he
    have hf : -d = f := by
      apply interior_unique Ω
      intro w
      have eq := (base w.val).symm.trans (he w.val)
      rwa [trace_zero, map_zero, map_zero, add_zero, add_zero] at eq
    refine ⟨hf, ?_⟩
    ext y
    have eq := (base (D.lift y)).symm.trans (he (D.lift y))
    rw [hf, D.right_inverse] at eq
    exact add_left_cancel eq

private def power (t : ℝ) := t ^ (-(1:ℝ)/4)

private lemma power_mem : MemLp power 2 (volume.restrict (Ioo (0:ℝ) 1)) := by
  apply (memLp_two_iff_integrable_sq (by unfold power; fun_prop)).mpr
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(1:ℝ)/4 * (↑(2:ℕ) : ℝ))) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
  exact Real.rpow_mul_natCast ht.1.le _ 2

private lemma mean_power (ε : ℝ) (he : 0 < ε) :
    ε⁻¹ * (∫ t in Ioo 0 ε, power t) = 4/3 * power ε := by
  unfold power
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le he.le,
    integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num),
    Real.rpow_add he, Real.rpow_one]
  field_simp
  ring

theorem badFlux : Spec.badFlux := by
  constructor
  · rw [frontier_Ioo zero_lt_one, Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (by simp)]
    simp
  refine ⟨power_mem.toLp power, ?_⟩
  intro G hG
  have ha := hG.trans power_mem.coeFn_toLp
  have ht : Tendsto power (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)
  constructor
  · rintro ⟨a, h⟩
    have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), G t < power t := by
      filter_upwards [h.eventually (gt_mem_nhds (show a < a+1 by linarith)),
        ht.eventually (eventually_gt_atTop (a+1))] with t h₁ h₂
      exact h₁.trans h₂
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    have hn : volume (Ioo 0 (min b 1)) = 0 := by
      apply measure_mono_null _ (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp ha))
      intro t htm
      obtain ⟨h₁,h₂⟩ := lt_min_iff.mp htm.2
      exact fun he => (hsub (show t ∈ Ioo 0 b from ⟨htm.1,h₁⟩) : G t < power t).ne
        (he ⟨htm.1,h₂⟩)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hn
    exact (lt_min hb zero_lt_one).not_ge hn
  · rintro ⟨a, h⟩
    apply not_tendsto_nhds_of_tendsto_atTop _ a h
    apply (ht.const_mul_atTop (show (0:ℝ) < 4/3 by norm_num)).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε he
    have heq : G =ᵐ[volume.restrict (Ioo 0 ε)] power :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right he.2.le) ha
    rw [integral_congr_ae heq, mean_power ε he.1]

end FourVolumes.EQ01.C02_04

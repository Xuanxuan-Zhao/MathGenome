import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TraceSeries
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SharpLoss

import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PowerLift
noncomputable section
open MeasureTheory
open scoped ENNReal
open Specs.JointAnalysis.AN11
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.PowerModel
open Specs.JointAnalysis.AN11.WeightedBlocks Specs.JointAnalysis.AN11.D02_06
namespace JointAnalysis.AN11.D02_06

private theorem graph : graphType := by
  intro n p hp φ f g v w hv hw
  obtain ⟨h, hs⟩ := hv
  obtain ⟨k, ks⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact hs.unique ks
  · have ha (j : ℕ) : traceBlock φ (f + g) j = traceBlock φ f j + traceBlock φ g j := by
      funext y
      unfold traceBlock slice blockFun
      rw [map_add]
      rfl
    unfold HasTrace
    simp only [ha]
    refine ⟨fun j => (h j).add (k j), ?_⟩
    refine (hs.add ks).congr_fun fun j => ?_
    exact ((h j).toLp_add (k j)).symm
  · intro z
    have hm (j : ℕ) : traceBlock φ (z • f) j = z • traceBlock φ f j := by
      funext y
      unfold traceBlock slice blockFun
      rw [map_smul]
      rfl
    unfold HasTrace
    simp only [hm]
    refine ⟨fun j => (h j).const_smul z, ?_⟩
    refine (hs.const_smul z).congr_fun fun j => ?_
    exact (MemLp.toLp_const_smul z (h j)).symm

private theorem bounded : boundedType := by
  intro n t a γ s p q hp hr ht hs φ hφ ψ hψ
  have H : Specs.JointAnalysis.AN11.TraceSeries.Range t a γ s p q := ⟨hr, ht, .inl hs⟩
  obtain ⟨C,hC,h⟩ := JointAnalysis.AN11.TraceSeries.bounds H hφ hψ
  refine ⟨C,hC,fun f hf => ?_⟩
  obtain ⟨v,hv,htr,hb,_⟩ := h f hf
  obtain ⟨w,hw⟩ := JointAnalysis.AN11.TraceSeries.independent H hφ f hf
  have he := (graph htr (hw φ hφ)).1 rfl
  exact ⟨v,hv,he.symm ▸ hw,hb hs⟩

private lemma exceed {ε C c K : ℝ} (hε : 0 < ε) (hC : 0 < C) (hc : 0 < c)
    (hK : 0 ≤ K) (r : ℝ) :
    ∃ j, ENNReal.ofReal K * (ENNReal.ofReal C * factor r j) <
      ENNReal.ofReal c * factor (r + ε) j := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (K*C/c) (Real.one_lt_rpow one_lt_two hε)
  refine ⟨j,?_⟩
  unfold factor
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_lt_ofReal_iff (by positivity), mul_add, Real.rpow_add (by norm_num),
    mul_comm (j : ℝ) ε, Real.rpow_mul_natCast (by norm_num)]
  rw [← mul_assoc K, mul_comm ((2 : ℝ) ^ ((j : ℝ) * r)) (((2 : ℝ) ^ ε) ^ j),
    ← mul_assoc c]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hj |>.trans_eq (mul_comm _ _)) (by positivity)

private theorem optimal : optimalType := by
  intro n t a γ s ε p q hr ht hs hε φ hφ ψ hψ K hK
  obtain ⟨A,η,f,g,C,c,_,_,_,_,_,hC,hc,H⟩ :=
    JointAnalysis.AN11.SharpLoss.sharpLoss hr hs hε hφ hψ
  have eq : s - sigma a γ p + ε - (Q a - a (Fin.last n)) / p.toReal =
      s - (Q a + γ * a (Fin.last n)) / p.toReal + ε := by
    by_cases hp : p = ∞
    · simp [hp, sigma]
    · rw [sigma, ite_eq_right hp]
      ring
  obtain ⟨j,hj⟩ := exceed hε hC hc hK (s - (Q a + γ * a (Fin.last n)) / p.toReal)
  rw [← eq] at hj
  obtain ⟨_,_,hfg,hB,hb,hF⟩ := H j
  refine ⟨f j,g j,hfg,?_⟩
  have hU : ENNReal.ofReal C * factor (s - (Q a + γ * a (Fin.last n)) / p.toReal) j < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  cases t with
  | false => exact ⟨hB.trans_lt hU, (mul_le_mul_right hB _).trans_lt (hj.trans_le hb)⟩
  | true =>
    obtain ⟨hu,hl⟩ := hF (ht rfl)
    exact ⟨hu.trans_lt hU, (mul_le_mul_right hu _).trans_lt (hj.trans_le hl)⟩

open P102.Specs.U3 (Euclidean Test)
open AN06.Fourier.Tempered (regularFunction)
open Specs.JointAnalysis.AN11.ScaledKernels (transposeFilter)
open private profile from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSeries
open private schwartzBlock from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TraceSeries
open private seq_le seq_meas mink geo from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VerticalProfiles

private lemma factorDecay (s : ℝ) (N j : ℕ) (C : ℝ) :
    factor s j * ENNReal.ofReal ((((2:ℝ)^j)^N)⁻¹ * C) =
    ENNReal.ofReal ((2:ℝ) ^ ((s - N) * j)) * ENNReal.ofReal C := by
  unfold factor
  rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  ring_nf

set_option maxHeartbeats 400000 in
/-- The high blocks decay in every spatial Lp seminorm of temperate growth. -/
private lemma blockDecay {d : ℕ} {a : Axis d} {φ : ℕ → Symbol d}
    (ha : Valid a) (hφ : Admissible a φ) (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure (Euclidean d)) [μ.HasTemperateGrowth] (f : Test d) :
    ∃ C : ℝ, ∀ j : ℕ, eLpNorm (blockFun φ (regularFunction f.hasTemperateGrowth) (j+1)) p μ ≤
      ENNReal.ofReal ((((2:ℝ)^(j+1))^N)⁻¹ * C) := by
  obtain ⟨m,hm,he⟩ := profile hφ
  let F := AN06.Fourier.schwartzFourier d
  let I := F.symm.toContinuousLinearMap
  let B := ((SchwartzMap.toLpCLM ℂ ℂ p μ).comp I).comp I
  obtain ⟨Q,_,hQ⟩ := ScaledKernels.rapid ha m hm
    ((normSeminorm ℂ (Lp ℂ p μ)).comp B.toLinearMap) B.continuous.norm N
  refine ⟨Q (F (F f)), fun j => ?_⟩
  have h : ‖B (transposeFilter (φ (j+1)) (F (F f)))‖ ≤
      (((2:ℝ)^(j+1))^N)⁻¹ * Q (F (F f)) := by
    rw [he]
    exact hQ (j+1) (F (F f))
  simp only [B, ContinuousLinearMap.comp_apply, I, ContinuousLinearEquiv.coe_coe,
    transposeFilter, F, ContinuousLinearEquiv.symm_apply_apply] at h
  let g := SchwartzMap.fourierMultiplierCLM ℂ (φ (j+1)).val f
  change ‖g.toLp p μ‖ ≤ _ at h
  rw [SchwartzMap.norm_toLp] at h
  rw [schwartzBlock]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_toReal (g.memLp p μ).eLpNorm_lt_top.ne] at h'
  exact h'

private lemma sumDecay (s : ℝ) (N : ℕ) (hN : s < N) (C : ℝ)
    (v : ℕ → ℝ≥0∞) (h0 : v 0 < ∞)
    (hC : ∀ j : ℕ, v (j+1) ≤ ENNReal.ofReal ((((2:ℝ)^(j+1))^N)⁻¹ * C)) :
    (∑' j, factor s j * v j) < ∞ := by
  let u := fun j : ℕ => ENNReal.ofReal ((2:ℝ) ^ ((s - N) * j)) * ENNReal.ofReal C
  have hu : (∑' j, u j) < ∞ :=
    geo (b := s - (N:ℝ)) (C := ENNReal.ofReal C) (sub_neg.mpr hN) ENNReal.ofReal_lt_top
  have hj (j : ℕ) : factor s (j+1) * v (j+1) ≤ u (j+1) :=
    (mul_le_mul_right (hC j) (factor s (j+1))).trans_eq (factorDecay s N (j+1) C)
  have ht : (∑' j : ℕ, u (j+1)) < ∞ :=
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective u).trans_lt hu
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h0,(ENNReal.tsum_le_tsum hj).trans_lt ht⟩

private lemma blockSum {d : ℕ} {a : Axis d} {φ : ℕ → Symbol d}
    (ha : Valid a) (hφ : Admissible a φ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure (Euclidean d)) [μ.HasTemperateGrowth] (f : Test d) :
    (∑' j, factor s j * eLpNorm
      (blockFun φ (regularFunction f.hasTemperateGrowth) j) p μ) < ∞ := by
  obtain ⟨N,hN⟩ := exists_nat_gt s
  obtain ⟨C,hC⟩ := blockDecay ha hφ N p μ f
  refine sumDecay s N hN C
    (fun j => eLpNorm (blockFun φ (regularFunction f.hasTemperateGrowth) j) p μ) ?_ hC
  rw [schwartzBlock]
  exact (SchwartzMap.memLp (SchwartzMap.fourierMultiplierCLM ℂ (φ 0).val f) p μ).eLpNorm_lt_top

theorem schwartzDomains : schwartzDomainsType := by
  intro n a γ p q hr φ hφ s f
  obtain ⟨_,ha,hγ,hp,hq⟩ := hr
  have : Fact (1 ≤ p) := ⟨hp⟩
  let μ := spatial (weight (n := n) γ) p
  have : μ.HasTemperateGrowth := by
    unfold μ spatial
    split
    · infer_instance
    · exact SharpLoss.power_growth hγ
  let g := blockFun φ (regularFunction f.hasTemperateGrowth)
  have hg (j) : Measurable (g j) := by
    unfold g
    rw [schwartzBlock]
    exact (SchwartzMap.continuous _).measurable
  have hs := blockSum ha hφ s p μ f
  have hw := PowerModel.allowed a hγ
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := zero_lt_one.trans_le hq
  refine ⟨⟨ha,hφ,hw,hp0,hq0,(seq_le hq _).trans_lt hs⟩,fun ht =>
    ⟨ha,hφ,hw,hp0,ht,hq0,?_⟩⟩
  let v := fun j x => factor s j * ‖g j x‖ₑ
  have hv (j) : AEMeasurable (v j) μ := (measurable_const.mul (hg j).enorm).aemeasurable
  refine lt_of_le_of_lt (eLpNorm_mono_enorm (seq_meas hq0.ne' hv).aestronglyMeasurable ?_)
    ((mink hp ht.ne hv).trans_lt ?_)
  · intro x
    simp only [enorm_eq_self]
    exact seq_le hq _
  · unfold v
    simp_rw [eLpNorm_const_mul_ennreal (hg _).enorm.aestronglyMeasurable,
      eLpNorm_enorm _ (hg _).aestronglyMeasurable]
    exact hs

theorem hyperplane_conditional (lift : PowerLift.liftType) : hyperplaneType :=
  ⟨graph, JointAnalysis.AN11.TraceSeries.schwartz, bounded, lift, optimal⟩

theorem hyperplane : hyperplaneType := hyperplane_conditional PowerLift.lift

end JointAnalysis.AN11.D02_06

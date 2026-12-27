import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.HarmonicPettis
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.DyadicIntervals
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_04
import MathGenome.Internal.RealAnalysis.D11.Ch06.ScalarIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Set
open scoped ENNReal lp unitInterval
namespace JointAnalysis.AN03.HarmonicPettis
open UnitVolume DyadicIntervals D01_04

def harmonic : Specs.JointAnalysis.AN03.HarmonicPettis.harmonicType :=
  Specs.JointAnalysis.AN03.HarmonicPettis.harmonicValue

variable (𝕜 : Type) [RCLike 𝕜]
private def scale (k : ℕ) := (2 : ℝ)^(k+1) / (k+1 : ℝ)
private def v (k : ℕ) : ℓ²(ℕ, 𝕜) := scale k • (lp.single 2 k (1 : 𝕜) : ℓ²(ℕ, 𝕜))
private def c (A : Set Completed) (k : ℕ) := scale k * (lebesgueVolume (A ∩ J k)).toReal

private theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

private theorem mass (k : ℕ) :
    scale k * (lebesgueVolume (J k)).toReal = 1 / (k+1 : ℝ) := by
  rw [volume_J, ENNReal.toReal_ofReal (by positivity), one_div (2 : ℝ), inv_pow]
  unfold scale
  field_simp

private theorem coord_mem (A : Set Completed) :
    Memℓp (fun k => c A k • (1 : 𝕜)) 2 := by
  have hs : Summable (fun k : ℕ => 1 / (k+1 : ℝ)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply memℓp_gen
  norm_num
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  have hc : 0 ≤ c A k := mul_nonneg (scale_pos k).le ENNReal.toReal_nonneg
  have hb : c A k ≤ 1 / (k+1 : ℝ) := by
    rw [← mass k]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_right)) (scale_pos k).le
  simpa [div_pow, one_div, inv_pow, abs_of_nonneg hc] using pow_le_pow_left₀ hc hb 2

private def y (A : Set Completed) : ℓ²(ℕ, 𝕜) := ⟨_, coord_mem 𝕜 A⟩

private theorem expansion (A : Set Completed) (L : ℓ²(ℕ, 𝕜) →L[𝕜] 𝕜) :
    HasSum (fun k => (lebesgueVolume (A ∩ J k)).toReal • L (v 𝕜 k)) (L (y 𝕜 A)) := by
  refine (L.hasSum (lp.hasSum_single ENNReal.ofNat_ne_top (y 𝕜 A))).congr_fun fun k => ?_
  change (lebesgueVolume (A ∩ J k)).toReal • L (v 𝕜 k) =
    L (lp.single 2 k (c A k • (1 : 𝕜)))
  rw [lp.single_smul, ← L.map_smul_of_tower, v, smul_smul, mul_comm, c]

private theorem divergent :
    (∫⁻ x, ‖harmonic 𝕜 x‖ₑ ∂lebesgueVolume) = ∞ := by
  have h := norm_integral (v 𝕜) MeasurableSet.univ
  simp only [Measure.restrict_univ, univ_inter] at h
  refine h.trans ?_
  by_contra hn
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine (ENNReal.summable_toReal hn).congr fun k => ?_
  rw [ENNReal.toReal_mul, toReal_enorm, v, norm_smul, lp.norm_single (by norm_num),
    norm_one, mul_one, Real.norm_of_nonneg (scale_pos k).le, mul_comm, mass]
  simp

private theorem scalar_step (L : ℓ²(ℕ, 𝕜) →L[𝕜] 𝕜) :
    (fun x => L (harmonic 𝕜 x)) = step (fun k => L (v 𝕜 k)) := by
  funext x
  change L (step (v 𝕜) x) = _
  by_cases hx : 0 < (x : I).val
  · obtain ⟨k,hk⟩ := mem_iUnion.mp (show x ∈ ⋃ k, J k from union_J.symm ▸ hx)
    rw [step_mem _ hk, step_mem _ hk]
  · have he : x = (0 : I) := by
      apply Subtype.ext
      exact le_antisymm (le_of_not_gt hx) x.property.1
    rw [he, step_zero, step_zero, map_zero]

private theorem tested (L : ℓ²(ℕ, 𝕜) →L[𝕜] 𝕜) :
    Integrable (fun x => L (harmonic 𝕜 x)) lebesgueVolume := by
  rw [scalar_step]
  refine ⟨(stronglyMeasurable_step _).aestronglyMeasurable, ?_⟩
  have hi := norm_integral (fun k => L (v 𝕜 k)) MeasurableSet.univ
  rw [Measure.restrict_univ] at hi
  rw [HasFiniteIntegral, hi]
  have hs := (expansion 𝕜 univ L).summable.norm
  have ht := ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs
  simp only [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ofReal_norm] at ht
  rw [← ht]
  exact ENNReal.ofReal_lt_top

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem harmonic_example :
    StronglyMeasurable (harmonic 𝕜) ∧
    (∫⁻ x, ‖harmonic 𝕜 x‖ₑ ∂lebesgueVolume) = ∞ ∧
    PettisIntegrable 𝕜 lebesgueVolume (harmonic 𝕜) ∧
    ∀ A, MeasurableSet A → ∃ z : ℓ²(ℕ, 𝕜),
      Represents 𝕜 lebesgueVolume (harmonic 𝕜) A z ∧
      ∀ k : ℕ, z k = (((2 : ℝ)^(k+1) / (k+1 : ℝ)) *
        (lebesgueVolume (A ∩ J k)).toReal) • (1 : 𝕜) := by
  have hr (A : Set Completed) (hA : MeasurableSet A) :
      Represents 𝕜 lebesgueVolume (harmonic 𝕜) A (y 𝕜 A) := by
    intro L
    exact (expansion 𝕜 A L).unique
      (scalar_integral (v 𝕜) L hA (tested 𝕜 L).integrableOn)
  refine ⟨stronglyMeasurable_step (v 𝕜), divergent 𝕜,
    ⟨?_, fun A hA => ⟨_, hr A hA⟩⟩, fun A hA => ⟨_, hr A hA, fun _ => rfl⟩⟩
  intro L
  have hm : Measurable (fun x => L (harmonic 𝕜 x)) := by
    rw [scalar_step]
    exact (stronglyMeasurable_step _).measurable
  exact (D11.Ch06.ScalarIntegral.native_integrable_iff _ _ hm).mpr (tested 𝕜 L)

end JointAnalysis.AN03.HarmonicPettis

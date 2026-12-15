import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MEntropy
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MContinuousTests
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.MetricSpace.Lipschitz

open MeasureTheory Set
open scoped NNReal

namespace Geo05

universe u

private theorem exists_lipschitzOnWith_rpow {ε R : ℝ} (hε : 0 < ε) (q : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t : ℝ => t ^ q) (Icc ε R) := by
  have hs : ContDiffOn ℝ 1 (fun t : ℝ => t ^ q) (Icc ε R) :=
    contDiffOn_id.rpow_const_of_ne (fun _ ht => (hε.trans_le ht.1).ne')
  exact hs.exists_lipschitzOnWith (by simp) (convex_Icc ε R) isCompact_Icc

section

variable {X : Type u} [MeasurableSpace X]

private theorem integrable_comp_Icc {ν : Measure X} [IsFiniteMeasure ν]
    {ε R : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc ε R))
    {f : X → ℝ} (hf : Measurable f) (hfI : ∀ x, f x ∈ Icc ε R) :
    Integrable (fun x => φ (f x)) ν := by
  have hmeas : Measurable (fun x => φ (f x)) :=
    hφ.domRestrict.measurable.comp (hf.subtype_mk (h := hfI))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  exact Integrable.of_bound hmeas.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC (f x) (hfI x))

private theorem abs_integral_comp_sub_le {ν : Measure X} [IsFiniteMeasure ν]
    {ε R : ℝ} {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzOnWith K φ (Icc ε R))
    {h g : X → ℝ} (hmh : Measurable h) (hmg : Measurable g)
    (hh : ∀ x, h x ∈ Icc ε R) (hg : ∀ x, g x ∈ Icc ε R)
    (hint : Integrable (fun x => |g x - h x|) ν) :
    |(∫ x, φ (g x) ∂ν) - ∫ x, φ (h x) ∂ν| ≤ (K : ℝ) * ∫ x, |g x - h x| ∂ν := by
  have hiG := integrable_comp_Icc (ν := ν) hφ.continuousOn hmg hg
  have hiH := integrable_comp_Icc (ν := ν) hφ.continuousOn hmh hh
  rw [← integral_sub hiG hiH, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono ((hiG.sub hiH).abs) (hint.const_mul _) fun x => ?_)
  simpa only [Real.dist_eq] using hφ.dist_le_mul (g x) (hg x) (h x) (hh x)

end

/-- Approximate the power entropy test of a Borel function by a continuous
test function with the same positive lower and finite upper bounds. -/
theorem exists_continuous_powerEntropyTest_close
    {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ m : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure m]
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (h : X → ℝ) (ε R : ℝ) (hmh : Measurable h) (hε : 0 < ε) (hεR : ε ≤ R)
    (hh : ∀ x, ε ≤ h x ∧ h x ≤ R) (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, ε ≤ g x ∧ g x ≤ R) ∧
      |powerEntropyTest p g μ m - powerEntropyTest p h μ m| < δ := by
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzOnWith_rpow (R := R) hε (p - 1)
  obtain ⟨K₂, hK₂⟩ := exists_lipschitzOnWith_rpow (R := R) hε p
  let L : ℝ := (K₁ : ℝ) + (K₂ : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let η : ℝ := δ / L
  have hη : 0 < η := div_pos hδ hL
  have hiH : Integrable h (μ + m) :=
    Integrable.of_bound hmh.aestronglyMeasurable R (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs, abs_of_pos (hε.trans_le (hh x).1)] using (hh x).2)
  obtain ⟨f, hf, hiF⟩ := hiH.exists_boundedContinuous_integral_sub_le hη
  -- Clamping fixes the values of h and cannot increase the pointwise error.
  let clamp : ℝ → ℝ := fun t => min (max t ε) R
  have hclamp : LipschitzWith 1 clamp := (LipschitzWith.id.max_const ε).min_const R
  let g : X → ℝ := clamp ∘ f
  have hcg : Continuous g := hclamp.continuous.comp f.continuous
  have hg : ∀ x, g x ∈ Icc ε R :=
    fun x => ⟨le_min (le_max_right _ _) hεR, min_le_right _ _⟩
  have hpoint : ∀ x, |g x - h x| ≤ ‖h x - f x‖ := by
    intro x
    have hfix : clamp (h x) = h x := by simp [clamp, (hh x).1, (hh x).2]
    simpa [g, hfix, Real.dist_eq, Real.norm_eq_abs, abs_sub_comm (f x) (h x)]
      using hclamp.dist_le_mul (f x) (h x)
  have hiFsub : Integrable (fun x => ‖h x - f x‖) (μ + m) := (hiH.sub hiF).norm
  have hmeas_sub : Measurable (fun x => |g x - h x|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hcg.measurable.sub hmh).norm
  have hiGsub : Integrable (fun x => |g x - h x|) (μ + m) :=
    hiFsub.mono' hmeas_sub.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_abs] using hpoint x)
  have hsum : (∫ x, |g x - h x| ∂(μ + m)) ≤ η :=
    (integral_mono hiGsub hiFsub hpoint).trans hf
  -- The error bound for the sum measure controls both test integrals.
  have hμ : μ ≤ μ + m := Measure.le_add_right le_rfl
  have hm : m ≤ μ + m := Measure.le_add_left le_rfl
  have hmono (ν : Measure X) (hν : ν ≤ μ + m) :
      (∫ x, |g x - h x| ∂ν) ≤ η :=
    (integral_mono_measure hν (Filter.Eventually.of_forall fun x => abs_nonneg (g x - h x))
      hiGsub).trans hsum
  have h₁ := (abs_integral_comp_sub_le hK₁ hmh hcg.measurable hh hg
    (hiGsub.mono_measure hμ)).trans
    (mul_le_mul_of_nonneg_left (hmono μ hμ) K₁.coe_nonneg)
  have h₂ := (abs_integral_comp_sub_le hK₂ hmh hcg.measurable hh hg
    (hiGsub.mono_measure hm)).trans
    (mul_le_mul_of_nonneg_left (hmono m hm) K₂.coe_nonneg)
  refine ⟨g, hcg, hg, ?_⟩
  let a := (∫ x, g x ^ (p - 1) ∂μ) - ∫ x, h x ^ (p - 1) ∂μ
  let b := (∫ x, g x ^ p ∂m) - ∫ x, h x ^ p ∂m
  have hsplit : powerEntropyTest p g μ m - powerEntropyTest p h μ m =
      p * a + (1 - p) * b := by
    unfold powerEntropyTest Specs.Geo05.powerEntropyTest a b
    ring
  rw [hsplit]
  have ha : |a| ≤ (K₁ : ℝ) * η := h₁
  have hb : |b| ≤ (K₂ : ℝ) * η := h₂
  calc
    |p * a + (1 - p) * b| ≤ |p * a| + |(1 - p) * b| := abs_add_le _ _
    _ ≤ |a| + |b| := by
      rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (sub_pos.mpr hp1)]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hp1.le)
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
    _ ≤ (K₁ : ℝ) * η + (K₂ : ℝ) * η := add_le_add ha hb
    _ < δ := by
      have hLη : L * η = δ := by
        dsimp [η]
        exact mul_div_cancel₀ δ hL.ne'
      dsimp [L] at hLη
      nlinarith

end Geo05

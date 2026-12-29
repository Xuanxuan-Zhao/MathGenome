import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C02_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIncreasingCosts
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTLipschitzDual

open MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction
namespace A056.OT

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private lemma real_minorant (c : X × Y → EReal) (n : ℕ) :
    ∃ d : X × Y → ℝ, (fun z => (d z : EReal)) = minorantCost c n ∧
      (∃ B, ∀ z, |d z| ≤ B) ∧
      ∀ z t, |d z - d t| ≤ n * (min 1 (dist z.1 t.1) + min 1 (dist z.2 t.2)) := by
  obtain ⟨hb, hl, _⟩ := costMinorant_bounds c n
  have fin z := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (hb z)
  let d := fun z => (costMinorant c n z).toReal
  refine ⟨d, funext fun z => EReal.coe_ennreal_toReal (fin z), ⟨n, fun z => ?_⟩, ?_⟩
  · rw [abs_of_nonneg (show 0 ≤ d z from ENNReal.toReal_nonneg)]
    simpa [d] using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (hb z)
  have bound (z t : X × Y) :
      d z - d t ≤ n * (min 1 (dist z.1 t.1) + min 1 (dist z.2 t.2)) := by
    have cap (a : ℝ≥0∞) : min 1 a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
    have hcap : cappedProductDist z t ≠ ∞ := by
      unfold cappedProductDist
      exact ENNReal.add_ne_top.mpr ⟨cap _, cap _⟩
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨fin t, ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hcap⟩)
      (hl z t)
    rw [ENNReal.toReal_add (fin t) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hcap),
      ENNReal.toReal_mul, cappedProductDist,
      ENNReal.toReal_add (cap _) (cap _),
      ENNReal.toReal_min ENNReal.one_ne_top (edist_ne_top _ _),
      ENNReal.toReal_min ENNReal.one_ne_top (edist_ne_top _ _)] at h
    apply sub_le_iff_le_add'.mpr
    simpa [d, dist_edist] using h
  intro z t
  rw [abs_sub_le_iff]
  exact ⟨bound z t, by simpa only [dist_comm] using bound t z⟩

variable [CompleteSpace X] [CompleteSpace Y]
  [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
  [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y]

private lemma shifted_bound (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {c : X × Y → EReal} {b : ℝ} (hc : LowerSemicontinuous c)
    (hb : ∀ z, (b : EReal) ≤ c z) :
    ∃ s : X × Y → EReal, LowerSemicontinuous s ∧ (∀ z, 0 ≤ s z) ∧
      (∀ z, s z + b = c z) ∧ kantorovich c μ ν ≤ kantorovich s μ ν + b := by
  let s := fun z => c z - (b : EReal)
  have hs : LowerSemicontinuous s := by
    apply hc.add' (g := fun _ => -(b : EReal)) lowerSemicontinuous_const
    intro z
    exact EReal.continuousAt_add (.inr (by simp)) (.inr (by simp))
  have h0 : ∀ z, 0 ≤ s z := fun z =>
    (EReal.sub_nonneg (.inr (EReal.coe_ne_top b)) (.inr (EReal.coe_ne_bot b))).mpr (hb z)
  refine ⟨s, hs, h0, fun _ => EReal.sub_add_cancel, ?_⟩
  obtain ⟨π, hp, he⟩ := exists_optimalPlan μ ν hs (b := 0) (by simpa using h0)
  rw [← he]
  refine (iInf₂_le (f := fun π _ => planCost c π) π hp).trans ?_
  unfold planCost
  rw [(integral_shift (μ := (π : Measure (X × Y))) hc.measurable hb).2,
    integral_nonneg_part (Filter.Eventually.of_forall h0)]
  simp [s]

private lemma above_level (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {c : X × Y → EReal} {b : ℝ} (hc : LowerSemicontinuous c)
    (hb : ∀ z, (b : EReal) ≤ c z) (r : ℝ) (hr : (r : EReal) < kantorovich c μ ν) :
    ∃ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ) (L : ℝ≥0),
      DualFeasible c f g ∧ LipschitzWith L f ∧ LipschitzWith L g ∧
      r < dualObjective μ ν f g := by
  obtain ⟨s, hs, h0, he, hk⟩ := shifted_bound μ ν hc hb
  have h : ((r - b : ℝ) : EReal) < kantorovich s μ ν := by
    rw [EReal.coe_sub]
    exact EReal.sub_lt_of_lt_add (hr.trans_le hk)
  rw [← (kantorovich_minorantCost μ ν hs h0).2] at h
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp h
  obtain ⟨a, ha, hna⟩ := EReal.exists_between_coe_real hn
  have har := EReal.coe_lt_coe_iff.mp ha
  obtain ⟨d, hd, hbd, hld⟩ := real_minorant s n
  obtain ⟨f, g, hf, fx, gy, hv⟩ := lipschitzDual μ ν d n (a - (r - b))
    (Nat.cast_nonneg _) (sub_pos.mpr har) hbd hld
  rw [hd] at hv hf
  have hv' := EReal.coe_lt_coe_iff.mp (hna.trans_le hv)
  refine ⟨f + BoundedContinuousFunction.const X b, g, ⟨n, Nat.cast_nonneg _⟩, ?_, ?_, ?_, ?_⟩
  · intro x y
    change ((f x + b + g y : ℝ) : EReal) ≤ c (x,y)
    rw [add_right_comm, EReal.coe_add, ← he (x,y)]
    apply add_le_add_left
    refine (hf x y).trans ?_
    rw [← (minorantCost_increases hs h0).2 (x,y)]
    exact le_iSup (fun k => minorantCost s k (x,y)) n
  · apply LipschitzWith.of_dist_le_mul
    intro x u
    change dist (f x + b) (f u + b) ≤ (n : ℝ) * dist x u
    rw [dist_add_right, Real.dist_eq]
    exact (fx x u).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n))
  · apply LipschitzWith.of_dist_le_mul
    intro y v
    rw [Real.dist_eq]
    exact (gy y v).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n))
  · change r < (∫ x, f x + b ∂(μ : Measure X)) + ∫ y, g y ∂(ν : Measure Y)
    rw [MeasureTheory.integral_add (f.integrable _) (integrable_const b), integral_const]
    simp only [probReal_univ, one_smul]
    unfold dualObjective at hv'
    linarith

theorem kantorovichDuality : Spec.kantorovichDuality := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν c b hc hb
  refine ⟨le_antisymm ?_ (weakDuality c μ ν), above_level μ ν hc hb⟩
  by_contra! h
  obtain ⟨r, hl, hr⟩ := EReal.exists_between_coe_real h
  obtain ⟨f, g, _, hf, _, _, hv⟩ := above_level μ ν hc hb r hr
  apply (hl.trans (EReal.coe_lt_coe_iff.mpr hv)).not_ge
  unfold dualValue
  exact le_iSup_of_le f (le_iSup_of_le g (le_iSup_of_le hf le_rfl))

end A056.OT

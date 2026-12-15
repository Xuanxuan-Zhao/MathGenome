import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusLipEnergy
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWeakGradientLimit
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRelaxation
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MFieldEnergy
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusLower

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Geo05

/-- The Cheeger energy controls the squared dual-norm energy of the
periodic distributional gradient. -/
theorem exists_distributionalGradient_le_cheegerEnergy :
    MTorusLowerSpec.LowerBound := by
  intro F m _ _ _ hm u hu
  let pullback : Lp ℝ 2 (flatMeasure F) →+ TorusL2 :=
    Lp.compMeasurePreserving (torusEquiv F)
      ((torusEquiv F).measurable.measurePreserving haar)
  obtain ⟨f, hf, henergy⟩ := exists_cheegerEnergy_recovery (flatMeasure F) u hu
  have hpullback : Continuous pullback :=
    (Lp.isometry_compMeasurePreserving
      ((torusEquiv F).measurable.measurePreserving haar)).continuous
  have hstrong : Tendsto (fun n => MTorusLipEnergySpec.pullbackLipschitzL2 F (f n))
      atTop (𝓝 (pullback u)) :=
    (hpullback.tendsto u).comp hf
  have hexists (n : ℕ) := lipschitz_gradient_energy F hm (f n)
  choose G hgrad _ hG using hexists
  obtain ⟨c, _, hc, _, hbounds⟩ := fieldEnergy_bounds F
  have hnonneg (n : ℕ) : 0 ≤ fieldEnergy F (G n) :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hbounds (G n)).1
  have hreal : Tendsto (fun n => fieldEnergy F (G n)) atTop
      (𝓝 (cheegerEnergy (flatMeasure F) u).toReal) := by
    refine ((ENNReal.tendsto_toReal hu.ne).comp henergy).congr fun n => ?_
    change (Specs.Geo05.MCheeger.lipschitzEnergyValue (flatMeasure F) (f n)).toReal = _
    rw [hG n, ENNReal.toReal_ofReal (hnonneg n)]
  have hbounded : ∃ C : ℝ, ∀ n, fieldEnergy F (G n) ≤ C := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto _ hreal)
    exact ⟨C, fun n => le_trans (le_abs_self _) (hC _ (Set.mem_range_self n))⟩
  obtain ⟨V, r, hr, hweak, hV⟩ := weakGradientLimit F _ _ G hstrong hgrad hbounded
  refine ⟨V, hV, ?_⟩
  have hle : fieldEnergy F V ≤ (cheegerEnergy (flatMeasure F) u).toReal := by
    by_contra! h
    obtain ⟨a, ha, haV⟩ := exists_between h
    have habove : ∀ᶠ n in atTop, a < fieldEnergy F (G (r n)) := by
      have hlsc := fieldEnergy_weakLowerSemicontinuous F (toWeakSpace ℝ TorusVectorL2 V)
      have haV' : a < fieldEnergy F ((toWeakSpace ℝ TorusVectorL2).symm
          (toWeakSpace ℝ TorusVectorL2 V)) := by simpa only [LinearEquiv.symm_apply_apply]
      simpa only [LinearEquiv.symm_apply_apply] using hweak.eventually (hlsc a haV')
    have hbelow : ∀ᶠ n in atTop, fieldEnergy F (G (r n)) < a :=
      (hreal.comp hr.tendsto_atTop).eventually (gt_mem_nhds ha)
    obtain ⟨_, h₁, h₂⟩ := (habove.and hbelow).exists
    exact lt_asymm h₁ h₂
  calc
    ENNReal.ofReal (fieldEnergy F V) ≤ ENNReal.ofReal (cheegerEnergy (flatMeasure F) u).toReal :=
      ENNReal.ofReal_le_ofReal hle
    _ = cheegerEnergy (flatMeasure F) u := ENNReal.ofReal_toReal hu.ne

end Geo05

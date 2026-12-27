import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C06_01
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory
open scoped ENNReal
universe u
namespace JointAnalysis.AN03.C06_01

theorem banach : Specs.JointAnalysis.AN03.C06_01.banach.{u} := by
  intro X _ K _ μ p hp
  exact ⟨inferInstance, fun c f => norm_smul c f⟩

theorem holder : Specs.JointAnalysis.AN03.C06_01.holder.{u} := by
  intro X _ K _ μ p q hpq f g
  have hi : Integrable (fun x => f x * g x) μ :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  refine ⟨hi, ?_⟩
  rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp f).ne (Lp.memLp g).ne)
  exact eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1)
    (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)

theorem minkowski : Specs.JointAnalysis.AN03.C06_01.minkowski.{u} := by
  intro X _ K _ μ p hp f h
  exact norm_add_le f h

end JointAnalysis.AN03.C06_01

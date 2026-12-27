import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.ScalarLp
import Mathlib.Analysis.RCLike.Lemmas

open MeasureTheory
open scoped ENNReal NNReal
universe u
namespace JointAnalysis.AN03.ScalarLp

abbrev space : Specs.JointAnalysis.AN03.ScalarLp.spaceType.{u} :=
  fun 𝕜 _ p _ μ => Lp 𝕜 p μ

theorem mem_finite : Specs.JointAnalysis.AN03.ScalarLp.mem_finite.{u} := by
  intro X _ K _ _ _ μ p hp ht f hf
  exact eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (zero_lt_one.trans_le hp).ne' ht hf.aestronglyMeasurable

theorem mem_top : Specs.JointAnalysis.AN03.ScalarLp.mem_top.{u} := by
  intro X _ K _ _ _ μ f hf
  rw [memLp_iff, eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact eLpNormEssSup_lt_top_iff_isBoundedUnder

theorem class_eq_iff : Specs.JointAnalysis.AN03.ScalarLp.class_eq_iff.{u} := by
  intro X _ K _ μ p f g hf hg
  exact hf.toLp_eq_toLp_iff hg

theorem representative : Specs.JointAnalysis.AN03.ScalarLp.representative.{u} := by
  intro X _ K _ _ _ μ p F
  exact ⟨(Lp.stronglyMeasurable F).measurable, (Lp.memLp F), Lp.toLp_coeFn F (Lp.memLp F)⟩

theorem coe_class : Specs.JointAnalysis.AN03.ScalarLp.coe_class.{u} := by
  intro X _ K _ μ p f hf
  exact hf.coeFn_toLp

theorem norm_finite : Specs.JointAnalysis.AN03.ScalarLp.norm_finite.{u} := by
  intro X _ K _ μ p hp ht f hf
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (zero_lt_one.trans_le hp).ne' ht hf.aestronglyMeasurable]

theorem norm_top : Specs.JointAnalysis.AN03.ScalarLp.norm_top.{u} := by
  intro X _ K _ μ f hf
  rw [Lp.norm_toLp, eLpNorm_exponent_top hf.aestronglyMeasurable]
  rfl

theorem nonzero_levels : Specs.JointAnalysis.AN03.ScalarLp.nonzero_levels.{u} := by
  intro X _ K _ _ _ μ p hp ht f hf hm
  constructor
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (nnnorm_pos.mpr hx)
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact nnnorm_pos.mp (lt_of_lt_of_le (by positivity) hn)
  · intro n
    exact ⟨measurableSet_le measurable_const hf.nnnorm,
      hm.meas_ge_lt_top (zero_lt_one.trans_le hp).ne' ht (by positivity)⟩

end JointAnalysis.AN03.ScalarLp

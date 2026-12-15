import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelGowers
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelLocal
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RoughDensity
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelLocal
open Filter
open scoped Topology

namespace OrdinaryV89.ModelGowers

open LocalUniformity (ModelPair)
open LocalUniformity.ModelSpec (coefficient model remainder IsChoice)
open LocalUniformity.SimultaneousModelSpec (meanLocalGowers)

private theorem remainder_norm_le_three
    {f : ArithmeticSequence} {X : ℝ} {a : ModelPair}
    (hf : OneBounded f) (hc : ‖coefficient f X a‖ ≤ 2)
    {n : ℕ} (hn : 0 < n) : ‖remainder f X a n‖ ≤ 3 := by
  have hg := (ModelDefs.model_one_bounded f X a hf).1 n hn
  calc
    ‖remainder f X a n‖ ≤ ‖f n‖ + ‖coefficient f X a * model f X a n‖ :=
      norm_sub_le _ _
    _ ≤ 1 + 2 * 1 := by
      rw [norm_mul]
      exact add_le_add (hf n hn) (mul_le_mul hc hg (norm_nonneg _) (by norm_num))
    _ = 3 := by norm_num

theorem meanGowers_conditional (hcorr : ModelLocalSpec.localCorrelationsStatement.{0, 0}) :
    ModelGowersSpec.meanGowersStatement := by
  intro j hj ε hε
  obtain ⟨S, hS⟩ := eventually_atTop.mp (RoughDensity.coefficient_size 1 one_pos)
  by_contra! h
  choose X H f a hX hH hadm hf hmult hchoice hlarge using
    fun m : ℕ => h (max S (m : ℝ)) (m : ℝ)
  have hXt : Tendsto X atTop atTop :=
    tendsto_atTop_mono (fun m => (le_max_right S (m : ℝ)).trans (hX m))
      tendsto_natCast_atTop_atTop
  have hHt : Tendsto H atTop atTop :=
    tendsto_atTop_mono hH tendsto_natCast_atTop_atTop
  let b (m : ℕ) := remainder (f m) (X m) (a m)
  have hb (m n : ℕ) (hn : 0 < n) : ‖b m n‖ ≤ 3 := by
    have hc := hS (X m) ((le_max_left _ _).trans (hX m)) (f m) (a m) (hf m)
      ((OrdinaryV89.multiplicative_dichotomy (f m)).mp (hmult m)) (hchoice m)
    exact remainder_norm_le_three (hf m) (by simpa only [one_add_one_eq_two] using hc) hn
  have htest : ∀ (k : ℕ), k ≤ j - 1 →
      ∀ (N : LocalUniformity.NilpotentLieGroup.{0, 0})
        (M : LocalUniformity.FilteredNilmanifold N k) (d : ℕ)
        (B : LocalUniformity.AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
        LocalUniformity.AtomSpec.IsFixedObservable B F →
        Tendsto (fun m => LocalUniformity.AtomSpec.localUniformity F (b m) (X m) (H m) /
          (X m * H m)) atTop (𝓝 0) := by
    intro k _ N M d B F hF
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨U, V, hUV⟩ := hcorr B F hF δ hδ
    filter_upwards [hXt.eventually_ge_atTop U, hHt.eventually_ge_atTop V] with m hu hv
    simpa only [Real.dist_eq, sub_zero, b] using
      hUV (X m) (H m) (f m) (a m) hu hv (hadm m) (hf m) (hmult m) (hchoice m)
  have hlim : Tendsto (fun m => meanLocalGowers j (b m) (X m) (H m)) atTop (𝓝 0) :=
    LocalUniformity.LocalInverse.meanGowers j hj b X H hb hXt hHt
      (Eventually.of_forall hadm) htest
  obtain ⟨m, hm⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim ε hε)
  exact (not_lt_of_ge (hlarge m)) (by simpa only [Real.dist_eq, sub_zero, b] using hm m le_rfl)

end OrdinaryV89.ModelGowers

theorem _root_.«OrdinaryV89».«ModelGowers».«meanGowers» : _root_.«OrdinaryV89».«ModelGowersSpec».«meanGowersStatement» :=
  @_root_.«OrdinaryV89».«ModelGowers».«meanGowers_conditional» (@_root_.«OrdinaryV89».«ModelLocal».«localCorrelations».{0, 0})

import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SimultaneousModel
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Power
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Power
open Filter MeasureTheory
open scoped Topology

namespace LocalUniformity.SimultaneousModel

open SimultaneousModelSpec

universe u v

theorem localCorrelations_conditional
    (htransfer : PowerSpec.remainderTransferStatement.{u,v}) :
    localCorrelationsStatement.{u,v} := by
  intro N k d M B F hF ε hε
  obtain ⟨X₀, H₀, h⟩ := htransfer B F hF ε hε
  refine ⟨X₀, H₀, ?_⟩
  intro X H f a hX hH hadm hf hm ha
  have hpositive : 0 < X * H := mul_pos (hadm.1.trans_le hadm.2) hadm.1
  have hnonneg : 0 ≤ AtomSpec.localUniformity F (ModelSpec.remainder f X a) X H := by
    apply integral_nonneg
    intro x
    exact Real.iSup_nonneg (fun _ => norm_nonneg _)
  rw [abs_of_nonneg (div_nonneg hnonneg hpositive.le)]
  exact h X H f a hX hH hadm hf hm ha

private theorem coefficientSize (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
      ‖ModelSpec.coefficient f X a‖ ≤ 1 + ε := by
  classical
  filter_upwards [Scalar.coefficient_size ε hε] with X h
  intro f a hf hm ha
  by_cases hz : ModelSpec.ZeroOnPositive f
  · simp [ModelSpec.coefficient, hz, (show 0 ≤ 1 + ε by positivity)]
  · exact h f a hf hm hz (ha.2 hz)

private theorem remainderNorm (f : ArithmeticSequence) (X : ℝ) (a : ModelPair)
    (hf : OneBounded f) (hc : ‖ModelSpec.coefficient f X a‖ ≤ 2)
    (n : ℕ) (hn : 0 < n) : ‖ModelSpec.remainder f X a n‖ ≤ 3 := by
  classical
  have hg : OneBounded (ModelSpec.model f X a) := by
    by_cases hz : ModelSpec.ZeroOnPositive f
    · intro m _
      simp [ModelSpec.model, hz]
    · simpa only [ModelSpec.model, ite_eq_right hz] using
        ModelData.model_one_bounded (modelCutoff X) f a.xi.character a.tau hf
  unfold ModelSpec.remainder
  calc
    _ ≤ ‖f n‖ + ‖ModelSpec.coefficient f X a * ModelSpec.model f X a n‖ := norm_sub_le _ _
    _ ≤ 1 + 2 * 1 := by
      rw [norm_mul]
      gcongr
      · exact hf n hn
      · exact hg n hn
    _ = 3 := by norm_num

private theorem distanceBound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
        δ ≤ ‖ModelSpec.coefficient f X a‖ →
        roughDistanceSq X (modelCutoff X) f a.xi.character a.tau ≤ K := by
  classical
  obtain ⟨K, hK, h⟩ := Scalar.coefficient_bound
  refine ⟨max 1 (2 * Real.log (K / (δ / 2))), by positivity, ?_⟩
  filter_upwards [h (δ / 2) (by positivity)] with X hX
  intro f a hf hm ha hc
  have hn : ¬ ModelSpec.ZeroOnPositive f := by
    intro hz
    simp [ModelSpec.coefficient, hz] at hc
    exact (not_le_of_gt hδ) hc
  let D := roughDistanceSq X (modelCutoff X) f a.xi.character a.tau
  have hb := hX f a hf hm hn (ha.2 hn)
  change ‖ModelSpec.coefficient f X a‖ ≤ K * Real.exp (-D / 2) + δ / 2 at hb
  have hexp : δ / 2 / K ≤ Real.exp (-D / 2) := by
    apply (div_le_iff₀ hK).mpr
    linarith
  have hlog := Real.log_le_log (by positivity : 0 < δ / 2 / K) hexp
  rw [Real.log_exp, Real.log_div (by positivity : δ / 2 ≠ 0) hK.ne'] at hlog
  apply le_trans _ (le_max_right 1 _)
  rw [Real.log_div hK.ne' (by positivity : δ / 2 ≠ 0)]
  linarith

private theorem uniformMeanGowers
    (hinverse : LocalInverseSpec.meanGowersStatement)
    (hcorr : localCorrelationsStatement.{0,0})
    (j : ℕ) (hj : 2 ≤ j) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ H₀ : ℝ, ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
      X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
      OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
      |meanLocalGowers j (ModelSpec.remainder f X a) X H| < ε := by
  classical
  obtain ⟨S, hS⟩ := eventually_atTop.mp (coefficientSize 1 one_pos)
  by_contra! h
  choose X H f a hX hH hadm hf hm ha hfail using
    fun m : ℕ => h (max S (m : ℝ)) (m : ℝ)
  have hXt : Tendsto X atTop atTop :=
    tendsto_atTop_mono (fun m => (le_max_right S (m : ℝ)).trans (hX m))
      tendsto_natCast_atTop_atTop
  have hHt : Tendsto H atTop atTop :=
    tendsto_atTop_mono hH tendsto_natCast_atTop_atTop
  let b (m : ℕ) := ModelSpec.remainder (f m) (X m) (a m)
  have hb (m n : ℕ) (hn : 0 < n) : ‖b m n‖ ≤ 3 := by
    apply remainderNorm _ _ _ (hf m) _ n hn
    simpa only [one_add_one_eq_two] using
      hS (X m) ((le_max_left _ _).trans (hX m)) (f m) (a m) (hf m) (hm m) (ha m)
  have hg := hinverse j hj b X H hb hXt hHt (Eventually.of_forall hadm) (by
    intro k _ N M d B F hF
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨U, V, hUV⟩ := hcorr B F hF η hη
    filter_upwards [hXt.eventually_ge_atTop U, hHt.eventually_ge_atTop V] with m hu hv
    simpa only [Real.dist_eq, sub_zero, b] using hUV _ _ _ _ hu hv
      (hadm m) (hf m) (hm m) (ha m))
  have hsmall := Metric.tendsto_nhds.mp hg ε hε
  have hfalse : ∀ᶠ m : ℕ in atTop, False := by
    filter_upwards [hsmall] with m hm
    have hm' : |meanLocalGowers j (b m) (X m) (H m)| < ε := by
      simpa only [Real.dist_eq, sub_zero, meanLocalGowers] using hm
    exact (not_lt_of_ge (hfail m)) hm'
  obtain ⟨m, hm⟩ := eventually_atTop.mp hfalse
  exact hm m le_rfl

theorem simultaneousApproximation_conditional
    (hlong : PowerSpec.remainderLongSumsStatement)
    (htransfer : PowerSpec.remainderTransferStatement.{0,0}) :
    simultaneousApproximationStatement :=
  ⟨coefficientSize,
    uniformMeanGowers LocalInverse.meanGowers (localCorrelations_conditional htransfer),
    hlong, distanceBound⟩

end LocalUniformity.SimultaneousModel

universe v8_closure_81ac1cfc7b18104c_u0 v8_closure_81ac1cfc7b18104c_u1
theorem _root_.«LocalUniformity».«SimultaneousModel».«localCorrelations» : _root_.«LocalUniformity».«SimultaneousModelSpec».«localCorrelationsStatement».{v8_closure_81ac1cfc7b18104c_u0, v8_closure_81ac1cfc7b18104c_u1} :=
  @_root_.«LocalUniformity».«SimultaneousModel».«localCorrelations_conditional».{v8_closure_81ac1cfc7b18104c_u0, v8_closure_81ac1cfc7b18104c_u1} (@_root_.«LocalUniformity».«Power».«remainderTransfer».{v8_closure_81ac1cfc7b18104c_u0, v8_closure_81ac1cfc7b18104c_u1})
theorem _root_.«LocalUniformity».«SimultaneousModel».«simultaneousApproximation» : _root_.«LocalUniformity».«SimultaneousModelSpec».«simultaneousApproximationStatement» :=
  @_root_.«LocalUniformity».«SimultaneousModel».«simultaneousApproximation_conditional» (@_root_.«LocalUniformity».«Power».«remainderLongSums») (@_root_.«LocalUniformity».«Power».«remainderTransfer».{0, 0})

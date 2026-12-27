import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SummingIdeal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SummingInclusion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NuclearSumming
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace JointAnalysis.AN08.Summing
open Filter Topology AN07
universe x y

section
variable {𝕜 : Type} [RCLike 𝕜] {X : Type x} {Y : Type y}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {p : ℝ}

private theorem listNorm_limit (hp : 1 ≤ p) {s : ℕ → X →L[𝕜] Y} {T : X →L[𝕜] Y}
    (hs : Tendsto s atTop (𝓝 T)) {k : ℕ} (a : Fin k → X) :
    Tendsto (fun n => listNorm p (s n ∘ a)) atTop (𝓝 (listNorm p (T ∘ a))) := by
  have hp0 := zero_le_one.trans hp
  unfold listNorm
  apply Tendsto.rpow_const _ (.inr (div_nonneg zero_le_one hp0))
  apply tendsto_finsetSum
  intro i _
  have he : Tendsto (fun n => s n (a i)) atTop (𝓝 (T (a i))) :=
    ((ContinuousLinearMap.apply 𝕜 Y (a i)).continuous.tendsto T).comp hs
  exact he.norm.rpow_const (.inr hp0)

theorem summingComplete [CompleteSpace X] [CompleteSpace Y] (hp : 1 ≤ p) :
    IdealNormComplete (family 𝕜 hp X Y) := by
  intro s hs
  let f : ℕ → X →L[𝕜] Y := fun n => (s n).val
  have hd (n m : ℕ) : AbsolutelySumming p (f n - f m) := (s n - s m).property
  have hc : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_le_piNorm hp _ (hd n m)) (hN n hn m hm)
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hc
  have tail (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ε ∈ constants p (f n - T) := by
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun n hn => ⟨hε.le, fun k a => ?_⟩⟩
    have ht : Tendsto (fun m => f n - f m) atTop (𝓝 (f n - T)) :=
      tendsto_const_nhds.sub hT
    apply le_of_tendsto (listNorm_limit hp ht a)
    filter_upwards [eventually_ge_atTop N] with m hm
    exact ((isLeast_piNorm p _ (hd n m)).1.2 k a).trans
      (mul_le_mul_of_nonneg_right (hN n hn m hm).le (weakNorm_bounds 𝕜 hp a).2.2.2.1)
  have hmem : T ∈ space 𝕜 X Y hp := by
    obtain ⟨N, hN⟩ := tail 1 zero_lt_one
    have hdN : f N - T ∈ space 𝕜 X Y hp := ⟨1, hN N le_rfl⟩
    have hfN : f N ∈ space 𝕜 X Y hp := (s N).property
    simpa only [sub_sub_cancel] using (space 𝕜 X Y hp).sub_mem hfN hdN
  refine ⟨⟨T, hmem⟩, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := tail (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn => lt_of_le_of_lt
    ((isLeast_piNorm p (f n - T) ⟨_, hN n hn⟩).2 (hN n hn)) (half_lt_self hε)⟩

end

theorem summingNormsAndInclusion (𝕜 : Type) [RCLike 𝕜] {p : ℝ} (hp : 1 ≤ p) :
    (∃ I : IdealFamily.{0,x,y} 𝕜, IsBanachOperatorIdeal I ∧
      ∀ (X : Type x) (Y : Type y)
        [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
        ((I X Y).space : Set (X →L[𝕜] Y)) = operators p ∧
        ∀ T : (I X Y).space, (I X Y).α T = piNorm p T.val) ∧
    ∀ {X : Type x} {Y : Type y}
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y),
      (AbsolutelySumming p T → ‖T‖ ≤ piNorm p T ∧
        ∀ q : ℝ, p ≤ q → AbsolutelySumming q T ∧ piNorm q T ≤ piNorm p T) ∧
      ∀ h : IsNuclearMap T, AbsolutelySumming 1 T ∧ piNorm 1 T ≤ nuclearNorm ⟨T, h⟩ := by
  constructor
  · refine ⟨family 𝕜 hp, ⟨normed 𝕜 hp, ?_⟩, fun _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
    intros
    exact summingComplete hp
  · intro X Y _ _ _ _ _ _ T
    refine ⟨fun h => ⟨norm_le_piNorm hp T h, fun q hpq => ?_⟩, nuclear_summing T⟩
    have hc := constants_mono hp hpq T (isLeast_piNorm p T h).1
    exact ⟨⟨_, hc⟩, (isLeast_piNorm q T ⟨_, hc⟩).2 hc⟩

end JointAnalysis.AN08.Summing

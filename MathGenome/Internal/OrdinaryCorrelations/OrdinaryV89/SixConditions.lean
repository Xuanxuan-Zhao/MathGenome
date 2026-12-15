import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SixConditions
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrdinaryCycle
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShortContradiction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BalancedFromE
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BToU
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicWindows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.MToT
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TwistsDirect
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrdinaryCycle
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ShortContradiction
open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.SixConditions

universe v

theorem sixConditions_conditional
    (ordinaryCycle : OrdinaryCycleSpec.ordinaryCycleStatement.{v})
    (primeImpliesLogarithmic : ShortContradictionSpec.primeImpliesLogarithmicStatement) :
    SixConditionsSpec.sixConditionsStatement.{v} := by
  intro b hb hm
  obtain ⟨hEO, hEM, hEU, hEC, hEJ, _, _⟩ := ordinaryCycle b hb hm
  have hDT := TwistsDirect.twists_iff b hb hm
  have hDE : D b ↔ E b :=
    ⟨fun hD => hEC.mpr (primeImpliesLogarithmic b hb hm hD),
      fun hE => hDT.mpr (MToT.m_to_t.{v} b hb (hEM.mp hE))⟩
  have hEbalanced : E b ↔ BalancedCorrelations b :=
    ⟨OrdinaryV89.balancedCorrelations_of_E b hb hm,
      fun h => hEU.mpr (b_to_u b hb (OrdinaryV89.B_of_balancedCorrelations b h))⟩
  have hEB : E b ↔ B b :=
    ⟨OrdinaryV89.B_of_E b hb hm, fun h => hEU.mpr (b_to_u b hb h)⟩
  exact ⟨hDE.trans hEU, hDE.trans hEC, hDE.trans hEO, hDE.trans hEM, hDE,
    hDE.trans hEJ, hDE.trans hEB, hDE.trans hEbalanced,
    fun hreal => (hDE.trans hEbalanced).trans
      (OrdinaryV89.balancedCorrelations_iff_evenOrder_of_real b hreal),
    hDT, TwistsDirect.height_iff b hb⟩

private theorem zero_prime_distance (b : ArithmeticSequence) (hb : ZeroOnPositive b)
    (A : ℝ) : DAtHeight A b := by
  obtain ⟨B₀, K₀, hK, hMertens⟩ := PrimeCounts.reciprocalMertens
  apply (dAtHeight_iff_uniform A b).2
  intro q _ χ M₀
  have hloglog : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    tendsto_atTop.mp Real.tendsto_log_atTop 1,
    tendsto_atTop.mp hloglog (M₀ - B₀ + K₀)] with X hX hlog hlarge t _
  have hd :
      pretentiousDistanceSq b (characterTwist χ t) X =
        ∑ p ∈ LocalUniformity.primesUpTo X, (p : ℝ)⁻¹ := by
    rw [pretentiousDistanceSq_twist]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hb p ((LocalUniformity.mem_primesUpTo X p).mp hp).1.pos]
    simp [one_div]
  have herr : K₀ / Real.log X ≤ K₀ := div_le_self hK hlog
  rw [hd]
  have hlow := (abs_le.mp (hMertens X hX)).1
  linarith

private theorem zero_piecewise (b : ArithmeticSequence) (hb : ZeroOnPositive b) : M.{v} b := by
  intro Y _ _ _ S _ _ f a _ P _
  have hrow (N : ℕ) (I : IntegerInterval) (hI : I ∈ (P N).intervals) (y : Y) :
      ∑ n ∈ I.indices, a n * (b n * f ((S^[n - I.lower]) y)) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hmem : n ∈ LocalUniformity.initialSegment N := by
      rw [← (P N).cover]
      exact Finset.mem_biUnion.mpr ⟨I, hI, hn⟩
    have hpos : 0 < n := (Finset.mem_Icc.mp hmem).1
    simp [hb n hpos]
  have hzero (N : ℕ) :
      piecewiseAverage S a (fun n y => b n * f y) (P N) = 0 := by
    unfold piecewiseAverage
    have hsum : (∑ I ∈ (P N).intervals,
        ⨆ y : Y, ‖∑ n ∈ I.indices, a n * (b n * f ((S^[n - I.lower]) y))‖) = 0 := by
      refine Finset.sum_eq_zero fun I hI => ?_
      simp [hrow N I hI, ciSup_const]
    rw [hsum, zero_div]
  simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem zeroConditions_conditional : SixConditionsSpec.zeroConditionsStatement.{v} := by
  intro b hb
  have hz := zeroExtend_of_zeroOnPositive b hb
  have hbound : OneBounded b := by
    intro n hn
    simp [hb n hn]
  have hprod (k : ℕ) (hk : 0 < k) (L : Fin k → AffineForm)
      (f : Fin k → ArithmeticSequence) (hf : f ⟨0, hk⟩ = b) (n : ℤ) :
      affineProduct L f n = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k))
    rw [hf, hz]
  have hE : E b := by
    intro k _ F
    simp [hprod k F.arity_pos F.forms F.factors F.first_factor, prefixAverage]
  have hJ : J.{v} b := by
    intro k F
    exact zero_piecewise _ (fun n _ => hprod k F.arity_pos F.forms F.factors F.first_factor n)
  have hbalanced : BalancedCorrelations b := by
    intro m hm h _
    have hleft (n : ℕ) : (∏ i : Fin m, zeroExtend b ((n : ℤ) + h (.inl i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) (hz _)
    simp [hleft, prefixAverage]
  have hB : OrdinaryV89.B b := OrdinaryV89.B_of_balancedCorrelations b hbalanced
  have hU : U b := b_to_u b hbound hB
  have hO : O.{v} b := by
    intro Y _ _ _ S _ _ f y
    have hzero (N : ℕ) : orbitAverage S b f y N = 0 := by
      unfold orbitAverage
      have hsum : (∑ n ∈ LocalUniformity.initialSegment N, b n * f ((S^[n]) y)) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          have hpos : 0 < n := (Finset.mem_Icc.mp hn).1
          simp [hb n hpos]
      rw [hsum, zero_div]
    rw [show orbitAverage S b f y = (fun _ => 0) from funext hzero]
    exact tendsto_const_nhds
  have hT : T b := MToT.m_to_t.{v} b hbound (zero_piecewise b hb)
  exact ⟨zero_prime_distance b hb 1, hU, DyadicWindows.ordinaryImpliesLogarithmic b hbound hU,
    hO, zero_piecewise b hb, hE, hJ, hB, hbalanced,
    (OrdinaryV89.balancedCorrelations_iff_evenOrder_of_real b
      (fun n hn => by simp [hb n hn])).mp hbalanced,
    hT, fun A _ => zero_prime_distance b hb A, hprod⟩

end OrdinaryV89.SixConditions

universe v8_closure_fb29f156cd5837b3_u0
theorem _root_.«OrdinaryV89».«SixConditions».«sixConditions» : _root_.«OrdinaryV89».«SixConditionsSpec».«sixConditionsStatement».{v8_closure_fb29f156cd5837b3_u0} :=
  @_root_.«OrdinaryV89».«SixConditions».«sixConditions_conditional».{v8_closure_fb29f156cd5837b3_u0} (@_root_.«OrdinaryV89».«OrdinaryCycle».«ordinaryCycle».{v8_closure_fb29f156cd5837b3_u0}) (@_root_.«OrdinaryV89».«ShortContradiction».«primeImpliesLogarithmic»)
theorem _root_.«OrdinaryV89».«SixConditions».«zeroConditions» : _root_.«OrdinaryV89».«SixConditionsSpec».«zeroConditionsStatement».{v8_closure_fb29f156cd5837b3_u0} :=
  @_root_.«OrdinaryV89».«SixConditions».«zeroConditions_conditional».{v8_closure_fb29f156cd5837b3_u0}

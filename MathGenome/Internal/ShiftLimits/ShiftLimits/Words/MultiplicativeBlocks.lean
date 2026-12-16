import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.MultiplicativeBlocks
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.GapLimit
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.StructureGap
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.GapContinuity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.HeineCantor

import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.OrdinaryStructure
import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.FiniteBlocks
open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits

private theorem circleRow_phase (f : Phase) :
    ProcessSpec.circleRow (fun n : ℕ+ => f (n : ℕ)) = f.circleExtend := by
  funext h
  by_cases hh : 0 < h
  · simp [ProcessSpec.circleRow, Phase.circleExtend, hh]
  · simp [ProcessSpec.circleRow, Phase.circleExtend, hh, Int.toNat_of_nonpos (le_of_not_gt hh)]

theorem multiplicativeBlockCriterion_conditional
    (finiteBlocks : FiniteBlocksSpec.finiteBlockCriterionStatement)
    (ordinaryStructure : OrdinaryStructureSpec.statement) :
    MultiplicativeBlocksSpec.multiplicativeBlockCriterionStatement := by
  intro α coefficient hα hcoeff f
  have hrow := circleRow_phase f
  have h := (finiteBlocks α coefficient hα hcoeff (fun n : ℕ+ => f (n : ℕ))).mp
  simp only [hrow] at h
  exact h (ordinaryStructure f)

private theorem stationaryBlockGapLimit_from_gapLimit :
    StationaryBlocksSpec.stationaryBlockGapLimitStatement := by
  intro α coefficient hα hcoeff X hX
  let index (m : ℕ+) : ℕ := (m : ℕ) - 1
  have h_index : Tendsto index atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp tendsto_PNat_val_atTop_atTop
  refine ⟨(⨅ m : ℕ+, GroupingSpec.groupingInfimum α coefficient
    (ProcessSpec.wordLaw (m : ℕ) X) / (m : ℕ)) - ArcSpec.arcEntropyRate α X, ?_⟩
  have h := (groupingGap_limit α coefficient hα hcoeff X hX).comp h_index
  have h_index_succ (m : ℕ+) : (⟨index m + 1, Nat.succ_pos _⟩ : ℕ+) = m := by
    apply Subtype.ext
    exact Nat.sub_add_cancel m.pos
  change Tendsto (fun m => StationaryBlocksSpec.normalizedGap α coefficient X
    ⟨index m + 1, Nat.succ_pos _⟩) atTop _ at h
  simpa only [h_index_succ] using h

private theorem liminf_normalizedGap_eq_zero_of_noiseRepresentation
    (α coefficient : ℝ) (hα : ArcSpec.IsArcLength α) (hcoeff : 1 < coefficient)
    {X : ProcessSpec.ProcessLaw Circle} (hX : StructureSpec.HasNoiseRepresentation X) :
    liminf (StationaryBlocksSpec.normalizedGap α coefficient X) atTop = 0 := by
  obtain ⟨Y, ν, h⟩ := hX
  exact (structureGapLimit α coefficient hα hcoeff h).liminf_eq

private theorem noiseRepresentation_of_prefix_tendsto
    (finiteBlocks : FiniteBlocksSpec.finiteBlockCriterionStatement)
    (α coefficient : ℝ) (hα : ArcSpec.IsArcLength α) (hcoeff : 1 < coefficient)
    {X : ProcessSpec.ProcessLaw Circle} (hX : ProcessSpec.Stationary X)
    {a : ℕ+ → Circle}
    (ha : Tendsto (ProcessSpec.empiricalLaw (ProcessSpec.circleRow a)) atTop (𝓝 X))
    (hzero : liminf (StationaryBlocksSpec.normalizedGap α coefficient X) atTop = 0) :
    StructureSpec.HasNoiseRepresentation X := by
  obtain ⟨d, hd⟩ := stationaryBlockGapLimit_from_gapLimit α coefficient hα hcoeff X hX
  have hd₀ : d = 0 := hd.liminf_eq.symm.trans hzero
  subst d
  have hb := (finiteBlocks α coefficient hα hcoeff a).mpr
  have hAll := hb (by
    intro ε hε L
    obtain ⟨m, hm⟩ := ((eventually_ge_atTop L).and (hd.eventually_lt_const hε)).exists
    let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
    have hmpos : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.pos
    have hgap : GroupingSpec.groupingGap α coefficient (ProcessSpec.wordLaw (m : ℕ) X) <
        ε * (m : ℝ) := (div_lt_iff₀ hmpos).mp hm.2
    have hword : Continuous (ProcessSpec.word (E := Circle) (m : ℕ)) :=
      continuous_pi fun i => continuous_apply ((i : ℕ) : ℤ)
    have hw := (ProbabilityMeasure.continuous_map hword).continuousAt.tendsto.comp ha
    have hg := ((continuousGroupingGap α coefficient hα hcoeff).continuousAt.tendsto.comp hw)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hg.eventually_lt_const hgap)
    exact ⟨m, N₀, hm.1, fun N hN => ⟨m, hm.1, le_rfl, (hN₀ N hN).le⟩⟩)
  let cutoffs (j : ℕ) : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
  have hcut : Tendsto cutoffs atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (n : ℕ)] with j hj
    exact show (n : ℕ) ≤ j + 1 by omega
  exact hAll X ⟨cutoffs, tendsto_add_atTop_nat 1, ha.comp hcut⟩

noncomputable section

open scoped InnerProductSpace BigOperators Uniformity
open Set TopologicalSpace

open private measurePreserving_translate from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private integral_uniformPrefix_eq_sum from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

private abbrev CirclePath := ProcessSpec.Path Circle

/-- A continuous observation on the compact full shift is nearly determined by a finite window. -/
private theorem finite_window
    {E : Type*} [NormedAddCommGroup E] (g : CirclePath → E) (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ x y : CirclePath,
      (∀ i : ℤ, |i| ≤ (R : ℤ) → x i = y i) → ‖g x - g y‖ < ε := by
  classical
  have he : {p : CirclePath × CirclePath | dist (g p.1) (g p.2) < ε} ∈
      𝓤 CirclePath := (CompactSpace.uniformContinuous_of_continuous hg) (Metric.dist_mem_uniformity hε)
  rw [Pi.uniformity] at he
  obtain ⟨S, hS⟩ := (mem_iInf_finite _).mp he
  obtain ⟨U, hU, hEq⟩ := mem_iInf_finset.mp hS
  refine ⟨S.sup Int.natAbs, fun x y hxy => ?_⟩
  rw [← dist_eq_norm]
  have hmem : (x, y) ∈ ⋂ i ∈ S, U i := by
    simp only [Set.mem_iInter]
    intro i hi
    obtain ⟨V, hV, hVU⟩ := mem_comap.mp (hU i hi)
    apply hVU
    have hle : i.natAbs ≤ (S.sup Int.natAbs : ℕ) := Finset.le_sup (f := Int.natAbs) hi
    have hle' : |i| ≤ ((S.sup Int.natAbs : ℕ) : ℤ) := by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hle)
    change (x i, y i) ∈ V
    rw [hxy i hle']
    exact refl_mem_uniformity hV
  rw [← hEq] at hmem
  exact hmem

private def translatedPath (x : CirclePath) (r : ℕ) : CirclePath :=
  fun i => x (i + r)

private def stitchedRow (x : ℕ → CirclePath) (n : ℕ+) : Circle :=
  let j := (n : ℕ) - 1
  x j.sqrt ((j : ℤ) - (j.sqrt : ℤ) ^ 2)

private theorem stitchedRow_agrees (x : ℕ → CirclePath) (k r R : ℕ)
    (h₁ : R ≤ r) (h₂ : r + R < 2 * k + 1) (i : ℤ) (hi : |i| ≤ (R : ℤ)) :
    ProcessSpec.shiftedRow (ProcessSpec.circleRow (stitchedRow x)) (k ^ 2 + r + 1) i =
      translatedPath (x k) r i := by
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  have hsquare : 0 ≤ (k : ℤ)^2 := sq_nonneg _
  have klo : (k : ℤ)^2 ≤ (k : ℤ)^2 + r + i := by omega
  have khi : (k : ℤ)^2 + r + i < (k : ℤ)^2 + (2 * k + 1) := by omega
  have hjpos : 0 < ((k ^ 2 + r + 1 : ℕ) : ℤ) + i := by push_cast; omega
  simp only [ProcessSpec.shiftedRow, ProcessSpec.circleRow, dite_eq_left hjpos,
    stitchedRow, translatedPath]
  let j : ℕ := (((k ^ 2 + r + 1 : ℕ) : ℤ) + i).toNat - 1
  have hj : (j : ℤ) = (k : ℤ)^2 + r + i := by
    change (((((k ^ 2 + r + 1 : ℕ) : ℤ) + i).toNat - 1 : ℕ) : ℤ) = _
    have heNat : 1 ≤ (((k ^ 2 + r + 1 : ℕ) : ℤ) + i).toNat := by omega
    rw [Int.ofNat_sub heNat]
    have heCast := Int.toNat_of_nonneg hjpos.le
    push_cast at heCast ⊢
    omega
  have hk : j.sqrt = k := by
    apply Eq.symm
    apply (Nat.eq_sqrt').mpr
    constructor
    · exact_mod_cast (show (k : ℤ)^2 ≤ j by omega)
    · exact_mod_cast (show (j : ℤ) < ((k : ℤ) + 1)^2 by nlinarith only [khi, hj])
  change x j.sqrt ((j : ℤ) - (j.sqrt : ℤ)^2) = x k (i + r)
  rw [hk, hj]
  congr 1
  ring

/-- Each orbit block has mean zero by stationarity. Choose its starting path so
that its inner product with the previous sum is nonpositive. -/
private theorem greedy_blocks {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (X : ProcessSpec.ProcessLaw Circle) (hX : ProcessSpec.Stationary X)
    (g : CirclePath → E) (hg : Continuous g) {B : ℝ}
    (hb : ∀ x, ‖g x‖ ≤ B) (hmean : ∫ x, g x ∂(X : Measure CirclePath) = 0) :
    ∃ x : ℕ → CirclePath, ∀ n : ℕ,
      ‖∑ k ∈ Finset.range n, ∑ r ∈ Finset.range (2 * k + 1), g (translatedPath (x k) r)‖ ^ 2
        ≤ B^2 * (n : ℝ)^3 * 4 := by
  let A (k : ℕ) (x : CirclePath) := ∑ r ∈ Finset.range (2 * k + 1), g (translatedPath x r)
  have ha k : Continuous (A k) :=
    continuous_finsetSum _ fun r _ => hg.comp (continuous_pi fun i => continuous_apply (i + r))
  have haMean k : ∫ x, A k x ∂(X : Measure CirclePath) = 0 := by
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro r _
      have hpres := measurePreserving_translate X hX (r : ℤ)
      calc
        _ = ∫ x, g x ∂Measure.map (translatedPath · r) (X : Measure CirclePath) :=
          (integral_map hpres.measurable.aemeasurable hg.aestronglyMeasurable).symm
        _ = 0 := by
          rw [show Measure.map (translatedPath · r) (X : Measure CirclePath) = X from hpres.map_eq, hmean]
    · intro r _
      exact (hg.comp (continuous_pi fun i => continuous_apply (i + r))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hchoose (k : ℕ) (v : E) : ∃ x, inner ℝ v (A k x) ≤ 0 := by
    let L : E →L[ℝ] ℝ := innerSL ℝ v
    have hInt : Integrable (A k) (X : Measure CirclePath) :=
      (ha k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨x, hx⟩ := exists_le_integral (L.integrable_comp hInt)
    refine ⟨x, hx.trans_eq ?_⟩
    rw [L.integral_comp_comm hInt, haMean, map_zero]
  choose next hnext using hchoose
  let v : ℕ → E := Nat.rec 0 fun k s => s + A k (next k s)
  let x (k : ℕ) := next k (v k)
  have he (n : ℕ) : v n = ∑ k ∈ Finset.range n, A k (x k) := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
  refine ⟨x, fun n => ?_⟩
  change ‖∑ k ∈ Finset.range n, A k (x k)‖ ^ 2 ≤ _
  rw [← he]
  induction n with
  | zero => simp [v]
  | succ n ih =>
    change ‖v n + A n (x n)‖^2 ≤ _
    rw [norm_add_sq_real]
    have hh : ‖A n (x n)‖ ≤ (2 * (n : ℝ) + 1) * B := by
      calc
        _ ≤ ∑ r ∈ Finset.range (2 * n + 1), ‖g (translatedPath (x n) r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.range (2 * n + 1), B := Finset.sum_le_sum fun r _ => hb _
        _ = _ := by simp [Nat.cast_add, Nat.cast_mul]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    push_cast
    have hstep : 4 * (n : ℝ)^3 + (2 * (n : ℝ) + 1)^2 ≤ 4 * ((n : ℝ) + 1)^3 := by
      nlinarith [sq_nonneg (n : ℝ)]
    have hstep' := mul_le_mul_of_nonneg_left hstep (sq_nonneg B)

    nlinarith [hnext n (v n)]

/-- Block boundaries occupy a vanishing fraction of the prefix. Interpolating
between square cutoffs controls the final partial block. -/
private theorem stitched_blocks_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : CirclePath → E) (hg : Continuous g) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖g x‖ ≤ B) (x : ℕ → CirclePath)
    (hx : ∀ n : ℕ,
      ‖∑ k ∈ Finset.range n, ∑ r ∈ Finset.range (2 * k + 1), g (translatedPath (x k) r)‖ ^ 2
        ≤ B^2 * (n : ℝ)^3 * 4) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ •
      ∑ j ∈ Finset.range N, g (ProcessSpec.shiftedRow (ProcessSpec.circleRow (stitchedRow x)) (j + 1)))
      atTop (𝓝 0) := by
  classical
  let w (j : ℕ) := g (ProcessSpec.shiftedRow (ProcessSpec.circleRow (stitchedRow x)) (j + 1))
  let S (N : ℕ) := ∑ j ∈ Finset.range N, w j
  let T (n : ℕ) := ∑ k ∈ Finset.range n, ∑ r ∈ Finset.range (2 * k + 1),
    g (translatedPath (x k) r)
  have hS (n d : ℕ) : S (n+d) = S n + ∑ j ∈ Finset.range d, w (n+j) := by
    simpa [S, Nat.add_comm] using Finset.sum_range_add w n d
  have hcut (n : ℕ) : (n + 1)^2 = n^2 + (2 * n + 1) := by ring
  have hnorm : Tendsto (fun n : ℕ => ‖T n‖ / ((n : ℝ)^2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => Real.sqrt (4 * B^2 / (n : ℝ))) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4*B^2)
      simpa [div_eq_mul_inv] using h.sqrt
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ ht
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow, div_le_iff₀ (by positivity)]
    calc
      _ ≤ B^2 * (n : ℝ)^3 * 4 := hx n
      _ = _ := by field_simp
  have herr (ε : ℝ) (hε : 0 < ε) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖S (n^2) - T n‖ ≤ ε * (n : ℝ)^2 + C*n := by
    obtain ⟨R, hR⟩ := finite_window g hg hε
    refine ⟨4*B*R, by positivity, ?_⟩
    intro n
    induction n with
    | zero => simp [S, T]
    | succ n ih =>
      let l := 2 * n + 1
      let δ (r : ℕ) := w (n^2 + r) - g (translatedPath (x n) r)
      have hδ (r) : ‖δ r‖ ≤ 2*B := by
        change ‖w (n^2+r) - g (translatedPath (x n) r)‖ ≤ 2*B
        have hwr : ‖w (n^2+r)‖ ≤ B := hb _
        have hgr := hb (translatedPath (x n) r)
        exact (norm_sub_le _ _).trans (by linarith)
      let good := Finset.Ico R (l-R)
      have hgood : good ⊆ Finset.range l := by
        intro r hr
        simp only [good, Finset.mem_Ico] at hr
        exact Finset.mem_range.mpr (hr.2.trans_le (Nat.sub_le ..))
      have hbad : ((Finset.range l) \ good).card ≤ 2*R := by
        rw [Finset.card_sdiff_of_subset hgood, Finset.card_range, Nat.card_Ico]
        omega
      have hδgood (r) (hr : r ∈ good) : ‖δ r‖ ≤ ε := by
        simp only [good, Finset.mem_Ico] at hr
        exact (hR _ _ (stitchedRow_agrees x n r R hr.1 (by omega))).le
      have hblock : ‖∑ r ∈ Finset.range l, δ r‖ ≤ ε * l + 4*B*R := by
        apply (norm_sum_le _ _).trans
        rw [← Finset.sum_sdiff hgood]
        have h₁ := Finset.sum_le_sum (s := (Finset.range l) \ good) (fun r _ => hδ r)
        have h₂ := Finset.sum_le_sum (s := good) hδgood
        simp only [Finset.sum_const, nsmul_eq_mul] at h₁ h₂
        have h₃ := mul_le_mul_of_nonneg_right (show
          (((Finset.range l) \ good).card : ℝ) ≤ 2*R by exact_mod_cast hbad) (by positivity : 0 ≤ 2*B)
        have h₄ := mul_le_mul_of_nonneg_right (show (good.card : ℝ) ≤ l by
          exact_mod_cast (Finset.card_le_card hgood).trans_eq (Finset.card_range l)) hε.le
        linarith
      have he : S ((n+1)^2) - T (n+1) =
          (S (n^2) - T n) + ∑ r ∈ Finset.range l, δ r := by
        rw [hcut, hS, show T (n+1) = T n + _ from Finset.sum_range_succ ..]
        simp only [δ, Finset.sum_sub_distrib]
        abel
      rw [he]
      exact (norm_add_le _ _).trans ((add_le_add ih hblock).trans (by push_cast [l]; ring_nf; linarith))
  have hSquares : Tendsto (fun n : ℕ => ‖S (n^2)‖ / ((n : ℝ)^2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C, hC, hCe⟩ := herr (ε/3) (by positivity)
    have ht : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    filter_upwards [hnorm.eventually_lt_const (show 0 < ε/3 by positivity),
      ht.eventually_lt_const (show 0 < ε/3 by positivity),
      eventually_ge_atTop (1 : ℕ)] with n hn htN hnpos
    have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (‖S (n^2) - T n‖ + ‖T n‖) / ((n : ℝ)^2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa using norm_add_le (S (n^2) - T n) (T n)
      _ ≤ (ε/3 * (n : ℝ)^2 + C*n + ‖T n‖) / ((n : ℝ)^2) :=
        div_le_div_of_nonneg_right (add_le_add_left (hCe n) _) (by positivity)
      _ = ε/3 + C/n + ‖T n‖ / ((n : ℝ)^2) := by field_simp
      _ < ε := by linarith
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.mpr fun k => (eventually_ge_atTop (k^2)).mono fun n hn => Nat.le_sqrt'.mpr hn
  have hsmall : Tendsto (fun n : ℕ => (3*B) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (3*B)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(hSquares.comp hsqrt).eventually_lt_const (show 0 < ε/2 by positivity),
    (hsmall.comp hsqrt).eventually_lt_const (show 0 < ε/2 by positivity),
    (tendsto_atTop.mp hsqrt 1)] with N hN hSN hk
  let n := N.sqrt
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hle : n^2 ≤ N := Nat.sqrt_le' N
  have hNp : (0 : ℝ) < N := by exact_mod_cast (Nat.sqrt_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hk))
  have hd : N - n^2 ≤ 2*n := by
    have := Nat.lt_succ_sqrt' N
    rw [show N.sqrt.succ = n+1 from rfl, hcut] at this
    omega
  have htail : ‖S N‖ ≤ ‖S (n^2)‖ + (3*(n : ℝ))*B := by
    have he : S N = S (n^2) + ∑ j ∈ Finset.range (N-n^2), w (n^2+j) := by
      rw [← hS, Nat.add_sub_of_le hle]
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    calc
      _ ≤ ∑ j ∈ Finset.range (N-n^2), ‖w (n^2+j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (N-n^2), B := Finset.sum_le_sum fun _ _ => hb _
      _ = ((N-n^2 : ℕ) : ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have hd' : ((N-n^2 : ℕ) : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast hd
        linarith) hB
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp)]
  change (N : ℝ)⁻¹ * ‖S N‖ < ε
  rw [← div_eq_inv_mul]
  calc
    _ ≤ (‖S (n^2)‖ + (3*(n : ℝ))*B) / (N : ℝ) :=
      div_le_div_of_nonneg_right htail hNp.le
    _ ≤ (‖S (n^2)‖ + (3*(n : ℝ))*B) / ((n : ℝ)^2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hle)
    _ = ‖S (n^2)‖ / ((n : ℝ)^2) + 3*B/n := by field_simp
    _ < ε := add_halves ε ▸ add_lt_add hN hSN

private abbrev TestSpace := lp (fun _ : ℕ => ℝ) 2

local instance : MeasurableSpace TestSpace := borel TestSpace
local instance : BorelSpace TestSpace := ⟨rfl⟩

private def testWeight (f : ℕ → C(CirclePath, ℝ)) (i : ℕ) : ℝ :=
  (1/2 : ℝ)^i / (1 + ‖f i‖)

private theorem testWeight_pos (f : ℕ → C(CirclePath, ℝ)) (i : ℕ) :
    0 < testWeight f i := by unfold testWeight; positivity

private def testVector (f : ℕ → C(CirclePath, ℝ)) (v : ℕ → ℝ) : TestSpace :=
  ∑' i, lp.single 2 i (testWeight f i * v i)

private theorem testTerm_norm (f : ℕ → C(CirclePath, ℝ)) {v : ℕ → ℝ}
    (hv : ∀ i, ‖v i‖ ≤ ‖f i‖) (i : ℕ) :
    ‖(lp.single 2 i (testWeight f i * v i) : TestSpace)‖ ≤ (1/2 : ℝ)^i := by
  rw [lp.norm_single (by norm_num), norm_mul, Real.norm_of_nonneg (testWeight_pos f i).le]
  unfold testWeight
  calc
    _ ≤ ((1/2 : ℝ)^i / (1 + ‖f i‖)) * (1 + ‖f i‖) := by gcongr; linarith [hv i]
    _ = _ := div_mul_cancel₀ _ (by positivity)

private theorem testVector_norm (f : ℕ → C(CirclePath, ℝ)) {v : ℕ → ℝ}
    (hv : ∀ i, ‖v i‖ ≤ ‖f i‖) : ‖testVector f v‖ ≤ 2 := by
  have hs : Summable (fun i : ℕ => (1/2 : ℝ)^i) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc
    _ ≤ ∑' i, ‖(lp.single 2 i (testWeight f i * v i) : TestSpace)‖ :=
      norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (testTerm_norm f hv) hs)
    _ ≤ ∑' i, (1/2 : ℝ)^i := Summable.tsum_le_tsum (testTerm_norm f hv)
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (testTerm_norm f hv) hs) hs
    _ = _ := by rw [tsum_geometric_of_norm_lt_one (by norm_num)]; norm_num

private theorem testVector_apply (f : ℕ → C(CirclePath, ℝ)) {v : ℕ → ℝ}
    (hv : ∀ i, ‖v i‖ ≤ ‖f i‖) (i : ℕ) :
    testVector f v i = testWeight f i * v i := by
  let L : TestSpace →L[ℝ] ℝ := lp.evalCLM ℝ _ 2 i
  have hs : Summable (fun j : ℕ => (1/2 : ℝ)^j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  change L (∑' j, lp.single 2 j (testWeight f j * v j)) = _
  rw [L.map_tsum (Summable.of_norm_bounded hs (testTerm_norm f hv)), tsum_eq_single i]
  · change (lp.single 2 i (testWeight f i * v i) : TestSpace) i = _
    simp
  · intro j hj
    change (lp.single 2 j (testWeight f j * v j) : TestSpace) i = 0
    simp [Pi.single_eq_of_ne hj.symm]

private theorem continuous_testVector (f : ℕ → C(CirclePath, ℝ))
    {Ω : Type*} [TopologicalSpace Ω] (v : ℕ → Ω → ℝ) (hv : ∀ i, Continuous (v i))
    (hb : ∀ x i, ‖v i x‖ ≤ ‖f i‖) : Continuous (fun x => testVector f (fun i => v i x)) := by
  apply continuous_tsum
  · intro i
    exact (lp.isometry_single (p := 2) i).continuous.comp (continuous_const.mul (hv i))
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)
  · intro i x
    exact testTerm_norm f (hb x) i

private theorem norm_integral_test_le (f : C(CirclePath, ℝ)) (μ : ProcessSpec.ProcessLaw Circle) :
    ‖∫ x, f x ∂(μ : Measure CirclePath)‖ ≤ ‖f‖ := by
  simpa using norm_integral_le_of_norm_le_const
    (μ := (μ : Measure CirclePath)) (Eventually.of_forall f.norm_coe_le_norm)

private theorem continuous_integral_test (μ : ProcessSpec.ProcessLaw Circle) :
    Continuous (fun f : C(CirclePath, ℝ) => ∫ x, f x ∂(μ : Measure CirclePath)) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact norm_integral_test_le (f-g) μ

private theorem integral_encoded (f : ℕ → C(CirclePath, ℝ)) (μ : ProcessSpec.ProcessLaw Circle) :
    (∫ x, testVector f (fun i => f i x) ∂(μ : Measure CirclePath)) =
      testVector f (fun i => ∫ x, f i x ∂(μ : Measure CirclePath)) := by
  have hc := continuous_testVector f (fun i x => f i x) (fun i => (f i).continuous)
    (fun x i => (f i).norm_coe_le_norm x)
  ext i
  let L : TestSpace →L[ℝ] ℝ := lp.evalCLM ℝ _ 2 i
  change L (∫ x, testVector f (fun i => f i x) ∂(μ : Measure CirclePath)) = _
  rw [← L.integral_comp_comm (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [show ∀ v : TestSpace, L v = v i from fun v => rfl]
  simp_rw [testVector_apply f (fun j => (f j).norm_coe_le_norm _) i]
  rw [integral_const_mul, testVector_apply f (fun j => norm_integral_test_le (f j) μ)]

/-- A countable dense family of tests embeds weak convergence into a Hilbert
space, so one choice of orbit blocks works for all tests at once. -/
private theorem exists_prefix_tendsto (X : ProcessSpec.ProcessLaw Circle)
    (hX : ProcessSpec.Stationary X) :
    ∃ a : ℕ+ → Circle, Tendsto (ProcessSpec.empiricalLaw (ProcessSpec.circleRow a)) atTop (𝓝 X) := by
  obtain ⟨f, hf⟩ := exists_dense_seq C(CirclePath, ℝ)
  let lawVector (μ : ProcessSpec.ProcessLaw Circle) :=
    testVector f (fun i => ∫ x, f i x ∂(μ : Measure CirclePath))
  have hcLaw : Continuous lawVector :=
    continuous_testVector f _ (fun i => ProbabilityMeasure.continuous_integral_continuousMap (f i))
      (fun μ i => norm_integral_test_le (f i) μ)
  have hiLaw : Function.Injective lawVector := by
    intro μ ν h
    have htest : ∀ i, (∫ x, f i x ∂(μ : Measure CirclePath)) = ∫ x, f i x ∂(ν : Measure CirclePath) := by
      intro i
      have hi := congrArg (fun v : TestSpace => v i) h
      change testVector f _ i = testVector f _ i at hi
      rw [testVector_apply f (fun j => norm_integral_test_le (f j) μ),
        testVector_apply f (fun j => norm_integral_test_le (f j) ν)] at hi
      exact mul_left_cancel₀ (testWeight_pos f i).ne' hi
    have he :=
      hf.equalizer (continuous_integral_test μ) (continuous_integral_test ν) (funext htest)
    apply Subtype.ext
    exact ext_of_forall_integral_eq_of_IsFiniteMeasure
      (μ := (μ : Measure CirclePath)) (ν := (ν : Measure CirclePath))
      (fun u => congrFun he u.toContinuousMap)
  let g (x : CirclePath) := testVector f (fun i => f i x) - lawVector X
  have hc : Continuous g := (continuous_testVector f (fun i x => f i x)
    (fun i => (f i).continuous) (fun x i => (f i).norm_coe_le_norm x)).sub continuous_const
  have hb : ∀ x, ‖g x‖ ≤ 4 := by
    intro x
    have hpath := testVector_norm f (fun i => (f i).norm_coe_le_norm x)
    have hlaw : ‖lawVector X‖ ≤ 2 := testVector_norm f (fun i => norm_integral_test_le (f i) X)
    exact (norm_sub_le _ _).trans (by linarith)
  have hmean : ∫ x, g x ∂(X : Measure CirclePath) = 0 := by
    have hc' := continuous_testVector f (fun i x => f i x)
      (fun i => (f i).continuous) (fun x i => (f i).norm_coe_le_norm x)
    rw [show g = _ from rfl, integral_sub
      (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const (lawVector X)), integral_const, integral_encoded]
    simp [lawVector]
  obtain ⟨x, hx⟩ := greedy_blocks X hX g hc hb hmean
  let a := stitchedRow x
  have h := (stitched_blocks_tendsto g hc (by norm_num) hb x hx).comp tendsto_PNat_val_atTop_atTop
  refine ⟨a, (hcLaw.isClosedEmbedding hiLaw).tendsto_nhds_iff.mpr ?_⟩
  have havg (N : ℕ+) : lawVector (ProcessSpec.empiricalLaw (ProcessSpec.circleRow a) N) -
      lawVector X = ((N : ℝ)⁻¹) •
        ∑ j ∈ Finset.range (N : ℕ), g (ProcessSpec.shiftedRow (ProcessSpec.circleRow a) (j+1)) := by
    apply lp.ext
    funext i
    let L : TestSpace →L[ℝ] ℝ := lp.evalCLM ℝ _ 2 i
    change L (_ - _) = L (((N : ℝ)⁻¹) • _)
    rw [map_sub, map_smul, map_sum]
    have hval (μ : ProcessSpec.ProcessLaw Circle) :
        L (lawVector μ) = testWeight f i * (∫ y, f i y ∂(μ : Measure CirclePath)) :=
      testVector_apply f (fun j => norm_integral_test_le (f j) μ) i
    have hgi (y : CirclePath) : L (g y) = testWeight f i * f i y - L (lawVector X) := by
      change L (_ - _) = _
      rw [map_sub]
      exact congrArg (· - L (lawVector X))
        (testVector_apply f (fun j => (f j).norm_coe_le_norm y) i)
    simp_rw [hgi, hval, smul_eq_mul]
    change _ * (∫ y, f i y ∂Measure.map (ProcessSpec.shiftedRow (ProcessSpec.circleRow a))
      (ProcessSpec.uniformPrefix N : Measure ℕ)) - _ = _
    rw [integral_map (measurable_of_countable _).aemeasurable (f i).continuous.aestronglyMeasurable,
      integral_uniformPrefix_eq_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [(show (N : ℝ) ≠ 0 by positivity)]
  have hlim := h.congr fun n => (havg n).symm
  simpa [Function.comp_def] using hlim.add (tendsto_const_nhds (x := lawVector X))

end

theorem finiteBlockTheorem_conditional
    (finiteBlocks : FiniteBlocksSpec.finiteBlockCriterionStatement)
    (ordinaryStructure : OrdinaryStructureSpec.statement) :
    MultiplicativeBlocksSpec.finiteBlockTheoremStatement := by
  refine ⟨stationaryBlockGapLimit_from_gapLimit, ?_, finiteBlocks,
    multiplicativeBlockCriterion_conditional finiteBlocks ordinaryStructure⟩
  intro α coefficient hα hcoeff X hX
  refine ⟨liminf_normalizedGap_eq_zero_of_noiseRepresentation α coefficient hα hcoeff, ?_⟩
  intro hzero
  obtain ⟨a, ha⟩ := exists_prefix_tendsto X hX
  exact noiseRepresentation_of_prefix_tendsto finiteBlocks α coefficient hα hcoeff hX ha hzero

end ShiftLimits

theorem _root_.«ShiftLimits».«finiteBlockTheorem» : _root_.«ShiftLimits».«MultiplicativeBlocksSpec».«finiteBlockTheoremStatement» :=
  @_root_.«ShiftLimits».«finiteBlockTheorem_conditional» (@_root_.«ShiftLimits».«finiteBlockCriterion») (@_root_.«ShiftLimits».«ordinaryStructure»)
theorem _root_.«ShiftLimits».«multiplicativeBlockCriterion» : _root_.«ShiftLimits».«MultiplicativeBlocksSpec».«multiplicativeBlockCriterionStatement» :=
  @_root_.«ShiftLimits».«multiplicativeBlockCriterion_conditional» (@_root_.«ShiftLimits».«finiteBlockCriterion») (@_root_.«ShiftLimits».«ordinaryStructure»)

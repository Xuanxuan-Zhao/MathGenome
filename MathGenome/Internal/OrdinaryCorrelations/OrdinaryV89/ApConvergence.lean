import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApConvergence
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89.ApConvergence

open Specs.OrdinaryV89.ApConvergence

theorem simpleIntegralLevels : SimpleIntegralLevels := by
  intro α _ μ s
  refine ⟨s.measurableSet_fiber, ?_, s.lintegral_eq_lintegral μ⟩
  intro r t hrt
  refine Set.disjoint_left.2 fun x hr ht => hrt ?_
  exact (Set.mem_singleton_iff.1 hr).symm.trans (Set.mem_singleton_iff.1 ht)

theorem simpleIntegralCommonRefinement : SimpleIntegralCommonRefinement := by
  intro α _ μ s t
  rw [SimpleFunc.add_eq_map₂, SimpleFunc.map_lintegral]
  refine Finset.sum_congr rfl ?_
  rintro ⟨r, t⟩ _
  rw [SimpleFunc.pair_preimage_singleton]

theorem simpleIntegralLinear : SimpleIntegralLinear := by
  classical
  intro α _ μ ι I c s
  induction I using Finset.induction_on with
  | empty =>
    simp [← SimpleFunc.lintegral_eq_lintegral]
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, SimpleFunc.add_lintegral,
      SimpleFunc.const_mul_lintegral, ih]

theorem simpleIntegralMonotone : SimpleIntegralMonotone := by
  intro α _ μ s t h
  exact SimpleFunc.lintegral_mono_fun h

theorem lowerIntegralConvention : LowerIntegralConvention := by
  intro α _ μ f
  rw [MeasureTheory.lintegral_def]

private noncomputable def dyadicGrid (n k : ℕ) : ℝ≥0∞ :=
  (k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n

private theorem dyadicGrid_succ (n k : ℕ) : dyadicGrid (n + 1) (k * 2) = dyadicGrid n k := by
  rw [dyadicGrid, dyadicGrid, Nat.cast_mul, Nat.cast_ofNat, pow_succ,
    ENNReal.mul_div_mul_right _ _ (by norm_num) (by simp)]

/-- A grid value below any positive real bound can exceed any smaller nonnegative lower bound. -/
private theorem exists_dyadicGrid_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ n k : ℕ, k ≤ n * 2 ^ n ∧ ENNReal.ofReal a < dyadicGrid n k ∧
      dyadicGrid n k ≤ ENNReal.ofReal b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max b (1 / (b - a)))
  have hd : 0 < b - a := sub_pos.mpr hab
  have hpow : (n : ℝ) < 2 ^ n := by exact_mod_cast n.lt_two_pow_self
  have hscale : 1 < (b - a) * (2 : ℝ) ^ n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp ((le_max_right b _).trans_lt (hn.trans hpow))
  let k := ⌊b * (2 : ℝ) ^ n⌋₊
  have hb : 0 ≤ b := ha.trans hab.le
  have hfloor : (k : ℝ) ≤ b * 2 ^ n := Nat.floor_le (by positivity)
  have hnext : b * (2 : ℝ) ^ n < k + 1 := Nat.lt_floor_add_one _
  have hk : k ≤ n * 2 ^ n := by
    exact_mod_cast hfloor.trans ((mul_le_mul_of_nonneg_right
      ((le_max_left b _).trans hn.le) (by positivity)) :
      b * (2 : ℝ) ^ n ≤ (n : ℝ) * 2 ^ n)
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hval : dyadicGrid n k = ENNReal.ofReal ((k : ℝ) / 2 ^ n) := by
    rw [dyadicGrid, ENNReal.ofReal_div_of_pos hpos]
    simp
  have hal : a < (k : ℝ) / 2 ^ n := by
    apply (lt_div_iff₀ hpos).2
    rw [sub_mul] at hscale
    linarith
  refine ⟨n, k, hk, ?_, ?_⟩
  · rw [hval]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).2 hal
  · rw [hval]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos).2 hfloor)

theorem dyadicSimpleApproximation : DyadicSimpleApproximation := by
  classical
  intro α _ f hf
  let s (n : ℕ) := SimpleFunc.approx (dyadicGrid n) f (n * 2 ^ n + 1)
  have hs (n : ℕ) (x : α) : IsGreatest
      {r : ℝ≥0∞ | r ≤ f x ∧ ∃ k : ℕ, k ≤ n * 2 ^ n ∧ r = dyadicGrid n k}
      (s n x) := by
    change IsGreatest _ (SimpleFunc.approx (dyadicGrid n) f (n * 2 ^ n + 1) x)
    rw [SimpleFunc.approx_apply x hf]
    have hzero : 0 ∈ {r : ℝ≥0∞ | r ≤ f x ∧
        ∃ k : ℕ, k ≤ n * 2 ^ n ∧ r = dyadicGrid n k} :=
      ⟨zero_le, 0, Nat.zero_le _, by simp [dyadicGrid]⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup (Finset.range (n * 2 ^ n + 1))
        Finset.nonempty_range_add_one
        (fun k => @ite _ (dyadicGrid n k ≤ f x) (Classical.propDecidable _) (dyadicGrid n k) 0)
      rw [he]
      split_ifs with h
      · exact ⟨h, k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), rfl⟩
      · exact hzero
    · rintro r ⟨hr, k, hk, rfl⟩
      have hmem : k ∈ Finset.range (n * 2 ^ n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)
      simpa only [ite_eq_left hr] using
        (Finset.le_sup (f := fun k =>
          @ite _ (dyadicGrid n k ≤ f x) (Classical.propDecidable _) (dyadicGrid n k) 0) hmem)
  refine ⟨s, monotone_nat_of_le_succ ?_, hs, ?_⟩
  · intro n x
    obtain ⟨hle, k, hk, he⟩ := (hs n x).1
    refine (hs (n + 1) x).2 ⟨hle, k * 2, ?_, he.trans (dyadicGrid_succ n k).symm⟩
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right 2 (Nat.le_trans hk (Nat.mul_le_mul_right _ (Nat.le_succ n)))
  · intro x
    apply le_antisymm (iSup_le fun n => (hs n x).1.1)
    by_contra! h
    obtain ⟨q, _, hq, hq'⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    let a := (⨆ n, s n x).toReal
    let b : ℝ := Real.toNNReal q
    have ht : (⨆ n, s n x) ≠ ∞ := ne_top_of_lt h
    have ha : ENNReal.ofReal a = ⨆ n, s n x := ENNReal.ofReal_toReal ht
    have hb : ENNReal.ofReal b = (Real.toNNReal q : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    have hab : a < b := (ENNReal.lt_ofReal_iff_toReal_lt ht).mp (hb.symm ▸ hq)
    obtain ⟨n, k, hk, hlt, hle⟩ := exists_dyadicGrid_between (a := a) (b := b)
      ENNReal.toReal_nonneg hab
    have hgrid := (hs n x).2 ⟨hle.trans (hb.symm ▸ hq'.le), k, hk, rfl⟩
    rw [ha] at hlt
    exact hlt.not_ge (hgrid.trans (le_iSup (fun n => s n x) n))

theorem nonnegativeMonotoneConvergence : NonnegativeMonotoneConvergence := by
  intro α _ μ F hF hmono
  refine ⟨lintegral_iSup' hF hmono, ?_⟩
  exact lintegral_tendsto_of_tendsto_of_monotone hF hmono
    (hmono.mono fun _ hx => tendsto_atTop_iSup hx)

theorem nonnegativeSeriesIntegral : NonnegativeSeriesIntegral := by
  intro α _ μ F hF
  exact lintegral_tsum hF

theorem fatou : Fatou := by
  intro α _ μ F hF
  exact lintegral_liminf_le' hF

theorem realIntegralParts : RealIntegralParts := by
  intro α _ μ f hf
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf

theorem complexIntegralParts : ComplexIntegralParts := by
  intro α _ μ f hf
  exact (integral_re_add_im hf).symm

theorem dominatedL1Convergence : DominatedL1Convergence := by
  intro α _ μ E _ F f g hF hg hdom hlim
  have hf := aestronglyMeasurable_of_tendsto_ae _ hF hlim
  refine ⟨fun n => hg.mono' (hF n) (hdom n),
    ⟨hf, hasFiniteIntegral_of_dominated_convergence hg.hasFiniteIntegral hdom hlim⟩, ?_⟩
  have heq (n : ℕ) : eLpNorm (F n - f) 1 μ = ∫⁻ x, ‖F n x - f x‖ₑ ∂μ :=
    eLpNorm_one_eq_lintegral_enorm ((hF n).sub hf)
  simpa only [heq, ofReal_norm] using
    tendsto_lintegral_norm_of_dominated_convergence hF hg.hasFiniteIntegral hdom hlim

theorem firstBorelCantelli : FirstBorelCantelli := by
  intro α _ μ E h
  exact ⟨measure_limsup_atTop_eq_zero h.ne, ae_finite_setOfPred_mem h.ne⟩

end OrdinaryV89.ApConvergence

import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineMoments
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimitiveForms
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PositiveCutoff
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PartialLog
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrbitDefs
import Mathlib.Topology.ContinuousMap.Compact

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrdinaryClassical
open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.AffineMoments

universe v
noncomputable section

private noncomputable def groupedFactor {k : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ClassicalFactor) (e : Fin k → ℕ) (P : AffineForm) :
    ArithmeticSequence := by
  classical
  exact if Odd (groupedExponent L e P) then
    if P ∈ moebiusGroups L f then moebius else liouville
  else
    if P ∈ moebiusGroups L f then fun n => moebius n ^ 2 else fun _ => 1

private theorem groupedFactor_oneBounded {k : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ClassicalFactor) (e : Fin k → ℕ) (P : AffineForm) :
    OneBounded (groupedFactor L f e P) := by
  classical
  unfold groupedFactor
  split <;> split
  · exact LocalUniformity.Arith.moebius_one_bounded
  · exact LocalUniformity.Arith.liouville_one_bounded
  · intro n hn
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (LocalUniformity.Arith.moebius_one_bounded n hn)
  · intro n _
    simp

private theorem groupedFactor_multiplicative {k : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ClassicalFactor) (e : Fin k → ℕ) (P : AffineForm) :
    Multiplicative (groupedFactor L f e P) := by
  classical
  unfold groupedFactor
  split <;> split
  · exact moebius_multiplicative
  · exact ⟨liouville_completelyMultiplicative.1,
      fun m n hm hn _ => liouville_completelyMultiplicative.2 m n hm hn⟩
  · refine ⟨by simp [moebius_multiplicative.1], ?_⟩
    intro m n hm hn hcop
    change moebius (m * n) ^ 2 = moebius m ^ 2 * moebius n ^ 2
    rw [moebius_multiplicative.2 m n hm hn hcop, mul_pow]
  · exact ⟨rfl, fun _ _ _ _ _ => (mul_one (1 : ℂ)).symm⟩

private theorem groupedFactor_eval {k : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ClassicalFactor) (e : Fin k → ℕ) (P : AffineForm)
    (m : ℤ) (hm : 0 < m) : by
    classical
    exact zeroExtend (groupedFactor L f e P) m =
      (if P ∈ moebiusGroups L f then zeroExtend moebius m ^ 2 else 1) *
      (if Odd (groupedExponent L e P) then zeroExtend liouville m else 1) := by
  classical
  simp only [zeroExtend_positive _ _ hm, groupedFactor]
  split <;> split <;> simp only [one_mul, mul_one,
    ← LocalUniformity.Arith.moebius_eq_sq_mul_liouville _ (by omega : 0 < m.toNat)]

private theorem groupedProduct_tail {k r : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ClassicalFactor) (e : Fin k → ℕ) (he : ∀ i, 0 < e i)
    (η : Fin r ≃ ↥(primitiveGroups L)) (n : ℕ)
    (hL : affineCutoff L ≤ n)
    (hP : affineCutoff (fun i => (η i).val) ≤ n) :
    affineProduct L (fun i m => (f i).sequence m ^ e i) n =
      contentCoefficient L f e * contentWeight L f n *
        affineProduct (fun i => (η i).val) (fun i => groupedFactor L f e (η i).val) n := by
  classical
  have hpL := affine_eval_pos_of_cutoff L (n : ℤ) (by exact_mod_cast hL)
  have hpP := affine_eval_pos_of_cutoff (fun i => (η i).val) (n : ℤ) (by exact_mod_cast hP)
  have hJ : moebiusGroups L f ⊆ primitiveGroups L := by
    unfold moebiusGroups primitiveGroups
    exact Finset.image_mono _ (Finset.filter_subset _ _)
  have hsq :
      (primitiveGroups L).filter (· ∈ moebiusGroups L f) = moebiusGroups L f := by
    ext P
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hJ h, h⟩⟩
  have hgroup :
      affineProduct (fun i => (η i).val) (fun i => groupedFactor L f e (η i).val) n =
        (∏ P ∈ moebiusGroups L f, zeroExtend moebius (P.eval n) ^ 2) *
        (∏ P ∈ (primitiveGroups L).filter (fun P => Odd (groupedExponent L e P)),
          zeroExtend liouville (P.eval n)) := by
    unfold affineProduct
    simp_rw [groupedFactor_eval L f e _ _ (hpP _)]
    rw [Finset.prod_mul_distrib]
    congr 1
    · calc
        _ = ∏ P ∈ primitiveGroups L,
            if P ∈ moebiusGroups L f then zeroExtend moebius (P.eval n) ^ 2 else 1 := by
          rw [← Finset.prod_coe_sort (s := primitiveGroups L)]
          exact η.prod_comp (fun Q : ↥(primitiveGroups L) =>
            if Q.val ∈ moebiusGroups L f then zeroExtend moebius (Q.val.eval n) ^ 2 else 1)
        _ = _ := by rw [← Finset.prod_filter, hsq]
    · rw [Finset.prod_filter, ← Finset.prod_coe_sort (s := primitiveGroups L)]
      exact η.prod_comp (fun Q : ↥(primitiveGroups L) =>
        if Odd (groupedExponent L e Q.val) then zeroExtend liouville (Q.val.eval n) else 1)
  rw [hgroup, ← mul_assoc, ← remove_content L f e n he hpL]
  unfold affineProduct
  exact Finset.prod_congr rfl fun i _ => by
    simp only [zeroExtend_positive _ _ (hpL i)]

private theorem boundedPeriodic_mul {a w : ArithmeticSequence}
    (ha : BoundedPeriodic a) (hw : BoundedPeriodic w) :
    BoundedPeriodic (fun n => a n * w n) := by
  obtain ⟨⟨A, hA, hAb⟩, p, hp, hpa⟩ := ha
  obtain ⟨⟨C, hC, hCb⟩, q, hq, hqw⟩ := hw
  refine ⟨⟨A * C, mul_nonneg hA hC, fun n hn => ?_⟩, p * q, Nat.mul_pos hp hq, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hAb n hn) (hCb n hn) (norm_nonneg _) hA
  · intro n hn
    have hshift {u : ArithmeticSequence} {d : ℕ}
        (h : ∀ n : ℕ, 0 < n → u (n + d) = u n) (m : ℕ) :
        u (n + m * d) = u n := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]
    change a (n + p * q) * w (n + p * q) = a n * w n
    rw [hshift hqw p, Nat.mul_comm p q, hshift hpa q]

private theorem sum_le_cutoff (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) {K : ℕ}
    (hz : ∀ n, K ≤ n → d n = 0) (s : Finset ℕ) :
    ∑ n ∈ s, d n ≤ ∑ n ∈ Finset.range K, d n := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n => n < K) d]
  have hzero : ∑ n ∈ s.filter (fun n => ¬ n < K), d n = 0 :=
    Finset.sum_eq_zero fun n hn => hz n (Nat.le_of_not_lt (Finset.mem_filter.mp hn).2)
  rw [hzero, add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) (fun n _ _ => hd n)

private theorem prefix_transfer {B G : ArithmeticSequence} {K : ℕ}
    (h : ∀ n, K ≤ n → B n = G n) (a : ArithmeticSequence)
    (hG : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n => a n * G n)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n => a n * B n)) atTop (𝓝 0) := by
  let E (n : ℕ) := ‖a n * B n - a n * G n‖
  let C := ∑ n ∈ Finset.range K, E n
  have hE (N : ℕ) : ∑ n ∈ prefixIndices (N : ℝ), E n ≤ C :=
    sum_le_cutoff E (fun _ => norm_nonneg _)
      (fun n hn => by simp [E, h n hn]) _
  let A (b : ArithmeticSequence) (N : ℕ) := prefixAverage (N : ℝ) (fun n => a n * b n)
  have hbound (N : ℕ) : ‖A B N - A G N‖ ≤ C / (N : ℝ) := by
    dsimp only [A, prefixAverage]
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg N)]
    exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (hE N)) (Nat.cast_nonneg _)
  have hdiff : Tendsto (fun N => A B N - A G N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (fun _ => norm_nonneg _) hbound
  change Tendsto (A G) atTop (𝓝 0) at hG
  simpa only [zero_add, sub_add_cancel] using hdiff.add hG

private theorem partition_transfer {B G : ArithmeticSequence} {K : ℕ}
    (h : ∀ n, K ≤ n → B n = G n) (hG : M.{v} G) : M.{v} B := by
  intro Y _ _ _ T hT hzero f a ha P hP
  let E (n : ℕ) := ‖a n * (B n - G n)‖ * ‖f‖
  let C := ∑ n ∈ Finset.range K, E n
  let A (b : ArithmeticSequence) (N : ℕ) :=
    piecewiseAverage T a (fun n y => b n * f y) (P N)
  have hE (N : ℕ) : ∑ n ∈ LocalUniformity.initialSegment N, E n ≤ C :=
    sum_le_cutoff E (fun _ => by positivity) (fun n hn => by simp [E, h n hn]) _
  let row (b : ArithmeticSequence) (I : IntegerInterval) (y : Y) : ℂ :=
    ∑ n ∈ I.indices, a n * (b n * f ((T^[n - I.lower]) y))
  have hrow (I : IntegerInterval) :
      BddAbove (Set.range (fun y => ‖row G I y‖)) :=
    boundedOrbitRows_of_continuous T hT a (fun n y => G n * f y)
      (fun _ => continuous_const.mul f.continuous) I
  have hblock (I : IntegerInterval) :
      (⨆ y, ‖row B I y‖) ≤ (⨆ y, ‖row G I y‖) + ∑ n ∈ I.indices, E n := by
    apply ciSup_le
    intro y
    have herr : ‖row B I y - row G I y‖ ≤ ∑ n ∈ I.indices, E n := by
      unfold row
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [← mul_sub, ← sub_mul, ← mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
    calc
      ‖row B I y‖ ≤ ‖row G I y‖ + ‖row B I y - row G I y‖ := by
        simpa only [add_sub_cancel] using norm_add_le (row G I y) (row B I y - row G I y)
      _ ≤ _ := add_le_add (le_ciSup (hrow I) y) herr
  have hbound (N : ℕ) : A B N ≤ A G N + C / (N : ℝ) := by
    unfold A piecewiseAverage
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ I ∈ (P N).intervals, ((⨆ y, ‖row G I y‖) + ∑ n ∈ I.indices, E n) :=
        Finset.sum_le_sum fun I _ => hblock I
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_biUnion (P N).disjoint, (P N).cover]
        exact add_le_add le_rfl (hE N)
  have hnonneg (N : ℕ) : 0 ≤ A B N := by
    unfold A piecewiseAverage
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
      (Nat.cast_nonneg _)
  have hlim : Tendsto (fun N => A G N + C / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (hG Y T hT hzero f a ha P hP).add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
          Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hnonneg hbound

theorem oddAffineMoments_conditional
    (mixed : OrdinaryClassicalSpec.mixedAffinePowersStatement.{v}) :
    AffineMomentsSpec.oddAffineMomentsStatement.{v} := by
  classical
  intro k L f e he ⟨Q, hQ, hodd⟩ B
  let S := primitiveGroups L
  let η : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let P (i : Fin S.card) := (η i).val
  let g (i : Fin S.card) := groupedFactor L f e (P i)
  let j := η.symm ⟨Q, hQ⟩
  have hj : P j = Q := congrArg Subtype.val (η.apply_symm_apply ⟨Q, hQ⟩)
  have hjclass : g j = liouville ∨ g j = moebius := by
    simp only [g, hj, groupedFactor, ite_eq_left hodd]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hinj : Function.Injective (fun i => (P i).ratio) := by
    intro i j hij
    have h := (primitiveGroups_properties L).2.2 (η i).property (η j).property hij
    exact η.injective (Subtype.ext h)
  let A : ArithmeticSequence := fun n => affineProduct P g (n : ℤ)
  have hA : OrdinaryClassicalSpec.ProductConclusion.{v} A :=
    mixed _ P g j (g j) 1 hinj hjclass Nat.one_pos (by decide)
      (by simp) (fun i _ => groupedFactor_oneBounded L f e (P i))
      (fun i _ => groupedFactor_multiplicative L f e (P i))
  let c := contentCoefficient L f e
  let w : ArithmeticSequence := fun n => c * contentWeight L f n
  let G : ArithmeticSequence := fun n => w n * A n
  have hc : BoundedPeriodic (fun _ => c) :=
    ⟨⟨‖c‖, norm_nonneg _, fun _ _ => le_rfl⟩, 1, Nat.one_pos, fun _ _ => rfl⟩
  have hw : BoundedPeriodic w := boundedPeriodic_mul hc (contentWeight_boundedPeriodic L f)
  have htail : ∀ n, max (affineCutoff L) (affineCutoff P) ≤ n → B n = G n := by
    intro n hn
    exact groupedProduct_tail L f e he η n
      ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  have hprefix (a : ArithmeticSequence) (ha : BoundedPeriodic a) :
      Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n => a n * B n)) atTop (𝓝 0) := by
    apply prefix_transfer htail a
    simpa only [G, mul_assoc] using hA.1 (fun n => a n * w n) (boundedPeriodic_mul ha hw)
  have hM : M.{v} B := by
    apply partition_transfer htail
    intro Y _ _ _ T hT hzero F a ha R hR
    simpa only [piecewiseAverage, G, mul_assoc] using
      hA.2 Y T hT hzero F (fun n => a n * w n) (boundedPeriodic_mul ha hw) R hR
  refine ⟨⟨hprefix, hM⟩, ?_⟩
  intro a ha ε hε
  obtain ⟨C, hC, hAb⟩ := ha.1
  have hB (n : ℕ) : ‖B n‖ ≤ 1 := by
    unfold B affineProduct
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    apply zeroExtend_mem_K
    intro m hm
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    cases f i with
    | liouville => exact LocalUniformity.Arith.liouville_one_bounded m hm
    | moebius => exact LocalUniformity.Arith.moebius_one_bounded m hm
  have hAbound (n : ℕ) (hn : 0 < n) : ‖a n * B n‖ ≤ C := by
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul (hAb n hn) (hB n) (norm_nonneg _) hC
  have hlim := hprefix a ha
  have hmean (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ _ : Unit,
      ‖prefixAverage (N : ℝ) (fun n => a n * B n) - 0‖ < δ := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
    exact ⟨N₀, fun N hN _ => by simpa only [dist_eq_norm] using hN₀ N hN⟩
  obtain ⟨W₀, hW₀, hW⟩ := uniform_log_limit_of_prefix
    (fun (_ : Unit) n => a n * B n) 0 C hC (fun _ => hAbound) hmean ε hε
  exact ⟨W₀, hW₀, fun X W h₁ h₂ => by simpa only [sub_zero] using hW X W h₁ h₂ ()⟩

end
end OrdinaryV89.AffineMoments

universe v8_closure_7d3777b3c16c128b_u0
theorem _root_.«OrdinaryV89».«AffineMoments».«oddAffineMoments» : _root_.«OrdinaryV89».«AffineMomentsSpec».«oddAffineMomentsStatement».{v8_closure_7d3777b3c16c128b_u0} :=
  @_root_.«OrdinaryV89».«AffineMoments».«oddAffineMoments_conditional».{v8_closure_7d3777b3c16c128b_u0} (@_root_.«OrdinaryV89».«OrdinaryClassical».«mixedAffinePowers».{v8_closure_7d3777b3c16c128b_u0})

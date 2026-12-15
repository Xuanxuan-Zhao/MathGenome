import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SingleSign
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PiecePrediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Magnitude
import Mathlib.Data.Nat.Periodic
import Batteries.Tactic.OpenPrivate

open Filter
open scoped Topology BigOperators

namespace OrdinaryV89.SingleSign

open SingleSignSpec

universe u

noncomputable section

open private partitionSeminorm nullRows piecewise_eq_sum_norm partitionSeminorm_nonneg
  partitionSeminorm_add partitionSeminorm_le from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PiecePrediction

private theorem compactK : CompactSpace ↥K := by
  have hK : K = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp [K, dist_eq_norm]
  exact isCompact_iff_compactSpace.mp (hK ▸ isCompact_closedBall (0 : ℂ) 1)

private instance : CompactSpace ↥K := compactK
private instance : CompactSpace Magnitude := isCompact_iff_compactSpace.mp isCompact_Icc
private instance : CompactSpace SignedUnit := isCompact_iff_compactSpace.mp isCompact_Icc

private theorem prefixAverage_affine (f : ℕ → ℝ) (c d : ℝ) {N : ℕ} (hN : 0 < N) :
    radialPrefixAverage (fun n => c + d * f n) N = c + d * radialPrefixAverage f N := by
  unfold radialPrefixAverage
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  simp only [Finset.sum_const, LocalUniformity.initialSegment, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne')]

private theorem compareRows {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (hT : Continuous T) (a : ArithmeticSequence)
    (P : (N : ℕ) → IntervalPartition N) (G : ℕ → C(Y, ℂ))
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ → C(Y, ℂ), R ∈ nullRows T hT a P ∧
      ∀ᶠ N : ℕ in atTop,
        radialPrefixAverage (fun n => ‖a n‖ * ‖(G - R) n‖) N ≤ ε) :
    Tendsto (fun N => piecewiseAverage T a (fun n y => G n y) (P N)) atTop (𝓝 0) := by
  simp only [piecewise_eq_sum_norm T hT a G]
  change Tendsto (fun N => partitionSeminorm T hT a (P N) G) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR, herr⟩ := h (ε / 2) (by positivity)
  have ht : Tendsto (fun N => partitionSeminorm T hT a (P N) R) atTop (𝓝 0) := hR
  filter_upwards [herr, ht.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))] with N he hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (partitionSeminorm_nonneg T hT a _ _)]
  have hsub := (partitionSeminorm_le T hT a (P N) (G - R)).trans he
  have hadd := partitionSeminorm_add T hT a (P N) R (G - R)
  rw [add_sub_cancel] at hadd
  linarith

/-- A rowwise error bound survives the orbit suprema and sums over the partition. -/
private theorem rowError {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (a : ArithmeticSequence) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ C)
    (G R : ℕ → C(Y, ℂ)) {f : ℕ → ℝ} (hf : ∀ n y, ‖G n y - R n y‖ ≤ f n)
    (hfn : ∀ n, 0 ≤ f n) (N : ℕ) :
    radialPrefixAverage (fun n => ‖a n‖ * ‖(G - R) n‖) N ≤
      radialPrefixAverage (fun n => C * f n) N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro n hn
  have hnorm : ‖(G - R) n‖ ≤ f n :=
    (ContinuousMap.norm_le _ (hfn n)).2 (hf n)
  exact mul_le_mul (ha n (Finset.mem_Icc.mp hn).1) hnorm (norm_nonneg _) hC

private def predictorRows {Y : Type*} [TopologicalSpace Y] {k : ℕ}
    (b : ArithmeticSequence) (F : ExternalObservations k) (L : AffineForm)
    (Φ : C(Magnitude × ((Fin k → ↥K) × Y), ℂ)) (r : ℕ → Magnitude) :
    ℕ → C(Y, ℂ) := fun n =>
  ⟨fun y => zeroExtend b (L.eval n) * Φ (r n, F.point n, y),
    continuous_const.mul (Φ.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))⟩

private theorem predictorRows_periodic {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {b : ArithmeticSequence} (hp : PiecewisePrediction.{u} b)
    {k : ℕ} (F : ExternalObservations k) (L : AffineForm)
    (hL : ∀ j, L.ratio ≠ (F.forms j).ratio)
    (T : Y → Y) (hT : Continuous T) (hzero : LocalUniformity.HasZeroOrbitBallEntropy T)
    (Φ : C(Magnitude × ((Fin k → ↥K) × Y), ℂ))
    (a : ArithmeticSequence) (ha : BoundedPeriodic a)
    (P : (N : ℕ) → IntervalPartition N) (hP : SublinearPartitionCount P)
    (r : ℕ → Magnitude) {q : ℕ} (hq : 0 < q) (hr : Function.Periodic r q) :
    predictorRows b F L Φ r ∈ nullRows T hT a P := by
  classical
  -- Freeze the magnitude at its value in each residue class.
  let R (j : ℕ) : ℕ → C(Y, ℂ) :=
    fun n => if n % q = j then predictorRows b F L Φ (fun _ => r j) n else 0
  have hR (j : ℕ) : R j ∈ nullRows T hT a P := by
    let w : ArithmeticSequence := fun n => if n % q = j then a n else 0
    obtain ⟨C, hC, haC⟩ := ha.1
    obtain ⟨p, hpPos, hp'⟩ := ha.2
    have hw : BoundedPeriodic w := by
      refine ⟨⟨C, hC, fun n hn => ?_⟩, ⟨p * q, Nat.mul_pos hpPos hq, fun n hn => ?_⟩⟩
      · unfold w
        split
        · exact haC n hn
        · simpa
      · have hmod : (n + p * q) % q = n % q := by simp [Nat.add_mod]
        have hperiod (m : ℕ) : a (n + p * m) = a n := by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.mul_succ, ← Nat.add_assoc, hp' _ (by omega), ih]
        simp [w, hmod, hperiod]
    let Ψ : C((Fin k → ↥K) × Y, ℂ) :=
      ⟨fun z => Φ (r j, z), Φ.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have ht := hp k F L hL Y T hT hzero Ψ w hw P hP
    change Tendsto (fun N => partitionSeminorm T hT a (P N) (R j)) atTop (𝓝 0)
    have heq (N : ℕ) : piecewiseAverage T w
        (fun n y => zeroExtend b (L.eval (n : ℤ)) * Ψ (F.point (n : ℤ), y)) (P N) =
        piecewiseAverage T a (fun n y => R j n y) (P N) := by
      unfold piecewiseAverage
      congr 1
      apply Finset.sum_congr rfl
      intro I _
      congr 1
      funext y
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n % q = j <;> simp [w, R, hn, predictorRows, Ψ]
    simp_rw [heq, piecewise_eq_sum_norm T hT a (R j)] at ht
    exact ht
  have hsum : predictorRows b F L Φ r = ∑ j ∈ Finset.range q, R j := by
    funext n
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single (n % q)]
    · simp [R, predictorRows, hr.map_mod_nat]
    · intro i _ hi
      simp [R, Ne.symm hi]
    · intro hn
      exact (hn (Finset.mem_range.mpr (Nat.mod_lt n hq))).elim
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ => hR j

theorem magnitudePrediction : magnitudePredictionStatement.{u} := by
  intro b hb hm hE k F L hL Y _ _ _ T hT hzero Φ a ha P hP
  let m : ℕ → Magnitude := fun n => magnitudePoint b hb (L.eval n)
  change Tendsto (fun N =>
    piecewiseAverage T a (fun n y => predictorRows b F L Φ m n y) (P N)) atTop (𝓝 0)
  apply compareRows T hT a P
  intro ε hε
  obtain ⟨C, hC, haC⟩ := ha.1
  let η := ε / (2 * (C + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous Φ.continuous) η hη
  let D := 2 * ‖Φ‖ / δ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ht : 0 < η / (D + 1) := by positivity
  obtain ⟨r, ⟨hr, q, hq, hper⟩, herr⟩ :=
    Magnitude.affineApproximation b hb hm L (η / (D + 1)) ht
  let s : ℕ → Magnitude := fun n => ⟨r n, hr n⟩
  have hs : Function.Periodic s q := fun n => Subtype.ext (hper n)
  refine ⟨predictorRows b F L Φ s, predictorRows_periodic
    (e_to_piecewisePrediction b hb hm hE) F L hL T hT hzero Φ a ha P hP s hq hs, ?_⟩
  let f : ℕ → ℝ := fun n => |‖zeroExtend b (L.eval n)‖ - r n|
  have hnear (n : ℕ) (y : Y) :
      ‖predictorRows b F L Φ m n y - predictorRows b F L Φ s n y‖ ≤ η + D * f n := by
    have hdist : dist (m n, F.point (n : ℤ), y) (s n, F.point (n : ℤ), y) = f n := by
      simp [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, f, m, s, magnitudePoint]
    change ‖zeroExtend b (L.eval n) * Φ (m n, F.point n, y) -
      zeroExtend b (L.eval n) * Φ (s n, F.point n, y)‖ ≤ _
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (zeroExtend_mem_K b hb _)).trans ?_
    by_cases hsmall : f n < δ
    · have h := hUC (hdist.trans_lt hsmall)
      rw [dist_eq_norm] at h
      exact h.le.trans (le_add_of_nonneg_right (mul_nonneg hD (abs_nonneg _)))
    -- On the exceptional indices the uniform bound is at most the scaled magnitude error.
    · have hfδ : δ ≤ f n := le_of_not_gt hsmall
      calc
        _ ≤ ‖Φ (m n, F.point n, y)‖ + ‖Φ (s n, F.point n, y)‖ := norm_sub_le _ _
        _ ≤ 2 * ‖Φ‖ := by linarith [Φ.norm_coe_le_norm (m n, F.point n, y),
            Φ.norm_coe_le_norm (s n, F.point n, y)]
        _ = D * δ := by dsimp [D]; field_simp
        _ ≤ η + D * f n := by
          linarith [mul_le_mul_of_nonneg_left hfδ hD]
  filter_upwards [herr, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  refine (rowError a hC haC _ _ hnear (fun n => by dsimp [f]; positivity) N).trans ?_
  have hre : radialPrefixAverage f N < η / (D + 1) := hN
  have hDf : D * radialPrefixAverage f N ≤ η := calc
    _ ≤ D * (η / (D + 1)) := mul_le_mul_of_nonneg_left hre.le hD
    _ ≤ (D + 1) * (η / (D + 1)) := by gcongr; linarith
    _ = η := by field_simp
  simp_rw [mul_add, ← mul_assoc]
  rw [prefixAverage_affine f _ _ hpos, mul_assoc, ← mul_add]
  calc
    _ ≤ C * (η + η) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hDf) hC
    _ ≤ (C + 1) * (η + η) := by gcongr; linarith
    _ = ε := by dsimp [η]; field_simp; ring

private theorem continuous_negative : Continuous negative :=
  continuous_subtype_val.neg.subtype_mk _

private theorem continuous_positivePoint : Continuous positivePoint :=
  continuous_subtype_val.subtype_mk _

private theorem zeroExtend_cast_re {b : ArithmeticSequence}
    (hreal : ∀ n : ℕ, 0 < n → (b n).im = 0) (t : ℤ) :
    (((zeroExtend b t).re : ℝ) : ℂ) = zeroExtend b t := by
  apply Complex.ext
  · simp
  · change (0 : ℝ) = (LocalUniformity.zeroExtend b t).im
    unfold LocalUniformity.zeroExtend
    split
    · rename_i ht
      exact (hreal _ (by omega)).symm
    · simp

theorem signSymmetry : signSymmetryStatement.{u} := by
  intro b hb hm hE hreal k F L hL Y _ _ _ T hT hz Φ a ha P hP
  let H : C(SignedUnit × ((Fin k → ↥K) × Y), ℂ) :=
    ⟨fun z => (Φ z - Φ (negative z.1, z.2)) / 2,
      (Φ.continuous.sub (Φ.continuous.comp
        ((continuous_negative.comp continuous_fst).prodMk continuous_snd))).div_const _⟩
  have neg_neg (x : SignedUnit) : negative (negative x) = x :=
    Subtype.ext (neg_neg x.val)
  have hodd (x : SignedUnit) (z : (Fin k → ↥K) × Y) :
      H (negative x, z) = -H (x, z) := by
    change (Φ (negative x, z) - Φ (negative (negative x), z)) / 2 =
      -((Φ (x, z) - Φ (negative x, z)) / 2)
    rw [neg_neg]
    ring
  let x (n : ℕ) := signedPoint b hb (L.eval n)
  let m (n : ℕ) := magnitudePoint b hb (L.eval n)
  have hx (n : ℕ) : ((x n).val : ℂ) = zeroExtend b (L.eval n) :=
    zeroExtend_cast_re hreal _
  have hmabs (n : ℕ) : (m n).val = |(x n).val| := by
    change ‖zeroExtend b (L.eval n)‖ = _
    rw [← hx n, Complex.norm_real, Real.norm_eq_abs]
  have hpos (n : ℕ) (hn : 0 ≤ (x n).val) : positivePoint (m n) = x n :=
    Subtype.ext ((hmabs n).trans (abs_of_nonneg hn))
  have hneg (n : ℕ) (hn : (x n).val < 0) : positivePoint (m n) = negative (x n) :=
    Subtype.ext ((hmabs n).trans (abs_of_neg hn))
  let G : ℕ → C(Y, ℂ) := fun n =>
    ⟨fun y => H (x n, F.point n, y),
      H.continuous.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))⟩
  have hG (n : ℕ) (y : Y) :
      Φ (x n, F.point n, y) -
        (Φ (positivePoint (m n), F.point n, y) +
          Φ (negative (positivePoint (m n)), F.point n, y)) / 2 = G n y := by
    change _ = (Φ (x n, F.point n, y) - Φ (negative (x n), F.point n, y)) / 2
    rcases le_or_gt 0 (x n).val with hn | hn
    · rw [hpos n hn]
      ring
    · rw [hneg n hn, neg_neg]
      ring
  change Tendsto (fun N => piecewiseAverage T a (fun n y =>
    Φ (x n, F.point n, y) - (Φ (positivePoint (m n), F.point n, y) +
      Φ (negative (positivePoint (m n)), F.point n, y)) / 2) (P N)) atTop (𝓝 0)
  simp_rw [hG]
  apply compareRows T hT a P G
  intro ε hε
  obtain ⟨C, hC, haC⟩ := ha.1
  let η := ε / (C + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) η hη
  let Q : C(Magnitude × ((Fin k → ↥K) × Y), ℂ) :=
    ⟨fun z => H (positivePoint z.1, z.2) / ((max z.1.val δ : ℝ) : ℂ), by
      apply (H.continuous.comp
        ((continuous_positivePoint.comp continuous_fst).prodMk continuous_snd)).div
      · exact Complex.continuous_ofReal.comp
          ((continuous_subtype_val.comp continuous_fst).max continuous_const)
      · intro z
        exact_mod_cast (hδ.trans_le (le_max_right z.1.val δ)).ne'⟩
  let R := predictorRows b F L Q m
  refine ⟨R, ?_, ?_⟩
  · have ht := magnitudePrediction b hb hm hE k F L hL Y T hT hz Q a ha P hP
    simp only [← show ∀ n y, R n y =
      zeroExtend b (L.eval n) * Q (magnitudePoint b hb (L.eval n), F.point n, y) from
        fun _ _ => rfl, piecewise_eq_sum_norm T hT a R] at ht
    exact ht
  have hscaled (n : ℕ) (y : Y) :
      R n y = (((m n).val / max (m n).val δ : ℝ) : ℂ) * G n y := by
    change zeroExtend b (L.eval n) *
      (H (positivePoint (m n), F.point n, y) / ((max (m n).val δ : ℝ) : ℂ)) = _
    rw [← hx n, Complex.ofReal_div, ← mul_div_assoc, div_mul_eq_mul_div]
    change _ = ((↑(m n).val : ℂ) * H (x n, F.point n, y)) / _
    rcases le_or_gt 0 (x n).val with hn | hn
    · rw [hpos n hn, hmabs, abs_of_nonneg hn]
    · rw [hneg n hn, hmabs, abs_of_neg hn, Complex.ofReal_neg, hodd]
      ring
  have hnear (n : ℕ) (y : Y) : ‖G n y - R n y‖ ≤ η := by
    rw [hscaled]
    by_cases hn : δ ≤ (m n).val
    · rw [max_eq_left hn, div_self (hδ.trans_le hn).ne', Complex.ofReal_one, one_mul,
        sub_self, norm_zero]
      exact hη.le
    · let o : SignedUnit := ⟨0, by norm_num, by norm_num⟩
      have hzero (z : (Fin k → ↥K) × Y) : H (o, z) = 0 := by
        have ho : negative o = o := Subtype.ext (neg_zero : -(0 : ℝ) = 0)
        change (Φ (o, z) - Φ (negative o, z)) / 2 = _
        simp [ho]
      have hd : dist (x n, F.point (n : ℤ), y) (o, F.point (n : ℤ), y) = (m n).val := by
        simp [Prod.dist_eq, Subtype.dist_eq, hmabs, o]
      have hH := hUC (hd.trans_lt (lt_of_not_ge hn))
      rw [dist_eq_norm, hzero, sub_zero] at hH
      let s : ℝ := (m n).val / max (m n).val δ
      have hsn : 0 ≤ s := by
        exact div_nonneg (m n).property.1 (hδ.le.trans (le_max_right _ _))
      have hsl : s ≤ 1 :=
        (div_le_one (hδ.trans_le (le_max_right _ _))).2 (le_max_left _ _)
      change ‖G n y - (s : ℂ) * G n y‖ ≤ η
      rw [← one_sub_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsl)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hH.le
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  refine (rowError a hC haC G R hnear (fun _ => hη.le) N).trans ?_
  have hconst := prefixAverage_affine (fun _ => (0 : ℝ)) (C * η) 0 hN
  simp only [zero_mul, add_zero] at hconst
  rw [hconst]
  calc
    C * η ≤ (C + 1) * η := by gcongr; linarith
    _ = ε := by dsimp [η]; field_simp

end
end OrdinaryV89.SingleSign

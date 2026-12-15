import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TwistsDirect
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CompleteTwists
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Correction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TToD
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Floor.Semifield

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.TwistsDirect

open Correction (completeExtension primePowerCorrection correctionBound)
open LocalUniformity (archimedeanTwist mem_primesUpTo)
open private archNorm archMul from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CompleteTwists

private theorem prefix_pos {X : ℝ} {n : ℕ} (hn : n ∈ prefixIndices X) : 0 < n := by
  exact (Finset.mem_Icc.mp (show n ∈ Finset.Icc 1 ⌊X⌋₊ from hn)).1

private theorem twist_weight_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (v : ℝ) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    star (characterTwist χ v (d * m)) =
      star (characterTwist χ v d) * star (characterTwist χ v m) := by
  simp only [conjugate_characterTwist, characterSequence, LocalUniformity.characterSequence,
    Nat.cast_mul, map_mul, star_mul, archMul (-v) hd hm]
  ring

private theorem norm_twist_weight_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (v : ℝ) (n : ℕ) : ‖star (characterTwist χ v n)‖ ≤ 1 := by
  rw [conjugate_characterTwist, norm_mul, norm_star, archNorm, mul_one]
  exact χ.norm_le_one _

private theorem norm_twisted_prefix_le_one {q : ℕ} [NeZero q]
    {a : ArithmeticSequence} (ha : OneBounded a) (χ : DirichletCharacter ℂ q)
    (v : ℝ) {Y : ℝ} (hY : 0 < Y) : ‖twistedPrefixAverage a χ v Y‖ ≤ 1 := by
  rw [twistedPrefixAverage, prefixAverage, norm_div, Complex.norm_of_nonneg hY.le,
    div_le_iff₀ hY, one_mul]
  calc
    ‖∑ n ∈ prefixIndices Y, a n * star (characterTwist χ v n)‖
      ≤ ∑ n ∈ prefixIndices Y, ‖a n * star (characterTwist χ v n)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ prefixIndices Y, (1 : ℝ) :=
      Finset.sum_le_sum fun n hn => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_twist_weight_le_one χ v n)).trans
          (ha n (prefix_pos hn))
    _ = (⌊Y⌋₊ : ℝ) := by
      simp [prefixIndices, LocalUniformity.initialSegment, Nat.card_Icc]
    _ ≤ Y := Nat.floor_le hY.le

/-- Sum the convolution after twisting, then group all terms with the same divisor.
The positive indices permit the use of complete multiplicativity of the twist. -/
private theorem twisted_prefix_convolution {q : ℕ} [NeZero q]
    (b : ArithmeticSequence) (hb : Multiplicative b) (χ : DirichletCharacter ℂ q)
    (v : ℝ) {X : ℝ} (hX : 0 < X) :
    twistedPrefixAverage b χ v X =
      ∑ d ∈ prefixIndices X, (primePowerCorrection b d * star (characterTwist χ v d) /
          (d : ℂ)) * twistedPrefixAverage (completeExtension b) χ v (X / (d : ℝ)) := by
  let w : ArithmeticFunction ℂ :=
    ⟨fun d => if d = 0 then 0 else primePowerCorrection b d * star (characterTwist χ v d),
      ite_eq_left rfl⟩
  let a : ArithmeticFunction ℂ :=
    ⟨fun m => if m = 0 then 0 else completeExtension b m * star (characterTwist χ v m),
      ite_eq_left rfl⟩
  have hw (d : ℕ) (hd : 0 < d) :
      w d = primePowerCorrection b d * star (characterTwist χ v d) := ite_eq_right hd.ne'
  have ha (m : ℕ) (hm : 0 < m) :
      a m = completeExtension b m * star (characterTwist χ v m) := ite_eq_right hm.ne'
  have hconv (n : ℕ) (hn : 0 < n) : b n * star (characterTwist χ v n) = (w * a) n := by
    rw [Correction.convolution_extension b hb n hn, ArithmeticFunction.mul_apply]
    unfold CorrectionSpec.dirichletConvolution LocalUniformity.PrimePowersSpec.dirichletConvolution
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hd := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hm := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    rw [hw p.1 hd, ha p.2 hm, ← (Nat.mem_divisorsAntidiagonal.mp hp).1,
      twist_weight_mul χ v hd hm]
    ring
  unfold twistedPrefixAverage prefixAverage
  simp_rw [Finset.sum_div]
  change (∑ n ∈ prefixIndices X, b n * star (characterTwist χ v n) / (X : ℂ)) = _
  rw [← Finset.sum_div]
  calc
    _ = (∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (w * a) n) / (X : ℂ) := by
      congr 1
      exact Finset.sum_congr (by rfl) fun n hn => hconv n (prefix_pos hn)
    _ = _ := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, Finset.sum_div]
      refine Finset.sum_congr (by rfl) fun d hd => ?_
      have hdpos := prefix_pos hd
      rw [hw d hdpos]
      have hs : Finset.Ioc 0 (⌊X⌋₊ / d) = prefixIndices (X / (d : ℝ)) := by
        unfold prefixIndices LocalUniformity.initialSegment
        rw [Nat.floor_div_natCast]
        rfl
      rw [hs, Finset.sum_congr rfl (fun m hm => ha m (prefix_pos hm)), ← Finset.sum_div]
      push_cast
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
      field_simp

private theorem complete_extension_d {b : ArithmeticSequence} (hb : D b) :
    D (completeExtension b) := by
  apply (dAtHeight_iff_uniform 1 (completeExtension b)).2
  intro q _ χ M
  filter_upwards [(dAtHeight_iff_uniform 1 b).1 hb q χ M] with X hX t ht
  have heq :
      pretentiousDistanceSq (completeExtension b) (characterTwist χ t) X =
        pretentiousDistanceSq b (characterTwist χ t) X := by
    simp only [pretentiousDistanceSq_twist]
    exact Finset.sum_congr rfl fun p hp => by
      have hp' := ((mem_primesUpTo X p).mp hp).1
      have hprime : completeExtension b p = b p :=
        (Correction.completeExtension_properties b).2.1 p hp'
      rw [hprime]
  rw [heq]
  exact hX t ht

private theorem eventually_frequency_rescale (A : ℝ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ X : ℝ in atTop, X ^ A ≤ (X / (d : ℝ)) ^ (A + 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop ((d : ℝ) ^ (A + 1))]
    with X hX hXd
  rw [Real.div_rpow hX.le hd'.le, Real.rpow_add hX, Real.rpow_one,
    le_div_iff₀ (Real.rpow_pos_of_pos hd' _)]
  exact mul_le_mul_of_nonneg_left hXd (Real.rpow_nonneg hX.le _)

private theorem d_to_t (b : ArithmeticSequence) (hb : OneBounded b)
    (hm : Multiplicative b) (hD : D b) : T b := by
  obtain ⟨hc, _, hcb⟩ := Correction.completeExtension_properties b
  have hT := CompleteTwists.twists (completeExtension b) (hcb hb) hc
    (complete_extension_d hD)
  apply (t_iff_uniform b).2
  intro A hA q _ χ ε hε
  let weight (d : ℕ) := ‖primePowerCorrection b d‖ / (d : ℝ)
  obtain ⟨hs, hsum⟩ : Summable weight ∧ (∑' d, weight d) ≤ correctionBound :=
    Correction.correction_over_index_bound b hm hb
  have hw (d : ℕ) : 0 ≤ weight d := by dsimp [weight]; positivity
  have hC : 0 ≤ correctionBound := (tsum_nonneg hw).trans hsum
  let δ := ε / (2 * (correctionBound + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have htailLimit : Tendsto (fun R : ℝ => correctionBound * R ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul correctionBound
  obtain ⟨R, hR, htail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htailLimit.eventually (gt_mem_nhds (half_pos hε)))).exists
  let tail (d : ℕ) := if R < (d : ℝ) then weight d else 0
  obtain ⟨hts, htsum⟩ : Summable tail ∧
      (∑' d, tail d) ≤ correctionBound * R ^ (-(1 / 4 : ℝ)) :=
    Correction.correction_tail_bound b hm hb R hR
  have hsmall : ∀ᶠ X : ℝ in atTop, ∀ d ∈ prefixIndices R, ∀ v : ℝ, |v| ≤ X ^ A →
      ‖twistedPrefixAverage (completeExtension b) χ v (X / (d : ℝ))‖ < δ := by
    apply (prefixIndices R).eventually_all.2
    intro d hd
    have hdpos := prefix_pos hd
    have hd' : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hscale : Tendsto (fun X : ℝ => X / (d : ℝ)) atTop atTop :=
      (tendsto_div_const_atTop_of_pos hd').2 tendsto_id
    have hmean := (t_iff_uniform _).1 hT (A + 1) (by linarith) q χ δ hδ
    filter_upwards [hscale.eventually hmean, eventually_frequency_rescale A hdpos]
      with X hmean hheight v hv
    exact hmean v (hv.trans hheight)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with X hX hsmall v hv
  rw [twisted_prefix_convolution b hm χ v hX]
  have hterm (d : ℕ) (hd : d ∈ prefixIndices X) :
      ‖(primePowerCorrection b d * star (characterTwist χ v d) / (d : ℂ)) *
          twistedPrefixAverage (completeExtension b) χ v (X / (d : ℝ))‖
        ≤ δ * weight d + tail d := by
    have hdpos := prefix_pos hd
    have hd' : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hw' : ‖primePowerCorrection b d * star (characterTwist χ v d) / (d : ℂ)‖ ≤ weight d := by
      rw [norm_div, norm_mul, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (norm_twist_weight_le_one χ v d)) hd'.le
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hw' (norm_nonneg _)).trans ?_
    by_cases hRd : R < (d : ℝ)
    · have hbound := norm_twisted_prefix_le_one (hcb hb) χ v (div_pos hX hd')
      rw [show tail d = weight d from ite_eq_left hRd]
      exact (mul_le_of_le_one_right (hw d) hbound).trans
        (le_add_of_nonneg_left (mul_nonneg hδ.le (hw d)))
    · have hdR : d ∈ prefixIndices R :=
        (Finset.mem_Icc).2 ⟨hdpos, (Nat.le_floor_iff hR.le).2 (le_of_not_gt hRd)⟩
      rw [show tail d = 0 from ite_eq_right hRd, add_zero, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hsmall d hdR v hv).le (hw d)
  calc
    _ ≤ ∑ d ∈ prefixIndices X, (δ * weight d + tail d) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ δ * correctionBound + correctionBound * R ^ (-(1 / 4 : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hδ.le) ?_
      · exact (hs.sum_le_tsum _ (fun d _ => hw d)).trans hsum
      · exact (hts.sum_le_tsum _ (fun d _ => by dsimp [tail]; split <;> positivity)).trans htsum
    _ < ε := by
      have hhead : δ * correctionBound ≤ ε / 2 := by
        calc
          δ * correctionBound ≤ δ * (correctionBound + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ.le
          _ = ε / 2 := by dsimp [δ]; field_simp
      linarith

theorem twists_iff : TwistsDirectSpec.twistsIffStatement := by
  intro b hb hm
  exact ⟨d_to_t b hb hm, fun hT => t_to_dAtHeight b hb hm hT 1 le_rfl⟩

theorem height_iff : TwistsDirectSpec.heightIffStatement :=
  DistanceHeights.heightInvariant

end OrdinaryV89.TwistsDirect

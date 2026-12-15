import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LongComplete
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FarTwists
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LongBeyond
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NearTwists

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FarTwists
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LongBeyond
namespace OrdinaryV89.LongComplete

open Filter Set LocalUniformity
open scoped Classical
open LocalUniformity.ModelSpec (coefficient)
open LocalUniformity.RoughSpec (twistedRoughSum)
open LocalUniformity.ScalarSpec (completeRemainder)
open LongCompleteSpec

open private LocalUniformity.Scalar.same_character rough_lower_margin rough_sum_remainder
  log_tendsto loglog_tendsto remainder_norm_le completeModel_on_smooth
  loglog_pow_le_rpow density_pos long_smooth_range smooth_convolution_bound
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar
open private OrdinaryV89.NearTwists.coefficient_le_two from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NearTwists

theorem roughDifference_conditional
    (far : OrdinaryV89.FarTwistsSpec.farTwistsStatement) : roughDifferenceStatement := by
  obtain ⟨γ, k, _, _, _, hk, far⟩ := far
  obtain ⟨B, hB, near⟩ := NearTwists.near_twists
  let κ := min k (1 / 10 : ℝ)
  refine ⟨κ, lt_min hk (by norm_num), ?_⟩
  intro A C hA hC
  obtain ⟨K, hK, far⟩ := far A C hA hC
  refine ⟨3 * (K + B), by positivity, ?_⟩
  filter_upwards [far, near A hA, OrdinaryV89.NearTwists.coefficient_le_two,
    eventually_ge_atTop (1 : ℝ), log_tendsto.eventually_ge_atTop 1,
    loglog_tendsto.eventually_ge_atTop 1] with X hfar hnear hcoef hX hL hl
  intro f a hf hm hn ha ψ hψ v hv Z hZ
  let L := modelLog X
  let T := L ^ (1 / 50 : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hT : 1 ≤ T := Real.one_le_rpow hL (by norm_num)
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hZp : 0 < Z := (mul_pos hXp (Real.exp_pos _)).trans_le hZ.1
  by_cases h : (⟨(ψ.level : ℕ), ψ.character⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠
      ⟨(a.xi.level : ℕ), a.xi.character⟩ ∨ 2 * T < |v - a.tau|
  · have hZZ := (rough_lower_margin hXp hl hLp hZ.1).trans
        (mul_le_of_le_one_right hZp.le
          (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)))
    have htest := hfar f a hf hm hn ha ψ hψ v hv h
    have h₁ := (htest _ (.inl rfl)).2 Z ⟨hZZ, hZ.2⟩
    have h₂ := (htest _ (.inr rfl)).2 Z ⟨hZZ, hZ.2⟩
    have hpow : L ^ (-k) ≤ L ^ (-κ) :=
      Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _))
    have hscale : K * L ^ (-k) * Z ≤ K * (Z * L ^ (-κ)) := by
      rw [mul_right_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hZp.le) hK.le
    have h₁' := ((div_le_iff₀ hZp).mp h₁).trans hscale
    have h₂' := ((div_le_iff₀ hZp).mp h₂).trans hscale
    rw [rough_sum_remainder]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have hprod := mul_le_mul (hcoef f a hf hm hn ha) h₂' (norm_nonneg _)
      (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [mul_nonneg (show 0 ≤ B by positivity)
      (mul_nonneg hZp.le (Real.rpow_nonneg hLp.le (-κ)))]
  · push Not at h
    have he := LocalUniformity.Scalar.same_character h.1
    subst ψ
    have ht : |a.tau| ≤ X ^ A + 2 * T := by
      have habs := abs_add_le v (-(v - a.tau))
      rw [show v + -(v - a.tau) = a.tau by ring, abs_neg] at habs
      linarith [h.2]
    refine (hnear f a hf hm hn ha ht v h.2 Z hZ).trans ?_
    have hpow : L ^ (-(1 / 10 : ℝ)) ≤ L ^ (-κ) :=
      Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _))
    have htPow : T * L ^ (-(1 / 5 : ℝ)) ≤ L ^ (-(1 / 10 : ℝ)) := by
      dsimp [T]
      rw [← Real.rpow_add hLp]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have hinv : (L ^ 2)⁻¹ ≤ L ^ (-(1 / 10 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hLp.le]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have hmain : (1 + T) * L ^ (-(1 / 5 : ℝ)) ≤ 2 * L ^ (-(1 / 10 : ℝ)) := by
      calc
        _ ≤ (2 * T) * L ^ (-(1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hLp.le _)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htPow (by norm_num)
    change B * (Z * ((1 + T) * L ^ (-(1 / 5 : ℝ)) + (L ^ 2)⁻¹)) ≤ _
    calc
      _ ≤ B * (Z * (3 * L ^ (-(1 / 10 : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) hZp.le) hB.le
      _ = 3 * B * (Z * L ^ (-(1 / 10 : ℝ))) := by ring
      _ ≤ 3 * (K + B) * (Z * L ^ (-κ)) := by gcongr; linarith

private theorem remainder_mul {f : ArithmeticSequence} {X : ℝ} {a : ModelPair}
    (hn : ¬ ModelSpec.ZeroOnPositive f) {d m : ℕ} (hd : d ∈ smoothNumbers (modelCutoff X))
    (hm : 0 < m) :
    completeRemainder f X a (d * m) = completeExtension f d * completeRemainder f X a m := by
  have hg : ModelSpec.complete f X a (d * m) =
      ModelSpec.complete f X a d * ModelSpec.complete f X a m := by
    simp only [ModelSpec.complete, ite_eq_right hn]
    exact ModelData.completeModel_multiplicative (modelCutoff X) f a.xi.character a.tau d m hd.1 hm
  have hgd : ModelSpec.complete f X a d = completeExtension f d := by
    rw [ModelSpec.complete, ite_eq_right hn]
    exact completeModel_on_smooth _ _ hd
  unfold completeRemainder
  have hfc : completeExtension f (d * m) = completeExtension f d * completeExtension f m :=
    ModelData.completeExtension_multiplicative f d m hd.1 hm
  rw [hfc, hg, hgd]
  ring

theorem remainderDilation_conditional : remainderDilationStatement := by
  filter_upwards [OrdinaryV89.NearTwists.coefficient_le_two] with X hcoef
  intro f a hf hm hn ha
  dsimp only
  constructor
  · intro n hn₀
    rw [norm_div, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num, div_le_iff₀ (by norm_num), one_mul]
    exact remainder_norm_le hf hn (hcoef f a hf hm hn ha) n hn₀
  · intro p hp hpR
    refine ⟨hf p hp.pos, ?_⟩
    intro n hn₀
    have hd : p ∈ smoothNumbers (modelCutoff X) := by
      refine ⟨hp.pos, ?_⟩
      intro q hq
      rw [hp.primeFactors, Finset.mem_singleton] at hq
      simpa [hq] using hpR
    change completeRemainder f X a (p * n) / 3 = f p * (completeRemainder f X a n / 3)
    have hfp : completeExtension f p = f p := ModelData.completeExtension_prime f p hp
    rw [remainder_mul hn hd hn₀, hfp]
    ring

theorem longComplete_conditional (far : OrdinaryV89.FarTwistsSpec.farTwistsStatement) :
    longCompleteStatement := by
  obtain ⟨k, hk, hdiff⟩ := roughDifference_conditional far
  refine ⟨k / 2, by positivity, ?_⟩
  intro A C D hA hC hD
  obtain ⟨B, hB, hdiff⟩ := hdiff A C hA hC
  obtain ⟨c, c', hc, _, hδ⟩ := RoughDensity.density_scale
  obtain ⟨E, hE, htail⟩ := RoughDensity.smooth_tail (k / 2) (by positivity)
  refine ⟨B + 3 * E, by positivity, ?_⟩
  filter_upwards [hdiff, hδ, htail, ModelData.cutoff_eventually_gt C,
    loglog_pow_le_rpow 2 hc (show 0 < k / 2 by positivity), long_smooth_range D hD,
    OrdinaryV89.NearTwists.coefficient_le_two, log_tendsto.eventually_ge_atTop 1,
    loglog_tendsto.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with X hdiff hδ htail hcut hs hrange hsize hL hl hX
  intro f a hf hm hn ha Z v hZ₁ hZ₂ hv Q _ hQ χ
  have hLp : 0 < modelLog X := zero_lt_one.trans_le hL
  have hZ : 0 ≤ Z := (mul_nonneg (zero_le_one.trans hX)
    (Real.rpow_nonneg hLp.le _)).trans hZ₁
  -- Absorb the smooth reciprocal sum by spending half the rough saving.
  have hden : (roughDensity (modelCutoff X))⁻¹ ≤ modelLog X ^ (k / 2) := by
    have hp := density_pos (modelCutoff X)
    have hlog : 0 < modelLogLog X ^ 2 := pow_pos (zero_lt_one.trans_le hl) _
    rw [modelCutoff, Real.log_exp] at hδ
    rw [inv_le_comm₀ hp (Real.rpow_pos_of_pos hLp _)]
    calc
      (modelLog X ^ (k / 2))⁻¹ ≤ c / modelLogLog X ^ 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hLp _) hlog, one_mul]
        exact hs
      _ ≤ _ := hδ.1
  -- Split into smooth and rough factors. On the rough factor the twist is
  -- the conjugate of the primitive character inducing the conjugate of χ.
  have hbnd := smooth_convolution_bound χ (completeRemainder f X a) (completeExtension f)
    hZ hLp.le hB.le (show (0 : ℝ) ≤ 3 by norm_num) hQ (hQ.trans hcut.le)
    (ModelData.completeExtension_one_bounded f hf)
    (remainder_norm_le hf hn (hsize f a hf hm hn ha))
    (fun _ hd _ hm' => remainder_mul hn hd hm')
    (fun ψ hψ d hd hd' => hdiff f a hf hm hn ha ψ hψ v hv (Z / (d : ℝ))
      (hrange Z hZ₁ hZ₂ d hd.1 hd')) htail.1 htail.2
  refine hbnd.trans ?_
  calc
    _ ≤ B * (Z * modelLog X ^ (-k)) * modelLog X ^ (k / 2) +
        3 * Z * (E * modelLog X ^ (-(k / 2))) := by gcongr
    _ = _ := by
      rw [mul_assoc B (Z * _), mul_assoc Z, ← Real.rpow_add hLp,
        show -k + k / 2 = -(k / 2) by ring]
      unfold modelLog
      ring

private theorem weaken_longBound {A C D k κ B K X : ℝ} {b : ArithmeticSequence}
    (hk : κ ≤ k) (hB : 0 ≤ B) (hK : B ≤ K) (hX : 1 ≤ X) (hL : 1 ≤ modelLog X)
    (hb : DilSpec.LongTwistBound A C D k B X b) :
    DilSpec.LongTwistBound A C D κ K X b := by
  intro Z v hZ₁ hZ₂ hv Q _ hQ χ
  have hZ : 0 ≤ Z := (mul_nonneg (zero_le_one.trans hX)
    (Real.rpow_nonneg (zero_le_one.trans hL) _)).trans hZ₁
  refine (hb Z v hZ₁ hZ₂ hv Q hQ χ).trans ?_
  change B * (Z * modelLog X ^ (-k)) ≤ K * (Z * modelLog X ^ (-κ))
  exact mul_le_mul hK
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hk)) hZ)
    (mul_nonneg hZ (Real.rpow_nonneg (zero_le_one.trans hL) _)) (hB.trans hK)

theorem longSums_conditional (far : OrdinaryV89.FarTwistsSpec.farTwistsStatement)
    (beyond : LongBeyondSpec.longBeyondStatement) : longSumsStatement := by
  obtain ⟨k₁, hk₁, hcomp⟩ := longComplete_conditional far
  obtain ⟨k₂, hk₂, hbeyond⟩ := beyond
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, ?_⟩
  intro A C D hA hC hD
  obtain ⟨B₁, hB₁, hcomp⟩ := hcomp A C D hA hC hD
  obtain ⟨B₂, hB₂, hbeyond⟩ := hbeyond A C D hA hC hD
  refine ⟨max B₁ B₂, hB₁.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hcomp, hbeyond, eventually_ge_atTop (1 : ℝ),
    log_tendsto.eventually_ge_atTop 1] with X hcomp hbeyond hX hL
  intro f a hf hm hn ha
  exact ⟨weaken_longBound (min_le_left _ _) hB₁.le (le_max_left _ _) hX hL
      (hcomp f a hf hm hn ha),
    fun hb => weaken_longBound (min_le_right _ _) hB₂.le (le_max_right _ _) hX hL
      (hbeyond f a hf hm hn ha hb)⟩

end OrdinaryV89.LongComplete

theorem _root_.«OrdinaryV89».«LongComplete».«longComplete» : _root_.«OrdinaryV89».«LongCompleteSpec».«longCompleteStatement» :=
  @_root_.«OrdinaryV89».«LongComplete».«longComplete_conditional» (@_root_.«OrdinaryV89».«FarTwists».«farTwists»)
theorem _root_.«OrdinaryV89».«LongComplete».«longSums» : _root_.«OrdinaryV89».«LongCompleteSpec».«longSumsStatement» :=
  @_root_.«OrdinaryV89».«LongComplete».«longSums_conditional» (@_root_.«OrdinaryV89».«FarTwists».«farTwists») (@_root_.«OrdinaryV89».«LongBeyond».«longBeyond»)
theorem _root_.«OrdinaryV89».«LongComplete».«remainderDilation» : _root_.«OrdinaryV89».«LongCompleteSpec».«remainderDilationStatement» :=
  @_root_.«OrdinaryV89».«LongComplete».«remainderDilation_conditional»
theorem _root_.«OrdinaryV89».«LongComplete».«roughDifference» : _root_.«OrdinaryV89».«LongCompleteSpec».«roughDifferenceStatement» :=
  @_root_.«OrdinaryV89».«LongComplete».«roughDifference_conditional» (@_root_.«OrdinaryV89».«FarTwists».«farTwists»)

import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NearTwists
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RoughStability
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RoughDensity
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.NearTwists

open Filter Set
open scoped BigOperators Classical
open LocalUniformity
open LocalUniformity.ModelSpec (coefficient)
open LocalUniformity.RoughSpec (twistedRoughSum)
open LocalUniformity.ScalarSpec (completeRemainder)
open LocalUniformity.TailSpec (roughCount)
open NearTwistsSpec

open private LocalUniformity.Scalar.height_margin density_pos coefficient_eq rough_sum_remainder
  complete_rough_sum_center partial_twist arch_norm arch_add remainder_norm_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar

theorem height_margin : heightMarginStatement :=
  fun A hA => (LocalUniformity.Scalar.height_margin A hA).mono (fun _ h => h.2)

private theorem coefficient_le_two :
    ∀ᶠ X : ℝ in atTop, ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ¬ ModelSpec.ZeroOnPositive f →
      ModelSpec.IsMaximizer f X a → ‖coefficient f X a‖ ≤ 2 := by
  filter_upwards [RoughDensity.coefficient_size 1 one_pos] with X hsize
  intro f a hf hm hn ha
  have hcases := (multiplicative_dichotomy f).mp hm
  norm_num at hsize
  exact hsize f a hf hcases ⟨fun hz => (hn hz).elim, fun _ => ha⟩

theorem near_at_center : nearAtCenterStatement := by
  obtain ⟨B, X₀, hB, hX₀, hstable⟩ := RoughStability.rough_stability
  obtain ⟨D, hD, hcount⟩ := RoughDensity.rough_count_asymptotic (1 / 5) (by norm_num)
  refine ⟨B + 2 * D, by positivity, ?_⟩
  intro A hA
  filter_upwards [hcount, eventually_ge_atTop X₀, coefficient_le_two,
    height_margin A hA, RoughStability.centered_maximizer] with X hcount hX hsize hheight hmax
  intro f a hf hm hn ha ht Z hZ
  have hτ := ht.trans hheight
  have hq := ha.1.1
  have hlevel : (a.xi.level : ℝ) ≤ modelCutoff X := by
    have hcond := (DirichletCharacter.isPrimitive_def _).mp a.xi.primitive
    have hR : 1 ≤ modelCutoff X := Real.one_le_exp (sq_nonneg _)
    change (a.xi.level.val : ℝ) ≤ _
    rw [← hcond]
    exact hq.trans (Real.sqrt_le_self_iff.mpr (.inr hR))
  have hcomplete := ModelDefs.complete_extension f
  have hs := hstable X hX (completeExtension f) (hcomplete.2.2 hf) (.inl hcomplete.1)
    a.xi.character a.xi.primitive hq a.tau
    (by simpa [ModelSpec.objective, MaxKernelSpec.vertical, MaxKernelSpec.abscissa]
      using hmax.2 f a ha hτ) Z hZ
  have hXp : 0 < X := by linarith
  have hZp : 0 < Z := (mul_pos hXp (Real.exp_pos _)).trans_le hZ.1
  have hUp : 0 < modelUpper X := mul_pos hXp (Real.exp_pos _)
  let R := modelCutoff X
  let c := coefficient f X a
  let S (Y : ℝ) := twistedRoughSum R Y (completeExtension f) a.xi.character a.tau
  have hU : S (modelUpper X) / (modelUpper X : ℂ) = c * (roughDensity R : ℂ) := by
    dsimp only [c]
    rw [coefficient_eq hn hτ, Complex.ofReal_mul]
    change S (modelUpper X) / (modelUpper X : ℂ) =
      (S (modelUpper X) / ((modelUpper X : ℂ) * (roughDensity R : ℂ))) * (roughDensity R : ℂ)
    have hδ := density_pos R
    field_simp [show (modelUpper X : ℂ) ≠ 0 by exact_mod_cast hUp.ne',
      show (roughDensity R : ℂ) ≠ 0 by exact_mod_cast hδ.ne']
  change ‖S Z / (Z : ℂ) - S (modelUpper X) / (modelUpper X : ℂ)‖ ≤ _ at hs
  rw [hU] at hs
  have hcancel : (S Z / (Z : ℂ) - c * (roughDensity R : ℂ)) * (Z : ℂ) =
      S Z - c * (roughDensity R * Z : ℝ) := by
    rw [sub_mul, div_mul_cancel₀ _ (by exact_mod_cast hZp.ne'), Complex.ofReal_mul, mul_assoc]
  have hmain : ‖S Z - c * (roughDensity R * Z : ℝ)‖ ≤
      B * modelLog X ^ (-(1 / 5 : ℝ)) * Z := by
    rw [← hcancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZp.le]
    exact mul_le_mul_of_nonneg_right hs hZp.le
  rw [rough_sum_remainder, complete_rough_sum_center hn hlevel]
  let d := roughDensity R * Z
  let N := roughCount R Z
  change ‖S Z - c * (N : ℂ)‖ ≤ _
  have herror : ‖c * ((d - (N : ℝ) : ℝ) : ℂ)‖ ≤
      2 * (D * Z * modelLog X ^ (-(1 / 5 : ℝ))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul (hsize f a hf hm hn ha) (hcount Z hZ.1 hZ.2) (abs_nonneg _) (by norm_num)
  calc
    _ = ‖(S Z - c * (d : ℂ)) + c * ((d - (N : ℝ) : ℝ) : ℂ)‖ := by
      simp only [Complex.ofReal_sub, Complex.ofReal_natCast]
      congr 1
      ring
    _ ≤ B * modelLog X ^ (-(1 / 5 : ℝ)) * Z +
        2 * (D * Z * modelLog X ^ (-(1 / 5 : ℝ))) :=
      (norm_add_le _ _).trans (add_le_add hmain herror)
    _ = _ := by ring

private theorem lower_le_cutoff {X Z : ℝ} (hX : 0 < X) (hL : 0 < modelLog X)
    (hl : 2 ≤ modelLogLog X)
    (hZ : X * Real.exp (-(modelLogLog X ^ 5) / 2) ≤ Z) :
    modelLower X ≤ Z / modelLog X ^ 2 := by
  let l := modelLogLog X
  have hl₄ : 4 ≤ l ^ 4 := by
    calc
      (4 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
      _ ≤ l ^ 4 := pow_le_pow_left₀ (by norm_num) hl _
  have hl₅ : 4 * l ≤ l ^ 5 := by
    simpa only [pow_succ] using mul_le_mul_of_nonneg_right hl₄ (show 0 ≤ l by linarith)
  have hlog : Real.exp l = modelLog X := Real.exp_log hL
  have hpow : Real.exp (2 * l) = modelLog X ^ 2 := by
    rw [show 2 * l = l + l by ring, Real.exp_add, hlog, pow_two]
  calc
    modelLower X ≤ X * Real.exp (-(l ^ 5) / 2 - 2 * l) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hX.le
    _ = (X * Real.exp (-(l ^ 5) / 2)) / modelLog X ^ 2 := by
      rw [Real.exp_sub, hpow, mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right hZ (sq_nonneg _)

theorem near_twists : nearTwistsStatement := by
  obtain ⟨B, hB, hnear⟩ := near_at_center
  refine ⟨max 3 (2 * B), by positivity, ?_⟩
  intro A hA
  have hlog : Tendsto modelLog atTop atTop := Real.tendsto_log_atTop
  have hloglog : Tendsto modelLogLog atTop atTop := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hnear A hA, coefficient_le_two, eventually_ge_atTop (1 : ℝ),
    hlog.eventually_ge_atTop 1, hloglog.eventually_ge_atTop 2] with X hcenter hsize hX hL hl
  intro f a hf hm hn ha ht v hv Z hZ
  let L := modelLog X
  let T := L ^ (1 / 50 : ℝ)
  let R := modelCutoff X
  let Y := Z / L ^ 2
  let b := completeRemainder f X a
  let c (n : ℕ) := roughCoefficients R b a.xi.character n * archimedeanTwist (-a.tau) n
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hZpos : 0 < Z := (mul_pos hXpos (Real.exp_pos _)).trans_le hZ.1
  have hYpos : 0 < Y := div_pos hZpos (pow_pos hLpos _)
  have hYZ : Y ≤ Z := div_le_self hZpos.le (one_le_pow₀ hL)
  have hlow : modelLower X ≤ Y := lower_le_cutoff hXpos hLpos hl hZ.1
  have hc0 : c 0 = 0 := by simp [c, roughCoefficients, roughNumbers]
  have hcn (n : ℕ) (hn₀ : 0 < n) : ‖c n‖ ≤ 3 := by
    by_cases hr : n ∈ roughNumbers R
    · dsimp only [c]
      rw [roughCoefficients, ite_eq_left hr, norm_mul, arch_norm, mul_one,
        norm_mul, conjugate, norm_star]
      have hb : ‖b n‖ ≤ 3 := remainder_norm_le hf hn (hsize f a hf hm hn ha) n hn₀
      exact (mul_le_mul_of_nonneg_left (a.xi.character.norm_le_one _)
        (norm_nonneg (b n))).trans (by rwa [mul_one])
    · norm_num [c, roughCoefficients, hr]
  have hsum (x : ℝ) (hx : x ∈ Icc Y Z) :
      ‖∑ n ∈ initialSegment ⌊x⌋₊, c n‖ ≤ (B * L ^ (-(1 / 5 : ℝ))) * x := by
    simpa [c, b, R, L, twistedRoughSum, mul_comm, mul_left_comm, mul_assoc] using
      hcenter f a hf hm hn ha ht x ⟨hlow.trans hx.1, hx.2.trans hZ.2⟩
  have hbound := partial_twist c hc0 hYpos hYZ (by positivity) hcn hsum (-(v - a.tau))
  have htwist :
      (∑ n ∈ initialSegment ⌊Z⌋₊, archimedeanTwist (-(v - a.tau)) n * c n) =
        twistedRoughSum R Z b a.xi.character v := by
    unfold twistedRoughSum
    apply Finset.sum_congr rfl
    intro n _
    rw [show -v = -(v - a.tau) + -a.tau by ring, arch_add]
    dsimp [c]
    ring
  rw [htwist, abs_neg] at hbound
  have hshort : 2 + |v - a.tau| ≤ 2 * (1 + T) := by
    change |v - a.tau| ≤ 2 * T at hv
    linarith
  change ‖twistedRoughSum R Z b a.xi.character v‖ ≤
    max 3 (2 * B) * (Z * ((1 + T) * L ^ (-(1 / 5 : ℝ)) + (L ^ 2)⁻¹))
  calc
    _ ≤ 3 * Y + (B * L ^ (-(1 / 5 : ℝ))) * Z * (2 + |v - a.tau|) := hbound
    _ ≤ 3 * Y + (B * L ^ (-(1 / 5 : ℝ))) * Z * (2 * (1 + T)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hshort (by positivity))
    _ = 3 * (Z * (L ^ 2)⁻¹) + (2 * B) * (Z * ((1 + T) * L ^ (-(1 / 5 : ℝ)))) := by
      dsimp [Y]
      rw [div_eq_mul_inv]
      ring
    _ ≤ max 3 (2 * B) * (Z * (L ^ 2)⁻¹) +
        max 3 (2 * B) * (Z * ((1 + T) * L ^ (-(1 / 5 : ℝ)))) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = _ := by ring

end OrdinaryV89.NearTwists

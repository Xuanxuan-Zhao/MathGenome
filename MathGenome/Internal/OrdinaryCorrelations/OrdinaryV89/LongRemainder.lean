import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LongRemainder
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LongComplete
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Correction
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LongComplete
namespace OrdinaryV89.LongRemainder

open Filter LocalUniformity ModelSpec PrimePowersSpec PowerSpec DilSpec
open scoped BigOperators
open private at_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers
open private characterTwist_norm_le_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData

private theorem exists_nonzero {f : ArithmeticSequence} (hz : ¬ ModelSpec.ZeroOnPositive f) :
    ∃ n : ℕ, 0 < n ∧ f n ≠ 0 := by
  simpa only [ModelSpec.ZeroOnPositive, not_forall, not_imp, exists_prop] using hz

theorem convolutionModel_conditional : LongRemainderSpec.convolutionModelStatement := by
  intro f X a hm hz n hn
  simpa only [model, complete, ite_eq_right hz] using
    PrimePowers.convolutionModel (modelCutoff X) f a.xi.character a.tau
      (at_one hm (exists_nonzero hz)) n hn

theorem convolutionResidual_conditional : LongRemainderSpec.convolutionResidualStatement := by
  intro f X a hm hz n hn
  have h := PrimePowers.convolutionResidual (modelCutoff X) f a.xi.character a.tau
    (coefficient f X a) hm (exists_nonzero hz)
  have hcomplete : complete f X a = completeModel (modelCutoff X) f a.xi.character a.tau := by
    simp only [complete, ite_eq_right hz]
  have hcenter : centered f X a = fun m =>
      (completeExtension f m -
        coefficient f X a * completeModel (modelCutoff X) f a.xi.character a.tau m) / 3 := by
    funext m
    change (completeExtension f m - coefficient f X a * complete f X a m) / 3 = _
    rw [hcomplete]
  rw [remainder, model, ite_eq_right hz, hcomplete, hcenter]
  exact h.1 n hn

private theorem twist_mul {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (t : ℝ) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    LocalUniformity.characterTwist χ t (d * m) =
      LocalUniformity.characterTwist χ t d * LocalUniformity.characterTwist χ t m := by
  have hlog : Real.log ((d : ℝ) * m) = Real.log d + Real.log m :=
    Real.log_mul (by positivity) (by positivity)
  simp only [LocalUniformity.characterTwist, LocalUniformity.characterSequence,
    Nat.cast_mul, map_mul, archimedeanTwist, hlog, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private theorem mem_segment {Z : ℝ} {n : ℕ} :
    n ∈ initialSegment ⌊Z⌋₊ ↔ 0 < n ∧ (n : ℝ) ≤ Z := by
  constructor
  · intro h
    obtain ⟨hn, hz⟩ := Finset.mem_Icc.mp h
    exact ⟨hn, (Nat.le_floor_iff' (Nat.ne_of_gt hn)).mp hz⟩
  · rintro ⟨hn, hz⟩
    exact Finset.mem_Icc.mpr ⟨hn, (Nat.le_floor_iff' hn.ne').mpr hz⟩

/-- Regroup the twisted convolution by its first factor. -/
private theorem twisted_convolution (w r : ArithmeticSequence)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (Z t : ℝ) :
    longTwistedSum (dirichletConvolution w r) χ Z t =
      ∑ d ∈ initialSegment ⌊Z⌋₊,
        (w d * characterTwist χ (-t) d) * longTwistedSum r χ (Z / d) t := by
  classical
  simp only [longTwistedSum, dirichletConvolution, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ × ℕ => ⟨p.2.1, p.2.2⟩)
    (fun p : Σ _ : ℕ, ℕ => ⟨p.1 * p.2, (p.1, p.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d, m⟩ hp
    obtain ⟨hn, hdm⟩ := Finset.mem_sigma.mp hp
    obtain ⟨he, _⟩ := Nat.mem_divisorsAntidiagonal.mp hdm
    have hd := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hdm)
    have hm := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hdm)
    have hnZ := (mem_segment.mp hn).2
    rw [← he, Nat.cast_mul] at hnZ
    have hdZ : (d : ℝ) ≤ Z :=
      (le_mul_of_one_le_right (Nat.cast_nonneg d) (by exact_mod_cast hm)).trans hnZ
    exact Finset.mem_sigma.mpr
      ⟨mem_segment.mpr ⟨hd, hdZ⟩,
        mem_segment.mpr ⟨hm, (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hnZ)⟩⟩
  · rintro ⟨d, m⟩ hp
    obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hd0, _⟩ := mem_segment.mp hd
    obtain ⟨hm0, hmZ⟩ := mem_segment.mp hm
    have hdm := Nat.mul_pos hd0 hm0
    have hZ := (le_div_iff₀ (show (0 : ℝ) < d by positivity)).mp hmZ
    exact Finset.mem_sigma.mpr
      ⟨mem_segment.mpr ⟨hdm, by simpa [Nat.cast_mul, mul_comm] using hZ⟩,
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hdm.ne'⟩⟩
  · rintro ⟨n, d, m⟩ hp
    have he := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hp).2).1
    change d * m = n at he
    subst n
    rfl
  · intro p _
    cases p
    rfl
  · rintro ⟨n, d, m⟩ hp
    have hdm := (Finset.mem_sigma.mp hp).2
    have he := (Nat.mem_divisorsAntidiagonal.mp hdm).1
    have hd := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hdm)
    have hm := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hdm)
    change d * m = n at he
    change 0 < d at hd
    change 0 < m at hm
    dsimp
    rw [← he, twist_mul χ (-t) hd hm]
    ring

private theorem twisted_sum_le {r : ArithmeticSequence} (hr : OneBounded r)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) {Z : ℝ} (hZ : 0 ≤ Z) (t : ℝ) :
    ‖longTwistedSum r χ Z t‖ ≤ Z := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ initialSegment ⌊Z⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul]
      simpa using mul_le_mul (hr n (mem_segment.mp hn).1)
        (characterTwist_norm_le_one χ (-t) n) (norm_nonneg _) zero_le_one
    _ ≤ Z := by simp [initialSegment, Nat.card_Icc, Nat.floor_le hZ]

private theorem weight_identity (f : ArithmeticSequence) {d : ℕ} (hd : 0 < d) :
    ‖primePowerCorrection f d‖ / (d : ℝ) =
      correctionWeight f d * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [correctionWeight, Real.rpow_neg hd'.le, div_eq_mul_inv, div_eq_mul_inv,
    mul_assoc, ← mul_inv, ← Real.rpow_add hd']
  norm_num

private theorem weighted_convolution_le {f w r : ArithmeticSequence}
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (Z t L E : ℝ)
    (hZ : 0 ≤ Z) (hL : 1 ≤ L) (hE : L ^ (-(1 / 4 : ℝ)) ≤ E)
    (hf : f 1 = 1 ∧ CoprimeMultiplicative f) (hb : OneBounded f) (hr : OneBounded r)
    (hw : ∀ d : ℕ, ‖w d‖ ≤ ‖primePowerCorrection f d‖)
    (hsmall : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ L →
      ‖w d‖ * ‖longTwistedSum r χ (Z / d) t‖ ≤
        (‖primePowerCorrection f d‖ / (d : ℝ)) * (Z * E)) :
    ‖longTwistedSum (dirichletConvolution w r) χ Z t‖ ≤ correctionBound * (Z * E) := by
  have hE0 := (Real.rpow_nonneg (zero_le_one.trans hL) _).trans hE
  have hweight (d : ℕ) : 0 ≤ correctionWeight f d := by unfold correctionWeight; positivity
  obtain ⟨hsum, htotal⟩ := Correction.weighted_correction_bound f hf hb
  rw [twisted_convolution]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ initialSegment ⌊Z⌋₊, correctionWeight f d * (Z * E) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := (mem_segment.mp hd).1
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd'
      have hle :
          ‖(w d * characterTwist χ (-t) d) * longTwistedSum r χ (Z / d) t‖ ≤
            ‖w d‖ * ‖longTwistedSum r χ (Z / d) t‖ := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (norm_nonneg _) (characterTwist_norm_le_one χ (-t) d))
          (norm_nonneg _)
      apply hle.trans
      by_cases hdL : (d : ℝ) ≤ L
      · apply (hsmall d hd' hdL).trans
        rw [weight_identity f hd']
        have hpow : (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hd1
            (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hweight d) hpow)
          (mul_nonneg hZ hE0)
      · calc
          _ ≤ ‖primePowerCorrection f d‖ * (Z / (d : ℝ)) :=
            mul_le_mul (hw d) (twisted_sum_le hr χ (by positivity) t)
              (norm_nonneg _) (norm_nonneg _)
          _ = correctionWeight f d * (Z * (d : ℝ) ^ (-(1 / 4 : ℝ))) := by
            rw [mul_left_comm (correctionWeight f d) Z, ← weight_identity f hd']
            ring
          _ ≤ correctionWeight f d * (Z * E) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hL) (le_of_not_ge hdL) (by norm_num)).trans hE) hZ)
              (hweight d)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((hsum.sum_le_tsum _ (fun d _ => hweight d)).trans htotal) (mul_nonneg hZ hE0)

private theorem centered_sum_le {f : ArithmeticSequence} {X : ℝ} {a : ModelPair}
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (Z t : ℝ) :
    ‖longTwistedSum (centered f X a) χ Z t‖ ≤
      ‖longTwistedSum (ScalarSpec.completeRemainder f X a) χ Z t‖ := by
  have heq : longTwistedSum (centered f X a) χ Z t =
      longTwistedSum (ScalarSpec.completeRemainder f X a) χ Z t / 3 := by
    simp only [longTwistedSum, centered, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [heq, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
  exact div_le_self (norm_nonneg _) (by norm_num)

private theorem coefficient_le_of_centered {f : ArithmeticSequence} {X : ℝ} {a : ModelPair}
    (hz : ¬ ModelSpec.ZeroOnPositive f) (hr : OneBounded (centered f X a)) :
    ‖coefficient f X a‖ ≤ 4 := by
  have h := hr 1 Nat.one_pos
  change ‖(completeExtension f 1 - coefficient f X a * complete f X a 1) / 3‖ ≤ 1 at h
  have h₁ : completeExtension f 1 = 1 := ModelData.completeExtension_one f
  have hg₁ : completeModel (modelCutoff X) f a.xi.character a.tau 1 = 1 :=
    ModelData.completeModel_one _ _ _ _
  rw [h₁, complete, ite_eq_right hz, hg₁,
    mul_one, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num, div_le_iff₀ (by norm_num)] at h
  have hsum := norm_add_le (1 : ℂ) (coefficient f X a - 1)
  rw [show (1 : ℂ) + (coefficient f X a - 1) = coefficient f X a by ring,
    norm_one, norm_sub_rev] at hsum
  linarith

theorem remainderLongSums_conditional
    (hcomplete : OrdinaryV89.LongCompleteSpec.longCompleteStatement)
    (hdilation : OrdinaryV89.LongCompleteSpec.remainderDilationStatement) :
    LongRemainderSpec.remainderLongSumsStatement := by
  obtain ⟨κ, hκ, hcomplete⟩ := hcomplete
  let saving := min κ (1 / 4)
  refine ⟨saving, lt_min hκ (by norm_num), fun A C D hA hC hD => ?_⟩
  obtain ⟨K, hK, hest⟩ := hcomplete A C (D + 1) hA hC (by linarith)
  let K₀ := max K 1
  refine ⟨(3 * K₀ + 4) * (|correctionBound| + 1), by positivity, ?_⟩
  filter_upwards [hest, hdilation, ModelData.cutoff_eventually_gt 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with X hest hdilation hcut hL hX
  intro f a hf hm ha Z t hlo hhi ht Q instQ hQ χ
  let L := Real.log X
  let E := L ^ (-saving)
  have hL0 := zero_lt_one.trans_le hL
  have hZ : 0 ≤ Z := (mul_nonneg hX.le (Real.rpow_nonneg hL0.le _)).trans hlo
  have hE : 0 ≤ E := Real.rpow_nonneg hL0.le _
  have hK₀ : 0 ≤ K₀ := hK.le.trans (le_max_left _ _)
  by_cases hz : ModelSpec.ZeroOnPositive f
  · have he : longTwistedSum (remainder f X a) χ Z t = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp [remainder, coefficient, hz, hz n (mem_segment.mp hn).1]
    rw [he, norm_zero]
    positivity
  have ha' := ha.2 hz
  let v := primePowerCorrection f
  let w := fun d => v d - smoothCorrection (modelCutoff X) f d
  let r := centered f X a
  let g := complete f X a
  let c := coefficient f X a
  have hnz := exists_nonzero hz
  have hnormal : f 1 = 1 ∧ CoprimeMultiplicative f := ⟨at_one hm hnz, hm⟩
  have hr : OneBounded r := (hdilation f a hf hm hz ha').1
  have hg : OneBounded g := by
    simpa only [g, complete, ite_eq_right hz] using
      ModelData.completeModel_one_bounded (modelCutoff X) f a.xi.character a.tau hf
  have hc : ‖c‖ ≤ 4 := coefficient_le_of_centered hz hr
  have hscale : L ^ (-(1 / 4 : ℝ)) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _))
  have hv : ‖longTwistedSum (dirichletConvolution v r) χ Z t‖ ≤
      correctionBound * (Z * (K₀ * E)) := by
    apply weighted_convolution_le χ Z t L (K₀ * E) hZ hL
      (hscale.trans (le_mul_of_one_le_left hE (le_max_right _ _)))
      hnormal hf hr (fun _ => le_rfl)
    intro d hd hdL
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlo' : X * L ^ (-(D + 1)) ≤ Z / d := by
      rw [show -(D + 1) = -D + -1 by ring, Real.rpow_add hL0, Real.rpow_neg_one,
        ← mul_assoc, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_left (mul_nonneg hX.le (Real.rpow_nonneg hL0.le _))
        hd0 hdL).trans (div_le_div_of_nonneg_right hlo hd0.le)
    have hhi' : Z / d ≤ X * L ^ (D + 1) :=
      (div_le_self hZ hd1).trans (hhi.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hX.le))
    have hlong := (hest f a hf hm hz ha') (Z / (d : ℝ)) t hlo' hhi' ht Q hQ χ
    have hs : ‖longTwistedSum r χ (Z / d) t‖ ≤ (Z / d) * (K₀ * E) := by
      refine (centered_sum_le χ _ _).trans (hlong.trans ?_)
      have hp : L ^ (-κ) ≤ E :=
        Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _))
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) hp
        (Real.rpow_nonneg hL0.le _) hK₀) (div_nonneg hZ hd0.le)
    calc
      ‖v d‖ * ‖longTwistedSum r χ (Z / d) t‖ ≤ ‖v d‖ * ((Z / d) * (K₀ * E)) :=
        mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ = (‖primePowerCorrection f d‖ / (d : ℝ)) * (Z * (K₀ * E)) := by
        change ‖v d‖ * ((Z / d) * (K₀ * E)) = (‖v d‖ / (d : ℝ)) * (Z * (K₀ * E))
        ring
  have hw : ‖longTwistedSum (dirichletConvolution w g) χ Z t‖ ≤ correctionBound * (Z * E) := by
    apply weighted_convolution_le χ Z t L E hZ hL hscale hnormal hf hg
    · intro d
      by_cases hd : d ∈ smoothNumbers (modelCutoff X) <;> simp [w, v, smoothCorrection, hd]
    · intro d hd hdL
      have hR : L ≤ modelCutoff X := by
        change L ^ (1 : ℝ) < modelCutoff X at hcut
        simpa only [Real.rpow_one] using hcut.le
      have hsmooth : d ∈ smoothNumbers (modelCutoff X) :=
        ⟨hd, fun p hp => (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp)).trans (hdL.trans hR)⟩
      have hzero : w d = 0 := by simp [w, v, smoothCorrection, hsmooth]
      rw [hzero, norm_zero, zero_mul]
      positivity
  have heq : longTwistedSum (remainder f X a) χ Z t =
      3 * longTwistedSum (dirichletConvolution v r) χ Z t +
        c * longTwistedSum (dirichletConvolution w g) χ Z t := by
    unfold longTwistedSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := (mem_segment.mp hn).1
    rw [convolutionResidual_conditional f X a hm hz n hn']
    change (3 * dirichletConvolution v r n + c * dirichletConvolution w g n) * _ = _
    ring
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
  calc
    _ ≤ 3 * (correctionBound * (Z * (K₀ * E))) + 4 * (correctionBound * (Z * E)) :=
      add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
        (mul_le_mul hc hw (norm_nonneg _) (by norm_num))
    _ = (3 * K₀ + 4) * correctionBound * (Z * E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) (by positivity))
      (mul_nonneg hZ hE)

end OrdinaryV89.LongRemainder

theorem _root_.«OrdinaryV89».«LongRemainder».«convolutionModel» : _root_.«OrdinaryV89».«LongRemainderSpec».«convolutionModelStatement» :=
  @_root_.«OrdinaryV89».«LongRemainder».«convolutionModel_conditional»
theorem _root_.«OrdinaryV89».«LongRemainder».«convolutionResidual» : _root_.«OrdinaryV89».«LongRemainderSpec».«convolutionResidualStatement» :=
  @_root_.«OrdinaryV89».«LongRemainder».«convolutionResidual_conditional»
theorem _root_.«OrdinaryV89».«LongRemainder».«remainderLongSums» : _root_.«OrdinaryV89».«LongRemainderSpec».«remainderLongSumsStatement» :=
  @_root_.«OrdinaryV89».«LongRemainder».«remainderLongSums_conditional» (@_root_.«OrdinaryV89».«LongComplete».«longComplete») (@_root_.«OrdinaryV89».«LongComplete».«remainderDilation»)

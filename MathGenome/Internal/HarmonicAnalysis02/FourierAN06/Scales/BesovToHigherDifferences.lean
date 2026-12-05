import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.BesovToHigherDifferences
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicReconstruction
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.HigherDifferenceNorm
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesovToDifference
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace FourierAN06.Scales

open Specs.AN06.Fourier
open HigherDifference (EuclideanLp translate difference modulus dyadicRadius dyadicSample dyadicNorm)

noncomputable section

set_option backward.isDefEq.respectTransparency false

open private AN06.FunctionSpaces.dyadicWeight dyadicWeight_pos dyadicWeight_neg
  dyadicWeight_eq_pow summable_dyadicWeight dyadicWeight_add_index
  dyadicWeight_add_exponent dyadicWeight_mono scaleOffset shiftRight offset_sum_le
  sequenceNorm_weighted_shifts_le convolution_difference_le dyadicKernel_shift_bound
  translationDifference
  from MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesovToDifference

open private compactSymbol_supported_below cutoff_eq_one_of_norm_le_pow
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicNorms
open private dilate_support symbol_temperate from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicReconstruction

local notation "weight" => AN06.FunctionSpaces.dyadicWeight

variable {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem regularLp_injective :
    Function.Injective (Tempered.regularLp (d := d) (p := p)) :=
  LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot

private abbrev besovSequence (r : InhomogeneousResolution d) (s : ℝ) (p : ℝ≥0∞)
    (T : Tempered.Distribution d) (j : ℕ) :=
  ENNReal.ofReal (weight s j) * eLpNorm (inhomogeneousBlockFun r j T) p volume

omit [Fact (1 ≤ p)] in
private theorem besovNorm_eq (r : InhomogeneousResolution d) (s : ℝ)
    (T : Tempered.Distribution d) :
    inhomogeneousBesovNorm r s p q T = eLpNorm (besovSequence r s p T) q Measure.count := by
  unfold inhomogeneousBesovNorm Specs.FourierAN06.Scales.inhomogeneousBesovNorm
    Specs.FourierAN06.Scales.besovExpression
  congr 1

omit [Fact (1 ≤ p)] in
private theorem block_norm_le (r : InhomogeneousResolution d) (s : ℝ)
    (hq : 1 ≤ q) (T : Tempered.Distribution d) (j : ℕ) :
    eLpNorm (inhomogeneousBlockFun r j T) p volume ≤
      ENNReal.ofReal (weight (-s) j) * inhomogeneousBesovNorm r s p q T := by
  have h := enorm_le_eLpNorm_count (besovSequence r s p T) j
    (zero_lt_one.trans_le hq).ne'
  rw [besovNorm_eq]
  change ENNReal.ofReal (weight s j) * _ ≤ _ at h
  have he : ENNReal.ofReal (weight (-s) j) * ENNReal.ofReal (weight s j) = 1 := by
    rw [← ENNReal.ofReal_mul (dyadicWeight_pos _ _).le, dyadicWeight_neg,
      inv_mul_cancel₀ (dyadicWeight_pos _ _).ne', ENNReal.ofReal_one]
  simpa only [← mul_assoc, he, one_mul] using
    mul_le_mul_right h (a := ENNReal.ofReal (weight (-s) j))

private theorem regular_reconstruction (r : InhomogeneousResolution d) {s : ℝ}
    (hs : 0 < s) (hq : 1 ≤ q) (T : Tempered.Distribution d)
    (hT : inhomogeneousBesovNorm r s p q T < ∞) :
    ∃ g : ℕ → EuclideanLp d p,
      (∀ j, (g j : Euclidean d → ℂ) =ᵐ[volume] inhomogeneousBlockFun r j T) ∧
      Summable (fun j => ‖g j‖) ∧
      (∀ j, Tempered.regularLp (g j) = inhomogeneousBlock r j T) ∧
      (∀ j, besovSequence r s p T j = ENNReal.ofReal (weight s j) * ‖g j‖ₑ) ∧
      Tempered.regularLp (∑' j, g j) = T ∧
      ‖∑' j, g j‖ₑ ≤ ENNReal.ofReal (∑' j, weight (-s) j) * inhomogeneousBesovNorm r s p q T := by
  let b (j : ℕ) : MemLp (inhomogeneousBlockFun r j T) p volume :=
    (block_norm_le r s hq T j).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT)
  let g (j : ℕ) : EuclideanLp d p := (b j).toLp _
  have hg (j : ℕ) : Tempered.regularLp (g j) = inhomogeneousBlock r j T := by
    change Tempered.regularLp (g j) = block (InhomogeneousResolution.symbol r j) T
    rw [← regularFunction_blockFun (InhomogeneousResolution.symbol r j) T (blockFun_temperate (InhomogeneousResolution.symbol r j) T)]
    apply DFunLike.ext
    intro φ
    rw [AN06.Fourier.Tempered.regularLp_apply, AN06.Fourier.Tempered.regularFunction_apply]
    exact integral_congr_ae ((b j).coeFn_toLp.mono fun x hx => congrArg (φ x * ·) hx)
  have hle (j : ℕ) : ‖g j‖ ≤ weight (-s) j * (inhomogeneousBesovNorm r s p q T).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.ne)
      ((Lp.enorm_toLp (b j)).trans_le (block_norm_le r s hq T j))
    simpa only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (dyadicWeight_pos _ _).le] using h
  have hw := summable_dyadicWeight (neg_neg_of_pos hs)
  have hgs : Summable (fun j => ‖g j‖) :=
    (hw.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨g, fun j => (b j).coeFn_toLp, hgs, hg, fun j => ?_, ?_, ?_⟩
  · change ENNReal.ofReal (weight s j) * _ = ENNReal.ofReal (weight s j) * ‖(b j).toLp _‖ₑ
    rw [Lp.enorm_toLp]
  · have h := hgs.of_norm.hasSum.mapL (Tempered.regularLp (d := d) (p := p))
    simp only [hg] at h
    exact h.unique (inhomogeneous_reconstruction r T)
  · rw [← ofReal_norm]
    apply (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hgs)).trans
    have hsumle := hgs.tsum_le_tsum hle (hw.mul_right _)
    rw [hw.tsum_mul_right] at hsumle
    exact (ENNReal.ofReal_le_ofReal hsumle).trans_eq (by
      rw [ENNReal.ofReal_mul (tsum_nonneg (fun _ => (dyadicWeight_pos _ _).le)),
        ENNReal.ofReal_toReal hT.ne])

private theorem difference_succ (m : ℕ) (h : Euclidean d) (f : EuclideanLp d p) :
    difference (m + 1) h f = translationDifference h (difference m h f) := by
  change ((translate h - 1) ^ (m + 1) : Module.End ℂ (EuclideanLp d p)) f = _
  rw [pow_succ']
  rfl

private theorem difference_eq_clm (m : ℕ) (h : Euclidean d) (f : EuclideanLp d p) :
    difference m h f = (translationDifference h ^ m) f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [difference_succ, ih, pow_succ']; rfl

private theorem weighted_scale_le (m : ℕ) (s : ℝ) (j k : ℕ) :
    weight s k * min 1 (((2 : ℝ) ^ j * dyadicRadius k) ^ m) ≤
      weight (max (s - m) (-s)) (scaleOffset j k) * weight s j := by
  by_cases h : j ≤ k
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have hrad : ((2 : ℝ) ^ j * dyadicRadius (j + n)) ^ m = weight (-(m : ℝ)) n := by
      change ((2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ (j + n)) ^ m = _
      rw [pow_add, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul,
        dyadicWeight_eq_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast,
        ← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n m]
    rw [hrad, scaleOffset, ite_eq_left h, Nat.add_sub_cancel_left, dyadicWeight_add_index]
    calc
      _ ≤ (weight s j * weight s n) * weight (-(m : ℝ)) n :=
        mul_le_mul_of_nonneg_left (min_le_right _ _)
          (mul_nonneg (dyadicWeight_pos _ _).le (dyadicWeight_pos _ _).le)
      _ = weight (s - m) n * weight s j := by
        rw [mul_assoc, ← dyadicWeight_add_exponent, sub_eq_add_neg, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (dyadicWeight_mono n (le_max_left _ _)) (dyadicWeight_pos _ _).le
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [scaleOffset, ite_eq_right h, Nat.add_sub_cancel_left]
    calc
      _ ≤ weight s k * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _)
        (dyadicWeight_pos _ _).le
      _ = weight (-s) n * weight s (k + n) := by
        rw [mul_one, dyadicWeight_add_index, mul_left_comm, ← dyadicWeight_add_exponent,
          neg_add_cancel, dyadicWeight_eq_pow 0 n, Real.rpow_zero, one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (dyadicWeight_mono n (le_max_right _ _)) (dyadicWeight_pos _ _).le

private theorem sample_bound {s : ℝ} {C : ℝ≥0∞} (m : ℕ)
    (g : ℕ → EuclideanLp d p) (hgs : Summable g) (a : ℕ → ℝ≥0∞)
    (ha : ∀ j, a j = ENNReal.ofReal (weight s j) * ‖g j‖ₑ)
    (hg : ∀ (j : ℕ) (h : Euclidean d), ‖difference m h (g j)‖ₑ ≤
      C * ENNReal.ofReal (min 1 (((2 : ℝ) ^ j * ‖h‖) ^ m)) * ‖g j‖ₑ) (k : ℕ) :
    dyadicSample m s (∑' j, g j) k ≤
      C * ∑' n, ENNReal.ofReal (weight (max (s - m) (-s)) n) *
        (shiftRight a n k + a (k + n)) := by
  let w (n : ℕ) := ENNReal.ofReal (weight (max (s - m) (-s)) n)
  change ENNReal.ofReal (weight s k) * (⨆ h : Euclidean d, ⨆ _ : ‖h‖ ≤ dyadicRadius k,
    ‖difference m h (∑' j, g j)‖ₑ) ≤ _
  simp only [ENNReal.mul_iSup]
  apply iSup_le
  intro h
  apply iSup_le
  intro hh
  have hcomm : difference m h (∑' j, g j) = ∑' j, difference m h (g j) := by
    simp only [difference_eq_clm, (translationDifference h ^ m).map_tsum hgs]
  rw [hcomm]
  have hsum := tsum_of_enorm_bounded (f := fun j => difference m h (g j))
    (g := fun j => ‖difference m h (g j)‖ₑ) ENNReal.summable.hasSum (fun _ => le_rfl)
  refine (mul_le_mul_right hsum _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' j, C * (w (scaleOffset j k) * a j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      apply (mul_le_mul_right (hg j h) _).trans
      rw [ha j]
      have hr : 0 ≤ (2 : ℝ) ^ j * ‖h‖ := by positivity
      have hle := (mul_le_mul_of_nonneg_left
        (min_le_min le_rfl (pow_le_pow_left₀ hr (mul_le_mul_of_nonneg_left hh (by positivity)) m))
        (dyadicWeight_pos s k).le).trans (weighted_scale_le m s j k)
      calc
        _ = C * (ENNReal.ofReal (weight s k * min 1 (((2 : ℝ) ^ j * ‖h‖) ^ m)) * ‖g j‖ₑ) := by
          rw [ENNReal.ofReal_mul (dyadicWeight_pos _ _).le]
          ac_rfl
        _ ≤ C * (ENNReal.ofReal
            (weight (max (s - m) (-s)) (scaleOffset j k) * weight s j) * ‖g j‖ₑ) :=
          mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _) _
        _ = _ := by
          rw [ENNReal.ofReal_mul (dyadicWeight_pos _ _).le, mul_assoc]
    _ = C * ∑' j, w (scaleOffset j k) * a j := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right (offset_sum_le a w k) _

private theorem sequence_bound {s : ℝ} {C : ℝ≥0∞} (m : ℕ) (hq : 1 ≤ q)
    (g : ℕ → EuclideanLp d p) (hgs : Summable g) (a : ℕ → ℝ≥0∞)
    (ha : ∀ j, a j = ENNReal.ofReal (weight s j) * ‖g j‖ₑ)
    (hg : ∀ (j : ℕ) (h : Euclidean d), ‖difference m h (g j)‖ₑ ≤
      C * ENNReal.ofReal (min 1 (((2 : ℝ) ^ j * ‖h‖) ^ m)) * ‖g j‖ₑ) :
    eLpNorm (dyadicSample m s (∑' j, g j)) q Measure.count ≤
      (C * (∑' n, ENNReal.ofReal (weight (max (s - m) (-s)) n)) * 2) *
        eLpNorm a q Measure.count := by
  let w (n : ℕ) := ENNReal.ofReal (weight (max (s - m) (-s)) n)
  let b (k : ℕ) := ∑' n, w n * (shiftRight a n k + a (k + n))
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  calc
    _ ≤ eLpNorm (fun k => C * b k) q Measure.count :=
      eLpNorm_mono_enorm StronglyMeasurable.of_discrete.aestronglyMeasurable
        (fun k => by simpa only [enorm_eq_self] using sample_bound m g hgs a ha hg k)
    _ = C * eLpNorm b q Measure.count :=
      eLpNorm_const_mul_ennreal StronglyMeasurable.of_discrete.aestronglyMeasurable
    _ ≤ C * ((∑' n, w n) * (2 * eLpNorm a q Measure.count)) :=
      mul_le_mul_right (sequenceNorm_weighted_shifts_le hq a w) _
    _ = _ := by simp only [mul_assoc, w]

section ReproducingKernel

open AN06.FunctionSpaces (dyadicPiece dyadicPieceFun dyadicKernel
  dyadicPieceFun_regularLp_convolution regularFunction_dyadicPieceFun dyadicPieceFun_temperate)

private theorem convolution_memLp (hd : 0 < d) (χ : DyadicCutoff d) (i : ℕ)
    (f : EuclideanLp d p) :
    MemLp (AN06.Convolution.convolution (dyadicKernel χ i) f) p volume :=
  (AN06.Convolution.young hd 1 p p le_rfl Fact.out Fact.out (by simp)
    (dyadicKernel χ i) f ((dyadicKernel χ i).memLp 1) (Lp.memLp f)).2.1

private def convolutionPiece (hd : 0 < d) (χ : DyadicCutoff d) (i : ℕ)
    (f : EuclideanLp d p) : EuclideanLp d p :=
  (convolution_memLp hd χ i f).toLp _

private theorem convolutionPiece_ae (hd : 0 < d) (χ : DyadicCutoff d) (i : ℕ)
    (f : EuclideanLp d p) :
    (convolutionPiece hd χ i f : Euclidean d → ℂ) =ᵐ[volume]
      AN06.Convolution.convolution (dyadicKernel χ i) f :=
  (convolution_memLp hd χ i f).coeFn_toLp

private theorem regularLp_convolutionPiece (hd : 0 < d) (χ : DyadicCutoff d) (i : ℕ)
    (f : EuclideanLp d p) :
    Tempered.regularLp (convolutionPiece hd χ i f) = dyadicPiece χ i (Tempered.regularLp f) := by
  rw [← regularFunction_dyadicPieceFun χ i _ (dyadicPieceFun_temperate χ i _)]
  apply DFunLike.ext
  intro φ
  rw [AN06.Fourier.Tempered.regularLp_apply, AN06.Fourier.Tempered.regularFunction_apply]
  apply integral_congr_ae
  filter_upwards [convolutionPiece_ae hd χ i f] with x hx
  rw [hx, (dyadicPieceFun_regularLp_convolution χ i f x).2]

private theorem convolutionPiece_translate (hd : 0 < d) (χ : DyadicCutoff d) (i : ℕ)
    (h : Euclidean d) (f : EuclideanLp d p) :
    convolutionPiece hd χ i (translate h f) = translate h (convolutionPiece hd χ i f) := by
  apply Lp.ext
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
    (convolutionPiece_ae hd χ i f)
  filter_upwards [convolutionPiece_ae hd χ i (translate h f),
    HigherDifference.translate_ae h (convolutionPiece hd χ i f), hshift] with x h₁ h₂ h₃
  rw [h₁, h₂]
  change convolutionPiece hd χ i f (x + h) =
    AN06.Convolution.convolution (dyadicKernel χ i) f (x + h) at h₃
  rw [h₃]
  change (∫ y, dyadicKernel χ i y * translate h f (x - y) ∂volume) =
    ∫ y, dyadicKernel χ i y * f (x + h - y) ∂volume
  apply integral_congr_ae
  have hpres := ((volume : Measure (Euclidean d)).measurePreserving_sub_left x).quasiMeasurePreserving
  filter_upwards [hpres.ae (HigherDifference.translate_ae h f)] with y hy
  change translate h f (x - y) = f (x - y + h) at hy
  rw [hy, show x - y + h = x + h - y by abel]

private def cutoffSum (hd : 0 < d) (χ : DyadicCutoff d) (N : ℕ)
    (f : EuclideanLp d p) : EuclideanLp d p :=
  ∑ i ∈ Finset.range (N + 1), convolutionPiece hd χ i f

private theorem regularLp_cutoffSum (hd : 0 < d) (χ : DyadicCutoff d) (N : ℕ)
    (f : EuclideanLp d p) :
    Tempered.regularLp (cutoffSum hd χ N f) =
      ∑ i ∈ Finset.range (N + 1), dyadicPiece χ i (Tempered.regularLp f) := by
  simp only [cutoffSum, map_sum, regularLp_convolutionPiece]

private theorem cutoffSum_translate (hd : 0 < d) (χ : DyadicCutoff d) (N : ℕ)
    (h : Euclidean d) (f : EuclideanLp d p) :
    cutoffSum hd χ N (translate h f) = translate h (cutoffSum hd χ N f) := by
  simp only [cutoffSum, map_sum, convolutionPiece_translate]

private theorem cutoffSum_sub (hd : 0 < d) (χ : DyadicCutoff d) (N : ℕ)
    (f g : EuclideanLp d p) :
    cutoffSum hd χ N (f - g) = cutoffSum hd χ N f - cutoffSum hd χ N g := by
  apply regularLp_injective
  simp only [map_sub, regularLp_cutoffSum, ← Finset.sum_sub_distrib]

private theorem cutoffSum_reproduces (hd : 0 < d) (χ : DyadicCutoff d) (N : ℕ)
    (a : CompactSymbol d) (hs : ∀ ξ, a ξ ≠ 0 → ‖ξ‖ ≤ (2 : ℝ) ^ N)
    (T : Tempered.Distribution d) (f : EuclideanLp d p)
    (hf : Tempered.regularLp f = block a T) : cutoffSum hd χ N f = f := by
  apply regularLp_injective
  rw [regularLp_cutoffSum, AN06.FunctionSpaces.sum_dyadicPiece_eq_multiplier, hf]
  let c : Euclidean d → ℂ := fun ξ => (χ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)
  have hc : c.HasTemperateGrowth := by
    change (fun ξ : Euclidean d => (AN06.FunctionSpaces.dyadicSymbol χ 0
      (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ)).HasTemperateGrowth
    exact (AN06.FunctionSpaces.dyadicSymbol_temperate χ 0).comp (by fun_prop)
  have h := TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
    (symbol_temperate a) hc T
  change Tempered.multiplier c (block a T) =
    Tempered.multiplier ((a : Euclidean d → ℂ) * c) T at h
  have hac : (a : Euclidean d → ℂ) * c = a := by
    funext ξ
    change a ξ * c ξ = a ξ
    by_cases hz : a ξ = 0
    · simp [hz]
    · have hone : c ξ = 1 := by
        simp only [c, cutoff_eq_one_of_norm_le_pow χ N ξ (hs ξ hz), Complex.ofReal_one]
      rw [hone, mul_one]
  rw [hac] at h
  exact h

omit [Fact (1 ≤ p)] in
private theorem resolution_symbol_bound (r : InhomogeneousResolution d) :
    ∃ L : ℕ, ∀ j ξ, InhomogeneousResolution.symbol r j ξ ≠ 0 → ‖ξ‖ ≤ (2 : ℝ) ^ (j + L) := by
  obtain ⟨L₀, hL₀⟩ := compactSymbol_supported_below r.low
  obtain ⟨L₁, hL₁⟩ := pow_unbounded_of_one_lt r.annular.outerRadius (one_lt_two : (1 : ℝ) < 2)
  let L := max L₀ L₁
  have mono (n : ℕ) (hn : n ≤ L) : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ L :=
    pow_le_pow_right₀ (by norm_num) hn
  refine ⟨L, fun j ξ hξ => ?_⟩
  cases j with
  | zero =>
    simpa only [zero_add] using (hL₀ ξ hξ).trans (mono _ (le_max_left _ _))
  | succ k =>
    have hb := (dilate_support r.annular ((k : ℤ) + 1) (subset_closure hξ)).2
    have hb' : ‖ξ‖ ≤ r.annular.outerRadius * (2 : ℝ) ^ (k + 1) := by
      simpa only [← Nat.cast_succ, zpow_natCast] using hb
    calc
      _ ≤ r.annular.outerRadius * (2 : ℝ) ^ (k + 1) := hb'
      _ ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (hL₁.le.trans (mono _ (le_max_right _ _))) (by positivity)
      _ = _ := by rw [← pow_add, add_comm L]

private theorem first_difference_cutoff_le (hd : 0 < d) (χ : DyadicCutoff d)
    (A : ℝ) (hA : 0 ≤ A)
    (hK : ∀ (i : ℕ) (h : Euclidean d),
      eLpNorm (fun y => dyadicKernel χ i (y + h) - dyadicKernel χ i y) 1 volume ≤
        ENNReal.ofReal (A * (2 : ℝ) ^ i * ‖h‖))
    (N : ℕ) (h : Euclidean d) (f : EuclideanLp d p) (hf : cutoffSum hd χ N f = f) :
    ‖translationDifference h f‖ₑ ≤ ENNReal.ofReal (A * (2 : ℝ) ^ (N + 1) * ‖h‖) * ‖f‖ₑ := by
  have hgeom : (∑ i ∈ Finset.range (N + 1), (2 : ℝ) ^ i) ≤ (2 : ℝ) ^ (N + 1) := by
    rw [geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num)]
    norm_num
  calc
    ‖translationDifference h f‖ₑ =
        ‖∑ i ∈ Finset.range (N + 1), translationDifference h (convolutionPiece hd χ i f)‖ₑ := by
      rw [← map_sum]
      exact congrArg (fun u : EuclideanLp d p => ‖translationDifference h u‖ₑ) hf.symm
    _ ≤ ∑ i ∈ Finset.range (N + 1), ‖translationDifference h (convolutionPiece hd χ i f)‖ₑ :=
      enorm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (A * (2 : ℝ) ^ i * ‖h‖) * ‖f‖ₑ :=
      Finset.sum_le_sum fun i _ =>
        (convolution_difference_le hd (dyadicKernel χ i) f _ (convolutionPiece_ae hd χ i f) h).trans
          (mul_le_mul_left (hK i h) _)
    _ = ENNReal.ofReal (∑ i ∈ Finset.range (N + 1), A * (2 : ℝ) ^ i * ‖h‖) * ‖f‖ₑ := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      gcongr

private theorem block_difference_le (hd : 0 < d) (r : InhomogeneousResolution d) (m : ℕ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ (j : ℕ) (T : Tempered.Distribution d) (f : EuclideanLp d p),
        Tempered.regularLp f = inhomogeneousBlock r j T →
          ∀ h : Euclidean d, ‖difference m h f‖ₑ ≤
            C * ENNReal.ofReal (min 1 (((2 : ℝ) ^ j * ‖h‖) ^ m)) * ‖f‖ₑ := by
  obtain ⟨χ⟩ := AN06.FunctionSpaces.cutoff_nonempty d
  obtain ⟨A, hA, hK⟩ := dyadicKernel_shift_bound χ
  obtain ⟨L, hL⟩ := resolution_symbol_bound r
  let B : ℝ := 2 + A * (2 : ℝ) ^ (L + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have htwo : (2 : ℝ) ≤ B := le_add_of_nonneg_right (by positivity)
  have hsmall : A * (2 : ℝ) ^ (L + 1) ≤ B := le_add_of_nonneg_left (by norm_num)
  refine ⟨ENNReal.ofReal (B ^ m), ENNReal.ofReal_pos.mpr (pow_pos hB _), ENNReal.ofReal_lt_top,
    fun j T f hf h => ?_⟩
  let t : ℝ := (2 : ℝ) ^ j * ‖h‖
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hfix : cutoffSum hd χ (j + L) f = f :=
    cutoffSum_reproduces hd χ _ _ (hL j) T f hf
  have hstep (u : EuclideanLp d p) (hu : cutoffSum hd χ (j + L) u = u) :
      cutoffSum hd χ (j + L) (translationDifference h u) = translationDifference h u := by
    change cutoffSum hd χ (j + L) (translate h u - u) = translate h u - u
    rw [cutoffSum_sub, cutoffSum_translate, hu]
  have hiter (n : ℕ) : cutoffSum hd χ (j + L) (difference n h f) = difference n h f := by
    induction n with
    | zero => exact hfix
    | succ n ih => rw [difference_succ]; exact hstep _ ih
  have hfirst (u : EuclideanLp d p) (hu : cutoffSum hd χ (j + L) u = u) :
      ‖translationDifference h u‖ₑ ≤ ENNReal.ofReal (B * t) * ‖u‖ₑ := by
    refine (first_difference_cutoff_le hd χ A hA hK _ h u hu).trans ?_
    apply mul_le_mul_left _ _
    apply ENNReal.ofReal_le_ofReal
    rw [show (j + L) + 1 = j + (L + 1) by omega, pow_add]
    calc
      _ = (A * (2 : ℝ) ^ (L + 1)) * t := by dsimp [t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall ht
  have hpow (n : ℕ) : ‖difference n h f‖ₑ ≤ (ENNReal.ofReal (B * t)) ^ n * ‖f‖ₑ := by
    induction n with
    | zero => simp [difference, Specs.FourierAN06.Scales.HigherDifference.difference]
    | succ n ih =>
      rw [difference_succ, pow_succ', mul_assoc]
      exact (hfirst _ (hiter n)).trans (mul_le_mul_right ih _)
  change ‖difference m h f‖ₑ ≤ ENNReal.ofReal (B ^ m) * ENNReal.ofReal (min 1 (t ^ m)) * ‖f‖ₑ
  by_cases hle : t ≤ 1
  · rw [min_eq_right (pow_le_one₀ ht hle), ← ENNReal.ofReal_mul (pow_nonneg hB.le _),
      ← mul_pow, ENNReal.ofReal_pow (mul_nonneg hB.le ht)]
    exact hpow m
  · rw [min_eq_left (one_le_pow₀ (le_of_not_ge hle)), ENNReal.ofReal_one, mul_one]
    refine (HigherDifference.enorm_difference_le m h f).trans (mul_le_mul_left ?_ _)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ))]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) htwo _)

end ReproducingKernel

/-- An inhomogeneous Besov distribution of positive smoothness is the (L^p)
sum of its dyadic blocks, and its higher-difference norm is controlled whenever
the order of the difference exceeds the smoothness. -/
theorem besov_to_higherDifferences : Specs.FourierAN06.Scales.besovToHigherDifferencesType := by
  intro d hd r p q hp hq m s hm hs hsm
  obtain ⟨A, hA, hAfinite, hblock⟩ := block_difference_le (p := p) hd r m
  obtain ⟨D, hD, hDfinite, hcomparison⟩ := HigherDifference.norm_comparison m s q hm hs hsm hq.out
  let L := ENNReal.ofReal (∑' j, weight (-s) j)
  let W := ∑' n, ENNReal.ofReal (weight (max (s - m) (-s)) n)
  have hW : W < ∞ :=
    (summable_dyadicWeight (max_lt (sub_neg.mpr hsm) (neg_neg_of_pos hs))).tsum_ofReal_lt_top
  let C := D * (1 + (L + A * W * 2))
  have hC : 0 < C :=
    ENNReal.mul_pos (zero_lt_one.trans_le hD).ne'
      (zero_lt_one.trans_le le_self_add).ne'
  have hCfinite : C < ∞ := ENNReal.mul_lt_top hDfinite
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (ENNReal.mul_lt_top hAfinite hW) (by simp)⟩⟩)
  refine ⟨C, hC, hCfinite, fun T hT => ?_⟩
  obtain ⟨g, hgae, hgs, hg, hseq, hf, hLp⟩ := regular_reconstruction r hs hq.out T hT
  let f := ∑' j, g j
  refine ⟨f, g, hgae, hgs, hgs.of_norm.hasSum, hf,
    fun u hu => regularLp_injective (hu.trans hf.symm), ?_⟩
  have hcount : eLpNorm (dyadicSample m s f) q Measure.count ≤
      (A * W * 2) * inhomogeneousBesovNorm r s p q T := by
    rw [besovNorm_eq]
    exact sequence_bound m hq.out g hgs.of_norm _ hseq (fun j h => hblock j T (g j) (hg j) h)
  refine (hcomparison f).1.trans ?_
  change D * (‖f‖ₑ + eLpNorm (dyadicSample m s f) q Measure.count) ≤
    C * inhomogeneousBesovNorm r s p q T
  calc
    _ ≤ D * (L * inhomogeneousBesovNorm r s p q T +
        (A * W * 2) * inhomogeneousBesovNorm r s p q T) :=
      mul_le_mul_right (add_le_add hLp hcount) _
    _ = D * ((L + A * W * 2) * inhomogeneousBesovNorm r s p q T) := by rw [add_mul]
    _ ≤ _ := by
      simp only [C, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_left le_add_self _) _

end

end FourierAN06.Scales

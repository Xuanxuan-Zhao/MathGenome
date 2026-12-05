import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.BonyLowHigh
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.SmoothPieces
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.Resolution
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Young
import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.TemperedAgreement
import MathGenome.Internal.FourierSobolev.P102.U3.LittlewoodPaleyUpper
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesselSquareNorm
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyWeightedKernel
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyLowpass
import Mathlib.Analysis.Fourier.Convolution
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter
open scoped ENNReal NNReal ContDiff FourierTransform Topology Convolution

namespace FourierAN06.Paraproducts

open AN06.Fourier AN06.FunctionSpaces
open Specs.FourierAN06.Paraproducts (ComplexLp lowHighTerm)
open P102.U2.CZLpData (Exponent StrongOperator)
open P102.U3.LittlewoodPaley (Annular symbol projection)
open P102.U3.Mihlin (scale)

noncomputable section

variable {d : ℕ}

/-- The common mask of all strictly positive dyadic blocks. -/
def highMask (χ : DyadicCutoff d) (ξ : Euclidean d) : ℝ :=
  χ ξ - χ ((2 : ℝ) • ξ)

theorem highMask_annular (χ : DyadicCutoff d) : Annular (highMask χ) := by
  refine ⟨χ.smooth.sub (χ.smooth.comp (contDiff_id.const_smul 2)), ?_, ?_⟩
  · intro ξ hξ
    unfold highMask
    rw [χ.eq_one _ (by linarith), χ.eq_one _ ?_, sub_self]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  · intro ξ hξ
    unfold highMask
    rw [χ.eq_zero _ (by linarith), χ.eq_zero _ ?_, sub_self]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

theorem highMask_symbol (χ : DyadicCutoff d) (k : ℕ) :
    symbol (highMask χ) (k + 1 : ℕ) = fun ξ => (dyadicSymbol χ (k + 1) ξ : ℂ) := by
  funext ξ
  have hpow : (2 : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 : ℝ) ^ k)⁻¹ := by
    rw [pow_succ]
    field_simp
  have hs : scale (-((k + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
    rw [scale, zpow_neg, zpow_natCast]
  unfold symbol
  rw [hs, highMask, smul_smul, hpow, dyadicSymbol_succ]

/-- A real, even cutoff equal to one on the sum of the separated frequency supports. -/
def outputMask (ξ : Euclidean d) : ℝ :=
  Real.smoothTransition ((‖ξ‖ ^ 2 - (5/16 : ℝ)^2) / ((3/8 : ℝ)^2 - (5/16 : ℝ)^2)) *
    Real.smoothTransition (((3 : ℝ)^2 - ‖ξ‖ ^ 2) / ((3 : ℝ)^2 - (17/8 : ℝ)^2))

theorem outputMask_annular : Annular (outputMask (d := d)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _))
  · intro ξ hξ
    unfold outputMask
    rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg ξ]) (by norm_num)
  · intro ξ hξ
    unfold outputMask
    rw [Real.smoothTransition.zero_of_nonpos
        (x := ((3 : ℝ)^2 - ‖ξ‖ ^ 2) / ((3 : ℝ)^2 - (17/8 : ℝ)^2)), mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg ξ]) (by norm_num)

theorem outputMask_even : Function.Even (outputMask (d := d)) := by
  intro ξ
  simp [outputMask]

theorem outputMask_eq_one {ξ : Euclidean d} (hlo : 3/8 ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ 17/8) :
    outputMask ξ = 1 := by
  unfold outputMask
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one] <;>
    apply (le_div_iff₀ (by norm_num)).2 <;> nlinarith [norm_nonneg ξ]

private theorem block_memLp (hd : 1 ≤ d) (χ : DyadicCutoff d) (j : ℕ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ComplexLp d p) :
    MemLp (dyadicPieceFun χ j (Tempered.regularLp f)) p volume := by
  have h : MemLp (AN06.Convolution.convolution (dyadicKernel χ j : Euclidean d → ℂ) f)
      p volume :=
    (AN06.Convolution.young hd 1 p p le_rfl Fact.out Fact.out
      (by simp [add_comm]) _ _ ((dyadicKernel χ j).memLp 1 volume) (Lp.memLp f)).2.1
  exact MemLp.ae_eq (Eventually.of_forall fun x =>
    (dyadicPieceFun_regularLp_convolution χ j f x).2.symm) h

private theorem lowSum_memLp (hd : 1 ≤ d) (χ : DyadicCutoff d) (n : ℕ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ComplexLp d p) :
    MemLp (fun x => ∑ j ∈ Finset.range (n + 1), dyadicPieceFun χ j (Tempered.regularLp f) x)
      p volume := by
  simpa only [Finset.sum_apply] using
    (memLp_finsetSum (Finset.range (n + 1)) (fun j _ => block_memLp hd χ j f))

theorem lowHighTerm_memLp (hd : 1 ≤ d) (χ : DyadicCutoff d)
    {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    [p₁.HolderTriple p₂ r] (f : ComplexLp d p₁) (g : ComplexLp d p₂) (n : ℕ) :
    MemLp (lowHighTerm χ f g n) r volume :=
  (lowSum_memLp hd χ n f).mul (block_memLp hd χ (n + 4) g)

theorem annularProjection_regular (hd : 1 ≤ d) {η : Euclidean d → ℝ} (hη : Annular η)
    (p : Exponent) (j : ℤ) (f : ComplexLp d p.val) :
    Tempered.regularLp (projection p η j f) =
      Tempered.multiplier (symbol η j) (Tempered.regularLp f) := by
  obtain ⟨T, hT, hR⟩ := P102.U3.LittlewoodPaley.projections d hd η hη p j
  have hc : HasCompactSupport (symbol η j) :=
    ((hη.hasCompactSupport).comp_homeomorph
      (Homeomorph.smulOfNeZero (scale (-j)) (P102.U3.Mihlin.scale_pos _).ne')).comp_left
        Complex.ofReal_zero
  have hs := P102.U3.LittlewoodPaley.symbol_smooth hη j
  obtain ⟨B, hB⟩ := (hc.isCompact_range hs.continuous).isBounded.exists_norm_le
  exact AN06.Multipliers.TemperedAgreement.agreement hd p.one_lt p.lt_top
    (hc.hasTemperateGrowth hs) ⟨B, fun x => hB _ (Set.mem_range_self x)⟩ hT hR f


private theorem block_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 1 ≤ d) (χ : DyadicCutoff d) (j : ℕ) (f : ComplexLp d p) :
    ((block_memLp hd χ j f).toLp (dyadicPieceFun χ j (Tempered.regularLp f)) :
        Euclidean d → ℂ) =ᵐ[volume] dyadicPieceFun χ j (Tempered.regularLp f) :=
  (block_memLp hd χ j f).coeFn_toLp

private def blockOperator {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 1 ≤ d) (χ : DyadicCutoff d) (j : ℕ) : ComplexLp d p →L[ℂ] ComplexLp d p :=
  LinearMap.mkContinuous
    { toFun := fun f => (block_memLp hd χ j f).toLp (dyadicPieceFun χ j (Tempered.regularLp f))
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [block_ae hd χ j (f + g),
          Lp.coeFn_add ((block_memLp hd χ j f).toLp _) ((block_memLp hd χ j g).toLp _),
          block_ae hd χ j f, block_ae hd χ j g] with x hfg hsum hf hg
        have hlin : dyadicPieceFun χ j (Tempered.regularLp (f + g)) x =
          dyadicPieceFun χ j (Tempered.regularLp f) x +
            dyadicPieceFun χ j (Tempered.regularLp g) x := by
          simp only [dyadicPieceFun, Specs.AN06.FunctionSpaces.dyadicPieceFun, map_add, add_apply]
        exact hfg.trans (hlin.trans ((hsum.trans (congrArg₂ (· + ·) hf hg)).symm))
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [block_ae hd χ j (c • f),
          Lp.coeFn_smul c ((block_memLp hd χ j f).toLp _), block_ae hd χ j f]
          with x hcf hsmul hf
        have hlin : dyadicPieceFun χ j (Tempered.regularLp (c • f)) x =
          c • dyadicPieceFun χ j (Tempered.regularLp f) x := by
          simp only [dyadicPieceFun, Specs.AN06.FunctionSpaces.dyadicPieceFun, map_smul,
            smul_apply]
        exact hcf.trans (hlin.trans ((hsmul.trans (congrArg (c • ·) hf)).symm)) }
    (eLpNorm (dyadicKernel χ j : Euclidean d → ℂ) 1 volume).toReal (by
      intro f
      change ‖(block_memLp hd χ j f).toLp (dyadicPieceFun χ j (Tempered.regularLp f))‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ((dyadicKernel χ j).memLp 1 volume).eLpNorm_ne_top
        (Lp.memLp f).eLpNorm_ne_top) ?_
      rw [eLpNorm_congr_ae (Eventually.of_forall fun x =>
        (dyadicPieceFun_regularLp_convolution χ j f x).2)]
      exact (AN06.Convolution.young hd 1 p p le_rfl Fact.out Fact.out
        (by simp [add_comm]) _ _ ((dyadicKernel χ j).memLp 1 volume) (Lp.memLp f)).2.2)

private theorem block_regular {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 1 ≤ d) (χ : DyadicCutoff d) (j : ℕ) (f : ComplexLp d p) :
    Tempered.regularLp (blockOperator hd χ j f) = dyadicPiece χ j (Tempered.regularLp f) := by
  rw [← regularFunction_dyadicPieceFun χ j _ (dyadicPieceFun_temperate χ j _)]
  ext φ
  rw [Tempered.regularLp_apply, Tempered.regularFunction_apply]
  exact integral_congr_ae (EventuallyEq.rfl.mul (block_ae hd χ j f))

private theorem projection_high (hd : 1 ≤ d) (χ : DyadicCutoff d) (k : ℕ)
    (p : Exponent) (f : ComplexLp d p.val) :
    (projection p (highMask χ) (k + 1 : ℕ) f : Euclidean d → ℂ) =ᵐ[volume]
      dyadicPieceFun χ (k + 1) (Tempered.regularLp f) := by
  have heq : projection p (highMask χ) (k + 1 : ℕ) f = blockOperator hd χ (k + 1) f := by
    apply Tempered.regularLp_injective
    rw [annularProjection_regular hd (highMask_annular χ), highMask_symbol, block_regular]
    rfl
  rw [heq]
  exact block_ae hd χ (k + 1) f

private def lowOperator {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 1 ≤ d) (χ : DyadicCutoff d) (n : ℕ) : ComplexLp d p →L[ℂ] ComplexLp d p :=
  ∑ j ∈ Finset.range (n + 1), blockOperator hd χ j

private theorem lowOperator_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 1 ≤ d) (χ : DyadicCutoff d) (n : ℕ) (f : ComplexLp d p) :
    (lowOperator hd χ n f : Euclidean d → ℂ) =ᵐ[volume]
      fun x => ∑ j ∈ Finset.range (n + 1), dyadicPieceFun χ j (Tempered.regularLp f) x := by
  simp only [lowOperator, sum_apply]
  apply (Lp.coeFn_fun_finsetSum _ _).trans
  filter_upwards [ae_all_iff.2 (fun j => block_ae hd χ j f)] with x hx
  exact Finset.sum_congr rfl fun j _ => hx j

private def termLp (hd : 1 ≤ d) (χ : DyadicCutoff d) {p₁ p₂ r : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r]
    (f : ComplexLp d p₁) (g : ComplexLp d p₂) (n : ℕ) : ComplexLp d r :=
  (ContinuousLinearMap.mul ℂ ℂ).holder r (lowOperator hd χ n f) (blockOperator hd χ (n + 4) g)

private theorem termLp_ae (hd : 1 ≤ d) (χ : DyadicCutoff d) {p₁ p₂ r : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r]
    (f : ComplexLp d p₁) (g : ComplexLp d p₂) (n : ℕ) :
    (termLp (r := r) hd χ f g n : Euclidean d → ℂ) =ᵐ[volume] lowHighTerm χ f g n :=
  ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder _ _).trans ((lowOperator_ae hd χ n f).mul (block_ae hd χ (n + 4) g))


open private sum_dyadicSymbol from
  MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.Resolution
open private dyadicKernel_fourier from
  MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.SmoothPieces

open ExpandedFA.PartIV.HardyMaximalSpec (dilate)

private theorem sum_kernel (χ : DyadicCutoff d) (n : ℕ) (x : Euclidean d) :
    (∑ j ∈ Finset.range (n + 1), dyadicKernel χ j x) =
      dilate (((2 : ℝ) ^ n)⁻¹) (dyadicKernel χ 0 : Euclidean d → ℂ) x := by
  let s : ℝ := ((2 : ℝ) ^ n)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  let K := ExpandedFA.PartIV.HardyLowpass.dilateSchwartz s hs (dyadicKernel χ 0)
  have hK : (∑ j ∈ Finset.range (n + 1), dyadicKernel χ j) = K := by
    apply (schwartzFourier d).injective
    ext ξ
    rw [map_sum]
    simp only [sum_apply, dyadicKernel_fourier, dyadicSymbolSchwartz_apply,
      sum_dyadicSymbol]
    rw [schwartzFourier_apply]
    have he : (K : Euclidean d → ℂ) = dilate s (dyadicKernel χ 0 : Euclidean d → ℂ) :=
      funext fun x => ExpandedFA.PartIV.HardyLowpass.dilateSchwartz_apply s hs _ x
    rw [he]
    have hphase (f : Euclidean d → ℂ) (y : Euclidean d) :
        integralFourier f y = ExpandedFA.Fourier.integralFourier f y := by
      rw [integralFourier_apply, ExpandedFA.Fourier.integralFourier]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [hphase, ExpandedFA.PartIV.HardyLowpass.integralFourier_dilate s hs, ← hphase]
    rw [← schwartzFourier_apply, dyadicKernel_fourier, dyadicSymbolSchwartz_apply, dyadicSymbol_zero]
  simpa only [K, s, sum_apply, ExpandedFA.PartIV.HardyLowpass.dilateSchwartz_apply]
    using congrArg (fun k : Schwartz d => k x) hK

private theorem lowSum_convolution {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (χ : DyadicCutoff d) (n : ℕ) (f : ComplexLp d p) (x : Euclidean d) :
    (∑ j ∈ Finset.range (n + 1), dyadicPieceFun χ j (Tempered.regularLp f) x) =
      ∫ y, dilate (((2 : ℝ) ^ n)⁻¹) (dyadicKernel χ 0 : Euclidean d → ℂ) (x - y) * f y := by
  simp_rw [(dyadicPieceFun_regularLp_convolution χ _ f x).2]
  change (∑ j ∈ Finset.range (n + 1), ∫ y, dyadicKernel χ j y * f (x - y)) = _
  rw [← integral_finsetSum (Finset.range (n+1)) (f := fun j y => dyadicKernel χ j y * f (x - y))
    (fun j _ => (dyadicPieceFun_regularLp_convolution χ j f x).1)]
  simp_rw [← Finset.sum_mul, sum_kernel]
  have hpres := (volume : Measure (Euclidean d)).measurePreserving_sub_left x
  simpa only [Function.comp_apply, sub_sub_cancel] using
    hpres.integral_comp (Homeomorph.subLeft x).measurableEmbedding
      (fun y => dilate (((2 : ℝ) ^ n)⁻¹) (dyadicKernel χ 0 : Euclidean d → ℂ) (x - y) * f y)

set_option maxHeartbeats 800000 in
private theorem lowSum_majorant (hd : 1 ≤ d) (χ : DyadicCutoff d) (p : Exponent) :
    ∃ C : ℝ≥0, ∀ f : ComplexLp d p.val, ∃ A : Euclidean d → ℝ≥0∞,
      Measurable A ∧ eLpNorm A p.val volume ≤ (C : ℝ≥0∞) * ‖f‖ₑ ∧
      ∀ n x, ‖∑ j ∈ Finset.range (n + 1), dyadicPieceFun χ j (Tempered.regularLp f) x‖ₑ ≤ A x := by
  let K := dyadicKernel χ 0
  let B : ℝ := 2 ^ (d + 1) *
    (Finset.Iic (d + 1, 0)).sup (schwartzSeminormFamily ℝ (Euclidean d) ℂ) K
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  have hdecay (z : Euclidean d) : ‖K z‖ ≤ B * (1 + ‖z‖) ^ (-(d : ℝ) - 1) := by
    have hb := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (d + 1, 0)) (k := d + 1) (n := 0) le_rfl le_rfl K z
    have hb' : (1 + ‖z‖) ^ (d + 1) * ‖K z‖ ≤ B := by
      rw [norm_iteratedFDeriv_zero] at hb
      exact hb
    rw [show -(d : ℝ) - 1 = -((d + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using hb')
  obtain ⟨D, _, hkernel⟩ :=
    ExpandedFA.PartIV.HardyWeightedKernel.shifted_average d hd 1 B one_pos hB
  have hp : 1 < p.val.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top p.lt_top.ne).2 p.one_lt
  obtain ⟨E, hmax⟩ := AN06.Maximal.centeredBallMaximal_strong_finite d hd p.val.toReal hp
  refine ⟨D.toNNReal * E, fun f => ?_⟩
  let M := AN06.Maximal.centeredBallMaximal (f : Euclidean d → ℂ)
  have hM := AN06.Maximal.centeredBallMaximal_measurable d hd (f : Euclidean d → ℂ)
  have hfin := hmax (f : Euclidean d → ℂ) (by simpa [ENNReal.ofReal_toReal p.lt_top.ne] using Lp.memLp f)
  simp only [ENNReal.ofReal_toReal p.lt_top.ne] at hfin
  have hnorm : eLpNorm M p.val volume ≤ (E : ℝ≥0∞) * ‖f‖ₑ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans p.one_lt).ne' p.lt_top.ne
      hM.aestronglyMeasurable, Lp.enorm_def]
    simpa only [enorm_eq_self] using hfin.1
  refine ⟨fun x => ENNReal.ofReal D * M x, measurable_const.mul hM, ?_, ?_⟩
  · rw [eLpNorm_const_mul_ennreal hM.aestronglyMeasurable, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl hnorm
  · intro n x
    rw [lowSum_convolution]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hb := hkernel (K : Euclidean d → ℂ) hdecay (fun z => ‖f z‖)
      (fun _ => norm_nonneg _) ((Lp.memLp f).norm.locallyIntegrable p.one_lt.le)
      (((2 : ℝ) ^ n)⁻¹) (by positivity) x x
    have he : AN06.Maximal.centeredBallMaximal (fun z => ‖f z‖) x = M x := by
      simp [M, AN06.Maximal.centeredBallMaximal,
        ExpandedFA.SingularIntegrals.MaximalWeakBoundSpec.MaximalValue, ← ofReal_norm]
    simp_rw [enorm_mul]
    simpa only [K, ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _),
      sub_self, norm_zero, zero_div, add_zero, one_pow, mul_one, he] using hb


private def lowSymbol (χ : DyadicCutoff d) (n : ℕ) (ξ : Euclidean d) : ℂ :=
  (χ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℂ)

private theorem lowSymbol_temperate (χ : DyadicCutoff d) (n : ℕ) :
    (lowSymbol χ n).HasTemperateGrowth := by
  let a : ℝ := ((2 : ℝ) ^ n)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (pow_ne_zero _ two_ne_zero)
  have hc : HasCompactSupport (fun ξ : Euclidean d => χ (a • ξ)) :=
    χ.compactSupport.comp_homeomorph (Homeomorph.smulOfNeZero a ha)
  have hs : ContDiff ℝ ∞ (fun ξ : Euclidean d => χ (a • ξ)) :=
    χ.smooth.comp (contDiff_id.const_smul a)
  exact (hc.comp_left Complex.ofReal_zero).hasTemperateGrowth
    (Complex.ofRealCLM.contDiff.comp hs)

private theorem lowOperator_regular {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 1 ≤ d) (χ : DyadicCutoff d) (n : ℕ) (f : ComplexLp d p) :
    Tempered.regularLp (lowOperator hd χ n f) =
      Tempered.multiplier (lowSymbol χ n) (Tempered.regularLp f) := by
  simp only [lowOperator, sum_apply, map_sum, block_regular]
  exact sum_dyadicPiece_eq_multiplier χ n _

private abbrev cmul := ContinuousLinearMap.mul ℂ ℂ

private def lowSchwartz (χ : DyadicCutoff d) (n : ℕ) (f : Schwartz d) : Schwartz d :=
  SchwartzMap.fourierMultiplierCLM ℂ (lowSymbol χ n) f

private def blockSchwartz (χ : DyadicCutoff d) (j : ℕ) (g : Schwartz d) : Schwartz d :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ => (dyadicSymbol χ j ξ : ℂ)) g

private def termSchwartz (χ : DyadicCutoff d) (n : ℕ) (f g : Schwartz d) : Schwartz d :=
  SchwartzMap.pairing cmul (lowSchwartz χ n f) (blockSchwartz χ (n + 4) g)

private theorem termLp_schwartz (hd : 1 ≤ d) (χ : DyadicCutoff d) {p₁ p₂ r : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r]
    (f g : Schwartz d) (n : ℕ) :
    termLp (r := r) hd χ (f.toLp p₁ volume) (g.toLp p₂ volume) n =
      (termSchwartz χ n f g).toLp r volume := by
  have hlow : lowOperator hd χ n (f.toLp p₁ volume) =
      (lowSchwartz χ n f).toLp p₁ volume := by
    apply Tempered.regularLp_injective
    rw [lowOperator_regular, Tempered.regularLp_toLp, Tempered.regularLp_toLp]
    exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (lowSymbol_temperate χ n) f
  have hhigh : blockOperator hd χ (n + 4) (g.toLp p₂ volume) =
      (blockSchwartz χ (n + 4) g).toLp p₂ volume := by
    apply Tempered.regularLp_injective
    rw [block_regular, Tempered.regularLp_toLp, Tempered.regularLp_toLp]
    exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (dyadicSymbol_temperate χ (n + 4)) g
  unfold termLp
  rw [hlow, hhigh]
  apply Lp.ext
  exact (cmul.coeFn_holder _ _).trans
    ((((lowSchwartz χ n f).coeFn_toLp p₁ volume).mul
      ((blockSchwartz χ (n + 4) g).coeFn_toLp p₂ volume)).trans
      ((termSchwartz χ n f g).coeFn_toLp r volume).symm)

private def outputBand (d n : ℕ) : Set (Euclidean d) :=
  {ξ | 6 * (2 : ℝ) ^ n ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 34 * (2 : ℝ) ^ n}

private theorem outputBand_eq_one {n : ℕ} {ξ : Euclidean d} (hξ : ξ ∈ outputBand d n) :
    symbol (outputMask (d := d)) (n + 4 : ℕ) ξ = 1 := by
  change 6 * (2 : ℝ) ^ n ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 34 * (2 : ℝ) ^ n at hξ
  have hscale : scale (-((n + 4 : ℕ) : ℤ)) = (16 * (2 : ℝ) ^ n)⁻¹ := by
    rw [scale, zpow_neg, zpow_natCast, pow_add, mul_comm]
    norm_num
  unfold symbol
  rw [hscale, outputMask_eq_one, Complex.ofReal_one]
  all_goals
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  · apply (le_div_iff₀ (by positivity)).2
    linarith [hξ.1]
  · apply (div_le_iff₀ (by positivity)).2
    linarith [hξ.2]

private theorem schwartzMultiplier_fourier {m : Euclidean d → ℂ} (hm : m.HasTemperateGrowth)
    (f : Schwartz d) (ξ : Euclidean d) :
    𝓕 (SchwartzMap.fourierMultiplierCLM ℂ m f) ξ = m ξ * 𝓕 f ξ := by
  rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  exact Tempered.schwartzMultiply_apply hm _ ξ

private theorem lowFourier_support (χ : DyadicCutoff d) (n : ℕ) (f : Schwartz d)
    {ξ : Euclidean d} (hξ : 𝓕 (lowSchwartz χ n f) ξ ≠ 0) :
    ‖ξ‖ ≤ 2 * (2 : ℝ) ^ n := by
  by_contra! hlarge
  apply hξ
  unfold lowSchwartz
  rw [schwartzMultiplier_fourier (lowSymbol_temperate χ n), lowSymbol, χ.eq_zero,
    Complex.ofReal_zero, zero_mul]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).2 hlarge.le

private theorem highFourier_support (χ : DyadicCutoff d) (n : ℕ) (g : Schwartz d)
    {ξ : Euclidean d} (hξ : 𝓕 (blockSchwartz χ (n + 4) g) ξ ≠ 0) :
    8 * (2 : ℝ) ^ n ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 32 * (2 : ℝ) ^ n := by
  have hsymbol : dyadicSymbol χ (n + 4) ξ ≠ 0 := by
    intro hz
    apply hξ
    unfold blockSchwartz
    rw [schwartzMultiplier_fourier (dyadicSymbol_temperate χ _), hz, Complex.ofReal_zero, zero_mul]
  have h := dyadicSymbol_support_succ χ (n + 3) (subset_tsupport _ hsymbol)
  change (2 : ℝ) ^ (n + 3) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (n + 5) at h
  simpa only [pow_add, show (2 : ℝ)^3 = 8 by norm_num, show (2 : ℝ)^5 = 32 by norm_num,
    mul_comm ((2 : ℝ) ^ n)] using h

private theorem schwartz_fourier_product (f g : Schwartz d) (ξ : Euclidean d) :
    𝓕 (SchwartzMap.pairing cmul f g) ξ = ∫ y, 𝓕⁻ f y * 𝓕⁻ g (-ξ - y) := by
  let v := SchwartzMap.convolution cmul (𝓕⁻ f) (𝓕⁻ g)
  have hv : 𝓕 v = SchwartzMap.pairing cmul f g := by
    simp only [v, SchwartzMap.fourier_convolution, FourierTransform.fourier_fourierInv_eq]
  rw [← hv]
  calc
    𝓕 (𝓕 v) ξ = 𝓕⁻ (𝓕 v) (-ξ) := by
      simp only [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe,
        Real.fourierInv_eq_fourier_neg, neg_neg]
    _ = v (-ξ) := by rw [FourierTransform.fourierInv_fourier_eq]
    _ = _ := SchwartzMap.convolution_apply cmul _ _ _

private theorem termSchwartz_fourier_zero (χ : DyadicCutoff d) (n : ℕ) (f g : Schwartz d)
    {ξ : Euclidean d} (hξ : ξ ∉ outputBand d n) :
    𝓕 (termSchwartz χ n f g) ξ = 0 := by
  unfold termSchwartz
  rw [schwartz_fourier_product]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun y => ?_
  change 𝓕⁻ (lowSchwartz χ n f) y * 𝓕⁻ (blockSchwartz χ (n + 4) g) (-ξ - y) = 0
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
  by_contra h
  have h₁ := lowFourier_support χ n f (left_ne_zero_of_mul h)
  have h₂ := highFourier_support χ n g (right_ne_zero_of_mul h)
  rw [norm_neg] at h₁ h₂
  have htri₁ : ‖ξ‖ ≤ ‖-ξ - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel, norm_neg] using norm_add_le (-ξ - y) y
  have htri₂ : ‖-ξ - y‖ ≤ ‖ξ‖ + ‖y‖ := by
    simpa only [norm_neg] using norm_sub_le (-ξ) y
  exact hξ ⟨by linarith [h₂.1], by linarith [h₂.2]⟩


set_option maxHeartbeats 1200000 in
/-- Frequency localization extends from Schwartz inputs by continuous testing
on the original Lebesgue spaces. -/
private theorem termLp_fourier_test_zero (hd : 1 ≤ d) (χ : DyadicCutoff d)
    {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
    [p₁.HolderTriple p₂ r] (hp₁ : p₁ ≠ (⊤ : ℝ≥0∞)) (hp₂ : p₂ ≠ (⊤ : ℝ≥0∞))
    (f : ComplexLp d p₁) (g : ComplexLp d p₂) (n : ℕ) (ψ : Schwartz d)
    (hψ : ∀ ξ ∈ outputBand d n, ψ ξ = 0) :
    Tempered.fourier d (Tempered.regularLp (termLp (r := r) hd χ f g n)) ψ = 0 := by
  let T (v : ComplexLp d p₁ × ComplexLp d p₂) : ComplexLp d r :=
    termLp hd χ v.1 v.2 n
  have hT : Continuous T :=
    (cmul.holderL (volume : Measure (Euclidean d)) p₁ p₂ r).continuous₂.comp
      (((lowOperator hd χ n).continuous.comp continuous_fst).prodMk
        ((blockOperator hd χ (n + 4)).continuous.comp continuous_snd))
  let test (v : ComplexLp d p₁ × ComplexLp d p₂) : ℂ :=
    Tempered.fourier d (Tempered.regularLp (T v)) ψ
  have htest : Continuous test :=
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ ψ).continuous.comp
      ((Tempered.fourier d).continuous.comp (Tempered.regularLp.continuous.comp hT))
  have h₁ : DenseRange (fun u : Schwartz d => u.toLp p₁ volume) :=
    SchwartzMap.denseRange_toLpCLM hp₁
  have h₂ : DenseRange (fun u : Schwartz d => u.toLp p₂ volume) :=
    SchwartzMap.denseRange_toLpCLM hp₂
  have heq : test = fun _ => 0 := by
    apply (h₁.prodMap h₂).equalizer htest continuous_const
    funext v
    change Tempered.fourier d
      (Tempered.regularLp (termLp (r := r) hd χ (v.1.toLp p₁ volume) (v.2.toLp p₂ volume) n))
      ψ = 0
    rw [termLp_schwartz, Tempered.regularLp_toLp]
    change (𝓕 (↑(termSchwartz χ n v.1 v.2) : Tempered.Distribution d)) ψ = 0
    rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq]
    change (∫ x, ψ x * 𝓕 (termSchwartz χ n v.1 v.2) x) = 0
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun x => ?_
    change ψ x * 𝓕 (termSchwartz χ n v.1 v.2) x = 0
    by_cases hx : x ∈ outputBand d n
    · rw [hψ x hx, zero_mul]
    · rw [termSchwartz_fourier_zero χ n v.1 v.2 hx, mul_zero]
  exact congrFun heq (f, g)

private theorem annular_symbol_temperate {η : Euclidean d → ℝ} (hη : Annular η) (j : ℤ) :
    (symbol η j).HasTemperateGrowth := by
  have hc : HasCompactSupport (symbol η j) :=
    ((hη.hasCompactSupport).comp_homeomorph
      (Homeomorph.smulOfNeZero (scale (-j)) (P102.U3.Mihlin.scale_pos _).ne')).comp_left
        Complex.ofReal_zero
  exact hc.hasTemperateGrowth (P102.U3.LittlewoodPaley.symbol_smooth hη j)

private theorem output_symbol_even (j : ℤ) :
    Function.Even (symbol (outputMask (d := d)) j) := by
  intro ξ
  simp only [symbol, smul_neg, outputMask, norm_neg]

private theorem termLp_reproduced (hd : 1 ≤ d) (χ : DyadicCutoff d)
    {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
    [p₁.HolderTriple p₂ r] (hp₁ : p₁ ≠ (⊤ : ℝ≥0∞)) (hp₂ : p₂ ≠ (⊤ : ℝ≥0∞))
    (f : ComplexLp d p₁) (g : ComplexLp d p₂) (n : ℕ) :
    Tempered.multiplier (symbol outputMask (n + 4 : ℕ))
        (Tempered.regularLp (termLp (r := r) hd χ f g n)) =
      Tempered.regularLp (termLp (r := r) hd χ f g n) := by
  let u := Tempered.regularLp (termLp (r := r) hd χ f g n)
  let m := symbol (outputMask (d := d)) (n + 4 : ℕ)
  have hm : m.HasTemperateGrowth := annular_symbol_temperate outputMask_annular _
  rw [Tempered.multiplier_apply]
  apply (ContinuousLinearEquiv.symm_apply_eq _).mpr
  ext ψ
  rw [Tempered.multiply_apply]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply termLp_fourier_test_zero hd χ hp₁ hp₂ f g
  intro ξ hξ
  simp only [sub_apply, Tempered.schwartzMultiply_apply hm, m,
    outputBand_eq_one hξ, one_mul, sub_self]

open private multiplier_apply_test from
  MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesselSquareNorm

private theorem term_pairing (hd : 1 ≤ d) (χ : DyadicCutoff d)
    (p₁ p₂ r q : Exponent) [p₁.val.HolderTriple p₂.val r.val]
    (f : ComplexLp d p₁.val) (g : ComplexLp d p₂.val) (n : ℕ) (h : Schwartz d) :
    (∫ x, h x * lowHighTerm χ f g n x) =
      ∫ x, projection q outputMask (n + 4 : ℕ) (h.toLp q.val volume) x * lowHighTerm χ f g n x := by
  let m := symbol (outputMask (d := d)) (n + 4 : ℕ)
  let H := SchwartzMap.fourierMultiplierCLM ℂ m h
  let u := termLp (r := r.val) hd χ f g n
  have hm : m.HasTemperateGrowth := annular_symbol_temperate outputMask_annular _
  have hproj : projection q outputMask (n + 4 : ℕ) (h.toLp q.val volume) =
      H.toLp q.val volume := by
    apply Tempered.regularLp_injective
    rw [annularProjection_regular hd outputMask_annular, Tempered.regularLp_toLp,
      Tempered.regularLp_toLp]
    exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hm h
  calc
    _ = Tempered.regularLp u h := by
      rw [Tempered.regularLp_apply]
      exact integral_congr_ae (EventuallyEq.rfl.mul (termLp_ae hd χ f g n).symm)
    _ = Tempered.multiplier m (Tempered.regularLp u) h :=
      congrArg (fun v : Tempered.Distribution d => v h)
        (termLp_reproduced hd χ p₁.lt_top.ne p₂.lt_top.ne f g n).symm
    _ = Tempered.regularLp u H :=
      multiplier_apply_test hm (output_symbol_even _) (Tempered.regularLp u) h
    _ = _ := by
      rw [Tempered.regularLp_apply, hproj]
      exact integral_congr_ae (((H.coeFn_toLp q.val volume).symm).mul (termLp_ae hd χ f g n))


private def squareTail (v : ℕ → Euclidean d → ℂ) (N : ℕ) (x : Euclidean d) : ℝ≥0∞ :=
  (∑' n : ℕ, ‖v (n + N) x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ)

private theorem squareTail_measurable {v : ℕ → Euclidean d → ℂ} (hv : ∀ n, Measurable (v n))
    (N : ℕ) : Measurable (squareTail v N) :=
  (Measurable.tsum (fun n => (hv (n + N)).enorm.pow_const (2 : ℕ))).pow_const (1 / 2 : ℝ)

private theorem finiteSquare_le_tail (v : ℕ → Euclidean d → ℂ) (s : Finset ℕ) (N : ℕ)
    (hs : ∀ n ∈ s, N ≤ n) (x : Euclidean d) :
    ENNReal.ofReal (Real.sqrt (∑ n ∈ s, ‖v n x‖ ^ 2)) ≤ squareTail v N x := by
  rw [squareTail, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc
    _ = ∑ k ∈ s.image (fun n => n - N), ‖v (k + N) x‖ₑ ^ (2 : ℕ) := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun n hn => by rw [Nat.sub_add_cancel (hs n hn)]
      · intro a ha b hb hab
        change a - N = b - N at hab
        have := hs a ha
        have := hs b hb
        omega
    _ ≤ _ := ENNReal.sum_le_tsum _

private theorem squareTail_le (v : ℕ → Euclidean d → ℂ) (N : ℕ) (x : Euclidean d) :
    squareTail v N x ≤ squareTail v 0 x := by
  unfold squareTail
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  simp only [Nat.add_zero]
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun n : ℕ => n + N) (fun a b h => Nat.add_right_cancel h)
    (fun n => ‖v n x‖ₑ ^ (2 : ℕ))

private theorem projection_squareTail_le {η : Euclidean d → ℝ} (p : Exponent)
    (f : ComplexLp d p.val) (N : ℕ) (x : Euclidean d) :
    squareTail (fun n x => projection p η (n + 4 : ℕ) f x) N x ≤
      P102.U3.LittlewoodPaley.infiniteSquare p η f x := by
  unfold squareTail P102.U3.LittlewoodPaley.infiniteSquare
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => ((n + N + 4 : ℕ) : ℤ))
    (fun a b h => by
      change ((a + N + 4 : ℕ) : ℤ) = ((b + N + 4 : ℕ) : ℤ) at h
      omega) (fun j => ‖projection p η j f x‖ₑ ^ (2 : ℕ))

private def highFunction (χ : DyadicCutoff d) (p : Exponent) (g : ComplexLp d p.val)
    (n : ℕ) : Euclidean d → ℂ :=
  dyadicPieceFun χ (n + 4) (Tempered.regularLp g)

private theorem highFunction_measurable (χ : DyadicCutoff d) (p : Exponent)
    (g : ComplexLp d p.val) (n : ℕ) : Measurable (highFunction χ p g n) :=
  (continuous_dyadicPieceFun χ (n + 4) (Tempered.regularLp g)).measurable

private theorem high_square (hd : 1 ≤ d) (χ : DyadicCutoff d) (p : Exponent) :
    ∃ C : ℝ≥0, ∀ g : ComplexLp d p.val,
      eLpNorm (squareTail (highFunction χ p g) 0) p.val volume ≤ (C : ℝ≥0∞) * ‖g‖ₑ ∧
      ∀ᵐ x ∂volume, squareTail (highFunction χ p g) 0 x < (⊤ : ℝ≥0∞) := by
  obtain ⟨C, _, hC⟩ := P102.U3.LittlewoodPaley.upper_bound d hd (highMask χ) (highMask_annular χ) p
  refine ⟨C, fun g => ?_⟩
  have hle : squareTail (highFunction χ p g) 0 ≤ᵐ[volume]
      P102.U3.LittlewoodPaley.infiniteSquare p (highMask χ) g := by
    have hproj (n : ℕ) :
        (projection p (highMask χ) (n + 4 : ℕ) g : Euclidean d → ℂ) =ᵐ[volume]
          highFunction χ p g n :=
      projection_high hd χ (n + 3) p g
    filter_upwards [ae_all_iff.2 hproj] with x hx
    have hb := projection_squareTail_le p g 0 x (η := highMask χ)
    simpa only [squareTail, Nat.add_zero, hx] using hb
  refine ⟨?_, ?_⟩
  · exact (eLpNorm_mono_enorm_ae (squareTail_measurable (highFunction_measurable χ p g) 0).aestronglyMeasurable
      (hle.mono fun _ hx => by simpa only [enorm_eq_self] using hx)).trans (hC g).2.2.2.2
  · filter_upwards [hle, (hC g).2.2.1] with x hx hy
    exact hx.trans_lt hy

private theorem extended_holder {p q r : ℝ≥0∞} [p.HolderTriple q r]
    {U V : Euclidean d → ℝ≥0∞} (hU : Measurable U) (hV : Measurable V) :
    eLpNorm (fun x => U x * V x) r volume ≤ eLpNorm U p volume * eLpNorm V q volume := by
  simpa only [enorm_eq_self, ENNReal.coe_one, one_mul] using
    (eLpNorm_le_eLpNorm_mul_eLpNorm_of_enorm (p := p) (q := q) (r := r)
      (· * ·) (1 : ℝ≥0) (fun h₁ h₂ => (h₁.aemeasurable.mul h₂.aemeasurable).aestronglyMeasurable)
      hU.aestronglyMeasurable hV.aestronglyMeasurable
      (ae_of_all _ fun _ => by simp) :
        eLpNorm (fun x => U x * V x) r volume ≤ (1 : ℝ≥0∞) * eLpNorm U p volume * eLpNorm V q volume)

private theorem tail_norm_tendsto (p : Exponent) {v : ℕ → Euclidean d → ℂ}
    (hv : ∀ n, Measurable (v n))
    (hfin : ∀ᵐ x ∂volume, squareTail v 0 x < (⊤ : ℝ≥0∞))
    (hnorm : eLpNorm (squareTail v 0) p.val volume < (⊤ : ℝ≥0∞)) :
    Tendsto (fun N => eLpNorm (squareTail v N) p.val volume) atTop (𝓝 0) := by
  have hp : 0 < p.val.toReal := ENNReal.toReal_pos (zero_lt_one.trans p.one_lt).ne' p.lt_top.ne
  have hEq (N : ℕ) : eLpNorm (squareTail v N) p.val volume =
      (∫⁻ x, squareTail v N x ^ p.val.toReal) ^ (1 / p.val.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans p.one_lt).ne' p.lt_top.ne
      (squareTail_measurable hv N).aestronglyMeasurable]
    simp only [enorm_eq_self]
  have hmom : (∫⁻ x, squareTail v 0 x ^ p.val.toReal) ≠ (⊤ : ℝ≥0∞) := by
    rw [hEq 0, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)] at hnorm
    exact hnorm.ne
  have ht (q : ℝ) (hq : 0 < q) :
      Tendsto (fun x : ℝ≥0∞ => x ^ q) (𝓝 0) (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos hq] using
      (ENNReal.continuous_rpow_const (y := q)).tendsto 0
  have hlim : Tendsto (fun N => ∫⁻ x, squareTail v N x ^ p.val.toReal) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      (tendsto_lintegral_of_dominated_convergence (μ := volume) (f := fun _ : Euclidean d => 0)
        (fun x => squareTail v 0 x ^ p.val.toReal)
        (fun N => (squareTail_measurable hv N).pow_const p.val.toReal)
        (fun N => ae_of_all _ fun x => ENNReal.rpow_le_rpow (squareTail_le v N x) hp.le)
        hmom (by
          filter_upwards [hfin] with x hx
          have hs : (∑' j : ℕ, ‖v j x‖ₑ ^ (2 : ℕ)) ≠ (⊤ : ℝ≥0∞) := by
            simp only [squareTail, Nat.add_zero] at hx
            exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : 0 < (1 / 2 : ℝ))).1 hx).ne
          exact (ht _ hp).comp ((ht (1 / 2) (by norm_num)).comp (ENNReal.tendsto_sum_nat_add _ hs))))
  simp only [hEq]
  exact (ht _ (one_div_pos.mpr hp)).comp hlim


private theorem sum_products_le_squares (s : Finset ℕ) (N : ℕ) (hs : ∀ n ∈ s, N ≤ n)
    (U V : ℕ → Euclidean d → ℂ) (x : Euclidean d) :
    (∑ n ∈ s, ‖U n x‖ₑ * ‖V n x‖ₑ) ≤ squareTail U N x * squareTail V 0 x := by
  have h := ENNReal.ofReal_le_ofReal
    (Real.sum_mul_le_sqrt_mul_sqrt s (fun n => ‖U n x‖) (fun n => ‖V n x‖))
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h
  simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm] at h
  exact h.trans (mul_le_mul' (finiteSquare_le_tail U s N hs x)
    (finiteSquare_le_tail V s 0 (fun _ _ => Nat.zero_le _) x))

private theorem lowHigh_integral_bound (χ : DyadicCutoff d) (p₁ p₂ r q : Exponent)
    [p₁.val.HolderTriple p₂.val r.val] [r.val.HolderConjugate q.val]
    (f : ComplexLp d p₁.val) (g : ComplexLp d p₂.val)
    (A : Euclidean d → ℝ≥0∞) (hA : Measurable A)
    (hmax : ∀ n x, ‖∑ j ∈ Finset.range (n + 1), dyadicPieceFun χ j (Tempered.regularLp f) x‖ₑ ≤ A x)
    (V : ℕ → Euclidean d → ℂ) (hV : ∀ n, Measurable (V n))
    (s : Finset ℕ) (N : ℕ) (hs : ∀ j ∈ s, N ≤ j) :
    ‖∑ n ∈ s, ∫ x, V n x * lowHighTerm χ f g n x‖ₑ ≤
      eLpNorm A p₁.val volume * eLpNorm (squareTail (highFunction χ p₂ g) N) p₂.val volume *
        eLpNorm (squareTail V 0) q.val volume := by
  let U := highFunction χ p₂ g
  let G := squareTail U N
  let H := squareTail V 0
  have hG : Measurable G := squareTail_measurable (highFunction_measurable χ p₂ g) N
  have hH : Measurable H := squareTail_measurable hV 0
  have hterm (n : ℕ) : Measurable (lowHighTerm χ f g n) := by
    apply Measurable.mul
    · exact Finset.measurable_sum _ fun j _ =>
        (continuous_dyadicPieceFun χ j (Tempered.regularLp f)).measurable
    · exact highFunction_measurable χ p₂ g n
  calc
    _ ≤ ∑ n ∈ s, ∫⁻ x, ‖V n x * lowHighTerm χ f g n x‖ₑ :=
      (enorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => enorm_integral_le_lintegral_enorm _)
    _ = ∫⁻ x, ∑ n ∈ s, ‖V n x * lowHighTerm χ f g n x‖ₑ :=
      (lintegral_finsetSum s (fun n _ => ((hV n).mul (hterm n)).enorm)).symm
    _ ≤ ∫⁻ x, (A x * G x) * H x := by
      apply lintegral_mono
      intro x
      calc
        _ ≤ ∑ n ∈ s, A x * (‖U n x‖ₑ * ‖V n x‖ₑ) := by
          apply Finset.sum_le_sum
          intro n _
          unfold lowHighTerm
          simp only [enorm_mul]
          calc
            _ = ‖∑ j ∈ Finset.range (n + 1), dyadicPieceFun χ j (Tempered.regularLp f) x‖ₑ *
                (‖U n x‖ₑ * ‖V n x‖ₑ) := by
              simp only [U, highFunction, dyadicPieceFun, Tempered.regularLp]
              ac_rfl
            _ ≤ _ := mul_le_mul' (hmax n x) le_rfl
        _ = A x * ∑ n ∈ s, ‖U n x‖ₑ * ‖V n x‖ₑ := (Finset.mul_sum _ _ _).symm
        _ ≤ (A x * G x) * H x := by
          rw [mul_assoc]
          exact mul_le_mul' le_rfl (sum_products_le_squares s N hs U V x)
    _ = eLpNorm (fun x => (A x * G x) * H x) 1 volume := by
      simpa only [enorm_eq_self] using
        (eLpNorm_one_eq_lintegral_enorm (f := fun x => (A x * G x) * H x)
          ((hA.mul hG).mul hH).aestronglyMeasurable).symm
    _ ≤ eLpNorm (fun x => A x * G x) r.val volume * eLpNorm H q.val volume :=
      extended_holder (hA.mul hG) hH
    _ ≤ _ := mul_le_mul' (extended_holder hA hG) le_rfl

open private representative_of_test_bound from
  MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesselSquareNorm

private theorem norm_le_of_test_bound (r q : Exponent) [q.val.HolderConjugate r.val]
    (u : ComplexLp d r.val) (K : ℝ≥0∞) (hK : K ≠ (⊤ : ℝ≥0∞))
    (hb : ∀ h : Schwartz d, ‖Tempered.regularLp u h‖ₑ ≤ K * ‖h.toLp q.val volume‖ₑ) :
    ‖u‖ₑ ≤ K := by
  have hb' (h : Schwartz d) : ‖Tempered.regularLp u h‖ ≤ K.toReal * ‖h.toLp q.val volume‖ := by
    simpa only [ENNReal.toReal_mul, toReal_enorm] using
      (ENNReal.toReal_mono (ENNReal.mul_ne_top hK enorm_ne_top) (hb h))
  obtain ⟨v, hv, hnorm⟩ :=
    representative_of_test_bound r q (Tempered.regularLp u) K.toReal ENNReal.toReal_nonneg hb'
  have heq : v = u := Tempered.regularLp_injective hv
  simpa only [ofReal_norm, ENNReal.ofReal_toReal hK, heq] using ENNReal.ofReal_le_ofReal hnorm


set_option maxHeartbeats 1000000 in
private theorem finiteSum_bound (hd : 1 ≤ d) (χ : DyadicCutoff d) (p₁ p₂ r q : Exponent)
    [p₁.val.HolderTriple p₂.val r.val] [r.val.HolderConjugate q.val] [q.val.HolderConjugate r.val]
    (D : ℝ≥0) (hD : P102.U3.LittlewoodPaley.UpperBound q (outputMask (d := d)) D)
    (f : ComplexLp d p₁.val) (g : ComplexLp d p₂.val)
    (A : Euclidean d → ℝ≥0∞) (hA : Measurable A)
    (hAfin : eLpNorm A p₁.val volume ≠ (⊤ : ℝ≥0∞))
    (hmax : ∀ n x, ‖∑ j ∈ Finset.range (n + 1), dyadicPieceFun χ j (Tempered.regularLp f) x‖ₑ ≤ A x)
    (s : Finset ℕ) (N : ℕ) (hs : ∀ j ∈ s, N ≤ j)
    (hGfin : eLpNorm (squareTail (highFunction χ p₂ g) N) p₂.val volume ≠ (⊤ : ℝ≥0∞)) :
    ‖∑ n ∈ s, termLp (r := r.val) hd χ f g n‖ₑ ≤
      ((D : ℝ≥0∞) * eLpNorm A p₁.val volume) *
        eLpNorm (squareTail (highFunction χ p₂ g) N) p₂.val volume := by
  apply norm_le_of_test_bound r q _ _
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hAfin) hGfin)
  intro h
  let z := h.toLp q.val volume
  let V (n : ℕ) (x : Euclidean d) := projection q outputMask (n + 4 : ℕ) z x
  have hV (n : ℕ) : Measurable (V n) := (Lp.stronglyMeasurable _).measurable
  have hVle : ∀ᵐ x ∂volume, ‖squareTail V 0 x‖ₑ ≤
      ‖P102.U3.LittlewoodPaley.infiniteSquare q outputMask z x‖ₑ :=
    ae_of_all _ fun x => by
      simpa only [enorm_eq_self, V] using projection_squareTail_le q z 0 x (η := outputMask)
  have hVnorm : eLpNorm (squareTail V 0) q.val volume ≤ (D : ℝ≥0∞) * ‖z‖ₑ :=
    (eLpNorm_mono_enorm_ae (squareTail_measurable hV 0).aestronglyMeasurable hVle).trans
      (hD z).2.2.2.2
  have hpair :
      Tempered.regularLp (∑ n ∈ s, termLp (r := r.val) hd χ f g n) h =
        ∑ n ∈ s, ∫ x, V n x * lowHighTerm χ f g n x := by
    simp only [map_sum, sum_apply, Tempered.regularLp_apply]
    apply Finset.sum_congr rfl
    intro n _
    calc
      _ = ∫ x, h x * lowHighTerm χ f g n x :=
        integral_congr_ae (EventuallyEq.rfl.mul (termLp_ae hd χ f g n))
      _ = _ := term_pairing hd χ p₁ p₂ r q f g n h
  rw [hpair]
  exact (lowHigh_integral_bound χ p₁ p₂ r q f g A hA hmax V hV s N hs).trans
    ((mul_le_mul' le_rfl hVnorm).trans_eq (by ac_rfl))

set_option maxHeartbeats 1500000 in
/-- The separated low–high series converges in the full open Banach range. -/
theorem bonyLowHigh : Specs.FourierAN06.Paraproducts.bonyLowHighType := by
  intro d hd χ p₁ p₂ r hp₁ hp₁t hp₂ hp₂t hr hrt hrel
  have : Fact (1 ≤ p₁) := ⟨hp₁.le⟩
  have : Fact (1 ≤ p₂) := ⟨hp₂.le⟩
  have : Fact (1 ≤ r) := ⟨hr.le⟩
  let P₁ : Exponent := ⟨p₁, hp₁, hp₁t⟩
  let P₂ : Exponent := ⟨p₂, hp₂, hp₂t⟩
  let R : Exponent := ⟨r, hr, hrt⟩
  have : P₁.val.HolderTriple P₂.val R.val := ⟨hrel.symm⟩
  have : R.val.HolderConjugate R.val.conjExponent := ENNReal.HolderConjugate.conjExponent hr.le
  let Q : Exponent :=
    { val := R.val.conjExponent
      one_lt := (ENNReal.HolderConjugate.lt_top_iff_one_lt R.val R.val.conjExponent).mp R.lt_top
      lt_top := (ENNReal.HolderConjugate.lt_top_iff_one_lt R.val.conjExponent R.val).mpr R.one_lt }
  have : R.val.HolderConjugate Q.val :=
    inferInstanceAs (R.val.HolderConjugate R.val.conjExponent)
  have : Q.val.HolderConjugate R.val := ENNReal.HolderConjugate.symm
  obtain ⟨C₁, hA₁⟩ := lowSum_majorant hd χ P₁
  obtain ⟨C₂, hA₂⟩ := high_square hd χ P₂
  obtain ⟨D, _, hD⟩ := P102.U3.LittlewoodPaley.upper_bound d hd _ outputMask_annular Q
  refine ⟨D * C₁ * C₂, fun f g => ?_⟩
  let u (n : ℕ) : ComplexLp d R.val := termLp (r := R.val) hd χ f g n
  obtain ⟨A, hA, hAnorm, hmax⟩ := hA₁ f
  obtain ⟨hGnorm, hGae⟩ := hA₂ g
  let G := highFunction χ P₂ g
  have hAfin : eLpNorm A p₁ volume ≠ (⊤ : ℝ≥0∞) :=
    (hAnorm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)).ne
  have hGfin : eLpNorm (squareTail G 0) p₂ volume < (⊤ : ℝ≥0∞) :=
    hGnorm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)
  have hGle (N : ℕ) : eLpNorm (squareTail G N) p₂ volume ≤ eLpNorm (squareTail G 0) p₂ volume :=
    eLpNorm_mono_enorm_ae (squareTail_measurable (highFunction_measurable χ P₂ g) N).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [enorm_eq_self] using squareTail_le G N x)
  let B := (D : ℝ≥0∞) * eLpNorm A p₁ volume
  have hB : B ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.coe_ne_top hAfin
  have ht (N : ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, N ≤ j) :
      ‖∑ n ∈ s, u n‖ₑ ≤ B * eLpNorm (squareTail G N) p₂ volume :=
    finiteSum_bound hd χ P₁ P₂ R Q D hD f g A hA hAfin hmax s N hs ((hGle N).trans_lt hGfin).ne
  have hfinite (s : Finset ℕ) : ‖∑ n ∈ s, u n‖ ≤ ((D * C₁ * C₂ : ℝ≥0) : ℝ) * ‖f‖ * ‖g‖ := by
    have hb : ‖∑ n ∈ s, u n‖ₑ ≤ ((D * C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * ‖f‖ₑ * ‖g‖ₑ := calc
      _ ≤ B * eLpNorm (squareTail G 0) p₂ volume := ht 0 s (fun _ _ => Nat.zero_le _)
      _ ≤ ((D : ℝ≥0∞) * ((C₁ : ℝ≥0∞) * ‖f‖ₑ)) * ((C₂ : ℝ≥0∞) * ‖g‖ₑ) :=
        mul_le_mul' (mul_le_mul' le_rfl hAnorm) hGnorm
      _ = _ := by simp only [ENNReal.coe_mul]; ac_rfl
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top)
        enorm_ne_top) hb
  have hlim : Tendsto (fun N => B * eLpNorm (squareTail G N) p₂ volume) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (tail_norm_tendsto P₂ (highFunction_measurable χ P₂ g) hGae hGfin)
        (Or.inr hB)
  have hsum : Summable u := by
    apply summable_iff_vanishing_norm.2
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hlim.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))
    refine ⟨Finset.range N, fun s hs => ?_⟩
    have hs' (n : ℕ) (hn : n ∈ s) : N ≤ n :=
      Nat.le_of_not_gt fun h => Finset.disjoint_left.mp hs hn (Finset.mem_range.mpr h)
    have hlt := (ht N s hs').trans_lt (hN N le_rfl)
    simpa only [toReal_enorm, ENNReal.toReal_ofReal hε.le] using
      (ENNReal.toReal_lt_toReal enorm_ne_top ENNReal.ofReal_ne_top).2 hlt
  refine ⟨u, ∑' n, u n, fun n => termLp_ae hd χ f g n, hsum.hasSum, hfinite, ?_⟩
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hsum.hasSum)
    (Eventually.of_forall hfinite)

end
end FourierAN06.Paraproducts

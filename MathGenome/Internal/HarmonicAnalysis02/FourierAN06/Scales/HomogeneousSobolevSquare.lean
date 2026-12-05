import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.HomogeneousSobolevSquare
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.CutoffEquivalence
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.Lifting
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.HomogeneousLittlewoodPaley
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.FunctionSpaces.ScalarLpDuality
import Mathlib.Analysis.Normed.Module.HahnBanach
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology FourierTransform

namespace FourierAN06.Scales.HomogeneousSobolevSquare

open Specs.AN06.Fourier
open Specs.FourierAN06.Scales (cutoffKernel)
open FourierAN06.Scales.Lifting (homogeneousPotentialEquiv homogeneousPotential_spec
  homogeneousTriebelLizorkinLifting)

noncomputable section

variable {d : ℕ}

private abbrev lowCutoff (d : ℕ) := P102.U3.Mihlin.cutoff d

private theorem lowCutoff_admissible (d : ℕ) :
    AN06.Fourier.HomogeneousProjections.Cutoff (lowCutoff d) := by
  obtain ⟨hs, _, hb, h1, h0⟩ := P102.U3.Mihlin.cutoff_isCutoff d
  refine ⟨hs, ?_, hb, h1, h0⟩
  intro x y hxy
  apply Real.smoothTransition.monotone
  have hsq := pow_le_pow_left₀ (norm_nonneg x) hxy 2
  change (4 - ‖y‖ ^ 2) / 3 ≤ (4 - ‖x‖ ^ 2) / 3
  linarith

private def dyadicCutoff (d : ℕ) : DyadicCutoff d where
  toFun := lowCutoff d
  smooth := (lowCutoff_admissible d).1
  compactSupport := by
    apply (isCompact_closedBall (0 : Euclidean d) 2).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge fun h => hx ((lowCutoff_admissible d).2.2.2.2 x h)
  even := fun x => by simp [lowCutoff, P102.U3.Mihlin.cutoff]
  eq_one := (lowCutoff_admissible d).2.2.2.1
  eq_zero := (lowCutoff_admissible d).2.2.2.2

private def resolution (d : ℕ) : HomogeneousResolution d :=
  ⟨canonicalAnnular (dyadicCutoff d), canonicalHomogeneous_partition (dyadicCutoff d)⟩

private abbrev levelSymbol (j : ℤ) : CompactSymbol d :=
  (resolution d).annular.toCompactSymbol.dyadicDilate j

private def squareFunction (v : ℤ → Euclidean d → ℂ) (x : Euclidean d) : ℝ≥0∞ :=
  (∑' j, ‖v j x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ)

open private count_norm_finite from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MixedKernelBounds

private theorem squareFunction_norm (r : HomogeneousResolution d) (p : ℝ≥0∞)
    (Q : PolynomialQuotient d) :
    homogeneousTriebelLizorkinNorm r 0 p 2 Q =
      eLpNorm (squareFunction (fun j => homogeneousBlockFun r j Q)) p volume := by
  unfold homogeneousTriebelLizorkinNorm Specs.FourierAN06.Scales.homogeneousTriebelLizorkinNorm
    Specs.FourierAN06.Scales.triebelLizorkinExpression
  congr 1
  funext x
  simp only [Specs.FourierAN06.Scales.dyadicWeight, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [count_norm_finite _ (by norm_num) (by norm_num)]
  norm_num [squareFunction, ENNReal.rpow_two]

open private frequencyTest_fourier from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.Lifting

private theorem blockFun_regularLp (a : CompactSymbol d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (Euclidean d))) :
    blockFun a (Tempered.regularLp f) =
      Specs.AN06.Convolution.convolution (cutoffKernel a) f := by
  funext x
  change Tempered.regularLp f (schwartzFourier d (frequencyTest a x)) = _
  rw [AN06.Fourier.Tempered.regularLp_apply]
  simp_rw [frequencyTest_fourier]
  change (∫ y, cutoffKernel a (x - y) * f y) = ∫ y, cutoffKernel a y * f (x - y)
  simpa only [Function.comp_apply, sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y => cutoffKernel a (x - y) * f y) volume x).symm

private theorem levelKernel_eq (j : ℤ) :
    (cutoffKernel (levelSymbol (d := d) j) : Euclidean d → ℂ) =
      AN06.Fourier.HomogeneousProjections.blockKernel (lowCutoff d) j := by
  funext x
  rw [cutoffKernel, AN06.Fourier.schwartzFourierInv_apply]
  rfl

private def lpClass (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure (Euclidean d)) →ₗ[ℂ] PolynomialQuotient d :=
  (polynomials d).mkQ.comp (Tempered.regularLp (p := p)).toLinearMap

private theorem regular_two_sided (hd : 0 < d) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ∞) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : Lp ℂ p (volume : Measure (Euclidean d)),
      (C : ℝ≥0∞)⁻¹ * ‖f‖ₑ ≤ homogeneousTriebelLizorkinNorm (resolution d) 0 p 2 (lpClass p f) ∧
      homogeneousTriebelLizorkinNorm (resolution d) 0 p 2 (lpClass p f) ≤ (C : ℝ≥0∞) * ‖f‖ₑ := by
  have hp' : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt.ne).2 hp
  obtain ⟨C, hC, hLP⟩ := AN06.Fourier.HomogeneousLittlewoodPaley.littlewood_paley hd
    (lowCutoff d) (lowCutoff_admissible d) p.toReal hp'
  refine ⟨C, hC, fun f => ?_⟩
  have hpe : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hpt.ne
  rw [hpe] at hLP
  obtain ⟨_, hmeas, hfinite, hmem, hlo, hhi⟩ := hLP f (Lp.memLp f)
  have he : squareFunction (fun j => homogeneousBlockFun (resolution d) j (lpClass p f)) =
      AN06.Fourier.HomogeneousLittlewoodPaley.squareFunction (lowCutoff d) f := by
    unfold squareFunction AN06.Fourier.HomogeneousLittlewoodPaley.squareFunction
      Specs.AN06.Fourier.HomogeneousLittlewoodPaley.squareFunction
    funext x
    congr 2
    funext j
    change ‖blockFun (levelSymbol j) (Tempered.regularLp f) x‖ₑ ^ (2 : ℕ) = _
    rw [blockFun_regularLp, levelKernel_eq]
  rw [squareFunction_norm, he, Lp.enorm_def]
  have hnorm : eLpNorm (fun x =>
      (AN06.Fourier.HomogeneousLittlewoodPaley.squareFunction (lowCutoff d) f x).toReal)
      p volume = eLpNorm (AN06.Fourier.HomogeneousLittlewoodPaley.squareFunction (lowCutoff d) f)
        p volume := by
    apply eLpNorm_congr_enorm_ae hmem.aestronglyMeasurable hmeas.aestronglyMeasurable
    filter_upwards [hfinite] with x hx
    rw [Real.enorm_toReal hx.ne, enorm_eq_self]
  rw [← hnorm]
  exact ⟨hlo, hhi⟩

private abbrev auxiliary (d : ℕ) := P102.U3.LittlewoodPaley.enlargedCutoff (lowCutoff d)

private theorem auxiliary_annular (d : ℕ) : P102.U3.LittlewoodPaley.Annular (auxiliary d) :=
  (P102.U3.LittlewoodPaley.cutoff_construction d _ (P102.U3.Mihlin.cutoff_isCutoff d)).2.2.1

private def auxiliarySymbol (d : ℕ) : CompactSymbol d where
  toFun ξ := (auxiliary d ξ : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (auxiliary_annular d).1
  compactSupport := ((P102.U3.LittlewoodPaley.cutoff_construction d _
    (P102.U3.Mihlin.cutoff_isCutoff d)).2.2.2.1).comp_left Complex.ofReal_zero

private abbrev auxiliaryLevel (d : ℕ) (j : ℤ) : CompactSymbol d :=
  Specs.FourierAN06.Scales.CompactSymbol.dyadicDilate (auxiliarySymbol d) j

private theorem auxiliary_even (j : ℤ) :
    Function.Even (auxiliaryLevel d j : Euclidean d → ℂ) := by
  intro ξ
  change ((auxiliary d ((2 : ℝ) ^ (-j) • (-ξ)) : ℝ) : ℂ) =
    (auxiliary d ((2 : ℝ) ^ (-j) • ξ) : ℂ)
  simp only [smul_neg, P102.U3.LittlewoodPaley.enlargedCutoff]
  simp only [lowCutoff, P102.U3.Mihlin.cutoff, norm_neg]

private theorem auxiliary_reproduces (j : ℤ) (ξ : Euclidean d) :
    levelSymbol j ξ * auxiliaryLevel d j ξ = levelSymbol j ξ := by
  let η := (2 : ℝ) ^ (-j) • ξ
  change (P102.U3.Mihlin.annulus (lowCutoff d) η : ℂ) * (auxiliary d η : ℂ) =
    (P102.U3.Mihlin.annulus (lowCutoff d) η : ℂ)
  by_cases hz : P102.U3.Mihlin.annulus (lowCutoff d) η = 0
  · rw [hz, Complex.ofReal_zero, zero_mul]
  · have h := (P102.U3.LittlewoodPaley.cutoff_construction d _
      (P102.U3.Mihlin.cutoff_isCutoff d)).2.2.2.2 η (subset_tsupport _ hz)
    change auxiliary d η = 1 at h
    rw [h, Complex.ofReal_one, mul_one]

private def testBlock (a : CompactSymbol d) (v : Schwartz d) : Schwartz d :=
  (schwartzFourier d).symm (SchwartzMap.smulLeftCLM ℂ
    (a : Euclidean d → ℂ) (schwartzFourier d v))

private theorem fourier_testBlock (a : CompactSymbol d) (v : Schwartz d) (ξ : Euclidean d) :
    schwartzFourier d (testBlock a v) ξ = a ξ * schwartzFourier d v ξ := by
  unfold testBlock
  rw [ContinuousLinearEquiv.apply_symm_apply, SchwartzMap.smulLeftCLM_apply_apply
    (a.compactSupport.hasTemperateGrowth a.smooth)]
  rfl

private theorem fourierInv_testBlock (a : CompactSymbol d)
    (ha : Function.Even (a : Euclidean d → ℂ)) (v : Schwartz d) (ξ : Euclidean d) :
    (schwartzFourier d).symm (testBlock a v) ξ =
      a ξ * (schwartzFourier d).symm v ξ := by
  have hr (w : Schwartz d) :
      (schwartzFourier d).symm w ξ = schwartzFourier d w (-ξ) := by
    change (𝓕⁻ w) ξ = (𝓕 w) (-ξ)
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]
  rw [hr, hr, fourier_testBlock, ha]

open private block_apply symbolTest symbolTest_apply from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicReconstruction

private theorem block_pairing (j : ℤ) (Q : PolynomialQuotient d) (v : Schwartz d) :
    homogeneousBlock (resolution d) j Q v =
      ∫ x, testBlock (auxiliaryLevel d j) v x *
        homogeneousBlockFun (resolution d) j Q x := by
  let a := auxiliaryLevel d j
  have hreg := regularFunction_annularBlockFun (resolution d).annular j Q
    (annularBlockFun_temperate (resolution d).annular j Q)
  have htest : homogeneousBlock (resolution d) j Q v =
      homogeneousBlock (resolution d) j Q (testBlock a v) := by
    obtain ⟨T, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) Q
    change block (levelSymbol j) T v = block (levelSymbol j) T (testBlock a v)
    simp only [block_apply]
    congr 1
    ext ξ
    simp only [symbolTest_apply, fourierInv_testBlock a (auxiliary_even j), ← mul_assoc]
    rw [auxiliary_reproduces j ξ]
  rw [htest]
  change annularBlock (resolution d).annular j Q (testBlock a v) = _
  rw [← hreg, AN06.Fourier.Tempered.regularFunction_apply]
  rfl

open P102.U2.CZLpData (Exponent)
open P102.U3.LittlewoodPaley (projection symbol infiniteSquare projections upper_bound
  schwartz_projection_L2)

private theorem auxiliary_projection (hd : 0 < d) (q : Exponent) (j : ℤ) (v : Schwartz d) :
    (projection q (auxiliary d) j (v.toLp q.val volume) : Euclidean d → ℂ) =ᵐ[volume]
      testBlock (auxiliaryLevel d j) v := by
  obtain ⟨u, hu, hFu⟩ := schwartz_projection_L2 q j
    (projections d hd _ (auxiliary_annular d) q j) v
  let w := testBlock (auxiliaryLevel d j) v
  have hw : u = w.toLp 2 volume := by
    apply (AN06.Fourier.l2Fourier d).injective
    apply Lp.ext
    rw [AN06.Fourier.l2Fourier_toLp]
    change (𝓕 u : Lp ℂ 2 (volume : Measure (Euclidean d))) =ᵐ[volume] _
    filter_upwards [hFu, (schwartzFourier d w).coeFn_toLp 2 volume] with ξ hξ hξ'
    rw [hξ, hξ']
    exact (fourier_testBlock (auxiliaryLevel d j) v ξ).symm
  exact hu.trans (hw ▸ w.coeFn_toLp 2 volume)

private theorem auxiliary_square_bound (hd : 0 < d) (q : Exponent) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ v : Schwartz d,
      eLpNorm (squareFunction (fun j => testBlock (auxiliaryLevel d j) v))
        q.val volume ≤ (C : ℝ≥0∞) * ‖v.toLp q.val volume‖ₑ := by
  obtain ⟨C, hC, hUpper⟩ := upper_bound d hd _ (auxiliary_annular d) q
  refine ⟨C, hC, fun v => ?_⟩
  have hbound := (hUpper (v.toLp q.val volume)).2.2.2.2
  have heq : infiniteSquare q (auxiliary d) (v.toLp q.val volume) =ᵐ[volume]
      squareFunction (fun j => testBlock (auxiliaryLevel d j) v) := by
    filter_upwards [ae_all_iff.mpr (fun j => auxiliary_projection hd q j v)] with x hx
    unfold infiniteSquare squareFunction
    simp only [hx]
  rwa [← eLpNorm_congr_ae heq]

private theorem squareFunction_measurable {u : ℤ → Euclidean d → ℂ}
    (hu : ∀ j, Measurable (u j)) : Measurable (squareFunction u) :=
  (Measurable.tsum (fun j => (hu j).enorm.pow_const (2 : ℕ))).pow_const (1 / 2 : ℝ)

private theorem sum_mul_le_square (u v : ℤ → Euclidean d → ℂ) (x : Euclidean d)
    (J : Finset ℤ) :
    ∑ j ∈ J, ‖u j x‖ₑ * ‖v j x‖ₑ ≤ squareFunction u x * squareFunction v x := by
  refine (ENNReal.sum_le_tsum J).trans ?_
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℤ)
    Real.HolderConjugate.two_two (f := fun j => ‖u j x‖ₑ) (g := fun j => ‖v j x‖ₑ)
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  simpa only [Pi.mul_apply, lintegral_count, ENNReal.rpow_two,
    squareFunction] using h

private theorem pairing_sum_bound {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp : p ≠ ∞) (hq : q ≠ ∞) (u v : ℤ → Euclidean d → ℂ)
    (hu : ∀ j, Measurable (u j)) (hv : ∀ j, Measurable (v j)) (J : Finset ℤ) :
    ‖∑ j ∈ J, ∫ x, u j x * v j x ∂volume‖ₑ ≤
      eLpNorm (squareFunction u) p volume * eLpNorm (squareFunction v) q volume := by
  have hSu : AEMeasurable (squareFunction u) volume := (squareFunction_measurable hu).aemeasurable
  have hSv : AEMeasurable (squareFunction v) volume := (squareFunction_measurable hv).aemeasurable
  calc
    _ ≤ ∑ j ∈ J, ‖∫ x, u j x * v j x ∂volume‖ₑ := enorm_sum_le _ _
    _ ≤ ∑ j ∈ J, ∫⁻ x, ‖u j x * v j x‖ₑ ∂volume :=
      Finset.sum_le_sum (fun j _ => enorm_integral_le_lintegral_enorm _)
    _ = ∫⁻ x, ∑ j ∈ J, ‖u j x * v j x‖ₑ ∂volume :=
      (lintegral_finsetSum _ (fun j _ => ((hu j).mul (hv j)).enorm)).symm
    _ ≤ ∫⁻ x, squareFunction u x * squareFunction v x ∂volume :=
      lintegral_mono (fun x => by simpa only [enorm_mul] using sum_mul_le_square u v x J)
    _ ≤ _ := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
        (ENNReal.HolderConjugate.toReal_of_ne_top hp hq) hSu hSv
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.HolderConjugate.ne_zero p q) hp
        hSu.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.HolderConjugate.ne_zero q p) hq
        hSv.aestronglyMeasurable]
      simpa only [Pi.mul_apply, enorm_eq_self] using h

private theorem moment_pairing_bound (hd : 0 < d) {p : ℝ≥0∞}
    (hpt : p < ∞) (q : Exponent) [q.val.HolderConjugate p] :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (Q : PolynomialQuotient d) (v : momentTests d),
      ‖polynomialQuotientEquiv d Q v‖ₑ ≤
        homogeneousTriebelLizorkinNorm (resolution d) 0 p 2 Q *
          ((C : ℝ≥0∞) * ‖(v : Schwartz d).toLp q.val volume‖ₑ) := by
  obtain ⟨C, hC, hbound⟩ := auxiliary_square_bound hd q
  refine ⟨C, hC, fun Q v => ?_⟩
  let e := polynomialQuotientEquiv d
  let A (j : ℤ) := homogeneousBlock (resolution d) j Q
  let u (j : ℤ) := homogeneousBlockFun (resolution d) j Q
  let w (j : ℤ) := testBlock (auxiliaryLevel d j) (v : Schwartz d)
  have hsum : HasSum (fun j => A j (v : Schwartz d)) (e Q v) := by
    have h := e.toContinuousLinearMap.hasSum (homogeneous_reconstruction (resolution d) Q)
    change HasSum (fun j => e ((polynomials d).mkQ (A j))) (e Q) at h
    have he : Tendsto (fun J : Finset ℤ => (∑ j ∈ J, e ((polynomials d).mkQ (A j))) v)
        atTop (𝓝 (e Q v)) := tendsto_momentDual_iff.mp h v
    simpa only [HasSum, SummationFilter.unconditional_filter, sum_apply, e,
      polynomialQuotientEquiv_mkQ, restrict_apply] using he
  have hlim := continuous_enorm.continuousAt.tendsto.comp hsum
  apply le_of_tendsto' hlim
  intro J
  simp only [Function.comp_apply, A, block_pairing]
  have h := pairing_sum_bound (d := d) (p := q.val) (q := p) q.lt_top.ne hpt.ne (fun j => ⇑(w j)) u
    (fun j => (w j).continuous.measurable)
    (fun j => (annularBlockFun_temperate (resolution d).annular j Q).1.continuous.measurable) J
  have heq : eLpNorm (squareFunction u) p volume =
      homogeneousTriebelLizorkinNorm (resolution d) 0 p 2 Q :=
    (squareFunction_norm (resolution d) p Q).symm
  rw [heq, mul_comm] at h
  exact h.trans (mul_le_mul_right (hbound (v : Schwartz d)) _)

private theorem toLp_representative (hd : 0 < d) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p < ∞) :
    ∀ Q : PolynomialQuotient d,
      homogeneousTriebelLizorkinNorm (resolution d) 0 p 2 Q < ∞ →
      ∃ f : Lp ℂ p (volume : Measure (Euclidean d)), lpClass p f = Q := by
  let q : Exponent := ⟨ENNReal.conjExponent p,
    (ENNReal.HolderConjugate.lt_top_iff_one_lt p _).mp hpt,
    (ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).mpr hp⟩
  let : Fact (1 ≤ q.val) := ⟨q.one_lt.le⟩
  let : p.HolderConjugate q.val := ENNReal.HolderConjugate.conjExponent hp.le
  let : q.val.HolderConjugate p := ENNReal.HolderConjugate.symm (p := p) (q := q.val)
  obtain ⟨C, _, hpair⟩ := moment_pairing_bound hd hpt q
  intro Q hQ
  let E := Lp ℂ q.val (volume : Measure (Euclidean d))
  let m : momentTests d →ₗ[ℂ] E :=
    (SchwartzMap.toLpCLM ℂ ℂ q.val volume).toLinearMap.comp (momentTests d).subtype
  have hm : Function.Injective m := fun u v h =>
    Subtype.ext (SchwartzMap.injective_toLp q.val volume h)
  let e := LinearEquiv.ofInjective m hm
  let F : m.range →ₗ[ℂ] ℂ :=
    (polynomialQuotientEquiv d Q).toLinearMap.comp e.symm.toLinearMap
  let K := (homogeneousTriebelLizorkinNorm (resolution d) 0 p 2 Q).toReal * (C : ℝ)
  have hF (u : m.range) : ‖F u‖ ≤ K * ‖u‖ := by
    obtain ⟨v, rfl⟩ := e.surjective u
    have h := hpair Q v
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hQ.ne (ENNReal.mul_ne_top ENNReal.coe_ne_top (by finiteness))) h
    change ‖(polynomialQuotientEquiv d Q) (e.symm (e v))‖ ≤
      K * ‖(v : Schwartz d).toLp q.val volume‖
    rw [e.symm_apply_apply]
    simpa only [K, ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm, mul_assoc] using ht
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq m.range (F.mkContinuous K hF)
  obtain ⟨f, hf, _⟩ := ExpandedFA.FunctionSpaces.lp_duality_sigmaFinite
    (volume : Measure (Euclidean d)) q.val p q.lt_top.ne L
  refine ⟨f, (polynomialQuotientEquiv d).injective ?_⟩
  ext v
  have hLv := hL (e v)
  change L ((v : Schwartz d).toLp q.val volume) = F (e v) at hLv
  simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hLv
  refine Eq.trans ?_ hLv
  change (polynomialQuotientEquiv d ((polynomials d).mkQ (Tempered.regularLp f))) v =
    L ((v : Schwartz d).toLp q.val volume)
  rw [polynomialQuotientEquiv_mkQ, restrict_apply, AN06.Fourier.Tempered.regularLp_apply,
    (hf.1 ((v : Schwartz d).toLp q.val volume)).2]
  apply integral_congr_ae
  filter_upwards [(v : Schwartz d).coeFn_toLp q.val volume] with x hx
  rw [hx]

private theorem lpClass_injective (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpt : p < ∞) : Function.Injective (lpClass (d := d) p) := by
  obtain ⟨C, hC, hbound⟩ := regular_two_sided hd hp hpt
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have h := (hbound f).1
  rw [hf] at h
  have hzero : homogeneousTriebelLizorkinNorm (resolution d) 0 p 2 0 = 0 := by
    simpa only [map_zero, enorm_zero, mul_zero, nonpos_iff_eq_zero] using
      (hbound (0 : Lp ℂ p (volume : Measure (Euclidean d)))).2
  simpa [hzero, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] using h

/-- The homogeneous square norm is equivalent to the norm of the unique
regular representative after applying the homogeneous lift. -/
theorem homogeneousSobolevSquare : Specs.FourierAN06.Scales.homogeneousSobolevSquareType := by
  intro d hd r s p hp hpt
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  have htwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let J := homogeneousPotentialEquiv (d := d) s
  have hJ : Specs.FourierAN06.Scales.Lifting.IsHomogeneousLift s J.toContinuousLinearMap :=
    homogeneousPotential_spec s
  have hJinv : Specs.FourierAN06.Scales.Lifting.IsHomogeneousLift (-s)
      J.symm.toContinuousLinearMap := homogeneousPotential_spec (-s)
  obtain ⟨⟨A, hA, hF⟩, ⟨B, hB, hG⟩⟩ := homogeneousTriebelLizorkinLifting d hd r s s p 2
    hp.le hpt htwo J hJ hJinv
  rw [sub_self] at hF hG
  obtain ⟨D, E, hD, hE, hR⟩ := homogeneousTriebelLizorkinCutoffEquivalence hd r (resolution d)
    0 p 2 hp.le hpt htwo
  obtain ⟨C, hC, hCbound⟩ := regular_two_sided hd hp hpt
  refine ⟨J, hJ, hJinv, C * D * A, B * E * C, by positivity, by positivity, ?_⟩
  intro Q
  change (_ ↔ ∃ f, lpClass p f = J Q) ∧
    (∀ f g, lpClass p f = J Q → lpClass p g = J Q → f = g) ∧
    ∀ f, lpClass p f = J Q → _
  let N := homogeneousTriebelLizorkinNorm r s p 2 Q
  let N₀ := homogeneousTriebelLizorkinNorm r 0 p 2 (J Q)
  let N₁ := homogeneousTriebelLizorkinNorm (resolution d) 0 p 2 (J Q)
  have hcompare (h : N < ∞) : N₁ ≤ ((D * A : ℝ≥0) : ℝ≥0∞) * N := by
    simpa only [ENNReal.coe_mul, mul_assoc] using
      ((hR (J Q)).1.trans (mul_le_mul_right (hF Q h) (D : ℝ≥0∞)))
  have hregular (f : Lp ℂ p (volume : Measure (Euclidean d))) (hf : lpClass p f = J Q) :
      N ≤ ((B * E * C : ℝ≥0) : ℝ≥0∞) * ‖f‖ₑ := by
    have h₁ : N₁ ≤ (C : ℝ≥0∞) * ‖f‖ₑ := by
      dsimp only [N₁]
      rw [← hf]
      exact (hCbound f).2
    have h₀ : N₀ ≤ (E : ℝ≥0∞) * ((C : ℝ≥0∞) * ‖f‖ₑ) :=
      (hR (J Q)).2.trans (mul_le_mul_right h₁ _)
    have hfin : N₀ < ∞ := h₀.trans_lt (by finiteness)
    have hb := hG (J Q) hfin
    rw [ContinuousLinearEquiv.symm_apply_apply] at hb
    simpa only [ENNReal.coe_mul, mul_assoc] using hb.trans (mul_le_mul_right h₀ _)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    exact toLp_representative hd hp hpt (J Q) ((hcompare h).trans_lt (by finiteness))
  · rintro ⟨f, hf⟩
    exact (hregular f hf).trans_lt (by finiteness)
  · intro f g hf hg
    exact lpClass_injective hd hp hpt (hf.trans hg.symm)
  · intro f hf
    have hfin : N < ∞ := (hregular f hf).trans_lt (by finiteness)
    have h₁ : (C : ℝ≥0∞)⁻¹ * ‖f‖ₑ ≤ N₁ := by
      dsimp only [N₁]
      rw [← hf]
      exact (hCbound f).1
    have hCn : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hC.ne'
    have hcancel : (C : ℝ≥0∞) * ((C : ℝ≥0∞)⁻¹ * ‖f‖ₑ) = ‖f‖ₑ := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hCn ENNReal.coe_ne_top, one_mul]
    refine ⟨?_, hregular f hf⟩
    calc
      ‖f‖ₑ = (C : ℝ≥0∞) * ((C : ℝ≥0∞)⁻¹ * ‖f‖ₑ) := hcancel.symm
      _ ≤ (C : ℝ≥0∞) * (((D * A : ℝ≥0) : ℝ≥0∞) * N) :=
        mul_le_mul_right (h₁.trans (hcompare hfin)) (C : ℝ≥0∞)
      _ = _ := by simp only [ENNReal.coe_mul, mul_assoc]; rfl

end

end FourierAN06.Scales.HomogeneousSobolevSquare

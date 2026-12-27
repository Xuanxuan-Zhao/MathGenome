import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BandBounds
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_01
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.Lifting
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Young
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology SchwartzMap
open Specs.AN06.Fourier
open Specs.FourierAN06.Scales hiding monomial
open Specs.JointAnalysis.AN11.BandBounds
open AN06.Fourier.Tempered (schwartzMultiply_apply)
open FourierAN06.Scales (blockFun_temperate regularFunction_blockFun frequencyTest_apply)
open FourierAN06.Scales.Lifting
open private symbolKernel symbolKernel_dilate frequencyTest_fourier fourier_multiplier_test
  blockFun_regularFunction ballCutoff_exists annularCutoff_exists from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.Lifting
open FourierAN06.Scales.MixedKernelBounds
open private scaledKernel_L1 from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MixedKernelBounds

namespace JointAnalysis.AN11.BandBounds
variable {d r : ℕ}

private theorem growth (w : Fin r → Fin d) : (monomial w).HasTemperateGrowth := by
  unfold monomial
  generalize (Finset.univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((Function.HasTemperateGrowth.const (2 * (Real.pi : ℂ) * Complex.I)).mul
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (w i))).hasTemperateGrowth).mul ih

private theorem scale (w : Fin r → Fin d) (t : ℝ) (ξ : Euclidean d) :
    monomial w (t • ξ) = (t : ℂ)^r * monomial w ξ := by
  simp only [monomial, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  simp_rw [mul_left_comm (2 * (Real.pi : ℂ) * Complex.I) (t : ℂ), Finset.prod_mul_distrib]
  simp

private def denom (r : ℕ) (ξ : Euclidean d) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I)^2 * (‖ξ‖^2 : ℝ))^r

private theorem squares (ξ : Euclidean d) :
    ∑ w : Fin r → Fin d, monomial w ξ * monomial w ξ = denom r ξ := by
  unfold monomial denom
  simp_rw [← Finset.prod_mul_distrib, ← sq, mul_pow (2 * (Real.pi : ℂ) * Complex.I) _ 2]
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => Fin d)
    (fun _ i => (2 * (Real.pi : ℂ) * Complex.I)^2 * (ξ i : ℂ)^2)]
  simp [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]

private theorem denom_ne (h : ξ ≠ (0 : Euclidean d)) (r : ℕ) : denom r ξ ≠ 0 := by
  unfold denom
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero)) (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr h))))

private def inverseSymbol (b : CompactSymbol d) (hb : ∀ᶠ x in 𝓝 0, b x = 0)
    (w : Fin r → Fin d) : CompactSymbol d where
  toFun x := b x * (monomial w x / denom r x)
  compactSupport := b.compactSupport.mul_right
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hb] with y hy
      rw [hy, zero_mul]
    have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (denom (d := d) r) := by
      unfold denom
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.norm_sq (𝕜 := ℝ)))).pow _
    simp only [div_eq_mul_inv]
    exact b.smooth.contDiffAt.mul ((growth w).1.contDiffAt.mul (hs.contDiffAt.inv (denom_ne hx r)))

private theorem uniform {ι : Type} [Fintype ι] (K : ι → CompactSymbol d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i (l : ℕ),
      eLpNorm (cutoffKernel ((K i).dyadicDilate l)) 1 volume ≤ C := by
  classical
  let B (i : ι) := ENNReal.ofReal (∫ x, ‖symbolKernel (K i) x‖ ∂volume)
  refine ⟨∑ i, B i, ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top, fun i l => ?_⟩
  change eLpNorm (symbolKernel ((K i).dyadicDilate l)) 1 volume ≤ _
  rw [show ⇑(symbolKernel ((K i).dyadicDilate l)) = _ from symbolKernel_dilate (K i) l,
    scaledKernel_L1]
  exact Finset.single_le_sum (f := B) (fun _ _ => bot_le) (Finset.mem_univ i)

private theorem inv_id (b : CompactSymbol d) (hb : ∀ᶠ x in 𝓝 0, b x = 0)
    (ξ : Euclidean d) :
    ∑ w : Fin r → Fin d, monomial w ξ * inverseSymbol b hb w ξ = b ξ := by
  by_cases h : ξ = 0
  · subst ξ
    simp [inverseSymbol, hb.self_of_nhds]
  calc
    _ = b ξ * ((∑ w : Fin r → Fin d, monomial w ξ * monomial w ξ) / denom r ξ) := by
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      simp only [inverseSymbol]
      ring
    _ = _ := by rw [squares, div_self (denom_ne h r), mul_one]

private theorem reproduce (b : CompactSymbol d) (hb : ∀ᶠ x in 𝓝 0, b x = 0)
    (l : ℕ) (T : Tempered.Distribution d) :
    blockFun (b.dyadicDilate l) T =
      ∑ w : Fin r → Fin d, (((2:ℝ)^l)⁻¹ ^ r) •
        blockFun ((inverseSymbol b hb w).dyadicDilate l) (partialD w T) := by
  let c := ((2:ℝ)^l)⁻¹ ^ r
  funext x
  let v (w : Fin r → Fin d) := frequencyTest ((inverseSymbol b hb w).dyadicDilate l) x
  have he : frequencyTest (b.dyadicDilate l) x =
      ∑ w, (c : ℂ) • SchwartzMap.smulLeftCLM ℂ (monomial w) (v w) := by
    ext ξ
    rw [sum_apply, frequencyTest_apply]
    let η := ((2:ℝ)^l)⁻¹ • ξ
    have hd (a : CompactSymbol d) : a.dyadicDilate l ξ = a η := by
      simp [CompactSymbol.dyadicDilate, η]
    rw [hd, ← inv_id (r := r) b hb η, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [smul_apply, schwartzMultiply_apply (growth w), smul_eq_mul]
    unfold v
    rw [frequencyTest_apply, hd]
    unfold η c
    rw [scale, Complex.ofReal_pow]
    ring
  rw [Finset.sum_apply]
  change Tempered.fourier d T (frequencyTest _ x) = _
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_smul]
  change _ = (c : ℂ) * Tempered.fourier d (Tempered.multiplier (monomial w) T) (v w)
  rw [fourier_multiplier_test]
  rfl

theorem annular : annularType := by
  intro d a r
  have hb : ∀ᶠ x in 𝓝 0, a.toCompactSymbol x = 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro h
    have he := (a.support_subset h).1
    rw [norm_zero] at he
    exact a.innerRadius_pos.not_ge he
  let K := fun w : Fin r → Fin d => inverseSymbol a.toCompactSymbol hb w
  obtain ⟨C, hC, hK⟩ := uniform K
  refine ⟨K, C, hC, fun l _ => ⟨fun w => ?_, reproduce _ hb l⟩⟩
  rw [mul_comm]
  exact mul_le_mul_left (hK w l) _

theorem partial_block (w : Fin r → Fin d) (a : CompactSymbol d) (T : Tempered.Distribution d) :
    partialD w (block a T) = block a (partialD w T) := by
  apply (Tempered.fourier d).injective
  ext v
  unfold partialD block
  simp only [fourier_multiplier_test]
  congr 1
  ext ξ
  simp only [schwartzMultiply_apply (growth w),
    schwartzMultiply_apply (a.compactSupport.hasTemperateGrowth a.smooth)]
  ring

private theorem reproduce_block (a b : CompactSymbol d)
    (hb : ∀ ξ, a ξ ≠ 0 → b ξ = 1) (T : Tempered.Distribution d) :
    blockFun b (block a T) = blockFun a T := by
  funext x
  unfold blockFun block
  rw [fourier_multiplier_test]
  congr 1
  ext ξ
  rw [schwartzMultiply_apply (a.compactSupport.hasTemperateGrowth a.smooth),
    frequencyTest_apply, frequencyTest_apply]
  by_cases h : a ξ = 0
  · simp [h]
  rw [hb ξ h, mul_one, mul_comm]

private theorem young_block (hd : 0 < d) (b a : CompactSymbol d)
    (T : Tempered.Distribution d) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (C : ℝ≥0∞) (hc : C ≠ 0) (hk : eLpNorm (cutoffKernel b) 1 volume ≤ C) :
    eLpNorm (blockFun b (block a T)) p volume ≤ C * eLpNorm (blockFun a T) p volume := by
  by_cases h : eLpNorm (blockFun a T) p volume = ∞
  · rw [h, ENNReal.mul_top hc]
    exact le_top
  have hm : MemLp (blockFun a T) p volume :=
    lt_top_iff_ne_top.mpr h
  have e : blockFun b (block a T) = Specs.AN06.Convolution.convolution (symbolKernel b) (blockFun a T) := by
    rw [← regularFunction_blockFun a T (blockFun_temperate a T)]
    exact blockFun_regularFunction b (blockFun_temperate a T)
  rw [e]
  exact (AN06.Convolution.young hd 1 p p le_rfl hp hp (by simp) _ _
    ((symbolKernel b).memLp 1) hm).2.2.trans (mul_le_mul_left hk _)

theorem reverse : reverseType := by
  intro d a r
  by_cases hd : d = 0
  · subst d
    refine ⟨1, by simp, fun l _ T p hp => ?_⟩
    have hz : blockFun (a.toCompactSymbol.dyadicDilate l) T = 0 := by
      funext x
      have h : frequencyTest (a.toCompactSymbol.dyadicDilate l) x = 0 := by
        ext ξ
        rw [frequencyTest_apply]
        apply mul_eq_zero_of_right
        change a.toCompactSymbol _ = 0
        by_contra hn
        have he := (a.support_subset (subset_tsupport _ hn)).1
        simp only [Subsingleton.elim (α := Euclidean 0) _ 0, norm_zero] at he
        exact a.innerRadius_pos.not_ge he
      unfold blockFun
      rw [h, map_zero]
      rfl
    rw [hz, eLpNorm_zero]
    exact bot_le
  obtain ⟨b, he, hz⟩ := annularCutoff_exists a
  have hb : ∀ᶠ x in 𝓝 0, b x = 0 := by
    have hn : ∀ᶠ x : Euclidean d in 𝓝 0, ‖x‖ < a.innerRadius / 2 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const
        (by simpa using half_pos a.innerRadius_pos)
    exact hn.mono fun x hx => hz x hx.le
  let K := fun w : Fin r → Fin d => inverseSymbol b hb w
  obtain ⟨C,hC,hK⟩ := uniform K
  refine ⟨C+1, ENNReal.add_ne_top.mpr ⟨hC, by simp⟩, fun l _ T p hp => ?_⟩
  let A := a.toCompactSymbol.dyadicDilate l
  have hA : ∀ ξ, A ξ ≠ 0 → CompactSymbol.dyadicDilate b l ξ = 1 :=
    fun _ hn => he _ (subset_tsupport _ hn)
  have h := reproduce (r := r) b hb l (block A T)
  rw [reproduce_block A _ hA] at h
  rw [h, Finset.mul_sum]
  refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [partial_block, eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity),
    mul_comm (C+1), mul_assoc]
  exact mul_le_mul_right (young_block (Nat.pos_of_ne_zero hd) _ A _ p hp (C+1)
    (by simp) ((hK w l).trans le_self_add)) _

theorem blockFun_lp (b : CompactSymbol d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Lp ℂ p (volume : Measure (Euclidean d))) :
    blockFun b (Tempered.regularLp g) =
      Specs.AN06.Convolution.convolution (cutoffKernel b) g := by
  funext x
  change Tempered.fourier d (Tempered.regularLp g) (frequencyTest b x) =
    ∫ y, symbolKernel b y * g (x - y) ∂volume
  rw [AN06.Fourier.Tempered.fourier_apply, AN06.Fourier.Tempered.regularLp_apply]
  have h (y : Euclidean d) : schwartzFourier d (frequencyTest b x) y = symbolKernel b (x-y) :=
    frequencyTest_fourier b x y
  simp_rw [h]
  simpa only [Function.comp_apply, sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y => symbolKernel b (x-y) * g y) volume x).symm

private def direct (b : CompactSymbol d) (w : Fin r → Fin d) : CompactSymbol d where
  toFun x := b x * monomial w x
  smooth := b.smooth.mul (growth w).1
  compactSupport := b.compactSupport.mul_right

private theorem localize (R : ℝ) (l : ℕ) (w : Fin r → Fin d)
    (b : CompactSymbol d) (hb : ∀ x, ‖x‖ ≤ R+1 → b x = 1)
    (T : Tempered.Distribution d) (ht : FrequencySupported T {ξ | ‖ξ‖ ≤ R * 2^l}) :
    partialD w T = ((((2:ℝ)^l)^r : ℝ) : ℂ) • block ((direct b w).dyadicDilate l) T := by
  let A := (direct b w).dyadicDilate l
  let t := (2:ℝ)^l
  have ht' : 0 < t := by unfold t; positivity
  apply (Tempered.fourier d).injective
  rw [map_smul]
  ext v
  change Tempered.fourier d (Tempered.multiplier (monomial w) T) v =
    ((t^r : ℝ) : ℂ) • Tempered.fourier d (Tempered.multiplier A T) v
  rw [fourier_multiplier_test, fourier_multiplier_test, ← map_smul,
    ← sub_eq_zero, ← map_sub]
  apply ht
  apply Set.disjoint_left.mpr
  intro ξ hξ h
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hξ
  have hn : ∀ᶠ y in 𝓝 ξ, ‖y‖ < (R+1)*t :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const
      (lt_of_le_of_lt (show ‖ξ‖ ≤ R*t from h) (by nlinarith))
  filter_upwards [hn] with y hy
  have he : b (t⁻¹ • y) = 1 := by
    apply hb
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht'), inv_mul_le_iff₀ ht', mul_comm]
    exact hy.le
  have ha : A y = b (t⁻¹ • y) * monomial w (t⁻¹ • y) := by
    simp [A, t, CompactSymbol.dyadicDilate, direct]
  rw [sub_apply, smul_apply, schwartzMultiply_apply (growth w),
    schwartzMultiply_apply (A.compactSupport.hasTemperateGrowth A.smooth), ha, he, scale]
  simp only [Pi.zero_apply, smul_eq_mul, Complex.ofReal_pow, Complex.ofReal_inv, one_mul]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'.ne'
  rw [inv_pow]
  field_simp
  simp

theorem bernstein : bernsteinType := by
  intro d r R hR
  by_cases hd : d = 0
  · subst d
    refine ⟨1, by simp, fun l w p _ g _ => ?_⟩
    have hr : r = 0 := by
      by_contra hn
      exact Fin.elim0 (w ⟨0, Nat.pos_of_ne_zero hn⟩)
    subst r
    refine ⟨g, ?_, by simp⟩
    apply (Tempered.fourier 0).injective
    ext v
    unfold partialD
    rw [fourier_multiplier_test]
    congr 1
    ext ξ
    rw [schwartzMultiply_apply (growth w)]
    simp [monomial]
  obtain ⟨b,hb⟩ := ballCutoff_exists (d := d) (R+1) (by positivity)
  obtain ⟨C,hC,hK⟩ := uniform (fun w : Fin r → Fin d => direct b w)
  refine ⟨C, hC, fun l w p hp g ht => ?_⟩
  let A := (direct b w).dyadicDilate l
  let T := Tempered.regularLp g
  let c := ((2:ℝ)^l)^r
  have hy := AN06.Convolution.young (Nat.pos_of_ne_zero hd) 1 p p le_rfl hp.out hp.out
    (by simp) _ _ ((cutoffKernel A).memLp 1) (Lp.memLp g)
  have hm : MemLp (blockFun A T) p volume := by
    unfold T
    rw [blockFun_lp]
    exact hy.2.1
  let f := hm.toLp (blockFun A T)
  have hf : Tempered.regularLp f = block A T := by
    rw [← regularFunction_blockFun A T (blockFun_temperate A T)]
    ext v
    rw [AN06.Fourier.Tempered.regularLp_apply, AN06.Fourier.Tempered.regularFunction_apply]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx => congrArg (v x * ·) hx)
  refine ⟨(c : ℂ) • f, ?_, ?_⟩
  · rw [map_smul, hf, localize R l w b hb _ ht]
  rw [eLpNorm_congr_ae (Lp.coeFn_smul (c : ℂ) f), eLpNorm_const_smul,
    ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold c; positivity), eLpNorm_congr_ae hm.coeFn_toLp,
    mul_comm C, mul_assoc]
  unfold T
  rw [blockFun_lp]
  exact mul_le_mul_right (hy.2.2.trans (mul_le_mul_left (hK w l) _)) _

theorem partial_zero (w : Fin 0 → Fin d) (T : Tempered.Distribution d) :
    partialD w T = T := by
  apply (Tempered.fourier d).injective
  ext v
  unfold partialD
  rw [fourier_multiplier_test]
  congr 1
  ext ξ
  rw [schwartzMultiply_apply (growth w)]
  simp [monomial]

theorem partial_succ (w : Fin (r+1) → Fin d) (T : Tempered.Distribution d) :
    partialD w T = LineDeriv.lineDerivOp (EuclideanSpace.single (w 0) (1 : ℝ))
      (partialD (fun i : Fin r => w i.succ) T) := by
  let v := fun i : Fin r => w i.succ
  let e := EuclideanSpace.single (w 0) (1 : ℝ)
  let q : Euclidean d → ℂ := fun x => ↑(inner ℝ x e)
  let c := 2 * (Real.pi : ℂ) * Complex.I
  have hq : q.HasTemperateGrowth := by
    have h : q = ⇑(Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (w 0))) := by
      funext x
      simp [q, e, EuclideanSpace.inner_single_right]
    rw [h]
    exact ContinuousLinearMap.hasTemperateGrowth _
  have he : monomial w = c • (monomial v * q) := by
    funext x
    simp [monomial, Fin.prod_univ_succ, v, q, e, EuclideanSpace.inner_single_right, c]
    ring
  rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM]
  unfold partialD Tempered.multiplier
  rw [he, TemperedDistribution.fourierMultiplierCLM_smul ((growth v).mul hq),
    smul_apply, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (growth v) hq]

/-- The distributional convolution at x pairs T against y ↦ K(x-y). -/
theorem convolution_test (a : CompactSymbol d) (x : Euclidean d) :
    ∃ v : Schwartz d, (∀ y, v y = cutoffKernel a (x-y)) ∧
      ∀ T : Tempered.Distribution d, blockFun a T x = T v :=
  ⟨schwartzFourier d (frequencyTest a x), frequencyTest_fourier a x, fun _ => rfl⟩

end JointAnalysis.AN11.BandBounds

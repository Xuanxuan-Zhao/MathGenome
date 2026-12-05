import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.BonyDecomposition
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Paraproducts.BonyLowHigh
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Paraproducts.BonyResonance
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.ApproximateRecovery
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.ScaledRecovery
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Order.Filter.AtTopBot.Finset

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace FourierAN06.Paraproducts

open AN06.Fourier AN06.FunctionSpaces
open AN06.Convolution (scaledKernel)
open Specs.FourierAN06.Paraproducts (ComplexLp lowHighTerm)
open Specs.AN06.Paraproducts (ResonantPair resonantTerm)
open P102.U2.CZLpData (Exponent)

noncomputable section

variable {d : ℕ}

open private lowOperator lowOperator_ae lowSum_convolution
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Paraproducts.BonyLowHigh
open private dyadicKernel_fourier
  from MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.SmoothPieces
open private scaledKernel_integral
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.ScaledRecovery

private theorem scaledKernel_integrable_of_integrable {𝕜 : Type} [RCLike 𝕜]
    {k : Euclidean d → 𝕜}
    (hk : Integrable k volume) {ε : ℝ} (hε : 0 < ε) :
    Integrable (scaledKernel k ε) volume :=
  (hk.comp_smul (inv_ne_zero hε.ne')).smul ((ε ^ d)⁻¹ : ℝ)

private theorem norm_scaledKernel (k : Euclidean d → ℂ) {ε : ℝ} (hε : 0 < ε)
    (y : Euclidean d) :
    ‖scaledKernel k ε y‖ = scaledKernel (fun z => ‖k z‖) ε y := by
  change ‖((ε ^ d)⁻¹ : ℝ) • k (ε⁻¹ • y)‖ = (ε ^ d)⁻¹ * ‖k (ε⁻¹ • y)‖
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

private theorem scaledSchwartz_approximateIdentity (K : Schwartz d)
    (hK : (∫ y, K y ∂volume) = 1) :
    AN06.Convolution.IsApproximateIdentity (scaledKernel (K : Euclidean d → ℂ)) := by
  have hnorm (ε : ℝ) (hε : 0 < ε) :
      (∫ y, ‖scaledKernel (K : Euclidean d → ℂ) ε y‖ ∂volume) = ∫ y, ‖K y‖ ∂volume := by
    simp_rw [norm_scaledKernel _ hε]
    exact scaledKernel_integral hε
  refine ⟨fun ε hε => scaledKernel_integrable_of_integrable K.integrable hε,
    fun ε hε => (scaledKernel_integral hε).trans hK,
    ⟨∫ y, ‖K y‖ ∂volume, integral_nonneg (fun _ => norm_nonneg _),
      fun ε hε => (hnorm ε hε).le⟩, ?_⟩
  -- The absolute mass outside radius δ is bounded by the first moment divided by δ.
  intro δ hδ
  let M : ℝ := ∫ y, ‖y‖ * ‖K y‖ ∂volume
  have hM : Integrable (fun y => ‖y‖ * ‖K y‖) volume := by
    simpa only [pow_one] using K.integrable_pow_mul volume 1
  let B (ε : ℝ) := ∫ y in {y : Euclidean d | δ < ‖y‖},
    ‖scaledKernel (K : Euclidean d → ℂ) ε y‖ ∂volume
  change Tendsto B (𝓝[>] 0) (𝓝 0)
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, B ε ≤ ε / δ * M := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    let A : Set (Euclidean d) := {y | δ < ‖y‖}
    have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_norm.measurable
    let L : Euclidean d → ℝ := fun y => ‖y‖ * ‖K y‖
    have hscaled : Integrable (scaledKernel L ε) volume :=
      scaledKernel_integrable_of_integrable hM hε
    have hpoint (y : Euclidean d) :
        ‖y‖ * ‖scaledKernel (K : Euclidean d → ℂ) ε y‖ = ε * scaledKernel L ε y := by
      rw [norm_scaledKernel _ hε]
      change ‖y‖ * ((ε ^ d)⁻¹ * ‖K (ε⁻¹ • y)‖) =
        ε * ((ε ^ d)⁻¹ * (‖ε⁻¹ • y‖ * ‖K (ε⁻¹ • y)‖))
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le]
      calc
        _ = (ε * ε⁻¹) * (‖y‖ * ((ε ^ d)⁻¹ * ‖K (ε⁻¹ • y)‖)) := by
          rw [mul_inv_cancel₀ hε.ne', one_mul]
        _ = _ := by ring
    calc
      B ε ≤ ∫ y in A, (ε / δ) * scaledKernel L ε y ∂volume := by
        refine setIntegral_mono_on
          (scaledKernel_integrable_of_integrable K.integrable hε).norm.integrableOn
          (hscaled.const_mul _).integrableOn hA ?_
        intro y hy
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ, ← hpoint]
        rw [mul_comm _ δ]
        exact mul_le_mul_of_nonneg_right (le_of_lt hy) (norm_nonneg _)
      _ ≤ ∫ y, (ε / δ) * scaledKernel L ε y ∂volume := by
        refine setIntegral_le_integral (hscaled.const_mul _) ?_
        exact ae_of_all _ fun y => by
          change 0 ≤ (ε / δ) * ((ε ^ d)⁻¹ * (‖ε⁻¹ • y‖ * ‖K (ε⁻¹ • y)‖))
          positivity
      _ = ε / δ * M := by rw [integral_const_mul, scaledKernel_integral hε]
  have ht : Tendsto (fun ε : ℝ => ε / δ * M) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => ε / δ * M) :=
      (continuous_id.div_const δ).mul_const M
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht
    (Eventually.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _)) hb

private theorem tendsto_lowOperator (hd : 1 ≤ d) (χ : DyadicCutoff d) (p : Exponent)
    (f : ComplexLp d p.val) :
    Tendsto (fun N => lowOperator hd χ N f) atTop (𝓝 f) := by
  let K := dyadicKernel χ 0
  have hmass : (∫ y, K y ∂volume) = 1 := by
    have h := congrArg (fun G : Schwartz d => G 0) (dyadicKernel_fourier χ 0)
    simpa only [K, schwartzFourier_apply, integralFourier_apply, dot, Specs.AN06.Fourier.dot,
      inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      dyadicSymbolSchwartz_apply, dyadicSymbol_zero, χ.eq_one 0 (by simp), Complex.ofReal_one] using h
  have hrec := (AN06.Convolution.approximateRecoveryLp hd
    (scaledSchwartz_approximateIdentity K hmass) p.one_lt.le p.lt_top.ne (Lp.memLp f)).2
  let ε (N : ℕ) : ℝ := ((2 : ℝ) ^ N)⁻¹
  have hε : Tendsto ε atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun N => ?_⟩
    · exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
    · change 0 < ε N
      dsimp [ε]
      positivity
  rw [tendsto_iff_edist_tendsto_0]
  convert hrec.comp hε using 1
  funext N
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [lowOperator_ae hd χ N f] with x hx
  change lowOperator hd χ N f x - f x =
    AN06.Convolution.convolution (scaledKernel (K : Euclidean d → ℂ) (ε N)) f x - f x
  rw [hx, lowSum_convolution χ N f x]
  congr 1
  exact (P102.U2.ApproximateIdentities.convolution_swap volume (scaledKernel (K : Euclidean d → ℂ) (ε N))
    (f : Euclidean d → ℂ) x)

private def squareIndices (N : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range N ×ˢ Finset.range N

private def resonantIndices (N : ℕ) : Finset ResonantPair :=
  (squareIndices N).preimage (fun jk : ResonantPair => jk.1) Subtype.val_injective.injOn

private theorem tendsto_resonantIndices : Tendsto resonantIndices atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro N M hNM jk hjk
    simp only [resonantIndices, Finset.mem_preimage, squareIndices, Finset.mem_product,
      Finset.mem_range] at hjk ⊢
    exact ⟨hjk.1.trans_le hNM, hjk.2.trans_le hNM⟩
  · intro jk
    refine ⟨max jk.1.1 jk.1.2 + 1, ?_⟩
    simp only [resonantIndices, Finset.mem_preimage, squareIndices, Finset.mem_product,
      Finset.mem_range]
    omega

-- Reindex the separated pairs by the high index minus four and the low index.
private theorem sum_separated (a b : ℕ → ℂ) (N : ℕ) :
    (∑ jk ∈ (squareIndices N).filter (fun jk => jk.1 + 4 ≤ jk.2), a jk.1 * b jk.2) =
      ∑ n ∈ Finset.range (N - 4), (∑ j ∈ Finset.range (n + 1), a j) * b (n + 4) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun jk => ⟨jk.2 - 4, jk.1⟩) (fun nj => (nj.2, nj.1 + 4))
    ?_ ?_ ?_ ?_ ?_
  · intro jk hjk
    simp only [Finset.mem_filter, squareIndices, Finset.mem_product, Finset.mem_range] at hjk
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro nj hnj
    simp only [Finset.mem_sigma, Finset.mem_range] at hnj
    simp only [Finset.mem_filter, squareIndices, Finset.mem_product, Finset.mem_range]
    omega
  · intro jk hjk
    have h := (Finset.mem_filter.mp hjk).2
    exact Prod.ext rfl (by dsimp; omega)
  · intro nj _
    simp
  · intro jk hjk
    have h := (Finset.mem_filter.mp hjk).2
    have he : jk.2 - 4 + 4 = jk.2 := by omega
    simp only [he]

private theorem finite_product_split (a b : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, a j) * (∑ k ∈ Finset.range N, b k) =
      (∑ n ∈ Finset.range (N - 4), (∑ j ∈ Finset.range (n + 1), a j) * b (n + 4)) +
      (∑ n ∈ Finset.range (N - 4), (∑ k ∈ Finset.range (n + 1), b k) * a (n + 4)) +
      ∑ jk ∈ resonantIndices N, a jk.1.1 * b jk.1.2 := by
  let P (jk : ℕ × ℕ) := jk.1 + 4 ≤ jk.2
  let Q (jk : ℕ × ℕ) := jk.2 + 4 ≤ jk.1
  let F (jk : ℕ × ℕ) := a jk.1 * b jk.2
  have hprod : (∑ j ∈ Finset.range N, a j) * (∑ k ∈ Finset.range N, b k) =
      ∑ jk ∈ squareIndices N, F jk := by
    rw [squareIndices, Finset.sum_mul, Finset.sum_product]
    simp only [Finset.mul_sum, F]
  have hleft := sum_separated a b N
  have hright : (∑ jk ∈ (squareIndices N).filter Q, F jk) =
      ∑ n ∈ Finset.range (N - 4), (∑ k ∈ Finset.range (n + 1), b k) * a (n + 4) := by
    rw [← sum_separated b a N]
    refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
    · intro jk
      simp only [squareIndices, Finset.mem_filter, Finset.mem_product, Equiv.prodComm_apply,
        Prod.fst_swap, Prod.snd_swap, Q]
      tauto
    · intro jk _
      exact mul_comm _ _
  have hfilter : ((squareIndices N).filter (fun jk => ¬ P jk)).filter Q =
      (squareIndices N).filter Q := by
    ext jk
    simp only [Finset.mem_filter]
    have h : Q jk → ¬ P jk := by dsimp [P, Q]; omega
    tauto
  let remaining := ((squareIndices N).filter (fun jk => ¬ P jk)).filter (fun jk => ¬ Q jk)
  have hmem (jk : ℕ × ℕ) : jk ∈ remaining ↔
      jk ∈ squareIndices N ∧ (jk.1 < jk.2 + 4 ∧ jk.2 < jk.1 + 4) := by
    simp only [remaining, Finset.mem_filter, P, Q, not_le]
    tauto
  have hres : (∑ jk ∈ resonantIndices N, F jk.1) = ∑ jk ∈ remaining, F jk := by
    refine Finset.sum_nbij (fun jk : ResonantPair => jk.1) ?_
      Subtype.val_injective.injOn ?_ (fun _ _ => rfl)
    · intro jk hjk
      exact (hmem jk.1).2 ⟨Finset.mem_preimage.mp hjk, jk.2⟩
    · intro jk hjk
      obtain ⟨hN, hj⟩ := (hmem jk).1 hjk
      exact ⟨⟨jk, hj⟩, Finset.mem_preimage.mpr hN, rfl⟩
  calc
    _ = (∑ jk ∈ (squareIndices N).filter P, F jk) +
        ∑ jk ∈ (squareIndices N).filter (fun jk => ¬ P jk), F jk :=
      hprod.trans (Finset.sum_filter_add_sum_filter_not _ P F).symm
    _ = _ := by
      rw [← Finset.sum_filter_add_sum_filter_not
        ((squareIndices N).filter (fun jk => ¬ P jk)) Q F, hfilter]
      change (∑ jk ∈ (squareIndices N).filter (fun jk => jk.1 + 4 ≤ jk.2),
          a jk.1 * b jk.2) +
        ((∑ jk ∈ (squareIndices N).filter Q, F jk) + ∑ jk ∈ remaining, F jk) = _
      rw [hleft, hright, ← hres, ← add_assoc]

private theorem coe_sum_ae {ι : Type*} {r : ℝ≥0∞} (terms : ι → ComplexLp d r)
    (a : ι → Euclidean d → ℂ) (ha : ∀ i, (terms i : Euclidean d → ℂ) =ᵐ[volume] a i)
    (s : Finset ι) :
    (↑(∑ i ∈ s, terms i) : Euclidean d → ℂ) =ᵐ[volume] fun x => ∑ i ∈ s, a i x := by
  refine (Lp.coeFn_fun_finsetSum s terms).trans ?_
  filter_upwards [s.eventually_all.mpr (fun i _ => ha i)] with x hx
  exact Finset.sum_congr rfl hx

private abbrev cmul := ContinuousLinearMap.mul ℂ ℂ

private theorem partial_product_eq (hd : 1 ≤ d) (χ : DyadicCutoff d) {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderTriple q r]
    (f : ComplexLp d p) (g : ComplexLp d q)
    (lowHigh highLow : ℕ → ComplexLp d r) (resonance : ResonantPair → ComplexLp d r)
    (hLH : ∀ n, (lowHigh n : Euclidean d → ℂ) =ᵐ[volume] lowHighTerm χ f g n)
    (hHL : ∀ n, (highLow n : Euclidean d → ℂ) =ᵐ[volume] lowHighTerm χ g f n)
    (hR : ∀ jk, (resonance jk : Euclidean d → ℂ) =ᵐ[volume]
      resonantTerm χ (Tempered.regularLp f) (Tempered.regularLp g) jk) (N : ℕ) :
    cmul.holder r (lowOperator hd χ N f) (lowOperator hd χ N g) =
      (∑ n ∈ Finset.range (N + 1 - 4), lowHigh n) +
      (∑ n ∈ Finset.range (N + 1 - 4), highLow n) +
      ∑ jk ∈ resonantIndices (N + 1), resonance jk := by
  let L := ∑ n ∈ Finset.range (N + 1 - 4), lowHigh n
  let H := ∑ n ∈ Finset.range (N + 1 - 4), highLow n
  let R := ∑ jk ∈ resonantIndices (N + 1), resonance jk
  change cmul.holder r _ _ = L + H + R
  apply Lp.ext
  filter_upwards [cmul.coeFn_holder (r := r) (lowOperator hd χ N f) (lowOperator hd χ N g),
    lowOperator_ae hd χ N f, lowOperator_ae hd χ N g, Lp.coeFn_add L H, Lp.coeFn_add (L + H) R,
    coe_sum_ae lowHigh _ hLH (Finset.range (N + 1 - 4)),
    coe_sum_ae highLow _ hHL (Finset.range (N + 1 - 4)),
    coe_sum_ae resonance _ hR (resonantIndices (N + 1))] with x hp hf hg hLHadd hAdd hL hH hRes
  rw [hp, hAdd]
  change lowOperator hd χ N f x * lowOperator hd χ N g x = (L + H) x + R x
  rw [hf, hg, show (L + H) x = L x + H x from hLHadd, hL, hH, hRes]
  exact finite_product_split
    (fun j => dyadicPieceFun χ j (Tempered.regularLp f) x)
    (fun k => dyadicPieceFun χ k (Tempered.regularLp g) x) (N + 1)

private theorem tendsto_holder {p q r : ℝ≥0∞} [p.HolderTriple q r]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {fN : ℕ → ComplexLp d p} {gN : ℕ → ComplexLp d q}
    {f : ComplexLp d p} {g : ComplexLp d q}
    (hf : Tendsto fN atTop (𝓝 f)) (hg : Tendsto gN atTop (𝓝 g)) :
    Tendsto (fun N => cmul.holder r (fN N) (gN N)) atTop (𝓝 (cmul.holder r f g)) := by
  let B := cmul.holderL (volume : Measure (Euclidean d)) p q r
  have hc : Continuous (fun v : ComplexLp d p × ComplexLp d q =>
      cmul.holder r v.1 v.2) := B.continuous₂
  have ht := (hc.tendsto (f, g)).comp (hf.prodMk_nhds hg)
  change Tendsto (fun N => cmul.holder r (fN N) (gN N)) atTop
    (𝓝 (cmul.holder r f g)) at ht
  exact ht

set_option maxHeartbeats 600000 in
/-- Bony's inhomogeneous product decomposition in the full open Banach range. -/
theorem bonyDecomposition : Specs.FourierAN06.Paraproducts.bonyDecompositionType := by
  intro d hd χ p q r hrel
  let : p.val.HolderTriple q.val r.val := ⟨hrel⟩
  obtain ⟨C₁, h₁⟩ := bonyLowHigh d hd χ p.val q.val r.val
    p.one_lt p.lt_top q.one_lt q.lt_top r.one_lt r.lt_top hrel.symm
  obtain ⟨C₂, h₂⟩ := bonyLowHigh d hd χ q.val p.val r.val
    q.one_lt q.lt_top p.one_lt p.lt_top r.one_lt r.lt_top (by rw [add_comm]; exact hrel.symm)
  obtain ⟨C₃, _, h₃⟩ := AN06.Paraproducts.bonyResonance d hd χ p q r hrel
  let C := max C₁ (max C₂ C₃)
  refine ⟨C, fun f g => ?_⟩
  obtain ⟨lowHigh, u, hLH, hLsum, _, hU⟩ := h₁ f g
  obtain ⟨highLow, v, hHL, hHsum, _, hV⟩ := h₂ g f
  obtain ⟨_, resonance, w, hR, hRsum, _, hW⟩ := h₃ f g
  refine ⟨lowHigh, highLow, resonance, u, v, w, hLH, hHL, hR,
    hLsum, hHsum, hRsum, ?_, ?_, ?_, ?_⟩
  · have hprod : Tendsto (fun N => cmul.holder r.val (lowOperator hd χ N f) (lowOperator hd χ N g))
        atTop (𝓝 (cmul.holder r.val f g)) :=
      tendsto_holder (r := r.val) (tendsto_lowOperator hd χ p f) (tendsto_lowOperator hd χ q g)
    have hshift : Tendsto (fun N : ℕ => N + 1 - 4) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun n => ⟨n + 4, fun N hN => ?_⟩
      omega
    have hrect : Tendsto (fun N : ℕ => resonantIndices (N + 1)) atTop atTop :=
      tendsto_resonantIndices.comp (tendsto_add_atTop_nat 1)
    have hsum := ((hLsum.tendsto_sum_nat.comp hshift).add
      (hHsum.tendsto_sum_nat.comp hshift)).add (hRsum.comp hrect)
    have hid := tendsto_nhds_unique
      (hprod.congr (partial_product_eq hd χ f g lowHigh highLow resonance hLH hHL hR)) hsum
    rw [← hid]
    exact cmul.coeFn_holder (r := r.val) f g
  all_goals
    have bound {A : ℝ≥0} (hA : A ≤ C) :
        (A : ℝ) * ‖f‖ * ‖g‖ ≤ C * ‖f‖ * ‖g‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hA)
        (norm_nonneg f)) (norm_nonneg g)
  · exact hU.trans (bound (le_max_left _ _))
  · exact (hV.trans_eq (by ring)).trans (bound ((le_max_left C₂ C₃).trans (le_max_right _ _)))
  · have hW' : ‖w‖ ≤ (C₃ : ℝ) * ‖f‖ * ‖g‖ := by
      simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top) enorm_ne_top) hW
    exact hW'.trans (bound ((le_max_right C₂ C₃).trans (le_max_right _ _)))

end

end FourierAN06.Paraproducts

import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesovToDifference
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.JetBound
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatJets
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.GraphDensity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BandBounds
import MathGenome.Internal.FourierSobolev.P102.U4.MeyersSerrin
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.BanachScales
import Batteries.Tactic.OpenPrivate

noncomputable section
open P102.U4 P102.Trace MeasureTheory Filter
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open scoped ENNReal Topology
namespace JointAnalysis.AN11.JetEstimate
open Expected (jetBoundBoundaryLp)
variable {n M : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
open private FourierAN06.Scales.mixedELpNorm FourierAN06.Scales.mixedELpNorm_liminf_le
  FourierAN06.Scales.norm_dyadic_scalar from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.BanachScales

/-- Fatou for the dyadic norm under convergence against Schwartz tests. -/
theorem besov_fatou (r : InhomogeneousResolution n) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℕ → Tempered.Distribution n}
    {g : Tempered.Distribution n} (h : Tendsto f atTop (𝓝 g)) :
    inhomogeneousBesovNorm r s p p g ≤
      atTop.liminf (fun k => inhomogeneousBesovNorm r s p p (f k)) := by
  let w (j : ℕ) : ℂ := ((2 : ℝ) ^ (((j : ℤ) : ℝ) * s) : ℝ)
  let B (u : Tempered.Distribution n) (j : ℕ) :=
    w j • inhomogeneousBlockFun r j u
  have hm (u : Tempered.Distribution n) (j : ℕ) : Measurable (B u j) :=
    (((FourierAN06.Scales.blockFun_temperate (r.symbol j) u).1.continuous).const_mul
      (w j)).measurable
  have he (u : Tempered.Distribution n) : inhomogeneousBesovNorm r s p p u =
      FourierAN06.Scales.mixedELpNorm Measure.count volume p p (B u) := by
    unfold inhomogeneousBesovNorm besovExpression FourierAN06.Scales.mixedELpNorm B
    congr 1
    funext j
    rw [eLpNorm_const_smul, show ‖w j‖ₑ = dyadicWeight s ↑j from FourierAN06.Scales.norm_dyadic_scalar s _]
  simp_rw [he]
  have hp := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine FourierAN06.Scales.mixedELpNorm_liminf_le hp hp (fun k => hm (f k)) (hm g)
    (fun _ => Measurable.of_discrete) Measurable.of_discrete ?_
  intro j x
  exact ((PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp h)
    (schwartzFourier n (frequencyTest (r.symbol j) x))).const_mul (w j)

theorem test_density (hM : 1 ≤ M) (hp : p ≠ ∞)
    (u : Sobolev ℂ (halfSpace n) M p) :
    ∃ (φ : ℕ → WholeTests (n+1) ℂ) (v : ℕ → Sobolev ℂ (halfSpace n) M p),
      (∀ k, RepresentsSobolevOn (φ k) (v k)) ∧ Tendsto v atTop (𝓝 u) := by
  obtain ⟨φ, hφ⟩ := graphDensity _ (flatGraph n) M hM p hp u
  choose a ha using fun k => smoothTest_hasSobolevRepresentative M p (φ k)
  let v := fun k => sobolevRestrict (halfSpace n) (a k)
  have hv (k : ℕ) : RepresentsSobolevOn (φ k) (v k) := fun α =>
    (domainLpRestrict_ae (halfSpace n) _).trans (ae_restrict_of_ae (ha k α))
  refine ⟨φ, v, hv, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hd (α : SobolevIndex (n+1) M) :
      Tendsto (fun k => ‖sobolevDerivative (v k - u) α‖) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hφ α)
    rw [ENNReal.toReal_zero] at h
    apply h.congr'
    filter_upwards with k
    rw [Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    change _ =ᵐ[_] ⇑(sobolevDerivative (v k) α - sobolevDerivative u α)
    exact (EventuallyEq.sub (hv k α).symm EventuallyEq.rfl).trans (Lp.coeFn_sub _ _).symm
  simp_rw [sobolev_norm]
  simpa using tendsto_finsetSum Finset.univ (fun α _ => hd α)

theorem normal_zero (hM : 1 ≤ M) (u : Sobolev ℂ (halfSpace n) M p) :
    sobolevUnderlying (normalDerivative ⟨0, hM⟩ u) = sobolevUnderlying u := by
  rw [normalDerivative_underlying, ← sobolev_derivative_zero (halfSpace n) M p u]
  congr 1

theorem normal_tendsto (hM : 1 ≤ M) {v : ℕ → Sobolev ℂ (halfSpace n) M p}
    {u : Sobolev ℂ (halfSpace n) M p} (h : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun k => normalDerivative ⟨0, hM⟩ (v k)) atTop
      (𝓝 (normalDerivative ⟨0, hM⟩ u)) := by
  let D := fun w : Sobolev ℂ (halfSpace n) M p => normalDerivative ⟨0, hM⟩ w
  let i := fun α : SobolevIndex (n+1) 1 =>
    (⟨α.val, α.property.trans hM⟩ : SobolevIndex (n+1) M)
  have he (w : Sobolev ℂ (halfSpace n) M p) (α : SobolevIndex (n+1) 1) :
      sobolevDerivative (D w) α = sobolevDerivative w (i α) := by
    symm
    apply sobolev_derivative_unique
    rw [show sobolevUnderlying (D w) = _ from normal_zero hM w]
    exact sobolev_derivative_distribution _ _ _ w (i α)
  have hd (α : SobolevIndex (n+1) 1) :
      Tendsto (fun k => ‖sobolevDerivative (D (v k) - D u) α‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp h)
    change ‖sobolevDerivative (D (v k)) α - sobolevDerivative (D u) α‖ ≤ _
    rw [he, he]
    exact PiLp.norm_apply_le (v k - u).val (i α)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [sobolev_norm]
  simpa using tendsto_finsetSum Finset.univ (fun α _ => hd α)

theorem smooth_trace (hM : 1 ≤ M) (hp : p ≠ ∞)
    {T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p} (hT : IsFlatTrace T)
    {φ : WholeTests (n+1) ℂ} {v : Sobolev ℂ (halfSpace n) M p}
    (hv : RepresentsSobolevOn φ v) :
    (fun z => flatJet hp T hT ⟨0, hM⟩ v z) =ᵐ[volume] fun z => φ (point n z 0) := by
  obtain ⟨F, hF, he⟩ := hT (normalDerivative ⟨0, hM⟩ v)
  apply vertical_boundary_compatibility n ℂ p _ _ φ
    (show HasVerticalBoundaryValues (normalDerivative ⟨0, hM⟩ v)
      (T (normalDerivative ⟨0, hM⟩ v)) by
        rw [← he]
        exact slice_hasVerticalBoundaryValues hp hF) φ.continuous.continuousOn
  rw [normal_zero]
  simpa [zeroSobolevIndex, multiPartial, partialWord, sobolevUnderlying] using
    hv (zeroSobolevIndex (n+1) M)

/-- It suffices to bound classical restrictions of compactly supported tests.
The constant is preserved, including at p = 1. -/
theorem of_smooth (r : InhomogeneousResolution n) (s : ℝ) (hM : 1 ≤ M)
    (hp : p ≠ ∞) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hs : ∀ (φ : WholeTests (n+1) ℂ) (v : Sobolev ℂ (halfSpace n) M p),
      RepresentsSobolevOn φ v → ∀ g : BoundaryLp n ℂ p,
      (fun z => g z) =ᵐ[volume] (fun z => φ (point n z 0)) →
      inhomogeneousBesovNorm r s p p (Tempered.regularLp (jetBoundBoundaryLp g)) ≤
        C * ENNReal.ofReal ‖v‖)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    (u : Sobolev ℂ (halfSpace n) M p) :
    inhomogeneousBesovNorm r s p p
      (Tempered.regularLp (jetBoundBoundaryLp (flatJet hp T hT ⟨0, hM⟩ u))) ≤
      C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨φ, v, hφ, hv⟩ := test_density hM hp u
  let A := fun w : Sobolev ℂ (halfSpace n) M p =>
    Tempered.regularLp (jetBoundBoundaryLp (flatJet hp T hT ⟨0, hM⟩ w))
  have hb : Continuous (@jetBoundBoundaryLp n p) :=
    (Lp.isometry_compMeasurePreserving ((boundaryCoordinates_measurePreserving n).comp
      (PiLp.volume_preserving_ofLp (Fin n)))).continuous
  have ht : Tendsto (fun k => A (v k)) atTop (𝓝 (A u)) :=
    ((Tempered.regularLp.continuous.comp hb).comp T.continuous).continuousAt.tendsto.comp
      (normal_tendsto hM hv)
  have hlim := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hv.norm) (Or.inr hC)
  refine (besov_fatou r s p ht).trans (le_trans ?_ hlim.liminf_eq.le)
  exact liminf_le_liminf (Eventually.of_forall fun k =>
    hs (φ k) (v k) (hφ k) _ (smooth_trace hM hp hT (hφ k)))

open private AN06.FunctionSpaces.sequenceNorm_shift_left AN06.FunctionSpaces.sequenceNorm_sum_le
  from MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesovToDifference

theorem tail_bound (a : ℕ → ℝ≥0∞) (q : ℝ≥0∞) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    eLpNorm (fun j => ∑' k : ℕ, q^k * a (j+k)) p Measure.count ≤
      (∑' k : ℕ, q^k) * eLpNorm a p Measure.count := by
  rw [← ENNReal.tsum_mul_right]
  refine AN06.FunctionSpaces.sequenceNorm_sum_le Fact.out (fun k j => q^k * a (j+k))
    (fun k => q^k * eLpNorm a p Measure.count) ?_
  intro k
  change eLpNorm (fun j => q^k * a (j+k)) p Measure.count ≤ _
  rw [eLpNorm_const_mul_ennreal AEStronglyMeasurable.of_discrete]
  exact mul_le_mul_right (AN06.FunctionSpaces.sequenceNorm_shift_left
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' a k) _

theorem low_bound (hn : 1 ≤ n) (r : InhomogeneousResolution n) (hM : 1 ≤ M)
    (hp : p ≠ ∞) (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    (u : Sobolev ℂ (halfSpace n) M p) :
    eLpNorm (inhomogeneousBlockFun r 0
      (Tempered.regularLp (jetBoundBoundaryLp (flatJet hp T hT ⟨0,hM⟩ u)))) p volume ≤
      eLpNorm (cutoffKernel (r.symbol 0)) 1 volume * ENNReal.ofReal (2 * ‖u‖) := by
  let v := normalDerivative ⟨0,hM⟩ u
  obtain ⟨F,hF,he⟩ := hT v
  obtain ⟨G,hG,-,-,hz⟩ := exists_slice_representative_with_control hp v
  have ht : ‖T v‖ ≤ 2 * ‖u‖ := by
    rw [← he, slice_unique n ℂ p v F G hF hG (by simp), two_mul]
    refine (slice_endpoint_norm_le hp hG hz).trans (add_le_add ?_ ?_)
    · unfold v
      rw [normal_zero]
      exact PiLp.norm_apply_le u.val (zeroSobolevIndex (n+1) M)
    · let i : SobolevIndex (n+1) M := ⟨_, (verticalIndex n).property.trans hM⟩
      have e : sobolevDerivative u i = sobolevDerivative v (verticalIndex n) := by
        apply sobolev_derivative_unique
        unfold v
        rw [normal_zero]
        exact sobolev_derivative_distribution _ _ _ u i
      rw [← e]
      exact PiLp.norm_apply_le u.val i
  let g := jetBoundBoundaryLp (T v)
  have hy := AN06.Convolution.young hn 1 p p le_rfl Fact.out Fact.out
    (by simp) _ _ ((cutoffKernel (r.symbol 0)).memLp 1) (Lp.memLp g)
  rw [inhomogeneousBlockFun, BandBounds.blockFun_lp]
  refine hy.2.2.trans (mul_le_mul_right ?_ _)
  rw [← Lp.enorm_def, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  unfold g jetBoundBoundaryLp
  rw [Lp.norm_compMeasurePreserving]
  exact ht

/-- Taking the p-norm of disjoint local p-norms does not increase the norm. -/
theorem disjoint_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) (hp : p ≠ ∞)
    (S : ℕ → Set X) (hm : ∀ j, MeasurableSet (S j))
    (hd : Pairwise (Function.onFun Disjoint S)) :
    eLpNorm (fun j => eLpNorm f p (μ.restrict (S j))) p Measure.count ≤ eLpNorm f p μ := by
  have hp0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpos := ENNReal.toReal_pos hp0 hp
  refine le_trans ?_ (eLpNorm_restrict_le f p μ (⋃ j, S j))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp AEStronglyMeasurable.of_discrete,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hf.restrict,
    Measure.restrict_iUnion hd hm, lintegral_sum_measure, lintegral_count]
  apply le_of_eq
  congr 1
  apply tsum_congr
  intro j
  rw [enorm_eq_self, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hf.restrict,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hpos.ne', ENNReal.rpow_one]

def strip (n j : ℕ) : Set (Space (n+1)) :=
  {x | x (Fin.last n) ∈ Set.Ioc ((2:ℝ)⁻¹ ^ j) (2 * (2:ℝ)⁻¹ ^ j)}

theorem strip_disjoint (n : ℕ) : Pairwise (Function.onFun Disjoint (strip n)) := by
  suffices h : ∀ i j : ℕ, i < j → Disjoint (strip n i) (strip n j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with e|e
    · exact h i j e
    · exact (h j i e).symm
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  have he : (2:ℝ)⁻¹ ^ j ≤ (2:ℝ)⁻¹ ^ (i+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  rw [pow_succ] at he
  exact (not_lt_of_ge (show x (Fin.last n) ≤ (2:ℝ)⁻¹ ^ i by
    linarith [show x (Fin.last n) ≤ 2 * (2:ℝ)⁻¹ ^ j from hy.2])) hx.1

def mass (v : Sobolev ℂ (halfSpace n) M p) (j : ℕ) : ℝ≥0∞ :=
  ∑ α : SobolevIndex (n+1) M, eLpNorm (sobolevDerivative v α) p
    ((volume.restrict (halfSpace n : Set (Space (n+1)))).restrict (strip n j))

theorem mass_bound (hp : p ≠ ∞) (v : Sobolev ℂ (halfSpace n) M p) :
    eLpNorm (mass v) p Measure.count ≤ ENNReal.ofReal ‖v‖ := by
  let a := fun (α : SobolevIndex (n+1) M) j => eLpNorm (sobolevDerivative v α) p
    ((volume.restrict (halfSpace n : Set (Space (n+1)))).restrict (strip n j))
  rw [show mass v = ∑ α, a α from funext fun j => (Finset.sum_apply j Finset.univ a).symm,
    sobolev_norm, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  refine (eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [ofReal_norm, Lp.enorm_def]
  exact disjoint_bound (Lp.aestronglyMeasurable _) hp (strip n)
    (fun j => measurableSet_Ioc.preimage
      (PiLp.continuous_apply 2 (fun _ => ℝ) (Fin.last n)).measurable) (strip_disjoint n)

/-- The remaining localized inequality. The k=0 summand also pays for
the initial terms of the Taylor expansion. -/
def HighEstimate (n M : ℕ) (r : InhomogeneousResolution n) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ D : ℝ≥0∞, D ≠ ∞ ∧
    ∀ (φ : WholeTests (n+1) ℂ) (v : Sobolev ℂ (halfSpace n) M p),
    RepresentsSobolevOn φ v → ∀ g : BoundaryLp n ℂ p,
    (fun z => g z) =ᵐ[volume] (fun z => φ (point n z 0)) →
    ∀ j : ℕ, 1 ≤ j →
      dyadicWeight s j * eLpNorm (inhomogeneousBlockFun r j
        (Tempered.regularLp (jetBoundBoundaryLp g))) p volume ≤
        D * ∑' k : ℕ, ENNReal.ofReal ((2:ℝ) ^ (-s)) ^ k * mass v (j+k)

theorem of_high_estimate
    (high : ∀ {n : ℕ}, 1 ≤ n → ∀ (r : InhomogeneousResolution n) (M : ℕ), 1 ≤ M →
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → 0 < (M : ℝ) - 1 / p.toReal →
      HighEstimate n M r ((M : ℝ) - 1 / p.toReal) p) :
    Expected.jetBound := by
  intro n hn r M hM p inst hp hs
  let s := (M : ℝ) - 1 / p.toReal
  let q := ENNReal.ofReal ((2:ℝ) ^ (-s))
  have hq : q < 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs))
  obtain ⟨D,hD,hhigh⟩ := high hn r M hM p hp hs
  let K := eLpNorm (cutoffKernel (r.symbol 0)) 1 volume
  have hK : K ≠ ∞ := ((cutoffKernel (r.symbol 0)).memLp 1).eLpNorm_ne_top
  let C := K * 2 + D * (1 - q)⁻¹
  have hC : C ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hK (by simp), ENNReal.mul_ne_top hD
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne')⟩
  refine ⟨C,hC,fun T hT => of_smooth r s hM hp hC ?_ T hT⟩
  intro φ v hv g hg
  let B := ENNReal.ofReal ‖v‖
  let A := ({0} : Set ℕ).indicator (fun _ => K * 2 * B)
  let R := fun j => ∑' k : ℕ, q^k * mass v (j+k)
  have ha : eLpNorm A p Measure.count = K * 2 * B := by
    unfold A
    rw [eLpNorm_indicator_const (measurableSet_singleton _).nullMeasurableSet
      (zero_lt_one.trans_le inst.out).ne' hp]
    simp
  have hr : eLpNorm R p Measure.count ≤ (1-q)⁻¹ * B := by
    rw [← ENNReal.tsum_geometric]
    exact (tail_bound (mass v) q p).trans (mul_le_mul_right (mass_bound hp v) _)
  unfold inhomogeneousBesovNorm besovExpression
  refine (eLpNorm_mono_enorm (g := A + fun j => D * R j)
    AEStronglyMeasurable.of_discrete ?_).trans ((eLpNorm_add_le inst.out).trans ?_)
  · intro j
    simp only [enorm_eq_self, Pi.add_apply]
    cases j with
    | zero =>
      refine le_add_right ?_
      have eg : g = flatJet hp T hT ⟨0,hM⟩ v :=
        Lp.ext (hg.trans (smooth_trace hM hp hT hv).symm)
      rw [eg]
      have hlow := low_bound hn r hM hp T hT v
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, ← mul_assoc] at hlow
      simpa only [dyadicWeight, Nat.cast_zero, Int.cast_zero, zero_mul, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul, A, Set.indicator_of_mem (Set.mem_singleton 0), K, B] using hlow
    | succ j => exact le_add_left (hhigh φ v hv g hg _ (Nat.succ_pos j))
  · rw [ha, eLpNorm_const_mul_ennreal AEStronglyMeasurable.of_discrete]
    unfold C
    rw [add_mul, mul_assoc D]
    exact add_le_add le_rfl (mul_le_mul_right hr _)

open Specs.JointAnalysis.AN11.BandBounds (partialD)

/-- Removal of r tangential derivatives costs 2^(-jr) on the j-th block.
Use r=0 for the Taylor remainder. -/
theorem slice_bound (hn : 1 ≤ n) (R : InhomogeneousResolution n) (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Tempered.Distribution n)
        (f : (Fin r → Fin n) → Lp ℂ p (volume : Measure (Space n))),
      (∀ w, partialD w u = Tempered.regularLp (f w)) →
      eLpNorm (inhomogeneousBlockFun R j u) p volume ≤
        C * ENNReal.ofReal (((2:ℝ)^j)⁻¹ ^ r) * ∑ w, eLpNorm (f w) p volume := by
  obtain ⟨K,C,hC,hK⟩ := BandBounds.annular R.annular r
  refine ⟨C,hC,?_⟩
  rintro (_|j) hj p inst u f hf
  · omega
  obtain ⟨hk,he⟩ := hK (j+1) hj
  rw [inhomogeneousBlockFun, InhomogeneousResolution.symbol, ← Nat.cast_succ, he,
    Finset.mul_sum]
  refine (eLpNorm_sum_le inst.out).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity), hf, BandBounds.blockFun_lp]
  have hy := AN06.Convolution.young hn 1 p p le_rfl inst.out inst.out (by simp) _ _
    ((cutoffKernel ((K w).dyadicDilate ↑(j+1 : ℕ))).memLp 1) (Lp.memLp (f w))
  exact (mul_le_mul_right hy.2.2 _).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_left (hk w) _)

section Taylor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def coeff (k : ℕ) (t : ℝ) := (-t)^k / k.factorial

private theorem coeff_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (coeff (k+1)) (-coeff k t) t := by
  have h := (((hasDerivAt_id' t).neg.pow (k+1)).div_const ((k+1).factorial : ℝ))
  convert h using 1
  · rfl
  simp only [coeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, Pi.neg_apply]
  field_simp

private theorem coeff_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : ‖coeff k t‖ ≤ t^k := by
  rw [coeff, norm_div, norm_pow, norm_neg, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)

private def polynomial (F : ℕ → ℝ → E) (m : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.range (m+1), coeff k t • F k t

private theorem polynomial_deriv {F : ℕ → ℝ → E}
    (h : ∀ k t, HasDerivAt (F k) (F (k+1) t) t) (m : ℕ) (t : ℝ) :
    HasDerivAt (polynomial F m) (coeff m t • F (m+1) t) t := by
  induction m with
  | zero =>
    rw [show polynomial F 0 = F 0 by ext; simp [polynomial, coeff]]
    simpa [coeff] using h 0 t
  | succ m ih =>
    have he : polynomial F (m+1) = polynomial F m + coeff (m+1) • F (m+1) := by
      ext x
      simp only [polynomial, Finset.sum_range_succ _ (m+1), Pi.add_apply]
      rfl
    rw [he]
    simpa only [neg_smul, ← add_assoc, add_comm (coeff m t • F (m+1) t),
      add_assoc, neg_add_cancel, add_zero] using
      ih.add ((coeff_deriv m t).smul (h (m+1) t))

/-- Backward Taylor estimate in a Banach space for a sequence of slice derivatives. -/
theorem backward_taylor [CompleteSpace E] {F : ℕ → ℝ → E}
    (h : ∀ k t, HasDerivAt (F k) (F (k+1) t) t) (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ‖F 0 0‖ ≤ (∑ k ∈ Finset.range (m+1), z^k * ‖F k z‖) +
      ∫ t in (0:ℝ)..z, t^m * ‖F (m+1) t‖ := by
  have hc (k : ℕ) : Continuous (F k) := continuous_iff_continuousAt.mpr
    (fun t => (h k t).continuousAt)
  have hc' : Continuous (coeff m) := by unfold coeff; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => polynomial_deriv h m t) ((hc'.smul (hc (m+1))).intervalIntegrable 0 z)
  have hzero : polynomial F m 0 = F 0 0 := by
    rw [polynomial, Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [coeff]
    intro k _ hk
    simp [coeff, zero_pow hk]
  rw [hzero] at he
  refine (norm_le_norm_add_norm_sub (polynomial F m z) (F 0 0)).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (coeff_le k hz) (norm_nonneg _)
  · rw [← he]
    apply intervalIntegral.norm_integral_le_of_norm_le hz
    · filter_upwards with t ht
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (coeff_le m ht.1.le) (norm_nonneg _)
    · exact ((continuous_id.pow m).mul (hc (m+1)).norm).intervalIntegrable _ _
end Taylor

/-- Differentiating smooth slices in Lp. A compact ambient support allows
one fixed Lp majorant for each normal derivative, uniformly in the height. -/
theorem hasDerivAt_Lp {X : Type} [MeasurableSpace X] {μ : Measure X}
    (hp : p ≠ ∞) {f g : ℝ → X → ℂ} (hf : ∀ t, MemLp (f t) p μ)
    (hg : ∀ t, MemLp (g t) p μ) (hd : ∀ x t, HasDerivAt (fun y => f y x) (g t x) t)
    {b : X → ℝ} (hb : MemLp b p μ) (hle : ∀ x t, ‖g t x‖ ≤ b x) (t : ℝ) :
    HasDerivAt (fun y => (hf y).toLp (f y)) ((hg t).toLp (g t)) t := by
  have hp0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpos := ENNReal.toReal_pos hp0 hp
  let S := fun y x => slope (fun r => f r x) t y - g t x
  have hs (y : ℝ) : MemLp (S y) p μ :=
    (((hf y).sub (hf t)).const_smul (y-t)⁻¹).sub (hg t)
  have hn (x : X) (y : ℝ) (hy : y ≠ t) : ‖S y x‖ ≤ b x + b x := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hle x t))
    rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy)), mul_comm]
    have hu := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hd x r).hasDerivWithinAt) (fun r _ => hle x r)
      (Set.mem_univ t) (Set.mem_univ y)
    exact hu
  have hlim : Tendsto (fun y => ∫⁻ x, ‖S y x‖ₑ ^ p.toReal ∂μ) (𝓝[≠] t) (𝓝 0) := by
    have hfin := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp
      (hb.add hb).aestronglyMeasurable).mp (hb.add hb)
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_filter_of_dominated_convergence' _
      (Eventually.of_forall fun y => ((hs y).aestronglyMeasurable.enorm.pow_const _)) ?_ hfin.ne ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact Eventually.of_forall fun x => ENNReal.rpow_le_rpow
        (by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((hn x y hy).trans (Real.le_norm_self _))) hpos.le
    · refine Eventually.of_forall fun x => ?_
      have h := ((hd x t).tendsto_slope.sub_const (g t x)).enorm
      simpa [Function.comp_def, S, ENNReal.zero_rpow_of_pos hpos] using
        (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp h
  have he : Tendsto (fun y => eLpNorm (S y) p μ) (𝓝[≠] t) (𝓝 0) := by
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp (hs _).aestronglyMeasurable]
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] using
      (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp hlim
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  rw [ENNReal.toReal_zero] at h
  apply h.congr'
  filter_upwards with y
  rw [Lp.norm_def, slope_def_module]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [(hf y).coeFn_toLp, (hf t).coeFn_toLp, (hg t).coeFn_toLp,
    Lp.coeFn_sub ((hf y).toLp _) ((hf t).toLp _),
    Lp.coeFn_smul (y-t)⁻¹ ((hf y).toLp _ - (hf t).toLp _),
    Lp.coeFn_sub ((y-t)⁻¹ • ((hf y).toLp _ - (hf t).toLp _)) ((hg t).toLp _)]
    with x hy ht hg' hsub hsm heq
  simp only [Pi.sub_apply, Pi.smul_apply] at *
  rw [heq, hsm, hsub, hy, ht, hg']
  rfl


abbrev SliceLp (n : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (Space n))

/-- Continuous action of a horizontal block on Lp curves. -/
theorem block_operator (hn : 1 ≤ n) (a : CompactSymbol n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ A : SliceLp n p →L[ℝ] SliceLp n p, ∀ f,
      ⇑(A f) =ᵐ[volume] blockFun a (Tempered.regularLp f) := by
  have hy (f : SliceLp n p) : MemLp (blockFun a (Tempered.regularLp f)) p volume ∧
      eLpNorm (blockFun a (Tempered.regularLp f)) p volume ≤
        eLpNorm (cutoffKernel a) 1 volume * eLpNorm f p volume := by
    rw [BandBounds.blockFun_lp]
    exact (AN06.Convolution.young hn 1 p p le_rfl Fact.out Fact.out (by simp) _ _
      ((cutoffKernel a).memLp 1) (Lp.memLp f)).2
  let A := fun f => (hy f).1.toLp _
  have he (f : SliceLp n p) : ⇑(A f) =ᵐ[volume] blockFun a (Tempered.regularLp f) :=
    (hy f).1.coeFn_toLp
  let L : SliceLp n p →ₗ[ℂ] SliceLp n p :=
    { toFun := A
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [he (f+g), he f, he g, Lp.coeFn_add (A f) (A g)] with x h hf hg ha
        rw [h, ha, Pi.add_apply, hf, hg]
        simp [blockFun]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [he (c • f), he f, Lp.coeFn_smul c (A f)] with x h hf hs
        rw [h, RingHom.id_apply, hs, Pi.smul_apply, hf]
        simp [blockFun] }
  refine ⟨(L.mkContinuous (eLpNorm (cutoffKernel a) 1 volume).toReal ?_).restrictScalars ℝ, he⟩
  intro f
  change ‖A f‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae (he f), Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ((cutoffKernel a).memLp 1).ne
    (Lp.memLp f).ne) (hy f).2

def inclusion (n : ℕ) : Space n →L[ℝ] Space (n+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.lastCases 0 (fun i => x i))
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }

def embed (x : Space n) (t : ℝ) : Space (n+1) :=
  inclusion n x + t • coordinateVector (n+1) (Fin.last n)

theorem embed_apply (x : Space n) (t : ℝ) (i : Fin n) :
    embed x t i.castSucc = x i := by
  simp [embed, inclusion, coordinateVector, Fin.castSucc_ne_last]

theorem embed_boundary (x : Space n) (t : ℝ) :
    point n (boundaryCoordinates n (WithLp.ofLp x)) t = embed x t := by
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [embed, inclusion, coordinateVector]
  · rw [embed_apply]
    simp [point, ACL.line, ExpandedFA.Sobolev.Lines.coordinateLine,
      boundaryCoordinates, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
      finSuccAboveEquiv_symm_apply_last]

theorem horizontal_embed (x : Space n) (t : ℝ) : horizontal (embed x t) = x := by
  exact PiLp.ext fun i => embed_apply x t i

def sectionWord (φ : WholeTests (n+1) ℂ) (l : List (Fin (n+1))) (t : ℝ) (x : Space n) :=
  partialWord φ l (embed x t)

theorem section_smooth (φ : WholeTests (n+1) ℂ) (l : List (Fin (n+1))) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (sectionWord φ l t) :=
  (partialWord_contDiff φ.contDiff l).comp ((inclusion n).contDiff.add contDiff_const)

theorem section_deriv (φ : WholeTests (n+1) ℂ) (l : List (Fin (n+1))) (t : ℝ) (x : Space n) :
    HasDerivAt (fun y => sectionWord φ l y x) (sectionWord φ (Fin.last n :: l) t x) t := by
  have h : HasDerivAt (embed x) (coordinateVector (n+1) (Fin.last n)) t := by
    have h0 := (((hasDerivAt_id' t).smul_const
      (coordinateVector (n+1) (Fin.last n))).const_add (inclusion n x))
    rw [one_smul] at h0
    exact h0
  exact ((partialWord_contDiff φ.contDiff l).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h

theorem section_support (φ : WholeTests (n+1) ℂ) (l : List (Fin (n+1))) :
    ∃ K : Set (Space n), IsCompact K ∧ ∀ t, Function.support (sectionWord φ l t) ⊆ K := by
  have hc : Continuous (@horizontal n) := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)
  have hk : HasCompactSupport (partialWord φ l) := by
    rw [← testPartialWord_coe]
    exact (testPartialWord ⊤ l φ).hasCompactSupport
  refine ⟨_, hk.image hc, fun t x hx => ?_⟩
  exact ⟨embed x t, subset_tsupport _ hx, horizontal_embed x t⟩

theorem section_mem (φ : WholeTests (n+1) ℂ) (l : List (Fin (n+1))) (t : ℝ) (p : ℝ≥0∞) :
    MemLp (sectionWord φ l t) p volume := by
  obtain ⟨K,hK,h⟩ := section_support φ l
  exact (section_smooth φ l t).continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK (h t))

def sectionLp (φ : WholeTests (n+1) ℂ) (l : List (Fin (n+1))) (p : ℝ≥0∞) (t : ℝ) :
    SliceLp n p := (section_mem φ l t p).toLp _

theorem sectionLp_deriv (φ : WholeTests (n+1) ℂ) (l : List (Fin (n+1))) (hp : p ≠ ∞)
    (t : ℝ) : HasDerivAt (sectionLp φ l p) (sectionLp φ (Fin.last n :: l) p t) t := by
  let w := Fin.last n :: l
  obtain ⟨K,hK,h⟩ := section_support φ w
  have hk : HasCompactSupport (partialWord φ w) := by
    rw [← testPartialWord_coe]
    exact (testPartialWord ⊤ w φ).hasCompactSupport
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous (partialWord_contDiff φ.contDiff w).continuous
  refine hasDerivAt_Lp hp (fun y => section_mem φ l y p) (fun y => section_mem φ w y p)
    (fun x y => section_deriv φ l y x)
    (memLp_indicator_const p hK.measurableSet.nullMeasurableSet C
      (Or.inr hK.measure_lt_top.ne)) ?_ t
  intro x y
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    exact hC _
  · have he : sectionWord φ w y x = 0 := not_ne_iff.mp fun hn => hx (h y hn)
    simp [he, hx]


def sectionSchwartz (φ : WholeTests (n+1) ℂ) (l : List (Fin (n+1))) (t : ℝ) : Schwartz n :=
  (HasCompactSupport.of_support_subset_isCompact (section_support φ l).choose_spec.1
    ((section_support φ l).choose_spec.2 t)).toSchwartzMap (section_smooth φ l t)

theorem section_regular (φ : WholeTests (n+1) ℂ) (l : List (Fin (n+1))) (t : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Tempered.regularLp (sectionLp φ l p t) =
      SchwartzMap.toTemperedDistributionCLM (Space n) ℂ volume (sectionSchwartz φ l t) :=
  Lp.toTemperedDistribution_toLp_eq (p := p) (μ := volume) (sectionSchwartz φ l t)

theorem inclusion_single (i : Fin n) :
    inclusion n (EuclideanSpace.single i 1) = coordinateVector (n+1) i.castSucc := by
  apply PiLp.ext
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j <;>
    simp [inclusion, coordinateVector, PiLp.single_apply, Fin.castSucc_ne_last]

theorem section_horizontal (φ : WholeTests (n+1) ℂ) (l : List (Fin (n+1))) (t : ℝ) (i : Fin n) :
    LineDeriv.lineDerivOp (EuclideanSpace.single i (1:ℝ)) (sectionSchwartz φ l t) =
      sectionSchwartz φ (i.castSucc :: l) t := by
  ext x
  change fderiv ℝ (sectionWord φ l t) x (EuclideanSpace.single i 1) = _
  have h : HasFDerivAt (fun y => embed y t) (inclusion n) x :=
    (inclusion n).hasFDerivAt.add_const _
  have he := ((partialWord_contDiff φ.contDiff l).differentiable (by simp)
    (embed x t)).hasFDerivAt.comp x h
  rw [show fderiv ℝ (sectionWord φ l t) x = _ from he.fderiv,
    ContinuousLinearMap.comp_apply, inclusion_single]
  rfl

theorem section_partial (φ : WholeTests (n+1) ℂ) (l : List (Fin (n+1))) (t : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℕ} (w : Fin r → Fin n) :
    partialD w (Tempered.regularLp (sectionLp φ l p t)) =
      Tempered.regularLp (sectionLp φ (List.ofFn (fun i => (w i).castSucc) ++ l) p t) := by
  induction r with
  | zero => simp [BandBounds.partial_zero]
  | succ r ih =>
    rw [BandBounds.partial_succ, ih, section_regular, section_regular,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq, section_horizontal,
      List.ofFn_succ, List.cons_append]

def width (j : ℕ) : ℝ := (2:ℝ)⁻¹ ^ j
def band (j : ℕ) := Set.Ioc (width j) (2 * width j)
abbrev bandVol (j : ℕ) := volume.restrict (band j)

theorem strip_preserving (n j : ℕ) :
    MeasurePreserving (fun q : Space n × ℝ => embed q.1 q.2)
      (volume.prod (bandVol j))
      ((volume.restrict (halfSpace n : Set (Space (n+1)))).restrict (strip n j)) := by
  have h := (point_measurePreserving n).comp
    (((boundaryCoordinates_measurePreserving n).comp
      (PiLp.volume_preserving_ofLp (Fin n))).prod (MeasurePreserving.id (volume : Measure ℝ)))
  have he : MeasurePreserving (fun q : Space n × ℝ => embed q.1 q.2)
      (volume.prod volume) volume := by
    simpa only [Function.comp_def, Prod.map, id, embed_boundary] using h
  have hm : MeasurableSet (strip n j) := measurableSet_Ioc.preimage
    (PiLp.continuous_apply 2 (fun _ => ℝ) (Fin.last n)).measurable
  have hs : strip n j ⊆ (halfSpace n : Set _) := fun x hx =>
    lt_trans (by positivity : (0:ℝ) < (2:ℝ)⁻¹ ^ j) hx.1
  rw [Measure.restrict_restrict hm, Set.inter_eq_left.mpr hs]
  have e : (fun q : Space n × ℝ => embed q.1 q.2) ⁻¹' strip n j = Set.univ ×ˢ band j := by
    ext q
    simp [strip, ← embed_boundary, band, width]
  have h' := he.restrict_preimage hm
  rw [e, ← Measure.prod_restrict, Measure.restrict_univ] at h'
  exact h'

theorem section_mass (hp : p ≠ ∞) {φ : WholeTests (n+1) ℂ}
    {v : Sobolev ℂ (halfSpace n) M p} (hv : RepresentsSobolevOn φ v)
    (l : List (Fin (n+1))) (hl : l.length ≤ M) (j : ℕ) :
    eLpNorm (fun t => ‖sectionLp φ l p t‖) p (bandVol j) ≤ mass v j := by
  let α : SobolevIndex (n+1) M := ⟨↑l, by simpa using hl⟩
  let μ := (volume.restrict (halfSpace n : Set (Space (n+1)))).restrict (strip n j)
  have he : ⇑(sobolevDerivative v α) =ᵐ[μ] partialWord φ l := by
    have he' : multiPartial φ α.val = partialWord φ l :=
      partialWord_perm φ.contDiff (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
    rw [← he']
    exact ae_restrict_of_ae (hv α)
  have hm : MemLp (partialWord φ l) p μ :=
    MemLp.ae_eq he ((Lp.memLp (sobolevDerivative v α)).restrict _)
  have hm' := hm.comp_measurePreserving (strip_preserving n j)
  have he' (t : ℝ) : ‖sectionLp φ l p t‖ = (eLpNorm (sectionWord φ l t) p volume).toReal := by
    rw [sectionLp, Lp.norm_def, eLpNorm_congr_ae (section_mem φ l t p).coeFn_toLp]
  simp_rw [he']
  refine le_trans ?_ (Finset.single_le_sum (f := fun β : SobolevIndex (n+1) M =>
    eLpNorm (sobolevDerivative v β) p μ) (fun _ _ => bot_le) (Finset.mem_univ α))
  rw [eLpNorm_congr_ae he, ← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
    (strip_preserving n j)]
  exact (eLpNorm_section_profile (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp hm').le

def normalList (n k : ℕ) := List.replicate k (Fin.last n)
def curve (φ : WholeTests (n+1) ℂ) (A : SliceLp n p →L[ℝ] SliceLp n p) (k : ℕ) (t : ℝ) :=
  A (sectionLp φ (normalList n k) p t)

theorem curve_deriv (φ : WholeTests (n+1) ℂ) (A : SliceLp n p →L[ℝ] SliceLp n p)
    (hp : p ≠ ∞) (k : ℕ) (t : ℝ) :
    HasDerivAt (curve φ A k) (curve φ A (k+1) t) t :=
  A.hasFDerivAt.comp_hasDerivAt t (sectionLp_deriv φ (normalList n k) hp t)

omit [Fact (1 ≤ p)] in
theorem curve_zero (φ : WholeTests (n+1) ℂ) {g : BoundaryLp n ℂ p}
    (hg : (fun z => g z) =ᵐ[volume] (fun z => φ (point n z 0))) :
    sectionLp φ (normalList n 0) p 0 = jetBoundBoundaryLp g := by
  have h := (boundaryCoordinates_measurePreserving n).comp
    (PiLp.volume_preserving_ofLp (Fin n))
  apply Lp.ext
  unfold sectionLp jetBoundBoundaryLp
  refine (section_mem φ _ _ _).coeFn_toLp.trans (EventuallyEq.trans ?_
    (Lp.coeFn_compMeasurePreserving g h).symm)
  filter_upwards [h.quasiMeasurePreserving.ae hg] with x hx
  simpa [Function.comp_def, embed_boundary, sectionWord, normalList, partialWord] using hx.symm

def IsBlock (a : CompactSymbol n) (A : SliceLp n p →L[ℝ] SliceLp n p) :=
  ∀ f, ⇑(A f) =ᵐ[volume] blockFun a (Tempered.regularLp f)

theorem curve_estimate (hn : 1 ≤ n) (R : InhomogeneousResolution n)
    (M k : ℕ) (hk : k ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
      ∀ (j : ℕ), 1 ≤ j → ∀ (A : SliceLp n p →L[ℝ] SliceLp n p),
      IsBlock (R.symbol j) A → ∀ (φ : WholeTests (n+1) ℂ)
      (v : Sobolev ℂ (halfSpace n) M p), RepresentsSobolevOn φ v →
      ∀ i : ℕ, eLpNorm (fun t => ‖curve φ A k t‖) p (bandVol i) ≤
        C * ENNReal.ofReal (width j ^ (M-k)) * mass v i := by
  obtain ⟨C,hC,h⟩ := slice_bound hn R (M-k)
  let W := Fin (M-k) → Fin n
  refine ⟨C * Fintype.card W, ENNReal.mul_ne_top hC (by simp), ?_⟩
  intro p inst hp j hj A hA φ v hv i
  let l (w : W) := List.ofFn (fun a => (w a).castSucc) ++ normalList n k
  let f (w : W) (t : ℝ) := ‖sectionLp φ (l w) p t‖ₑ
  let B := C * ENNReal.ofReal (width j ^ (M-k))
  have hm (w : W) : AEStronglyMeasurable (f w) (bandVol i) :=
    (continuous_enorm.comp (continuous_iff_continuousAt.mpr fun t =>
      (sectionLp_deriv φ (l w) hp t).continuousAt)).aestronglyMeasurable
  have hf (w : W) : eLpNorm (f w) p (bandVol i) ≤ mass v i := by
    have hl : (l w).length ≤ M := by simp [l, normalList, Nat.sub_add_cancel hk]
    refine le_trans ?_ (section_mass hp hv (l w) hl i)
    have hc : Continuous (sectionLp φ (l w) p) := continuous_iff_continuousAt.mpr
      fun t => (sectionLp_deriv φ (l w) hp t).continuousAt
    exact ((eLpNorm_enorm _ hc.aestronglyMeasurable).trans
      (eLpNorm_norm _ hc.aestronglyMeasurable).symm).le
  have hc : Continuous (curve φ A k) :=
    continuous_iff_continuousAt.mpr fun t => (curve_deriv φ A hp k t).continuousAt
  refine (eLpNorm_mono_enorm (g := fun t => B * (∑ w, f w) t)
    hc.norm.aestronglyMeasurable ?_).trans ?_
  · intro t
    rw [enorm_eq_self, Finset.sum_apply, enorm_norm, Lp.enorm_def, curve,
      eLpNorm_congr_ae (hA _)]
    simpa only [B, f, width, inv_pow, Lp.enorm_def, inhomogeneousBlockFun] using h j hj p
      (Tempered.regularLp (sectionLp φ (normalList n k) p t))
      (fun w => sectionLp φ (l w) p t) (fun w => section_partial φ _ t p w)
  · rw [eLpNorm_const_mul_ennreal (Finset.aestronglyMeasurable_sum _ (fun w _ => hm w))]
    refine (mul_le_mul_right ((eLpNorm_sum_le inst.out).trans
      (Finset.sum_le_sum fun w _ => hf w)) _).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B]
    exact le_of_eq (by ac_rfl)

def W (j : ℕ) := ENNReal.ofReal (width j)
theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity
theorem W_ne (j : ℕ) : W j ≠ 0 := (ENNReal.ofReal_pos.mpr (width_pos j)).ne'
theorem W_fin (j : ℕ) : W j ≠ ∞ := ENNReal.ofReal_ne_top

theorem band_volume (j : ℕ) : volume (band j) = W j := by
  rw [band, Real.volume_Ioc, two_mul, add_sub_cancel_right]
  rfl

theorem band_cover (j : ℕ) :
    Set.Ioc 0 (2 * width j) ⊆ ⋃ k : ℕ, band (j+k) := by
  intro t ht
  have he : ∃ k : ℕ, width (j+k) < t := by
    have h : Tendsto width atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k,hk⟩ := (h.eventually (gt_mem_nhds ht.1)).exists
    exact ⟨k,lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num) (Nat.le_add_left k j)) hk⟩
  refine Set.mem_iUnion.mpr ⟨Nat.find he, Nat.find_spec he, ?_⟩
  cases e : Nat.find he with
  | zero => exact ht.2
  | succ k =>
    have hk := Nat.find_min he (show k < Nat.find he by omega)
    rw [← Nat.add_assoc, width, pow_succ]
    unfold width at hk
    linarith

theorem weighted_integral (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℝ → ℝ}
    (hf : Continuous f) (j k : ℕ) :
    (∫⁻ t in band j, ENNReal.ofReal (t^k * f t)) ≤
      (2 * W j)^k * (eLpNorm f p (bandVol j) * W j ^ (1 - 1/p.toReal : ℝ)) := by
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
    (μ := bandVol j) hf.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable, ENNReal.toReal_one, div_one,
    bandVol, Measure.restrict_apply_univ, band_volume] at he
  refine le_trans ?_ (mul_le_mul_right he _)
  rw [← lintegral_const_mul _ hf.measurable.enorm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (band j) from measurableSet_Ioc)] with t ht
  have ht0 := (width_pos j).trans ht.1
  rw [ENNReal.ofReal_mul (pow_nonneg ht0.le k), ENNReal.ofReal_pow ht0.le]
  apply mul_le_mul'
  · have h := ENNReal.ofReal_le_ofReal ht.2
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h
    exact pow_le_pow_left' h _
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)


def moment {E : Type} [NormedAddCommGroup E] (F : ℕ → ℝ → E) (r k i : ℕ) :=
  ∫⁻ t in band i, ENNReal.ofReal (t^r * ‖F k t‖)

theorem averaged_taylor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℕ → ℝ → E} (h : ∀ k t, HasDerivAt (F k) (F (k+1) t) t) (m j : ℕ) :
    ‖F 0 0‖ₑ * W j ≤ (∑ k ∈ Finset.range (m+1), moment F k k j) +
      (∑' i : ℕ, moment F m (m+1) (j+i)) * W j := by
  have hc (k : ℕ) : Continuous (F k) :=
    continuous_iff_continuousAt.mpr fun t => (h k t).continuousAt
  let f (k : ℕ) (z : ℝ) := ENNReal.ofReal (z^k * ‖F k z‖)
  let R := ∑' i : ℕ, moment F m (m+1) (j+i)
  have hb (z : ℝ) (hz : z ∈ band j) :
      ‖F 0 0‖ₑ ≤ (∑ k ∈ Finset.range (m+1), f k z) + R := by
    have hz0 := ((width_pos j).trans hz.1).le
    have hnn (k : ℕ) (_ : k ∈ Finset.range (m+1)) : 0 ≤ z^k * ‖F k z‖ := by positivity
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (backward_taylor h m hz0)).trans
      (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_sum_of_nonneg hnn).le ?_))
    rw [intervalIntegral.integral_of_le hz0,
      ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ => x^m * ‖F (m+1) x‖)
        (((continuous_id.pow m).mul (hc (m+1)).norm).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
    · exact (lintegral_mono_set ((Set.Ioc_subset_Ioc_right hz.2).trans
        (band_cover j))).trans (lintegral_iUnion_le (fun i => band (j+i)) _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (pow_nonneg ht.1.le _) (norm_nonneg _)
  have hh : (∫⁻ _ in band j, ‖F 0 0‖ₑ) ≤
      ∫⁻ z in band j, (∑ k ∈ Finset.range (m+1), f k z) + R :=
    lintegral_mono_ae ((ae_restrict_mem (show MeasurableSet (band j) from measurableSet_Ioc)).mono hb)
  have hm (k : ℕ) : Measurable (f k) :=
    ((continuous_id.pow k).mul (hc k).norm).measurable.ennreal_ofReal
  rw [lintegral_add_right _ measurable_const, lintegral_finsetSum _ (fun k _ => hm k),
    setLIntegral_const, setLIntegral_const, band_volume] at hh
  exact hh

theorem dyadic_cancel (s : ℝ) (j i : ℕ) :
    dyadicWeight s j * W (j+i) ^ s = ENNReal.ofReal ((2:ℝ)^(-s)) ^ i := by
  have e (k : ℕ) : width k ^ s = (2:ℝ)^(-(k:ℝ) * s) := by
    rw [width, inv_pow, neg_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), Real.inv_rpow (by positivity)]
  rw [W, ENNReal.ofReal_rpow_of_pos (width_pos _), e, dyadicWeight,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring_nf

theorem moment_bound {E : Type} [NormedAddCommGroup E] (F : ℕ → ℝ → E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k r d b i : ℕ) (s : ℝ)
    (hs : (r:ℝ) + d + (1 - 1/p.toReal) = s + b)
    (hc : Continuous (F k)) {C X : ℝ≥0∞}
    (h : eLpNorm (fun t => ‖F k t‖) p (bandVol i) ≤
      C * ENNReal.ofReal (width i ^ d) * X) :
    moment F r k i ≤ (2^r * C) * W i ^ s * X * W i ^ b := by
  rw [ENNReal.ofReal_pow (width_pos i).le] at h
  have hx : W i ^ r * W i ^ d * W i ^ (1 - 1/p.toReal : ℝ) = W i ^ s * W i ^ b := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_add _ _ (W_ne i) (W_fin i),
      ← ENNReal.rpow_add _ _ (W_ne i) (W_fin i), hs,
      ENNReal.rpow_add _ _ (W_ne i) (W_fin i)]
  refine (weighted_integral p hc.norm i r).trans
    ((mul_le_mul_right (mul_le_mul_left h _) _).trans ?_)
  change (2 * W i)^r * (C * W i ^ d * X * _) ≤ _
  rw [mul_pow]
  apply le_of_eq
  calc
    _ = (2^r * C * X) * (W i ^ r * W i ^ d * W i ^ (1 - 1/p.toReal : ℝ)) := by ring
    _ = 2^r * C * W i ^ s * X * W i ^ b := by rw [hx]; ring

theorem combine_moments {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℕ → ℝ → E} (h : ∀ k t, HasDerivAt (F k) (F (k+1) t) t)
    (m j : ℕ) (s : ℝ) (C X : ℕ → ℝ≥0∞)
    (hi : ∀ k ∈ Finset.range (m+1),
      moment F k k j ≤ (2^k * C k) * W j ^ s * X j * W j)
    (hr : ∀ i, moment F m (m+1) (j+i) ≤ (2^m * C (m+1)) * W (j+i) ^ s * X (j+i)) :
    dyadicWeight s j * ‖F 0 0‖ₑ ≤
      ((∑ k ∈ Finset.range (m+1), 2^k * C k) + 2^m * C (m+1)) *
        ∑' i : ℕ, ENNReal.ofReal ((2:ℝ)^(-s)) ^ i * X (j+i) := by
  let q := ENNReal.ofReal ((2:ℝ)^(-s))
  let Y := ∑' i : ℕ, q^i * X (j+i)
  let a := dyadicWeight s j
  have hX : X j ≤ Y := by
    simpa using (ENNReal.le_tsum (f := fun i : ℕ => q^i * X (j+i)) 0)
  have he (i : ℕ) (D : ℝ≥0∞) :
      a * (D * W (j+i) ^ s * X (j+i)) = D * (q^i * X (j+i)) := by
    rw [← show a * W (j+i)^s = q^i from dyadic_cancel s j i]
    ac_rfl
  apply (ENNReal.mul_le_mul_iff_left (W_ne j) (W_fin j)).mp
  rw [mul_assoc (dyadicWeight s j), add_mul, add_mul]
  refine (mul_le_mul_right (averaged_taylor h m j) a).trans ?_
  rw [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← mul_assoc a,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro k hk
    refine (mul_le_mul_right (hi k hk) a).trans ?_
    have he0 := he 0 (2^k * C k)
    simp only [pow_zero, one_mul, Nat.add_zero] at he0
    rw [← mul_assoc a, he0]
    exact mul_le_mul_left (mul_le_mul_right hX _) _
  · apply mul_le_mul_left
    apply ENNReal.tsum_le_tsum
    intro i
    exact (mul_le_mul_right (hr i) a).trans_eq (he i _)


theorem high_estimate (hn : 1 ≤ n) (R : InhomogeneousResolution n) (m : ℕ)
    (hp : p ≠ ∞) : HighEstimate n (m+1) R (((m+1:ℕ):ℝ) - 1/p.toReal) p := by
  let s := ((m+1:ℕ):ℝ) - 1/p.toReal
  choose C hC h using fun k : ℕ =>
    curve_estimate hn R (m+1) (min k (m+1)) (min_le_right _ _)
  refine ⟨(∑ k ∈ Finset.range (m+1), 2^k * C k) + 2^m * C (m+1), ?_, ?_⟩
  · exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.sum_ne_top.mpr fun k _ => ENNReal.mul_ne_top (by finiteness) (hC k),
        ENNReal.mul_ne_top (by finiteness) (hC _)⟩
  intro φ v hv g hg j hj
  obtain ⟨A,hA⟩ := block_operator hn (R.symbol j) p
  let F := curve φ A
  have hc (k : ℕ) : Continuous (F k) := continuous_iff_continuousAt.mpr fun t =>
    (curve_deriv φ A hp k t).continuousAt
  have he : eLpNorm (inhomogeneousBlockFun R j (Tempered.regularLp (jetBoundBoundaryLp g)))
      p volume = ‖F 0 0‖ₑ := by
    rw [Lp.enorm_def, show F 0 0 = A (jetBoundBoundaryLp g) from
      congrArg A (curve_zero φ hg), eLpNorm_congr_ae (hA _)]
    rfl
  rw [he]
  apply combine_moments (curve_deriv φ A hp) m j s C (mass v)
  · intro k hk
    have hk' := (Finset.mem_range.mp hk).le
    have ha := h k p hp j hj A hA φ v hv j
    rw [min_eq_left hk'] at ha
    have hb : (k:ℝ) + ((m+1-k:ℕ):ℝ) + (1 - 1/p.toReal) = s + (1:ℕ) := by
      rw [Nat.cast_sub hk']
      unfold s
      push_cast
      ring
    simpa only [pow_one] using moment_bound F p k k (m+1-k) 1 j s hb (hc k) ha
  · intro i
    have ha := h (m+1) p hp j hj A hA φ v hv (j+i)
    rw [min_self, Nat.sub_self, pow_zero] at ha
    have hb : (m:ℝ) + ((0:ℕ):ℝ) + (1 - 1/p.toReal) = s + (0:ℕ) := by
      unfold s
      push_cast
      ring
    have ha' : eLpNorm (fun t => ‖F (m+1) t‖) p (bandVol (j+i)) ≤
        C (m+1) * ENNReal.ofReal (width (j+i) ^ 0) * mass v (j+i) := by
      rw [pow_zero]
      exact ha
    simpa only [pow_zero, mul_one] using
      moment_bound F p (m+1) m 0 0 (j+i) s hb (hc _) ha'

end JointAnalysis.AN11.JetEstimate

namespace JointAnalysis.AN11

/-- Zeroth trace estimate at every positive integer-order trace smoothness. -/
theorem jetBound : Expected.jetBound := by
  apply JetEstimate.of_high_estimate
  rintro n hn r (_|m) hm p inst hp _
  · omega
  exact JetEstimate.high_estimate hn r m hp

end JointAnalysis.AN11

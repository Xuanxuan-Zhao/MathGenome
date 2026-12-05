import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.SingularOperator
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.GoodLambda
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularSharpControl
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularDistributionFiniteness
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Maximal
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.GoodLambda
open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace AN06.Weighted

open AN06.Geometry
open Specs.AN06.Geometry
open Specs.AN06.SingularIntegrals
open Specs.AN06.Weighted

noncomputable section

open private weightMeasure_finiteOnCompacts from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.MaximalWeakType

private theorem ae_le_dyadicMaximal {d : ℕ} (hd : 0 < d)
    (G : DyadicGridData d) (hG : IsDyadicGridValue G) (g : Point d → ℝ)
    (hg : LocallyIntegrable g volume) (hn : 0 ≤ᵐ[(volume : Measure (Point d))] g) :
    ∀ᵐ x ∂volume, ENNReal.ofReal (g x) ≤ dyadicMaximalValue G g x := by
  let : NeZero d := ⟨hd.ne'⟩
  filter_upwards [AN06.Maximal.ae_dyadic_differentiation g hg] with x hx
  have hdiff := AN06.Maximal.dyadic_grid_differentiation_at_lebesguePoint g hg x hx.1 G hG
  let Q (n : ℕ) := G.cube (dyadicContainingValue G hG (0 - (n : ℤ)) x)
  have hlim : Tendsto (fun n => dyadicAbsAverageValue g (Q n)) atTop
      (𝓝 (ENNReal.ofReal (g x))) := by
    simp_rw [show ∀ q, dyadicAbsAverageValue g q = ENNReal.ofReal (dyadicAverageValue g q) from
      dyadicAbsAverage_of_nonneg g hg hn]
    exact (ENNReal.continuous_ofReal.tendsto (g x)).comp (hdiff.1 0).2
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun n =>
    le_iSup_of_le (dyadicContainingValue G hG (0 - (n : ℤ)) x) <|
      le_iSup_of_le (dyadicContaining_spec G hG (0 - (n : ℤ)) x).2 le_rfl

/-- The test bound using the good-λ theorem for the fixed standard grid. -/
theorem singularOperatorTestBound_conditional (goodLambda : GoodLambda) :
    SingularOperatorTestBound := by
  intro d hd T K α A hK p w hp hw
  let μ := weightMeasureValue w
  let : IsFiniteMeasureOnCompacts μ := weightMeasure_finiteOnCompacts hw.2.1
  let G := standardDyadicGridValue d
  have hG : IsDyadicGridValue G := standard_isDyadicGrid d
  let δ : ℝ := 1 / 2
  have hδ : 0 < δ := by norm_num [δ]
  have hδ₁ : δ < 1 := by norm_num [δ]
  let u := p / δ
  have hu : 0 < u := div_pos (zero_lt_one.trans hp) hδ
  have hup : ENNReal.ofReal u * ENNReal.ofReal δ = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul hu.le, div_mul_cancel₀ _ hδ.ne']
  obtain ⟨r, R, hr, -, hsubset⟩ := IsAp.reverseHolder_with_subset_bound hw
  have hη : 0 < 1 - 1 / r :=
    sub_pos.mpr ((div_lt_iff₀ (zero_lt_one.trans hr)).mpr (by simpa using hr))
  have hgrid (q : G.Index) (E : Set (Point d)) (hE : MeasurableSet E)
      (hEQ : E ⊆ cubeSetValue (G.cube q)) (_ : 0 < volume E) :
      μ E / μ (cubeSetValue (G.cube q)) ≤
        (R : ℝ≥0∞) * (volume E / volume (cubeSetValue (G.cube q))) ^ (1 - 1 / r) :=
    hsubset (G.cube q) hE hEQ
  obtain ⟨B, hB⟩ := goodLambda.2 d R (1 - 1 / r) hη u hu
  obtain ⟨S, hS⟩ := singular_sharp_control
  obtain ⟨M, hMtop, hM⟩ := IsAp.strongCubeMaximalBound hp hw
  let D : ℝ≥0∞ := (B : ℝ≥0∞) * (S d α A ‖T‖₊ δ : ℝ≥0∞) * M ^ δ
  have hD : D ^ δ⁻¹ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hδ.le)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hδ.le hMtop.ne))
  refine ⟨(D ^ δ⁻¹).toNNReal, fun f hf hc => ?_⟩
  dsimp only
  let h₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  let v : Point d → ℂ := T (h₂.toLp f)
  let g : Point d → ℝ := fun x => ‖v x‖ ^ δ
  let m : Point d → ℝ≥0∞ := cubeMaximalValue f
  have hfm : MemLp f (ENNReal.ofReal p) μ := hf.continuous.memLp_of_hasCompactSupport hc
  have hv : AEStronglyMeasurable v μ :=
    (Lp.aestronglyMeasurable (T (h₂.toLp f))).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hg : AEStronglyMeasurable g μ := by
    dsimp [g]
    fun_prop
  have hmlp : MemLp m (ENNReal.ofReal p) μ := IsAp.memLp_cubeMaximal hp hw hfm
  have hm := hmlp.aestronglyMeasurable
  obtain ⟨-, hloc, hanc, -⟩ := singularPowerEstimates hd T K α A hK G hG f hf hc δ hδ hδ₁
  have hn : ∀ x, 0 ≤ g x := fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have htrunc := (singularWeightedDistributionFiniteness hd T K α A hK G hG
    f hf hc δ hδ hδ₁ p w hp hw).2.1
  have hgood := hB G hG g hloc (Eventually.of_forall hn) hanc w hw.2.1 hgrid htrunc
  have hle : weightedLpNormValue u w g ≤ weightedLpNormValue u w (dyadicMaximalValue G g) := by
    apply eLpNorm_mono_enorm_ae hg
    have h := ae_le_dyadicMaximal hd G hG g hloc (Eventually.of_forall hn)
    rw [← IsWeight.ae_weightMeasure_eq hw.2.1] at h
    filter_upwards [h] with x hx
    simpa only [Real.enorm_eq_ofReal (hn x), enorm_eq_self] using hx
  have hsharp : weightedLpNormValue u w (dyadicSharpMaximalValue G g) ≤
      (S d α A ‖T‖₊ δ : ℝ≥0∞) * (weightedLpNormValue p w m) ^ δ := by
    have hmeas : AEStronglyMeasurable (dyadicSharpMaximalValue G g) μ := by
      let : Countable G.Index := hG.countable
      apply Measurable.aestronglyMeasurable
      unfold dyadicSharpMaximalValue
      apply Measurable.iSup
      intro q
      classical
      let a := dyadicAbsAverageValue (fun y => g y - dyadicAverageValue g (G.cube q)) (G.cube q)
      have heq : (fun (x : Point d) => ⨆ (_ : x ∈ dyadicBoxValue (G.cube q)), a) =
          fun x => if x ∈ dyadicBoxValue (G.cube q) then a else 0 := by
        funext x
        by_cases hx : x ∈ dyadicBoxValue (G.cube q)
        · rw [iSup_pos hx, ite_eq_left hx]
        · rw [iSup_neg hx, ite_eq_right hx]
          rfl
      change Measurable (fun (x : Point d) => ⨆ (_ : x ∈ dyadicBoxValue (G.cube q)), a)
      rw [heq]
      exact Measurable.ite (measurableSet_dyadicBox (G.cube q)) measurable_const measurable_const
    have hupper := hS d hd T K α A hK δ hδ hδ₁ G hG f hf hc v (EventuallyEq.rfl)
    change eLpNorm _ (ENNReal.ofReal u) μ ≤ _
    calc
      _ ≤ eLpNorm (fun x => (S d α A ‖T‖₊ δ : ℝ≥0∞) * m x ^ δ) (ENNReal.ofReal u) μ :=
        eLpNorm_mono_enorm hmeas (fun x => by simpa only [enorm_eq_self] using hupper x)
      _ = _ := by
        rw [eLpNorm_const_mul_ennreal (by fun_prop)]
        have he := eLpNorm_enorm_rpow (p := ENNReal.ofReal u) m hm hδ
        rw [hup] at he
        simpa only [enorm_eq_self, weightedLpNormValue] using
          congrArg ((S d α A ‖T‖₊ δ : ℝ≥0∞) * ·) he
  have hpow : (weightedLpNormValue p w v) ^ δ ≤ D * (weightedLpNormValue p w f) ^ δ := by
    calc
      _ = weightedLpNormValue u w g := by
        symm
        exact (eLpNorm_norm_rpow v hv hδ).trans (by rw [hup]; rfl)
      _ ≤ (B : ℝ≥0∞) * weightedLpNormValue u w (dyadicSharpMaximalValue G g) :=
        hle.trans hgood
      _ ≤ _ := by
        have hM' : weightedLpNormValue p w m ≤ M * weightedLpNormValue p w f := hM f hfm
        have hbound := ENNReal.rpow_le_rpow hM' hδ.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hδ.le] at hbound
        simpa only [D, mul_assoc] using
          mul_le_mul_right (hsharp.trans (mul_le_mul_right hbound _)) (B : ℝ≥0∞)
  change weightedLpNormValue p w v ≤ _
  rw [ENNReal.coe_toNNReal hD]
  have hs := ENNReal.rpow_le_rpow hpow (inv_nonneg.mpr hδ.le)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hδ.le),
    ENNReal.rpow_rpow_inv hδ.ne'] using hs

private def truncationSet {d : ℕ} (f : Point d → ℂ) (n : ℕ) : Set (Point d) :=
  {x | ‖x‖ ≤ (n : ℝ) + 1 ∧ ‖f x‖ ≤ (n : ℝ) + 1}

private theorem measurableSet_truncationSet {d : ℕ} {f : Point d → ℂ}
    (hf : Measurable f) (n : ℕ) : MeasurableSet (truncationSet f n) :=
  (measurableSet_le continuous_norm.measurable measurable_const).inter
    (measurableSet_le hf.norm measurable_const)

/-- Truncating in both space and magnitude converges in each finite positive exponent. -/
private theorem tendsto_truncation_error {d : ℕ} {μ : Measure (Point d)}
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hptop : p ≠ ⊤)
    {f : Point d → ℂ} (hf : Measurable f) (hfp : MemLp f p μ) :
    Tendsto (fun n => eLpNorm (f - (truncationSet f n).indicator f) p μ) atTop (𝓝 0) := by
  classical
  let e (n : ℕ) := f - (truncationSet f n).indicator f
  have he (n : ℕ) : Measurable (e n) := hf.sub (hf.indicator (measurableSet_truncationSet hf n))
  have hq := ENNReal.toReal_pos hp₀ hptop
  have hfin : (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ≠ ⊤ := by
    apply (lintegral_rpow_enorm_lt_top_of_eLpNorm'_lt_top hq _).ne
    rwa [← eLpNorm_eq_eLpNorm' hp₀ hptop hfp.aestronglyMeasurable]
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖e n x‖ₑ ^ p.toReal ≤ ‖f x‖ₑ ^ p.toReal := by
    refine Eventually.of_forall fun x => ENNReal.rpow_le_rpow ?_ hq.le
    by_cases hx : x ∈ truncationSet f n <;> simp [e, hx]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => ‖e n x‖ₑ ^ p.toReal) atTop (𝓝 (0 : ℝ≥0∞)) := by
    refine Eventually.of_forall fun x => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x‖ ‖f x‖)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hx : x ∈ truncationSet f n := ⟨by linarith [le_max_left ‖x‖ ‖f x‖],
      by linarith [le_max_right ‖x‖ ‖f x‖]⟩
    simp [e, hx, ENNReal.zero_rpow_of_pos hq]
  have h := tendsto_lintegral_of_dominated_convergence (fun x => ‖f x‖ₑ ^ p.toReal)
    (fun n => (he n).enorm.pow_const _) hdom hfin (f := fun _ => 0) hlim
  simp only [lintegral_zero] at h
  change Tendsto (fun n => eLpNorm (e n) p μ) atTop (𝓝 0)
  simp only [show ∀ n, eLpNorm (e n) p μ = eLpNorm' (e n) p.toReal μ from
    fun n => eLpNorm_eq_eLpNorm' hp₀ hptop (he n).aestronglyMeasurable, eLpNorm']
  simpa only [e, Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)] using
    ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp h

/-- For a bounded input supported in a ball, approximate in the larger exponent
for the sum of the two measures on a larger ball. A bump function keeps the
approximant supported there, so Hölder gives both smaller-exponent estimates. -/
private theorem smooth_approx_supported {d : ℕ} (μ₁ μ₂ : Measure (Point d))
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂]
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (ht₁ : p₁ ≠ ⊤) (ht₂ : p₂ ≠ ⊤)
    {f : Point d → ℂ} (hf : Measurable f) {R : ℝ} (hR : 0 < R)
    (hs : Function.support f ⊆ Metric.closedBall 0 R)
    {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Point d → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      eLpNorm (f - g) p₁ μ₁ ≤ ENNReal.ofReal ε ∧
      eLpNorm (f - g) p₂ μ₂ ≤ ENNReal.ofReal ε := by
  classical
  let bump : ContDiffBump (0 : Point d) := ⟨R, R + 1, hR, by linarith⟩
  let B := Metric.closedBall (0 : Point d) (R + 1)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBR : Metric.closedBall (0 : Point d) R ⊆ B := Metric.closedBall_subset_closedBall (by linarith)
  let ν := (μ₁ + μ₂).restrict B
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hB.measure_lt_top, hB.measure_lt_top⟩⟩
  let q := max p₁ p₂
  let factor (μ : Measure (Point d)) (p : ℝ≥0∞) : ℝ≥0∞ :=
    μ B ^ (1 / p.toReal - 1 / q.toReal)
  have hfactor (μ : Measure (Point d)) [IsFiniteMeasureOnCompacts μ] {p : ℝ≥0∞}
      (hp : 1 ≤ p) (hpq : p ≤ q) : factor μ p ≠ ⊤ := by
    have hqtop : q ≠ ⊤ := max_lt ht₁.lt_top ht₂.lt_top |>.ne
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' (hpq.trans_lt hqtop.lt_top).ne
    exact ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le hp0 (ENNReal.toReal_mono hqtop hpq)))
      hB.measure_lt_top.ne
  let C := max 1 (max (factor μ₁ p₁) (factor μ₂ p₂))
  have hCtop : C ≠ ⊤ := max_lt ENNReal.one_lt_top
    (max_lt (hfactor μ₁ hp₁ (le_max_left _ _)).lt_top (hfactor μ₂ hp₂ (le_max_right _ _)).lt_top) |>.ne
  have hCpos : 0 < C.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (le_max_left _ _)).ne' hCtop
  have hfq : MemLp f q ν := MemLp.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hb)
  obtain ⟨u, _, hus, herr⟩ := hfq.exist_eLpNorm_sub_le
    (max_lt ht₁.lt_top ht₂.lt_top).ne (hp₁.trans (le_max_left _ _)) (div_pos hε hCpos)
  let g := fun x => bump x • u x
  have hgs : ContDiff ℝ ∞ g := bump.contDiff.smul hus
  have hgB : Function.support g ⊆ B := by
    intro x hx
    have hsupp : x ∈ Function.support bump := fun hn => hx (by simp [g, hn])
    rw [bump.support_eq] at hsupp
    exact Metric.ball_subset_closedBall hsupp
  have hgc : HasCompactSupport g := hB.of_isClosed_subset isClosed_closure
    (closure_minimal hgB hB.isClosed)
  have hfg : f - g = fun x => bump x • (f - u) x := by
    funext x
    simp only [g, Pi.sub_apply, smul_sub]
    by_cases hx : x ∈ Metric.closedBall (0 : Point d) R
    · simp only [bump.one_of_mem_closedBall hx, one_smul]
    · have hfx : f x = 0 := Function.notMem_support.mp (fun h => hx (hs h))
      simp [hfx]
  have hc : eLpNorm (f - g) q ν ≤ ENNReal.ofReal (ε / C.toReal) := by
    apply (eLpNorm_mono_ae (hf.aestronglyMeasurable.sub hgs.continuous.aestronglyMeasurable) ?_).trans herr
    refine Eventually.of_forall fun x => ?_
    rw [hfg, norm_smul, Real.norm_of_nonneg (bump.nonneg' x)]
    exact mul_le_of_le_one_left (norm_nonneg _) bump.le_one
  have hsingle (μ : Measure (Point d)) (p : ℝ≥0∞) (hpq : p ≤ q)
      (hμ : μ ≤ μ₁ + μ₂) (hF : factor μ p ≤ C) :
      eLpNorm (f - g) p μ ≤ ENNReal.ofReal ε := by
    have heq : B.indicator (f - g) = f - g := by
      funext x
      by_cases hx : x ∈ B
      · simp [hx]
      · have hfx : f x = 0 := Function.notMem_support.mp (fun h => hx (hBR (hs h)))
        have hgx : g x = 0 := Function.notMem_support.mp (fun h => hx (hgB h))
        simp [hx, hfx, hgx]
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict B) hpq
      (hf.aestronglyMeasurable.sub hgs.continuous.aestronglyMeasurable)
    rw [Measure.restrict_apply_univ] at hle
    calc
      eLpNorm (f - g) p μ = eLpNorm (f - g) p (μ.restrict B) := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict hB.measurableSet.nullMeasurableSet, heq]
      _ ≤ eLpNorm (f - g) q (μ.restrict B) * factor μ p := hle
      _ ≤ ENNReal.ofReal (ε / C.toReal) * C :=
        mul_le_mul' ((eLpNorm_mono_measure _ (Measure.restrict_mono le_rfl hμ)).trans hc) hF
      _ = ENNReal.ofReal (ε / C.toReal) * ENNReal.ofReal C.toReal :=
        congrArg (ENNReal.ofReal (ε / C.toReal) * ·) (ENNReal.ofReal_toReal hCtop).symm
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hCpos.ne']
  refine ⟨g, hgs, hgc, ?_, ?_⟩
  · exact hsingle μ₁ p₁ (le_max_left _ _) (Measure.le_add_right le_rfl)
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact hsingle μ₂ p₂ (le_max_right _ _) (Measure.le_add_left le_rfl)
      ((le_max_right _ _).trans (le_max_right _ _))

private theorem exists_smooth_approx_pair {d : ℕ} {μ₁ μ₂ : Measure (Point d)}
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂] (hae : ae μ₁ = ae μ₂)
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (ht₁ : p₁ ≠ ⊤) (ht₂ : p₂ ≠ ⊤)
    {f : Point d → ℂ} (hf₁ : MemLp f p₁ μ₁) (hf₂ : MemLp f p₂ μ₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Point d → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      eLpNorm (g - f) p₁ μ₁ ≤ ENNReal.ofReal ε ∧
      eLpNorm (g - f) p₂ μ₂ ≤ ENNReal.ofReal ε := by
  classical
  let v := hf₁.aestronglyMeasurable.mk f
  have hv₁ : f =ᵐ[μ₁] v := hf₁.aestronglyMeasurable.ae_eq_mk
  have hv₂ : f =ᵐ[μ₂] v := by
    rw [← hae]
    exact hv₁
  have hm : Measurable v := hf₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hε' : 0 < ε / 2 := half_pos hε
  have hε'' : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr hε'
  have hlim₁ := tendsto_truncation_error (one_pos.trans_le hp₁).ne' ht₁ hm (hf₁.ae_eq hv₁)
  have hlim₂ := tendsto_truncation_error (one_pos.trans_le hp₂).ne' ht₂ hm (hf₂.ae_eq hv₂)
  obtain ⟨n, hn₁, hn₂⟩ := ((hlim₁.eventually_lt_const hε'').and
    (hlim₂.eventually_lt_const hε'')).exists
  let R : ℝ := (n : ℝ) + 1
  let u := (truncationSet v n).indicator v
  have hu : Measurable u := hm.indicator (measurableSet_truncationSet hm n)
  have hR : 0 < R := by positivity
  have hs : Function.support u ⊆ Metric.closedBall 0 R := by
    intro x hx
    have h : x ∈ truncationSet v n := support_indicator_subset hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using h.1
  have hb (x : Point d) : ‖u x‖ ≤ R := by
    by_cases hx : x ∈ truncationSet v n
    · simpa [u, hx] using hx.2
    · simpa [u, hx] using hR.le
  obtain ⟨g, hgs, hgc, hg₁, hg₂⟩ :=
    smooth_approx_supported μ₁ μ₂ hp₁ hp₂ ht₁ ht₂ hu hR hs hb hε'
  have hnorm {p : ℝ≥0∞} {μ : Measure (Point d)} (hp : 1 ≤ p) (hv : f =ᵐ[μ] v)
      (hn : eLpNorm (v - u) p μ ≤ ENNReal.ofReal (ε / 2))
      (hg : eLpNorm (u - g) p μ ≤ ENNReal.ofReal (ε / 2)) :
      eLpNorm (g - f) p μ ≤ ENNReal.ofReal ε := by
    rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub hv), eLpNorm_sub_comm g v,
      show v - g = (v - u) + (u - g) by abel]
    exact (eLpNorm_add_le hp).trans
      ((add_le_add hn hg).trans_eq (by rw [← ENNReal.ofReal_add hε'.le hε'.le, add_halves]))
  exact ⟨g, hgs, hgc, hnorm hp₁ hv₁ hn₁.le hg₁, hnorm hp₂ hv₂ hn₂.le hg₂⟩

private def smoothTests (d : ℕ) : Submodule ℂ (Point d → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c f hf := ⟨by
    change ContDiff ℝ ∞ (fun x => c * f x)
    exact contDiff_const.mul hf.1, .smul_left hf.2⟩

private theorem testMemLp {d : ℕ} (p : ℝ≥0∞) (μ : Measure (Point d)) [IsFiniteMeasureOnCompacts μ]
    (f : smoothTests d) : MemLp f.1 p μ :=
  f.2.1.continuous.memLp_of_hasCompactSupport f.2.2

private def testToLp {d : ℕ} (p : ℝ≥0∞) (μ : Measure (Point d)) [IsFiniteMeasureOnCompacts μ] :
    smoothTests d →ₗ[ℂ] Lp ℂ p μ where
  toFun f := (testMemLp p μ f).toLp f.1
  map_add' f g := MemLp.toLp_add (testMemLp p μ f) (testMemLp p μ g)
  map_smul' c f := MemLp.toLp_const_smul c (testMemLp p μ f)

private theorem denseRange_testToLp {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ ⊤) [Fact (1 ≤ p)]
    (μ : Measure (Point d)) [IsFiniteMeasureOnCompacts μ] : DenseRange (testToLp p μ) := by
  apply (Lp.dense_hasCompactSupport_contDiff hp).mono
  rintro f ⟨g, hfg, hc, hs⟩
  exact ⟨⟨g, hs, hc⟩, Lp.ext ((testMemLp p μ ⟨g, hs, hc⟩).coeFn_toLp.trans hfg.symm)⟩

/-- Equality of limits follows by taking a subsequence converging almost
everywhere for one measure, then a further subsequence for the other. -/
private theorem ae_eq_of_Lp_limits {d : ℕ} {μ₁ μ₂ : Measure (Point d)} (hae : ae μ₁ = ae μ₂)
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {f₁ : ℕ → Lp ℂ p₁ μ₁} {f₂ : ℕ → Lp ℂ p₂ μ₂}
    {g₁ : Lp ℂ p₁ μ₁} {g₂ : Lp ℂ p₂ μ₂}
    (h₁ : Tendsto f₁ atTop (𝓝 g₁)) (h₂ : Tendsto f₂ atTop (𝓝 g₂))
    (hEq : ∀ n, (f₁ n : Point d → ℂ) =ᵐ[μ₁] (f₂ n : Point d → ℂ)) :
    (g₁ : Point d → ℂ) =ᵐ[μ₁] (g₂ : Point d → ℂ) := by
  obtain ⟨s, hs, hns₁⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨t, ht, hns₂⟩ := (tendstoInMeasure_of_tendsto_Lp (h₂.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  rw [← hae] at hns₂
  filter_upwards [hns₁, hns₂, ae_all_iff.mpr hEq] with x hx₁ hx₂ hx
  exact tendsto_nhds_unique ((hx₁.comp ht.tendsto_atTop).congr fun n => hx (s (t n))) hx₂

/-- The compatible extension obtained by completing the action on the smooth tests. -/
theorem singularOperatorExtension_conditional (goodLambda : GoodLambda) :
    SingularOperatorExtension := by
  intro d hd T K α A hK p w hp hw
  let q := ENNReal.ofReal p
  let μ := weightMeasureValue w
  have hq : 1 ≤ q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  let : Fact (1 ≤ q) := ⟨hq⟩
  let : IsFiniteMeasureOnCompacts μ := weightMeasure_finiteOnCompacts hw.2.1
  have hae : ae μ = ae (volume : Measure (Point d)) := IsWeight.ae_weightMeasure_eq hw.2.1
  obtain ⟨C, hC⟩ := singularOperatorTestBound_conditional goodLambda hd T K α A hK p w hp hw
  let e := testToLp q μ
  let e₂ := testToLp 2 (volume : Measure (Point d))
  let image₂ := T.toLinearMap.comp e₂
  have hbound (f : smoothTests d) : eLpNorm (image₂ f : Point d → ℂ) q μ ≤
      (C : ℝ≥0∞) * eLpNorm (f : Point d → ℂ) q μ := hC f.1 f.2.1 f.2.2
  have hmem (f : smoothTests d) : MemLp (image₂ f : Point d → ℂ) q μ :=
    (hbound f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (testMemLp q μ f).eLpNorm_lt_top)
  let F (f : smoothTests d) := (hmem f).toLp (image₂ f : Point d → ℂ)
  have hF (f : smoothTests d) : (F f : Point d → ℂ) =ᵐ[μ] (image₂ f : Point d → ℂ) :=
    (hmem f).coeFn_toLp
  let P : smoothTests d →ₗ[ℂ] Lp ℂ q μ :=
    { toFun := F
      map_add' := fun f g => by
        apply Lp.ext
        have heq : (image₂ (f + g) : Point d → ℂ) =ᵐ[volume]
            (image₂ f : Point d → ℂ) + (image₂ g : Point d → ℂ) := by
          rw [map_add]
          exact Lp.coeFn_add _ _
        rw [← hae] at heq
        exact (hF _).trans (heq.trans (((hF f).add (hF g)).symm.trans (Lp.coeFn_add _ _).symm))
      map_smul' := fun c f => by
        apply Lp.ext
        have heq : (image₂ (c • f) : Point d → ℂ) =ᵐ[volume]
            c • (image₂ f : Point d → ℂ) := by
          rw [map_smul]
          exact Lp.coeFn_smul _ _
        rw [← hae] at heq
        exact (hF _).trans (heq.trans (((hF f).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm)) }
  have hP (f : smoothTests d) : ‖P f‖ ≤ (C : ℝ) * ‖e f‖ := by
    have hb : eLpNorm (P f : Point d → ℂ) q μ ≤
        (C : ℝ≥0∞) * eLpNorm (e f : Point d → ℂ) q μ := by
      change eLpNorm (F f : Point d → ℂ) q μ ≤ (C : ℝ≥0∞) * eLpNorm (e f : Point d → ℂ) q μ
      have hE : (e f : Point d → ℂ) =ᵐ[μ] (f : Point d → ℂ) :=
        (testMemLp q μ f).coeFn_toLp
      rw [eLpNorm_congr_ae (hF f), eLpNorm_congr_ae hE]
      exact hbound f
    have := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top (e f))) hb
    simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using this
  have he : DenseRange e := denseRange_testToLp hqtop μ
  let S := P.extendOfNorm e
  have hS (f : smoothTests d) : S (e f) = P f := LinearMap.extendOfNorm_eq he ⟨C, hP⟩ f
  have hStest (f : smoothTests d) :
      (S (e f) : Point d → ℂ) =ᵐ[volume] (T (e₂ f) : Point d → ℂ) := by
    rw [hS, ← hae]
    exact hF f
  refine ⟨S, ?_, ?_⟩
  · intro f hf₂ hfp
    let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hε : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have happrox (n : ℕ) : ∃ g : smoothTests d,
        eLpNorm ((g : Point d → ℂ) - f) 2 volume ≤ ENNReal.ofReal (ε n) ∧
        eLpNorm ((g : Point d → ℂ) - f) q μ ≤ ENNReal.ofReal (ε n) := by
      obtain ⟨g, hgs, hgc, h₁, h₂⟩ :=
        exists_smooth_approx_pair hae.symm (by norm_num) hq (by simp) hqtop hf₂ hfp
          (show 0 < ε n by dsimp [ε]; positivity)
      exact ⟨⟨g, hgs, hgc⟩, h₁, h₂⟩
    choose u hu₂ hup using happrox
    have hlim₂ : Tendsto (fun n => e₂ (u n)) atTop (𝓝 (hf₂.toLp f)) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => testMemLp 2 volume (u n)) f hf₂).2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
          (fun _ => zero_le) hu₂)
    have hlimp : Tendsto (fun n => e (u n)) atTop (𝓝 (hfp.toLp f)) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => testMemLp q μ (u n)) f hfp).2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
          (fun _ => zero_le) hup)
    exact (ae_eq_of_Lp_limits hae.symm (T.continuous.tendsto _ |>.comp hlim₂)
      (S.continuous.tendsto _ |>.comp hlimp) (fun n => (hStest (u n)).symm)).symm
  · intro R hR
    apply DFunLike.ext'
    refine R.continuous.ext_on he S.continuous ?_
    rintro _ ⟨f, rfl⟩
    apply Lp.ext
    rw [hae]
    exact (hR f.1 (testMemLp 2 volume f) (testMemLp q μ f)).trans (hStest f).symm

end

end AN06.Weighted

theorem _root_.«AN06».«Weighted».«singularOperatorExtension» : _root_.«Specs».«AN06».«Weighted».«SingularOperatorExtension» :=
  @_root_.«AN06».«Weighted».«singularOperatorExtension_conditional» (@_root_.«AN06».«Weighted».«goodLambda»)
theorem _root_.«AN06».«Weighted».«singularOperatorTestBound» : _root_.«Specs».«AN06».«Weighted».«SingularOperatorTestBound» :=
  @_root_.«AN06».«Weighted».«singularOperatorTestBound_conditional» (@_root_.«AN06».«Weighted».«goodLambda»)

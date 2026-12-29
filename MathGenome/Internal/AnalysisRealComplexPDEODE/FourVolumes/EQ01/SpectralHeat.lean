import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpectralHeat
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.PositiveSpectrum
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SemigroupFacts
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.SelfAdjointSmoothing
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.GeneratorDeterminesSemigroup
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.EulerAndTrotterProducts
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
open ExpandedFA ExpandedFA.Semigroups ExpandedFA.Unbounded Filter
open OperatorDomainsSpec MeasurableSpectralCalculus EulerTrotterSpec
open scoped NNReal Topology
namespace FourVolumes.EQ01.SpectralHeat
open PositiveOperators.Expected
universe u
private abbrev BM := RealNonnegativeSpectralCalculus.IsBoundedMeasurable
private def q (r : ℝ) (s : ℝ≥0) := (r + (s : ℝ))⁻¹
private def p (r : ℝ) (s : ℝ≥0) := (s : ℝ) * q r s
private lemma bq {r : ℝ} (hr : 0 < r) : BM (q r) := by
  refine ⟨by unfold q; fun_prop, r⁻¹, fun s => ?_⟩
  unfold q
  rw [abs_of_pos (by positivity)]
  exact inv_anti₀ hr (le_add_of_nonneg_right s.2)
private lemma bp {r : ℝ} (hr : 0 < r) : BM (p r) := by
  refine ⟨by unfold p q; fun_prop, 1, fun s => ?_⟩
  unfold p q
  rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left hr.le)

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]

private abbrev total (L : H →L[𝕜] H) := L.toLinearMap.toPMap ⊤

-- Only the product s/(r+s) needs the unbounded calculus. The remaining
-- operations use real-valued bounded symbols in either scalar field.
private structure Laws (A : Operator 𝕜 H H) (B : (ℝ≥0 → ℝ) → H →L[𝕜] H) : Prop where
  one : B 1 = 1
  add : ∀ f g, BM f → BM g → B (f + g) = B f + B g
  scale : ∀ r : ℝ, ∀ f, BM f → B (r • f) = algebraMap ℝ 𝕜 r • B f
  mul : ∀ f g, BM f → BM g → B (f * g) = B f * B g
  prod : ∀ r, 0 < r →
    (productValue A (total (B (q r)))).domain = ⊤ ∧
    productValue A (total (B (q r))) ≤ total (B (p r))
  lim : ∀ (a : ℕ → ℝ≥0 → ℝ) (f : ℝ≥0 → ℝ), (∀ n, Measurable (a n)) →
    (∀ n s, |a n s| ≤ 1) → (∀ s, Tendsto (fun n => a n s) atTop (𝓝 (f s))) →
    ∀ x, Tendsto (fun n => B (a n) x) atTop (𝓝 (B f x))

variable {A : Operator 𝕜 H H} {B : (ℝ≥0 → ℝ) → H →L[𝕜] H}
-- The domain product gives a right inverse. The Laplace resolvent supplies
-- the left inverse on exactly that domain, hence identifies the two maps.
private theorem resolve (L : Laws A B) (T : C0Semigroup 𝕜 H)
    (hT : IsHeatSemigroupValue A T) (r : ℝ) (hr : 0 < r) :
    let z := algebraMap ℝ 𝕜 r
    z ∈ resolventSetValue (-A) ∧ resolventValue z (-A) = B (q r) ∧
    ∃ R : ResolventInverse (-A) z, R.inverse = B (q r) := by
  have h : algebraMap ℝ 𝕜 r ∈ resolventSetValue (-A) ∧
      ∃ R : ResolventInverse (-A) (algebraMap ℝ 𝕜 r),
        R.inverse = resolventValue (algebraMap ℝ 𝕜 r) (-A) := by
    rw [← hT.1]
    have hh := SemigroupFacts.laplace_resolvent T 1 0 r
      (fun t => by simpa using hT.2 t) hr
    exact ⟨hh.1, hh.2.1⟩
  obtain ⟨hs, R, hR⟩ := h
  have hb : algebraMap ℝ 𝕜 r • B (q r) + B (p r) = 1 := by
    have hq : BM (r • q r) := by
      refine ⟨measurable_const.mul (bq hr).1, 1, fun s => ?_⟩
      change |r * (r + (s : ℝ))⁻¹| ≤ 1
      rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right s.2)
    rw [← L.scale r _ (bq hr), ← L.add _ _ hq (bp hr), ← L.one]
    congr 1
    funext s
    change r * (r + (s : ℝ))⁻¹ + (s : ℝ) * (r + (s : ℝ))⁻¹ = 1
    rw [← add_mul, mul_inv_cancel₀ (by positivity)]
  have he : R.inverse = B (q r) := by
    ext x
    obtain ⟨hd, hl⟩ := L.prod r hr
    have hx : x ∈ (productValue A (total (B (q r)))).domain := hd.symm ▸ Submodule.mem_top
    have hm : B (q r) x ∈ A.domain := hx.choose_spec
    have ha : A ⟨_, hm⟩ = B (p r) x := LinearPMap.apply_comp_inclusion hl ⟨x,hx⟩
    have hi := R.left_inverse ⟨_, hm⟩
    change R.inverse (algebraMap ℝ 𝕜 r • B (q r) x - -A ⟨_,hm⟩) = B (q r) x at hi
    rw [sub_neg_eq_add, ha] at hi
    have hh := DFunLike.congr_fun hb x
    change algebraMap ℝ 𝕜 r • B (q r) x + B (p r) x = x at hh
    rwa [hh] at hi
  exact ⟨hs, hR.symm.trans he, R, he⟩

private def step (h s : ℝ≥0) : ℝ := (1 + (h : ℝ) * s)⁻¹

private lemma stepBM (h : ℝ≥0) (n : ℕ) :
    Measurable (step h ^ n) ∧ ∀ s, |(step h ^ n) s| ≤ 1 := by
  refine ⟨(show Measurable (step h) by unfold step; fun_prop).pow_const n, fun s => ?_⟩
  rw [Pi.pow_apply, abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  unfold step
  rw [abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

private theorem stepEq (L : Laws A B) (T : C0Semigroup 𝕜 H)
    (hT : IsHeatSemigroupValue A T) (h : ℝ≥0) :
    implicitStep (-A) h = B (step h) := by
  unfold implicitStep
  split
  next hz =>
    subst h
    have he : step 0 = 1 := by ext; simp [step]
    rw [he, L.one]; rfl
  next hz =>
    have hp : 0 < (h : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hz)
    have hr := inv_pos.mpr hp
    rw [(resolve L T hT _ hr).2.1, ← L.scale _ _ (bq hr)]
    congr 1
    funext s
    change (h : ℝ)⁻¹ * ((h : ℝ)⁻¹ + (s : ℝ))⁻¹ = (1 + (h : ℝ) * s)⁻¹
    rw [← mul_inv, mul_add, mul_inv_cancel₀ hp.ne']

omit [CompleteSpace H] in
private theorem powers (L : Laws A B) (h : ℝ≥0) (n : ℕ) :
    B (step h ^ n) = B (step h) ^ n := by
  have bm : ∀ k : ℕ, BM (step h ^ k) :=
    fun k => ⟨(stepBM h k).1, 1, (stepBM h k).2⟩
  induction n with
  | zero => simpa using L.one
  | succ n ih =>
    rw [pow_succ, L.mul _ _ (bm n) (by simpa using bm 1), ih, pow_succ]

-- The implicit Euler powers converge strongly by the semigroup formula
-- and also by bounded pointwise convergence in the spectral calculus.
private theorem identify (L : Laws A B) (T : C0Semigroup 𝕜 H)
    (hT : IsHeatSemigroupValue A T) (t : ℝ≥0) :
    T.operators t = B (fun s => Real.exp (-(t : ℝ) * s)) := by
  ext x
  have ht := (EulerAndTrotterProducts.implicit_euler_formula T hT.2 x t t.2).tendsto_at
    (show (t : ℝ) ∈ Set.Icc 0 (t : ℝ) from ⟨t.2, le_rfl⟩)
  have hg : C0SemigroupSpec.generatorValue T = -A := hT.1
  simp only [hg, Real.toNNReal_coe, stepEq L T hT, ← powers L] at ht
  apply tendsto_nhds_unique ht
  refine L.lim _ _ (fun n => (stepBM _ n).1) (fun n => (stepBM _ n).2) ?_ x
  intro s
  have hu := (Real.tendsto_one_add_div_pow_exp ((t : ℝ) * s)).inv₀ (Real.exp_pos _).ne'
  rw [neg_mul, Real.exp_neg]
  apply hu.congr
  intro n
  rw [Pi.pow_apply, step, Real.coe_toNNReal _ (by positivity), inv_pow, div_mul_eq_mul_div]

private theorem finish (L : Laws A B) (T : C0Semigroup 𝕜 H)
    (hT : SelfAdjointSmoothing.SmoothingConclusion A T) : Expected.Conclusion A B := by
  have hc : IsHeatSemigroupValue A T := ⟨hT.1, fun t => (hT.2.1 t).2⟩
  have he : ∃ U, IsHeatSemigroupValue A U := ⟨T, hc⟩
  have eq : heatValue A = he.choose.operators := by
    unfold heatValue
    rw [dite_eq_left he]
  refine ⟨⟨_, he.choose_spec, eq.symm⟩, ?_, ?_, resolve L T hc⟩
  · intro U hU
    rw [eq]
    exact funext (GeneratorDeterminesSemigroup.generator_determines_semigroup U _
      (hU.trans he.choose_spec.1.symm))
  · rw [eq]
    exact identify L _ he.choose_spec

theorem realHeat : Expected.realHeat.{u} := by
  intro H _ _ _ A ha C he
  obtain ⟨T, ht⟩ := SelfAdjointSmoothing.selfadjoint_smoothing.1 A ha
  refine finish ⟨C.bounded_one, C.bounded_add, C.bounded_smul, C.bounded_mul,
    ?_, fun _ _ hm hb hl => PositiveSpectrum.realPointwise C hm hb hl⟩ T ht
  intro r hr
  have hm : Measurable RealNonnegativeSpectralCalculus.coordinate := by unfold RealNonnegativeSpectralCalculus.coordinate; fun_prop
  have hd := C.product_domain _ _ hm (bq hr).1
  have hl := C.product_le _ _ hm (bq hr).1
  have ep : RealNonnegativeSpectralCalculus.coordinate * q r = p r := rfl
  rw [ep, he, C.bounded_agrees _ (bq hr), C.bounded_agrees _ (bp hr)] at hd hl
  exact ⟨hd.trans (inf_idem _), hl⟩

private def liftR (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℂ := f s
private lemma liftBM {f : ℝ≥0 → ℝ} (hf : BM f) :
    SpectralMeasure.Spec.IsBoundedMeasurable (liftR f) := by
  obtain ⟨hm,M,hM⟩ := hf
  exact ⟨Complex.measurable_ofReal.comp hm, M, fun s => by
    simpa [liftR] using hM s⟩

theorem complexHeat : Expected.complexHeat.{u} := by
  intro H _ _ _ A ha E C he
  obtain ⟨T, ht, _⟩ := SelfAdjointSmoothing.selfadjoint_smoothing.2 A ha
  refine finish (B := fun f => C.integral (liftR f))
    ⟨?_, ?_, ?_, ?_, ?_, fun _ _ hm hb hl =>
      PositiveSpectrum.complexRealPointwise C hm hb hl⟩ T ht
  · have e : liftR 1 = fun _ => 1 := by funext; simp [liftR]
    rw [e, C.one]
  · intro f g hf hg
    have e : liftR (f + g) = liftR f + liftR g := by funext; simp [liftR]
    rw [e, C.add _ _ (liftBM hf) (liftBM hg)]
  · intro r f hf
    have e : liftR (r • f) = algebraMap ℝ ℂ r • liftR f := by
      funext; simp [liftR]
    rw [e, C.smul _ _ (liftBM hf)]
  · intro f g hf hg
    have e : liftR (f * g) = liftR f * liftR g := by funext; simp [liftR]
    rw [e, C.mul _ _ (liftBM hf) (liftBM hg)]
  · intro r hr
    have hm : Measurable (fun s : ℝ≥0 => ((s : ℝ) : ℂ)) := by fun_prop
    obtain ⟨hd, hl⟩ := SpectralProductAndSumDomains.product_rule C _ _ hm (liftBM (bq hr)).1
    have ep : (fun s : ℝ≥0 => ((s : ℝ) : ℂ)) * liftR (q r) = liftR (p r) := by
      funext; simp [liftR, p]
    rw [ep, he, RealNonnegativeSpectralCalculus.measurableIntegral_bounded_eq C _
      (liftBM (bq hr)), RealNonnegativeSpectralCalculus.measurableIntegral_bounded_eq C _
      (liftBM (bp hr))] at hd hl
    exact ⟨hd.trans (inf_idem _), hl⟩

end FourVolumes.EQ01.SpectralHeat

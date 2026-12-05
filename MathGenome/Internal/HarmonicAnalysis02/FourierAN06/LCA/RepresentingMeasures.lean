import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.FourierDensity
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.RepresentingMeasures
import MathGenome.Internal.RealAnalysis.D11.Ch19.CzeroDuality
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecificLimits.Basic

/-! The cross-density identity for Fourier–Stieltjes representing measures. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate CompactlySupported ENNReal NNReal Topology ZeroAtInfty

namespace FourierAN06.LCA

open D11.Ch14.ScalarIntegration
open D11.Ch14.TotalVariation (totalVariation complex_finite)
open ContinuousLinearMap (lsmul compL)

universe u v

section ComplexDensity

variable {X : Type u} [MeasurableSpace X]

/-- Multiply a complex measure by a weight using the complex pairing integral. -/
def complexDensity (ν : ComplexMeasure X) (w : X → ℂ) : ComplexMeasure X :=
  ν.withDensity w (ContinuousLinearMap.mul ℝ ℂ)

private abbrev complexMul := ContinuousLinearMap.mul ℝ ℂ

private abbrev realPairing : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (lsmul ℝ ℝ).flip

private theorem setToFun_congr_measure_and_setFunction {m n : Measure X}
    {A B : Set X → ℂ →L[ℝ] ℂ}
    (hA : DominatedFinMeasAdditive m A 1) (hB : DominatedFinMeasAdditive n B 1)
    (hm : m = n) (hAB : A = B) (f : X → ℂ) :
    setToFun m A hA f = setToFun n B hB f := by
  subst n
  subst B
  rfl

private theorem integral_pairing_of_transpose_eq {f : X → ℂ}
    {ν : ComplexMeasure X} {η : SignedMeasure X}
    {B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ} {C : ℂ →L[ℝ] ℝ →L[ℝ] ℂ}
    (hf : ν.Integrable f) (hf' : η.Integrable f)
    (h : ν.transpose B = η.transpose C) :
    ν.integral f B = η.integral f C := by
  rw [VectorMeasure.integral_eq_setToFun_transpose (B := B) hf,
    VectorMeasure.integral_eq_setToFun_transpose (B := C) hf']
  exact setToFun_congr_measure_and_setFunction _ _
    (congrArg (VectorMeasure.variation (V := ℂ →L[ℝ] ℂ)) h)
    (congrArg (fun τ : VectorMeasure X (ℂ →L[ℝ] ℂ) => (τ : Set X → ℂ →L[ℝ] ℂ)) h) f

private theorem complexIntegral_eq_vectorIntegral (ν : ComplexMeasure X) (f : X → ℂ)
    (hf : complexIntegrable ν f) : complexIntegral ν f hf = ν.integral f complexMul := by
  obtain ⟨hr, hi⟩ := complex_parts_integrable ν f hf
  have hv : ν.Integrable f := (complexIntegrable_iff ν f).mp hf |>.2
  have hvr : ν.re.Integrable f := (signedIntegrable_iff ν.re f).mp hr |>.2
  have hvi : ν.im.Integrable f := (signedIntegrable_iff ν.im f).mp hi |>.2
  let I_mul : ℂ →L[ℝ] ℂ := complexMul Complex.I
  let A : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    ((compL ℝ ℂ ℝ ℂ).flip Complex.reCLM) ∘L realPairing
  let C : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (compL ℝ ℝ ℂ ℂ I_mul) ∘L realPairing
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ((compL ℝ ℂ ℝ ℂ).flip Complex.imCLM) ∘L C
  have hA : ν.transpose A = ν.re.transpose realPairing := by
    ext s hs : 1
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hB : ν.transpose B = ν.im.transpose C := by
    ext s hs : 1
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hmul : A + B = complexMul := by
    ext z w
    change w.re • z + Complex.I * (w.im • z) = z * w
    simp only [Complex.real_smul]
    calc
      _ = z * (↑w.re + ↑w.im * Complex.I) := by ring
      _ = _ := by rw [Complex.re_add_im]
  rw [complexIntegral_eq_parts ν f hf hr hi, signedIntegral_eq_native ν.re f hr,
    signedIntegral_eq_native ν.im f hi, ← hmul, VectorMeasure.integral_add_cbm hv,
    integral_pairing_of_transpose_eq hv hvr hA, integral_pairing_of_transpose_eq hv hvi hB]
  congr 1
  exact VectorMeasure.continuousLinearMap_apply_integral (C := I_mul) hvi

/-- On a measurable set, the weighted mass is the D11 integral of the
weight multiplied by the indicator of that set. -/
theorem complexDensity_apply (ν : ComplexMeasure X) {w : X → ℂ}
    (hw : complexIntegrable ν w) {s : Set X} (hs : MeasurableSet s)
    (hws : complexIntegrable ν (s.indicator w)) :
    complexDensity ν w s = complexIntegral ν (s.indicator w) hws := by
  rw [complexDensity, VectorMeasure.withDensity_apply ((complexIntegrable_iff ν w).mp hw).2,
    ← VectorMeasure.integral_indicator hs, complexIntegral_eq_vectorIntegral]

private theorem integrable_mul_of_bound {m : Measure X} {g w : X → ℂ}
    (hg : Integrable g m) (hw : AEStronglyMeasurable w m)
    {C : ℝ} (hb : ∀ x, ‖w x‖ ≤ C) :
    Integrable (fun x => w x * g x) m :=
  hg.bdd_mul hw (Eventually.of_forall hb)

private theorem integrable_bounded_measurable {m : Measure X} [IsFiniteMeasure m]
    {w : X → ℂ} (hw : Measurable w) {C : ℝ} (hb : ∀ x, ‖w x‖ ≤ C) :
    Integrable w m :=
  Integrable.of_bound hw.aestronglyMeasurable C (Eventually.of_forall hb)

private theorem complexIntegrable_bounded (ν : ComplexMeasure X)
    {w : X → ℂ} (hw : Measurable w) {C : ℝ} (hb : ∀ x, ‖w x‖ ≤ C) :
    complexIntegrable ν w := by
  let := complex_finite ν
  exact (complexIntegrable_iff ν w).mpr ⟨hw, integrable_bounded_measurable hw hb⟩

private theorem complexIntegral_withDensity (m : Measure X) {g w : X → ℂ}
    (hg : Integrable g m) (hw : Measurable w) {C : ℝ} (hb : ∀ x, ‖w x‖ ≤ C) :
    complexIntegral (m.withDensityᵥ g) w
      (complexIntegrable_bounded (m.withDensityᵥ g) hw hb) =
      ∫ x, w x * g x ∂m := by
  let r := fun x => (g x).re
  let i := fun x => (g x).im
  have hr : Integrable r m := Complex.reCLM.integrable_comp hg
  have hi : Integrable i m := Complex.imCLM.integrable_comp hg
  let m₁ := m.withDensity (fun x => ENNReal.ofReal (r x))
  let m₂ := m.withDensity (fun x => ENNReal.ofReal (-r x))
  let m₃ := m.withDensity (fun x => ENNReal.ofReal (i x))
  let m₄ := m.withDensity (fun x => ENNReal.ofReal (-i x))
  let : IsFiniteMeasure m₁ := isFiniteMeasure_withDensity_ofReal hr.2
  let : IsFiniteMeasure m₂ := isFiniteMeasure_withDensity_ofReal hr.neg.2
  let : IsFiniteMeasure m₃ := isFiniteMeasure_withDensity_ofReal hi.2
  let : IsFiniteMeasure m₄ := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hν (s : Set X) (hs : MeasurableSet s) :
      m.withDensityᵥ g s = ((m₁ s).toReal : ℂ) - ((m₂ s).toReal : ℂ) +
        Complex.I * (((m₃ s).toReal : ℂ) - ((m₄ s).toReal : ℂ)) := by
    rw [withDensityᵥ_apply hg hs]
    nth_rw 1 [← Complex.re_add_im (∫ x in s, g x ∂m)]
    rw [← Complex.reCLM_apply, ← Complex.imCLM_apply,
      ← Complex.reCLM.integral_comp_comm hg.integrableOn,
      ← Complex.imCLM.integral_comp_comm hg.integrableOn]
    change ((∫ x in s, r x ∂m : ℝ) : ℂ) + ((∫ x in s, i x ∂m : ℝ) : ℂ) * Complex.I = _
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hr.integrableOn,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.integrableOn]
    push_cast
    simp [m₁, m₂, m₃, m₄, MeasureTheory.withDensity_apply _ hs, mul_comm]
  rw [complex_decomposition_independent _ _ _ m₁ m₂ m₃ m₄ hν
    (integrable_bounded_measurable hw hb) (integrable_bounded_measurable hw hb)
    (integrable_bounded_measurable hw hb) (integrable_bounded_measurable hw hb)]
  have hd (a : X → ℝ) (ha : Integrable a m) :
      (∫ x, w x ∂(m.withDensity (fun x => ENNReal.ofReal (a x)))) =
        ∫ x, (max (a x) 0) • w x ∂m := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      ha.aestronglyMeasurable.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => by simp)]
    simp [ENNReal.toReal_ofReal']
  rw [hd r hr, hd (fun x => -r x) hr.neg, hd i hi, hd (fun x => -i x) hi.neg]
  have hInt (a : X → ℝ) (ha : Integrable a m) :
      Integrable (fun x => max (a x) 0 • w x) m := by
    apply (ha.sup (integrable_zero _ _ _)).smul_bdd C hw.aestronglyMeasurable
    exact Eventually.of_forall hb
  rw [← integral_sub (hInt r hr) (hInt (fun x => -r x) hr.neg),
    ← integral_sub (hInt i hi) (hInt (fun x => -i x) hi.neg)]
  have hsub (a : ℝ) : max a 0 - max (-a) 0 = a := by
    rcases le_total 0 a with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  simp only [← sub_smul, hsub]
  have hsmul (a : X → ℝ) (ha : Integrable a m) :
      Integrable (fun x => a x • w x) m :=
    ha.smul_bdd C hw.aestronglyMeasurable (Eventually.of_forall hb)
  rw [← integral_const_mul, ← integral_add (hsmul r hr) ((hsmul i hi).const_mul _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change r x • w x + Complex.I * (i x • w x) = w x * g x
    simp only [Complex.real_smul, r, i]
    calc
      _ = w x * (↑(g x).re + ↑(g x).im * Complex.I) := by ring
      _ = _ := by rw [Complex.re_add_im]

/-- Successive multiplication of the density with a bounded Borel weight. -/
theorem complexDensity_withDensity (m : Measure X) (g w : X → ℂ)
    (hg : Integrable g m) (hw : Measurable w) (hb : ∃ C : ℝ, ∀ x, ‖w x‖ ≤ C) :
    complexDensity (m.withDensityᵥ g) w = m.withDensityᵥ (fun x => w x * g x) := by
  obtain ⟨C, hC⟩ := hb
  ext s hs : 1
  have hCs (x : X) : ‖s.indicator w x‖ ≤ max C 0 := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact (hC x).trans (le_max_left _ _)
    · simp [indicator_of_notMem hx]
  rw [complexDensity_apply _ (complexIntegrable_bounded _ hw hC) hs
    (complexIntegrable_bounded _ (hw.indicator hs) hCs),
    complexIntegral_withDensity m hg (hw.indicator hs) hCs,
    withDensityᵥ_apply (integrable_mul_of_bound hg hw.aestronglyMeasurable hC) hs,
    ← integral_indicator hs]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ s <;> simp [indicator, hx]

private theorem measureToComplex_eq_withDensity_one (m : Measure X) [IsFiniteMeasure m] :
    measureToComplex m = m.withDensityᵥ (fun _ => (1 : ℂ)) := by
  ext s hs : 1
  rw [measureToComplex, SignedMeasure.toComplexMeasure_apply,
    Measure.toSignedMeasure_apply_measurable hs, withDensityᵥ_apply (integrable_const _) hs]
  apply Complex.ext <;> simp [measureReal_def]

/-- Weighting a finite positive measure agrees with the Bochner density,
including for integrable weights that are unbounded. -/
theorem complexDensity_ofMeasure (m : Measure X) [IsFiniteMeasure m]
    (w : X → ℂ) (hw : Integrable w m) :
    complexDensity (measureToComplex m) w = m.withDensityᵥ w := by
  let ν := measureToComplex m
  have hv : ν.variation = m := by
    change (measureToComplex m).variation = m
    rw [measureToComplex_eq_withDensity_one m, Measure.variation_withDensityᵥ (integrable_const _)]
    simp
  have hi : ν.Integrable w := by
    simpa only [VectorMeasure.Integrable, hv] using hw
  ext s hs : 1
  rw [complexDensity, VectorMeasure.withDensity_apply hi, ← VectorMeasure.integral_indicator hs,
    withDensityᵥ_apply hw hs, ← integral_indicator hs, ← VectorMeasure.integral_toSignedMeasure]
  apply integral_pairing_of_transpose_eq
  · exact Integrable.indicator hi hs
  · simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      Integrable.indicator hw hs
  · ext t ht : 1
    apply ContinuousLinearMap.ext
    intro z
    simp only [transpose_eq_cbmApplyMeasure, cbmApplyMeasure_apply]
    change z * (measureToComplex m t) = m.toSignedMeasure t • z
    rw [measureToComplex, SignedMeasure.toComplexMeasure_apply]
    simp only [zero_apply, Complex.real_smul]
    rw [mul_comm z]
    congr 1

/-- A nonnegative weight on a finite positive measure agrees with the ordinary
positive-measure density whenever that density is finite. -/
theorem complexDensity_ofMeasure_nonnegative (m : Measure X) [IsFiniteMeasure m]
    (w : X → ℝ≥0) (hw : AEMeasurable w m)
    [IsFiniteMeasure (m.withDensity (fun x => (w x : ℝ≥0∞)))] :
    complexDensity (measureToComplex m) (fun x => ((w x : ℝ) : ℂ)) =
      measureToComplex (m.withDensity (fun x => (w x : ℝ≥0∞))) := by
  have hi : Integrable (w • (fun _ => (1 : ℂ))) m :=
    (integrable_withDensity_iff_integrable_smul₀ hw).mp (integrable_const _)
  have hFun : (fun x => ((w x : ℝ) : ℂ)) = w • (fun _ => (1 : ℂ)) := by
    funext x
    simp [NNReal.smul_def, Complex.real_smul]
  rw [hFun, complexDensity_ofMeasure _ _ hi,
    withDensityᵥ_smul_eq_withDensityᵥ_withDensity hw hi,
    ← measureToComplex_eq_withDensity_one]

end ComplexDensity

section Fubini

open ExpandedFA.BanachAlgebra.GroupAlgebraCharacters (exists_compact_continuous_approximation)

variable {X : Type u} {Y : Type v}
  [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem exists_ae_tendsto_compact (m : Measure X) [m.Regular]
    {f : X → ℂ} (hf : Integrable f m) :
    ∃ a : ℕ → C_c(X, ℂ), ∀ᵐ x ∂m, Tendsto (fun n => a n x) atTop (𝓝 (f x)) := by
  classical
  have hApprox (n : ℕ) := exists_compact_continuous_approximation
    ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hf)
    (pow_ne_zero n (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0))
  choose a ha hn hc hi using hApprox
  have ht : Tendsto (fun n => eLpNorm (a n - f) 1 m) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
    · exact fun _ => zero_le
    · intro n
      change eLpNorm (a n - f) 1 m ≤ _
      rw [eLpNorm_sub_comm]
      exact hn n
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht).exists_seq_tendsto_ae
  exact ⟨fun n => ⟨⟨a (s n), hc (s n)⟩, ha (s n)⟩, hs⟩

/-- Fubini for a bounded continuous kernel multiplied by two integrable factors.
Only the restrictions to the essential supports of the factors are σ-finite.
On their product the compactly supported approximants supply joint measurability. -/
private theorem integral_swap_weighted_kernel (m : Measure X) (n : Measure Y)
    [m.Regular] [n.Regular] {f : X → ℂ} {g : Y → ℂ} (hf : Integrable f m) (hg : Integrable g n)
    {K : X × Y → ℂ} (hK : Continuous K) {C : ℝ} (hC : ∀ p, ‖K p‖ ≤ C) :
    (∫ x, ∫ y, f x * g y * K (x, y) ∂n ∂m) =
      ∫ y, ∫ x, f x * g y * K (x, y) ∂m ∂n := by
  obtain ⟨s, hs, hfs, hms⟩ := hf.aefinStronglyMeasurable.exists_set_sigmaFinite
  obtain ⟨t, ht, hgt, hnt⟩ := hg.aefinStronglyMeasurable.exists_set_sigmaFinite
  let k : X → Y → ℂ := fun x y => f x * g y * K (x, y)
  have hleft (y : Y) : (∫ x in s, k x y ∂m) = ∫ x, k x y ∂m := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    apply (ae_restrict_iff' hs.compl).mp
    filter_upwards [hfs] with x hx
    simp [k, hx]
  have hright (x : X) : (∫ y in t, k x y ∂n) = ∫ y, k x y ∂n := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    apply (ae_restrict_iff' ht.compl).mp
    filter_upwards [hgt] with y hy
    simp [k, hy]
  have hOuterX : (∫ x in s, ∫ y in t, k x y ∂n ∂m) =
      ∫ x, ∫ y in t, k x y ∂n ∂m := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    apply (ae_restrict_iff' hs.compl).mp
    filter_upwards [hfs] with x hx
    simp [k, hx]
  have hOuterY : (∫ y in t, ∫ x in s, k x y ∂m ∂n) =
      ∫ y, ∫ x in s, k x y ∂m ∂n := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    apply (ae_restrict_iff' ht.compl).mp
    filter_upwards [hgt] with y hy
    simp [k, hy]
  suffices h : Integrable (Function.uncurry k) ((m.restrict s).prod (n.restrict t)) by
    calc
      _ = ∫ x, ∫ y in t, k x y ∂n ∂m := by
        change (∫ x, ∫ y, k x y ∂n ∂m) = _
        simp only [hright]
      _ = ∫ x in s, ∫ y in t, k x y ∂n ∂m := hOuterX.symm
      _ = ∫ y in t, ∫ x in s, k x y ∂m ∂n := integral_integral_swap h
      _ = ∫ y, ∫ x in s, k x y ∂m ∂n := hOuterY
      _ = _ := by
        change _ = (∫ y, ∫ x, k x y ∂m ∂n)
        simp only [hleft]
  obtain ⟨a, ha⟩ := exists_ae_tendsto_compact m hf
  obtain ⟨b, hb⟩ := exists_ae_tendsto_compact n hg
  let kₙ (j : ℕ) (p : X × Y) := a j p.1 * b j p.2 * K p
  have kₙ_meas (j : ℕ) : StronglyMeasurable (kₙ j) := by
    have hc : Continuous (kₙ j) :=
      (((a j).continuous.comp continuous_fst).mul ((b j).continuous.comp continuous_snd)).mul hK
    have hsupp : HasCompactSupport (kₙ j) := by
      refine HasCompactSupport.intro' ((a j).hasCompactSupport.prod (b j).hasCompactSupport)
        (IsClosed.prod (isClosed_tsupport _) (isClosed_tsupport _)) ?_
      intro p hp
      by_cases h₁ : p.1 ∈ tsupport (a j : X → ℂ)
      · have h₂ : p.2 ∉ tsupport (b j : Y → ℂ) := fun hh => hp ⟨h₁, hh⟩
        simp [kₙ, image_eq_zero_of_notMem_tsupport h₂]
      · simp [kₙ, image_eq_zero_of_notMem_tsupport h₁]
    exact hsupp.stronglyMeasurable_of_prod hc
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := m.restrict s) (ν := n.restrict t)).tendsto_ae
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := m.restrict s) (ν := n.restrict t)).tendsto_ae
  have hk : AEStronglyMeasurable (Function.uncurry k) ((m.restrict s).prod (n.restrict t)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun j => (kₙ_meas j).aestronglyMeasurable) ?_
    filter_upwards [h₁.eventually (ae_restrict_of_ae ha), h₂.eventually (ae_restrict_of_ae hb)]
      with p hp₁ hp₂
    exact (hp₁.mul hp₂).mul tendsto_const_nhds
  refine (((hf.restrict (s := s)).mul_prod (hg.restrict (s := t))).norm.const_mul C).mono' hk ?_
  exact Eventually.of_forall fun p => by
    rw [Function.uncurry_apply_pair, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _)).trans_eq (mul_comm _ _)

end Fubini

section FourierPairing

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

local notation "Gdual" => PontryaginDual G

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_characterEval_joint :
    Continuous (fun p : Gdual × G => characterEval p.2 p.1) :=
  continuous_subtype_val.comp
    (show Continuous (fun p : (G →ₜ* Circle) × G => p.1 p.2) from continuous_eval)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem characterEval_inv_mul (x z : G) (χ : Gdual) :
    characterEval (x⁻¹ * z) χ = conj (characterEval x χ) * characterEval z χ := by
  simp only [characterEval, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] in
private theorem norm_fourierIntegral_le_l1 (μ : Measure G) (f : G → ℂ) (χ : Gdual) :
    ‖fourierIntegral μ f χ‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  change ‖∫ x, f x * conj (characterEval x χ) ∂μ‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, Complex.norm_conj, norm_characterEval, mul_one]

private theorem fourier_pairing (μ : Measure G) [μ.Regular]
    (m : Measure Gdual) [m.Regular] {f : G → ℂ} {d : Gdual → ℂ}
    (hf : Integrable f μ) (hd : Integrable d m) (z : G) :
    (∫ χ, characterEval z χ * (fourierIntegral μ f χ * d χ) ∂m) =
      ∫ x, f x * (∫ χ, characterEval (x⁻¹ * z) χ * d χ ∂m) ∂μ := by
  let K (p : G × Gdual) := characterEval (p.1⁻¹ * z) p.2
  have hK : Continuous K :=
    continuous_characterEval_joint.comp
      (continuous_snd.prodMk (continuous_fst.inv.mul continuous_const))
  have hSwap := integral_swap_weighted_kernel μ m hf hd hK
    (C := 1) (fun p => (norm_characterEval _ _).le)
  calc
    _ = ∫ χ, ∫ x, f x * d χ * K (x, χ) ∂μ ∂m := by
      congr 1 with χ
      change characterEval z χ * ((∫ x, f x * conj (characterEval x χ) ∂μ) * d χ) = _
      rw [← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [K, characterEval_inv_mul]
        ring
    _ = ∫ x, ∫ χ, f x * d χ * K (x, χ) ∂m ∂μ := hSwap.symm
    _ = _ := by
      congr 1 with x
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun χ => by
        change f x * d χ * characterEval (x⁻¹ * z) χ =
          f x * (characterEval (x⁻¹ * z) χ * d χ)
        ring

omit [T2Space G] in
private theorem integral_inv_mul_swap (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (b c : G → ℂ) (z : G) :
    (∫ x, b x * c (x⁻¹ * z) ∂μ) = ∫ x, c x * b (x⁻¹ * z) ∂μ := by
  calc
    _ = ∫ x, b x⁻¹ * c (x * z) ∂μ := by
      simpa only [inv_inv] using
        (integral_inv_eq_self (fun x => b x * c (x⁻¹ * z)) μ).symm
    _ = ∫ x, b (x * z⁻¹)⁻¹ * c (x * z⁻¹ * z) ∂μ :=
      (integral_mul_right_eq_self (μ := μ) (fun x => b x⁻¹ * c (x * z)) z⁻¹).symm
    _ = _ := by
      congr 1 with x
      rw [show x * z⁻¹ * z = x by group, show (x * z⁻¹)⁻¹ = x⁻¹ * z by
        rw [mul_inv_rev, inv_inv, mul_comm], mul_comm]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem inverseComplex_withDensity (m : Measure Gdual) {d : Gdual → ℂ}
    (hd : Integrable d m) (x : G) :
    inverseComplex (m.withDensityᵥ d) x = ∫ χ, characterEval x χ * d χ ∂m :=
  complexIntegral_withDensity m hd (continuous_characterEval x).measurable
    (fun χ => (norm_characterEval x χ).le)

private theorem fourier_test_pairing (μ : Measure G) [μ.Regular]
    (m : Measure Gdual) [m.Regular] {f : G → ℂ} {d : Gdual → ℂ}
    (hf : Integrable f μ) (hd : Integrable d m) :
    (∫ χ, fourierIntegral μ f χ * d χ ∂m) =
      ∫ x, f x * inverseComplex (m.withDensityᵥ d) x⁻¹ ∂μ := by
  have hone (χ : Gdual) : characterEval (1 : G) χ = 1 := by simp [characterEval]
  simpa only [hone, one_mul, mul_one, inverseComplex_withDensity m hd]
    using fourier_pairing μ m hf hd (1 : G)

end FourierPairing

section RadonMeasures

variable {X : Type u} [MeasurableSpace X]

private theorem withDensity_rnDeriv_variation (ν : ComplexMeasure X) :
    ν.variation.withDensityᵥ (ν.rnDeriv ν.variation) = ν := by
  let m := ν.variation
  have : IsFiniteMeasure m := complex_finite ν
  have ha : ν ≪ᵥ m.toENNRealVectorMeasure := ν.absolutelyContinuous
  obtain ⟨hr, hi⟩ := (ComplexMeasure.absolutelyContinuous_ennreal_iff ν _).mp ha
  have hRe := SignedMeasure.withDensityᵥ_rnDeriv_eq ν.re m hr
  have hIm := SignedMeasure.withDensityᵥ_rnDeriv_eq ν.im m hi
  have hd := ν.integrable_rnDeriv m
  ext s hs : 1
  apply Complex.ext
  · rw [withDensityᵥ_apply hd hs, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hd.integrableOn]
    change (∫ x in s, ν.re.rnDeriv m x ∂m) = ν.re s
    rw [← withDensityᵥ_apply (ν.re.integrable_rnDeriv m) hs, hRe]
  · rw [withDensityᵥ_apply hd hs, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hd.integrableOn]
    change (∫ x in s, ν.im.rnDeriv m x ∂m) = ν.im s
    rw [← withDensityᵥ_apply (ν.im.integrable_rnDeriv m) hs, hIm]

end RadonMeasures

section RepresentingMeasures

open D11.Ch19
open D11.Ch19.CzeroDuality (complexMap complex_injective)
open D11.Ch18 (isRadon isRadon_iff_regular)

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

local notation "Gdual" => PontryaginDual G

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem regular_variation_of_isComplexRadon (ν : ComplexMeasure Gdual)
    (hν : isComplexRadon ν) : ν.variation.Regular :=
  (isRadon_iff_regular (totalVariation ν)).mp ((complexRadon_iff_variation ν).mp hν)

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
/-- A bounded Borel weight preserves the Radon property of a complex measure. -/
theorem complexDensity_isComplexRadon (ν : ComplexMeasure Gdual) (hν : isComplexRadon ν)
    {w : Gdual → ℂ} (hw : Measurable w) {C : ℝ} (hC : ∀ χ, ‖w χ‖ ≤ C) :
    isComplexRadon (complexDensity ν w) := by
  have : IsFiniteMeasure ν.variation := complex_finite ν
  let : ν.variation.Regular := regular_variation_of_isComplexRadon ν hν
  let D := ENNReal.ofReal C
  have hD : D ≠ ∞ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (D • ν.variation) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hD.lt_top (measure_lt_top _ _)⟩
  let : (D • ν.variation).Regular := Measure.Regular.smul hD
  apply (complexRadon_iff_variation (complexDensity ν w)).mpr
  apply finite_radon_of_le (D • ν.variation) _
    ((isRadon_iff_regular _).mpr inferInstance)
  change (complexDensity ν w).variation ≤ D • ν.variation
  have hInt : ν.Integrable w := integrable_bounded_measurable hw hC
  have hMul (a b : ℂ) : ‖complexMul a b‖₊ = ‖a‖₊ * ‖b‖₊ := nnnorm_mul a b
  rw [complexDensity, VectorMeasure.variation_withDensity hInt hMul,
    VectorMeasure.variation_transpose_eq _ _ hMul, ← withDensity_const]
  apply withDensity_mono
  exact Eventually.of_forall fun χ => by
    change ‖w χ‖ₑ ≤ ENNReal.ofReal C
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC χ)

private theorem inverseComplex_complexDensity_fourier (μ : Measure G) [μ.Regular]
    (ν : ComplexMeasure Gdual) (hν : isComplexRadon ν) {f : G → ℂ} (hf : Integrable f μ)
    (z : G) :
    inverseComplex (complexDensity ν (fourierIntegral μ f)) z =
      ∫ x, f x * inverseComplex ν (x⁻¹ * z) ∂μ := by
  let m := ν.variation
  let d := ν.rnDeriv m
  let : m.Regular := regular_variation_of_isComplexRadon ν hν
  have hd : Integrable d m := ν.integrable_rnDeriv m
  have hν' : m.withDensityᵥ d = ν := withDensity_rnDeriv_variation ν
  have hw := (continuous_fourierIntegral μ hf).measurable
  have hb := norm_fourierIntegral_le_l1 μ f
  have hwd : Integrable (fun χ => fourierIntegral μ f χ * d χ) m :=
    integrable_mul_of_bound hd hw.aestronglyMeasurable hb
  calc
    _ = inverseComplex (complexDensity (m.withDensityᵥ d) (fourierIntegral μ f)) z := by rw [hν']
    _ = ∫ χ, characterEval z χ * (fourierIntegral μ f χ * d χ) ∂m := by
      rw [complexDensity_withDensity m d _ hd hw ⟨_, hb⟩, inverseComplex_withDensity m hwd]
    _ = ∫ x, f x * (∫ χ, characterEval (x⁻¹ * z) χ * d χ ∂m) ∂μ :=
      fourier_pairing μ m hf hd z
    _ = _ := by simp only [← inverseComplex_withDensity m hd, hν']

private theorem complexMap_fourierCompactC0 (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ν : ComplexMeasure Gdual) (hν : isComplexRadon ν) (f : C_c(G, ℂ)) :
    complexMap ν (fourierCompactC0 μ f) = ∫ x, f x * inverseComplex ν x⁻¹ ∂μ := by
  let m := ν.variation
  let d := ν.rnDeriv m
  let : m.Regular := regular_variation_of_isComplexRadon ν hν
  have hd : Integrable d m := ν.integrable_rnDeriv m
  have hν' : m.withDensityᵥ d = ν := withDensity_rnDeriv_variation ν
  let F := fourierCompactC0 μ f
  calc
    _ = complexMap (m.withDensityᵥ d) F := by rw [hν']
    _ = ∫ χ, F χ * d χ ∂m :=
      complexIntegral_withDensity m hd F.continuous.measurable
        (fun χ => F.toBCF.norm_coe_le_norm χ)
    _ = _ := by
      simp only [F, fourierCompactC0_apply, fourier_test_pairing μ m f.integrable hd, hν']

/-- The two inverse transforms give the same finite measure after weighting each
representing measure by the Fourier transform of the other inverse transform. -/
theorem representing_measures (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (νb νc : ComplexMeasure Gdual) (hνb : isComplexRadon νb) (hνc : isComplexRadon νc)
    (hb : Integrable (inverseComplex νb) μ) (hc : Integrable (inverseComplex νc) μ) :
    complexDensity νc (fourierIntegral μ (inverseComplex νb)) =
      complexDensity νb (fourierIntegral μ (inverseComplex νc)) := by
  let ηc := complexDensity νc (fourierIntegral μ (inverseComplex νb))
  let ηb := complexDensity νb (fourierIntegral μ (inverseComplex νc))
  have hηc : isComplexRadon ηc := complexDensity_isComplexRadon νc hνc
    (continuous_fourierIntegral μ hb).measurable (norm_fourierIntegral_le_l1 μ _)
  have hηb : isComplexRadon ηb := complexDensity_isComplexRadon νb hνb
    (continuous_fourierIntegral μ hc).measurable (norm_fourierIntegral_le_l1 μ _)
  have hEq (z : G) : inverseComplex ηc z = inverseComplex ηb z := by
    dsimp only [ηc, ηb]
    rw [inverseComplex_complexDensity_fourier μ νc hνc hb,
      inverseComplex_complexDensity_fourier μ νb hνb hc]
    exact integral_inv_mul_swap μ _ _ z
  apply complex_injective ηc ηb hηc hηb
  apply DFunLike.coe_injective
  apply (denseRange_fourierCompactC0 μ).equalizer
    (complexMap ηc).continuous (complexMap ηb).continuous
  funext f
  change complexMap ηc (fourierCompactC0 μ f) = complexMap ηb (fourierCompactC0 μ f)
  rw [complexMap_fourierCompactC0 μ ηc hηc f, complexMap_fourierCompactC0 μ ηb hηb f]
  simp only [hEq]

end RepresentingMeasures

end FourierAN06.LCA

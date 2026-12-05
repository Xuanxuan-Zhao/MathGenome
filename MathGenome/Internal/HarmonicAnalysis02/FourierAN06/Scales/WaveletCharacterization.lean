import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.WaveletCharacterization
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.BanachScales
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.TestedBlockSums
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.WaveletAnalysis
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.WaveletSynthesisBound
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.WaveletTestExpansion
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

namespace FourierAN06.Scales

open Specs.AN06.Fourier
open Specs.FourierAN06.Scales
open FourierAN06.Meyer.Spec
  (BinaryType HomogeneousIndex InhomogeneousIndex EuclideanL2 LineFunctions TensorMultiresolution
    WaveletType Translation)

private def truncate {ι : Type*} (t : Finset ι) (a : ι → ℂ) (i : ι) : ℂ := by
  classical
  exact if i ∈ t then a i else 0

private def discard {ι : Type*} (t : Finset ι) (a : ι → ℂ) (i : ι) : ℂ := by
  classical
  exact if i ∈ t then 0 else a i

private theorem enorm_truncate_le {ι : Type*} (t : Finset ι) (a : ι → ℂ) (i : ι) :
    ‖truncate t a i‖ₑ ≤ ‖a i‖ₑ := by
  by_cases h : i ∈ t <;> simp [truncate, h]

private theorem enorm_discard_le {ι : Type*} (t : Finset ι) (a : ι → ℂ) (i : ι) :
    ‖discard t a i‖ₑ ≤ ‖a i‖ₑ := by
  by_cases h : i ∈ t <;> simp [discard, h]

private theorem enorm_truncate_le_discard {ι : Type*} {t u : Finset ι}
    (h : Disjoint t u) (a : ι → ℂ) (i : ι) : ‖truncate u a i‖ₑ ≤ ‖discard t a i‖ₑ := by
  by_cases hi : i ∈ u
  · have ht : i ∉ t := fun ht => Finset.disjoint_left.mp h ht hi
    simp [truncate, discard, hi, ht]
  · simp [truncate, hi]

private def finiteArray {ι : Type*} (t : Finset ι) (a : ι → ℂ) : ι →₀ ℂ :=
  Finsupp.onFinset t (truncate t a) (fun i => by
    by_contra hi
    simp_all [truncate])

private theorem finiteArray_apply {ι : Type*} (t : Finset ι) (a : ι → ℂ) :
    (finiteArray t a : ι → ℂ) = truncate t a := rfl

private theorem finiteArray_sum {ι X : Type*} [AddCommGroup X] [Module ℂ X]
    (t : Finset ι) (a : ι → ℂ) (w : ι → X) :
    (finiteArray t a).sum (fun i c => c • w i) = ∑ i ∈ t, a i • w i := by
  classical
  rw [finiteArray, Finsupp.sum_onFinset]
  · exact Finset.sum_congr rfl fun i hi => by simp [truncate, hi]
  · simp

/-- Completeness, finite synthesis, and vanishing coefficient tails give unconditional
synthesis. The tested basis separates elements of the ambient distribution space. -/
private theorem waveletCharacterization_of_finite_synthesis
    {ι X : Type*} [DecidableEq ι] [AddCommGroup X] [Module ℂ X]
    (N : X → ℝ≥0∞) (C : (ι → ℂ) → ℝ≥0∞) (e : X →ₗ[ℂ] (ι → ℂ)) (w : ι → X)
    (hBanach : IsDyadicBanach N)
    (hmono : ∀ {a b : ι → ℂ}, (∀ i, ‖a i‖ₑ ≤ ‖b i‖ₑ) → C a ≤ C b)
    (hvanish : ∀ a, C a < ∞ → Tendsto (fun t : Finset ι => C (discard t a)) atTop (𝓝 0))
    (A B : ℝ≥0) (hA : 0 < A) (hB : 0 < B)
    (hanalysis : ∀ T, N T < ∞ → C (e T) ≤ A * N T)
    (hsynthesis : ∀ (a : ι → ℂ) (t : Finset ι),
      N (∑ i ∈ t, a i • w i) ≤ B * C (truncate t a))
    (horth : ∀ i j, e (w i) j = if i = j then 1 else 0)
    (hsep : Function.Injective e)
    (htest : ∀ i, ∃ K : ℝ, ∀ T, N T < ∞ → ‖e T i‖ ≤ K * (N T).toReal) :
    WaveletNormCharacterization N C e w := by
  classical
  obtain ⟨S, hS, core, hcomplete⟩ := hBanach
  let : Norm S := ⟨fun x => (N x.1).toReal⟩
  let : NormedAddCommGroup S := NormedAddCommGroup.ofCore core
  let : CompleteSpace S := hcomplete
  have hmem (x : X) : x ∈ S ↔ N x < ∞ := Set.ext_iff.mp hS x
  have hfin (x : S) : N x.1 < ∞ := (hmem x.1).mp x.2
  have hnorm (x : S) : ‖x‖ = (N x.1).toReal := rfl
  have henorm (x : S) : ‖x‖ₑ = N x.1 := by
    rw [← ofReal_norm, hnorm, ENNReal.ofReal_toReal (hfin x).ne]
  have hecont (i : ι) : Continuous (fun x : S => e x.1 i) := by
    obtain ⟨K, hK⟩ := htest i
    let L : S →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (e.comp S.subtype)
    exact (L.mkContinuous K (fun x => hK x.1 (hfin x))).continuous
  have hs (a : ι → ℂ) (ha : C a < ∞) (t : Finset ι) :
      N (∑ i ∈ t, a i • w i) < ∞ :=
    ((hsynthesis a t).trans (mul_le_mul_right (hmono (enorm_truncate_le t a)) _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ha)
  have synthesize (a : ι → ℂ) (ha : C a < ∞) :
      ∃ T, N T < ∞ ∧ N T ≤ B * C a ∧ e T = a ∧
        Tendsto (fun t : Finset ι => N ((∑ i ∈ t, a i • w i) - T)) atTop (𝓝 0) := by
    let f (i : ι) : S := ⟨a i • w i, (hmem _).mpr (by simpa using hs a ha {i})⟩
    have hsum (t : Finset ι) : ((∑ i ∈ t, f i : S) : X) = ∑ i ∈ t, a i • w i := by
      exact map_sum S.subtype f t
    have hconv := (ENNReal.Tendsto.const_mul (hvanish a ha) (a := (B : ℝ≥0∞)) (by simp))
    rw [mul_zero] at hconv
    have hsummable : Summable f := by
      rw [summable_iff_vanishing_norm]
      intro ε hε
      have ht := hconv.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)
      obtain ⟨t, ht⟩ := eventually_atTop.mp ht
      refine ⟨t, fun u hu => ?_⟩
      have hle : N (∑ i ∈ u, a i • w i) ≤ (B : ℝ≥0∞) * C (discard t a) :=
        (hsynthesis a u).trans (mul_le_mul_right (hmono (enorm_truncate_le_discard hu.symm a)) _)
      rw [hnorm, hsum]
      exact ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt (ht t le_rfl))
    obtain ⟨z, hz⟩ := hsummable
    have hzlim : Tendsto (fun t : Finset ι => ∑ i ∈ t, f i) atTop (𝓝 z) := hz
    refine ⟨z.1, hfin z, ?_, ?_, ?_⟩
    · have hb (t : Finset ι) : ‖∑ i ∈ t, f i‖ₑ ≤ (B : ℝ≥0∞) * C a := by
        rw [henorm, hsum]
        exact (hsynthesis a t).trans (mul_le_mul_right (hmono (enorm_truncate_le t a)) _)
      rw [← henorm z]
      exact le_of_tendsto ((continuous_enorm.tendsto z).comp hzlim) (.of_forall hb)
    · funext i
      apply tendsto_nhds_unique ((hecont i).tendsto z |>.comp hzlim)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_finset_mem_atTop i] with t ht
      change a i = e ((∑ j ∈ t, f j : S) : X) i
      rw [hsum, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, horth, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', ite_eq_left ht]
    · have hsub : Tendsto (fun t : Finset ι => (∑ i ∈ t, f i) - z) atTop (𝓝 (0 : S)) := by
        simpa only [sub_self] using hzlim.sub (tendsto_const_nhds (x := z))
      have h := (continuous_enorm.tendsto (0 : S)).comp hsub
      simp only [enorm_zero] at h
      simpa only [Function.comp_def, henorm, Submodule.coe_sub, hsum] using h
  have synthesizeCoefficients (T : X) (hT : C (e T) < ∞) :
      N T ≤ B * C (e T) ∧
        Tendsto (fun t : Finset ι => N ((∑ i ∈ t, e T i • w i) - T)) atTop (𝓝 0) := by
    obtain ⟨R, _, hR, he, hlim⟩ := synthesize (e T) hT
    obtain rfl : R = T := hsep he
    exact ⟨hR, hlim⟩
  refine ⟨A, B, hA, hB, ?_, ?_, fun a ha => ⟨hvanish a ha, hs a ha, synthesize a ha⟩⟩
  · intro T
    constructor
    · by_cases hT : N T < ∞
      · exact hanalysis T hT
      · rw [ENNReal.not_lt_top.mp hT, ENNReal.mul_top (ENNReal.coe_pos.mpr hA).ne']
        exact le_top
    · by_cases hT : C (e T) < ∞
      · exact (synthesizeCoefficients T hT).1
      · rw [ENNReal.not_lt_top.mp hT, ENNReal.mul_top (ENNReal.coe_pos.mpr hB).ne']
        exact le_top
  · intro T hT
    exact (synthesizeCoefficients T
      ((hanalysis T hT).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hT))).2

/-- Dominated convergence in a finite-exponent extended norm, along a countably based filter. -/
private theorem eLpNorm_tendsto_zero_of_dominated {α κ : Type*} [MeasurableSpace α]
    {l : Filter κ} [l.IsCountablyGenerated] {μ : Measure α} {p : ℝ≥0∞}
    (hp : p ≠ 0) (hpt : p ≠ ∞) {u : κ → α → ℝ≥0∞} {v : α → ℝ≥0∞}
    (hu : ∀ k, Measurable (u k)) (hv : Measurable v)
    (hle : ∀ k x, u k x ≤ v x) (hfin : eLpNorm v p μ < ∞)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => u k x) l (𝓝 0)) :
    Tendsto (fun k => eLpNorm (u k) p μ) l (𝓝 0) := by
  have hpos := ENNReal.toReal_pos hp hpt
  have hinv : 0 < 1 / p.toReal := by positivity
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt hv.aestronglyMeasurable,
    ENNReal.rpow_lt_top_iff_of_pos hinv] at hfin
  simp only [enorm_eq_self] at hfin
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (l := l)
    (f := fun _ => 0) (fun x => v x ^ p.toReal)
    (.of_forall fun k => (hu k).pow_const _)
    (.of_forall fun k => .of_forall fun x => ENNReal.rpow_le_rpow (hle k x) hpos.le)
    hfin.ne
    (hlim.mono fun x hx => by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hpos] using
        ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp hx)
  simp only [lintegral_zero] at h
  have h' := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp h
  simpa only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt (hu _).aestronglyMeasurable,
    enorm_eq_self, Function.comp_def, ENNReal.zero_rpow_of_pos hinv] using h'

private theorem eLpNorm_ae_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞) {u : α → ℝ≥0∞}
    (hu : Measurable u) (hfin : eLpNorm u p μ < ∞) :
    ∀ᵐ x ∂μ, u x < ∞ := by
  have hpos := ENNReal.toReal_pos hp hpt
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt hu.aestronglyMeasurable,
    ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / p.toReal)] at hfin
  simp only [enorm_eq_self] at hfin
  exact (ae_lt_top (hu.pow_const p.toReal) hfin.ne).mono fun _ hx =>
    (ENNReal.rpow_lt_top_iff_of_pos hpos).mp hx

/-- Finiteness of the outer norm gives a finite dominating inner norm almost everywhere. -/
private theorem mixed_eLpNorm_tendsto_zero {α β κ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {l : Filter κ} [l.IsCountablyGenerated]
    {μ : Measure α} {ν : Measure β} {p q : ℝ≥0∞}
    (hp : p ≠ 0) (hpt : p ≠ ∞) (hq : q ≠ 0) (hqt : q ≠ ∞)
    {u : κ → α → β → ℝ≥0∞} {v : α → β → ℝ≥0∞}
    (hu : ∀ k x, Measurable (u k x)) (hv : ∀ x, Measurable (v x))
    (hU : ∀ k, Measurable (fun x => eLpNorm (u k x) q ν))
    (hV : Measurable (fun x => eLpNorm (v x) q ν))
    (hle : ∀ k x y, u k x y ≤ v x y)
    (hfin : eLpNorm (fun x => eLpNorm (v x) q ν) p μ < ∞)
    (hlim : ∀ x y, Tendsto (fun k => u k x y) l (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => eLpNorm (u k x) q ν) p μ) l (𝓝 0) := by
  refine eLpNorm_tendsto_zero_of_dominated hp hpt hU hV (fun k x => ?_) hfin ?_
  · exact eLpNorm_mono_enorm (hu k x).aestronglyMeasurable (by simpa only [enorm_eq_self] using hle k x)
  · exact (eLpNorm_ae_lt_top hp hpt hV hfin).mono fun x hx =>
      eLpNorm_tendsto_zero_of_dominated hq hqt (fun k => hu k x) (hv x)
        (fun k y => hle k x y) hx (.of_forall (hlim x))

section CoefficientNorms

variable {ι I : Type*} {d : ℕ} {ε : I → Type*} [∀ j, Fintype (ε j)]

private def weightedStep (level : I → ℤ) (s : ℝ)
    (index : (j : I) → ε j → Translation d → ι)
    (a : ι → ℂ) (j : I) (x : Euclidean d) : ℝ≥0∞ :=
  dyadicWeight s (level j) * coefficientStep (level j) (fun e k => a (index j e k)) x

private theorem weightedStep_measurable (level : I → ℤ) (s : ℝ)
    (index : (j : I) → ε j → Translation d → ι)
    (a : ι → ℂ) (j : I) : Measurable (weightedStep level s index a j) :=
  (coefficientStep_measurable (level j) _).const_mul _

private theorem weightedStep_mono (level : I → ℤ) (s : ℝ)
    (index : (j : I) → ε j → Translation d → ι)
    {a b : ι → ℂ} (hab : ∀ i, ‖a i‖ₑ ≤ ‖b i‖ₑ) (j : I) (x : Euclidean d) :
    weightedStep level s index a j x ≤ weightedStep level s index b j x := by
  obtain ⟨k, hk, _⟩ := waveletCube_partition (level j) x
  simp only [weightedStep, coefficientStep_apply _ _ hk]
  exact mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun e _ => hab _) _) _

/-- At a fixed point and scale, retaining the types on its unique cube kills the tail. -/
private theorem weightedStep_discard_tendsto_zero (level : I → ℤ) (s : ℝ)
    (index : (j : I) → ε j → Translation d → ι)
    (a : ι → ℂ) (j : I) (x : Euclidean d) :
    Tendsto (fun t : Finset ι => weightedStep level s index (discard t a) j x) atTop (𝓝 0) := by
  classical
  obtain ⟨k, hk, _⟩ := waveletCube_partition (level j) x
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Finset.univ.image
    (fun e => index j e k), fun t ht => ?_⟩)
  have hmem (e : ε j) : index j e k ∈ t :=
    ht (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩)
  simp [weightedStep, coefficientStep_apply _ _ hk, discard, hmem]

open private measurable_count_eLpNorm from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.BanachScales

variable [Countable ι] [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]

private theorem coefficientNorm_properties (level : I → ℤ) (s : ℝ)
    (index : (j : I) → ε j → Translation d → ι)
    (p q : ℝ≥0∞) (hp : p ≠ 0) (hpt : p < ∞) (hq : q ≠ 0) (hqt : q < ∞) :
    let steps (a : ι → ℂ) (j : I) :=
      coefficientStep (level j) (fun e k => a (index j e k))
    let B (a : ι → ℂ) := coefficientBesovExpression level s p q (steps a)
    let F (a : ι → ℂ) := coefficientTriebelLizorkinExpression level s p q (steps a)
    ((∀ {a b}, (∀ i, ‖a i‖ₑ ≤ ‖b i‖ₑ) → B a ≤ B b) ∧
      (∀ a, B a < ∞ → Tendsto (fun t : Finset ι => B (discard t a)) atTop (𝓝 0))) ∧
    ((∀ {a b}, (∀ i, ‖a i‖ₑ ≤ ‖b i‖ₑ) → F a ≤ F b) ∧
      (∀ a, F a < ∞ → Tendsto (fun t : Finset ι => F (discard t a)) atTop (𝓝 0))) := by
  let W := weightedStep level s index
  have hm (a j) : Measurable (W a j) := weightedStep_measurable level s index a j
  have hm' (a : ι → ℂ) : Measurable (fun x => eLpNorm (fun j => W a j x) q Measure.count) :=
    measurable_count_eLpNorm (hm a) q hq
  have hB (a : ι → ℂ) :
      coefficientBesovExpression level s p q (fun j =>
        coefficientStep (level j) (fun e k => a (index j e k))) =
        eLpNorm (fun j => eLpNorm (W a j) p volume) q Measure.count := by
    change coefficientSequenceNorm q (fun j => dyadicWeight s (level j) *
      eLpNorm (coefficientStep (level j) (fun e k => a (index j e k))) p volume) = _
    refine (coefficientSequenceNorm_eq_eLpNorm_count q _ hq hqt).trans ?_
    congr 1
    funext j
    exact (eLpNorm_const_mul_ennreal (coefficientStep_measurable (level j) _).aestronglyMeasurable).symm
  have hF (a : ι → ℂ) :
      coefficientTriebelLizorkinExpression level s p q (fun j =>
        coefficientStep (level j) (fun e k => a (index j e k))) =
        eLpNorm (fun x => eLpNorm (fun j => W a j x) q Measure.count) p volume := by
    simp only [Specs.FourierAN06.Scales.coefficientTriebelLizorkinExpression,
      coefficientSequenceNorm_eq_eLpNorm_count q _ hq hqt,
      W, weightedStep]
  dsimp only
  simp_rw [hB, hF]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a b hab
    refine eLpNorm_mono_enorm AEStronglyMeasurable.of_discrete (fun j => ?_)
    simp only [enorm_eq_self]
    exact eLpNorm_mono_enorm (hm a j).aestronglyMeasurable
      (by simpa only [enorm_eq_self] using weightedStep_mono level s index hab j)
  · intro a ha
    exact mixed_eLpNorm_tendsto_zero hq hqt.ne hp hpt.ne
      (fun t j => hm (discard t a) j) (hm a) (fun _ => Measurable.of_discrete)
      Measurable.of_discrete (fun t => weightedStep_mono level s index (enorm_discard_le t a))
      ha (weightedStep_discard_tendsto_zero level s index a)
  · intro a b hab
    refine eLpNorm_mono_enorm (hm' a).aestronglyMeasurable (fun x => ?_)
    simp only [enorm_eq_self]
    exact eLpNorm_mono_enorm AEStronglyMeasurable.of_discrete (fun j => by
      simpa only [enorm_eq_self] using weightedStep_mono level s index hab j x)
  · intro a ha
    exact mixed_eLpNorm_tendsto_zero hp hpt.ne hq hqt.ne
      (fun _ _ => Measurable.of_discrete) (fun _ => Measurable.of_discrete)
      (fun t => hm' (discard t a)) (hm' a)
      (fun t x j => weightedStep_mono level s index (enorm_discard_le t a) j x)
      ha (fun x j => weightedStep_discard_tendsto_zero level s index a j x)

end CoefficientNorms

section Testing

variable {ι X E : Type*} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

private def testAnalysisMap (Q : X →ₗ[ℂ] (E →Lₚₜ[ℂ] ℂ)) (w : ι → E) :
    X →ₗ[ℂ] (ι → ℂ) where
  toFun T i := Q T (w i)
  map_add' T R := by ext i; simp
  map_smul' c T := by ext i; simp

private theorem testAnalysisMap_injective
    (Q : X →ₗ[ℂ] (E →Lₚₜ[ℂ] ℂ)) (hQ : Function.Injective Q) (w : ι → E)
    (a : E → ι → ℂ) (ha : ∀ v, HasSum (fun i => a v i • w i) v) :
    Function.Injective (testAnalysisMap Q w) := by
  intro T R h
  apply hQ
  ext v
  change Q T v = Q R v
  have hT := (ha v).map (Q T : E →L[ℂ] ℂ) (Q T : E →L[ℂ] ℂ).continuous
  have hR := (ha v).map (Q R : E →L[ℂ] ℂ) (Q R : E →L[ℂ] ℂ).continuous
  apply hT.unique
  refine hR.congr_fun fun i => ?_
  change Q T (a v i • w i) = Q R (a v i • w i)
  rw [map_smul, map_smul]
  exact congrArg (fun z : ℂ => a v i • z) (congrFun h i)

end Testing

open scoped InnerProductSpace

private theorem orthonormal_pairing {d : ℕ} {ι : Type*} [DecidableEq ι]
    (w : ι → Schwartz d) (hw : Orthonormal ℂ (fun i => (w i).toLp 2 volume))
    (hr : ∀ i x, (w i x).im = 0) (i j : ι) :
    ((w i : Schwartz d) : Tempered.Distribution d) (w j) = if i = j then 1 else 0 := by
  rw [← orthonormal_iff_ite.mp hw i j, MeasureTheory.L2.inner_def, SchwartzMap.coe_apply]
  apply integral_congr_ae
  filter_upwards [(w i).coeFn_toLp 2 volume, (w j).coeFn_toLp 2 volume] with x hi hj
  rw [hi, hj, RCLike.inner_apply, Complex.conj_eq_iff_im.mpr (hr i x)]
  rfl

private def regularSchwartz (d : ℕ) : Schwartz d →ₗ[ℂ] Tempered.Distribution d :=
  (SchwartzMap.toTemperedDistributionCLM (Euclidean d) ℂ volume).toLinearMap

private def quotientSchwartz (d : ℕ) : Schwartz d →ₗ[ℂ] PolynomialQuotient d :=
  (polynomials d).mkQ.comp (regularSchwartz d)

private theorem homogeneousCoefficients_eq_test {d : ℕ}
    {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (h : TensorMultiresolution φ ψ U V)
    (T : PolynomialQuotient d) :
    homogeneousCoefficients h T =
      testAnalysisMap (polynomialQuotientEquiv d).toLinearEquiv.toLinearMap
        (homogeneousMomentWavelet h) T := by
  induction T using Submodule.Quotient.induction_on with
  | _ R =>
    funext i
    exact homogeneousCoefficients_mk h R i

private theorem homogeneousWavelet_orthonormal {d : ℕ}
    {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (h : TensorMultiresolution φ ψ U V) :
    Orthonormal ℂ (fun i => (homogeneousWavelet U i).toLp 2 volume) := by
  obtain ⟨B, hB⟩ := h.homogeneous_basis
  have heq : (fun i => (homogeneousWavelet U i).toLp 2 volume) = ⇑B := by
    funext i
    obtain ⟨j, ε, k⟩ := i
    exact (hB j ε k).symm
  rw [heq]
  exact B.orthonormal

private theorem inhomogeneousWavelet_orthonormal {d : ℕ}
    {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
    {V : ℤ → Submodule ℂ (EuclideanL2 d)} (h : TensorMultiresolution φ ψ U V) :
    Orthonormal ℂ (fun i => (inhomogeneousWavelet U i).toLp 2 volume) := by
  obtain ⟨B, hlow, hdetail⟩ := h.inhomogeneous_basis
  have heq : (fun i => (inhomogeneousWavelet U i).toLp 2 volume) = ⇑B := by
    funext i
    rcases i with k | ⟨j, ε, k⟩
    · exact (hlow k).symm
    · exact (hdetail j ε k).symm
  rw [heq]
  exact B.orthonormal

/-- Norm equivalence and unconditional synthesis for the homogeneous Meyer system. -/
theorem homogeneousWaveletCharacterization : homogeneousWaveletCharacterizationType := by
  classical
  intro d hd φ ψ U V h r s p q hp hpt hq hqt
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (1 ≤ q) := ⟨hq⟩
  let Q := polynomialQuotientEquiv d
  let e := testAnalysisMap Q.toLinearEquiv.toLinearMap (homogeneousMomentWavelet h)
  let w (i : HomogeneousIndex d) := quotientSchwartz d (homogeneousWavelet U i)
  have he (T : PolynomialQuotient d) : homogeneousCoefficients h T = e T :=
    homogeneousCoefficients_eq_test h T
  have horth (i j : HomogeneousIndex d) : e (w i) j = if i = j then 1 else 0 := by
    rw [← he]
    exact (homogeneousCoefficients_mk h _ _).trans
      (orthonormal_pairing (homogeneousWavelet U) (homogeneousWavelet_orthonormal h)
        (homogeneousWavelet_real h) i j)
  have hsep : Function.Injective e :=
    testAnalysisMap_injective Q.toLinearEquiv.toLinearMap Q.injective _
      (fun v i => waveletTestPairing (v : Schwartz d) (homogeneousWavelet U i))
      (homogeneousTest_hasSum hd h)
  obtain ⟨C, hC⟩ := homogeneousSynthesis_bound hd h r s p q hp hpt hq hqt
  let B : ℝ≥0 := max C 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hCB : (C : ℝ≥0∞) ≤ B := ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have hfinite (a : HomogeneousIndex d → ℂ) (t : Finset (HomogeneousIndex d)) :
      homogeneousBesovNorm r s p q (∑ i ∈ t, a i • w i) ≤
          B * homogeneousBesovCoefficientNorm s p q (truncate t a) ∧
      homogeneousTriebelLizorkinNorm r s p q (∑ i ∈ t, a i • w i) ≤
          B * homogeneousTriebelLizorkinCoefficientNorm s p q (truncate t a) := by
    have hs :
        quotientSchwartz d (homogeneousFiniteSynthesis U (finiteArray t a)) =
          ∑ i ∈ t, a i • w i := by
      simpa only [Specs.FourierAN06.Scales.homogeneousFiniteSynthesis, map_sum, map_smul, w] using
        congrArg (quotientSchwartz d) (finiteArray_sum t a (homogeneousWavelet U))
    have htr := hC (finiteArray t a)
    change
      homogeneousBesovNorm r s p q (quotientSchwartz d _) ≤
          C * homogeneousBesovCoefficientNorm s p q (finiteArray t a) ∧
      homogeneousTriebelLizorkinNorm r s p q (quotientSchwartz d _) ≤
          C * homogeneousTriebelLizorkinCoefficientNorm s p q (finiteArray t a) at htr
    rw [hs, finiteArray_apply] at htr
    exact ⟨htr.1.trans (mul_le_mul_left hCB _), htr.2.trans (mul_le_mul_left hCB _)⟩
  obtain ⟨⟨hmonoB, htailB⟩, ⟨hmonoF, htailF⟩⟩ := coefficientNorm_properties
    (d := d) (ε := fun _ : ℤ => WaveletType d) id s (fun j ε k => (j, ε, k))
    p q (zero_lt_one.trans_le hp).ne' hpt (zero_lt_one.trans_le hq).ne' hqt
  obtain ⟨AB, hAB, hAnalysisB⟩ := homogeneousWaveletBesovAnalysis hd h r s p q hp hpt hq hqt
  obtain ⟨AF, hAF, hAnalysisF⟩ :=
    homogeneousWaveletTriebelLizorkinAnalysis hd h r s p q hp hpt hq hqt
  obtain ⟨K, D, _, htest⟩ := homogeneous_test_bound hd (p := p) (q := q) s r
  have htest' (T : PolynomialQuotient d) (i : HomogeneousIndex d) :
      (homogeneousBesovNorm r s p q T < ∞ →
        ‖e T i‖ ≤ (D * (homogeneousBesovNorm r s p q T).toReal) *
          testSeminorm K (homogeneousWavelet U i)) ∧
      (homogeneousTriebelLizorkinNorm r s p q T < ∞ →
        ‖e T i‖ ≤ (D * (homogeneousTriebelLizorkinNorm r s p q T).toReal) *
          testSeminorm K (homogeneousWavelet U i)) := by
    induction T using Submodule.Quotient.induction_on with
    | _ R =>
      have hb := htest R (homogeneousMomentWavelet h i)
      exact ⟨hb.1, hb.2 hpt⟩
  have e_eq : (e : PolynomialQuotient d → HomogeneousIndex d → ℂ) =
      homogeneousCoefficients h := funext fun T => (he T).symm
  dsimp only
  refine ⟨?_, ?_, homogeneousBesovArrayNorm_comparison s p q hp hpt hq hqt⟩
  · change WaveletNormCharacterization _ _ (homogeneousCoefficients h) w
    rw [← e_eq]
    refine waveletCharacterization_of_finite_synthesis _ _ e w
      (homogeneousBesovBanach hd r s p q hp hq).1 hmonoB htailB AB B hAB hB
      (fun T hT => by rw [← he]; exact hAnalysisB T hT) (fun a t => (hfinite a t).1)
      horth hsep (fun i => ⟨D * testSeminorm K (homogeneousWavelet U i), ?_⟩)
    intro T hT
    simpa only [mul_right_comm D] using (htest' T i).1 hT
  · change WaveletNormCharacterization _ _ (homogeneousCoefficients h) w
    rw [← e_eq]
    refine waveletCharacterization_of_finite_synthesis _ _ e w
      (homogeneousTriebelLizorkinBanach hd r s p q hp hpt hq).1 hmonoF htailF AF B hAF hB
      (fun T hT => by rw [← he]; exact hAnalysisF T hT) (fun a t => (hfinite a t).2)
      horth hsep (fun i => ⟨D * testSeminorm K (homogeneousWavelet U i), ?_⟩)
    intro T hT
    simpa only [mul_right_comm D] using (htest' T i).2 hT

/-- Norm equivalence and unconditional synthesis for the inhomogeneous Meyer system. -/
theorem inhomogeneousWaveletCharacterization : inhomogeneousWaveletCharacterizationType := by
  classical
  intro d hd φ ψ U V hline h r s p q hp hpt hq hqt
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (1 ≤ q) := ⟨hq⟩
  let e := testAnalysisMap
    (LinearMap.id : Tempered.Distribution d →ₗ[ℂ] Tempered.Distribution d) (inhomogeneousWavelet U)
  let w (i : InhomogeneousIndex d) := regularSchwartz d (inhomogeneousWavelet U i)
  have horth (i j : InhomogeneousIndex d) : e (w i) j = if i = j then 1 else 0 :=
    orthonormal_pairing (inhomogeneousWavelet U) (inhomogeneousWavelet_orthonormal h)
      (inhomogeneousWavelet_real h) i j
  have hsep : Function.Injective e :=
    testAnalysisMap_injective LinearMap.id Function.injective_id (inhomogeneousWavelet U)
      (fun v i => waveletTestPairing v (inhomogeneousWavelet U i)) (inhomogeneousTest_hasSum hd h)
  obtain ⟨C, hC⟩ := inhomogeneousSynthesis_bound hd hline h r s p q hp hpt hq hqt
  let B : ℝ≥0 := max C 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hCB : (C : ℝ≥0∞) ≤ B := ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have hfinite (a : InhomogeneousIndex d → ℂ) (t : Finset (InhomogeneousIndex d)) :
      inhomogeneousBesovNorm r s p q (∑ i ∈ t, a i • w i) ≤
          B * inhomogeneousBesovCoefficientNorm s p q (truncate t a) ∧
      inhomogeneousTriebelLizorkinNorm r s p q (∑ i ∈ t, a i • w i) ≤
          B * inhomogeneousTriebelLizorkinCoefficientNorm s p q (truncate t a) := by
    have hs : regularSchwartz d (inhomogeneousFiniteSynthesis U (finiteArray t a)) =
          ∑ i ∈ t, a i • w i := by
      simpa only [Specs.FourierAN06.Scales.inhomogeneousFiniteSynthesis, map_sum, map_smul, w] using
        congrArg (regularSchwartz d) (finiteArray_sum t a (inhomogeneousWavelet U))
    have htr := hC (finiteArray t a)
    change
      inhomogeneousBesovNorm r s p q (regularSchwartz d _) ≤
          C * inhomogeneousBesovCoefficientNorm s p q (finiteArray t a) ∧
      inhomogeneousTriebelLizorkinNorm r s p q (regularSchwartz d _) ≤
          C * inhomogeneousTriebelLizorkinCoefficientNorm s p q (finiteArray t a) at htr
    rw [hs, finiteArray_apply] at htr
    exact ⟨htr.1.trans (mul_le_mul_left hCB _), htr.2.trans (mul_le_mul_left hCB _)⟩
  obtain ⟨⟨hmonoB, htailB⟩, ⟨hmonoF, htailF⟩⟩ := coefficientNorm_properties
    (ε := InhomogeneousLevelType d) (fun j : ℕ => (j : ℤ)) s inhomogeneousLevelIndex
    p q (zero_lt_one.trans_le hp).ne' hpt (zero_lt_one.trans_le hq).ne' hqt
  obtain ⟨AB, hAB, hAnalysisB⟩ :=
    inhomogeneousWaveletBesovAnalysis hd hline h r s p q hp hpt hq hqt
  obtain ⟨AF, hAF, hAnalysisF⟩ :=
    inhomogeneousWaveletTriebelLizorkinAnalysis hd hline h r s p q hp hpt hq hqt
  obtain ⟨K, D, _, htest⟩ := inhomogeneous_test_bound hd (p := p) (q := q) s r
  dsimp only
  refine ⟨?_, ?_, inhomogeneousBesovArrayNorm_comparison s p q hp hpt hq hqt⟩
  · exact waveletCharacterization_of_finite_synthesis _ _ e w
      (inhomogeneousBesovBanach hd r s p q hp hq).1 hmonoB htailB AB B hAB hB
      hAnalysisB (fun a t => (hfinite a t).1) horth hsep (fun i =>
        ⟨D * testSeminorm K (inhomogeneousWavelet U i), fun T hT => by
          change ‖T (inhomogeneousWavelet U i)‖ ≤ _
          simpa only [mul_right_comm D] using (htest T (inhomogeneousWavelet U i)).1 hT⟩)
  · exact waveletCharacterization_of_finite_synthesis _ _ e w
      (inhomogeneousTriebelLizorkinBanach hd r s p q hp hpt hq).1 hmonoF htailF AF B hAF hB
      hAnalysisF (fun a t => (hfinite a t).2) horth hsep (fun i =>
        ⟨D * testSeminorm K (inhomogeneousWavelet U i), fun T hT => by
          change ‖T (inhomogeneousWavelet U i)‖ ≤ _
          simpa only [mul_right_comm D] using (htest T (inhomogeneousWavelet U i)).2 hpt hT⟩)

end FourierAN06.Scales

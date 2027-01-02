import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatNormalRadius
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_07
import Mathlib.Analysis.InnerProductSpace.Trace

noncomputable section
namespace IndexGeometry.GEO12.Heat.C03_07
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

lemma traceRemainder {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (D : F →ₗ[ℂ] F) {B : ℝ} (h : ∀ w, ‖D w‖ ≤ B * ‖w‖) :
    ‖LinearMap.trace ℂ F D‖ ≤ (Module.finrank ℂ F : ℝ) * B := by
  let b := stdOrthonormalBasis ℂ F
  rw [LinearMap.trace_eq_sum_inner D b]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℂ F), B := by
      apply Finset.sum_le_sum
      intro i _
      have hi := h (b i)
      rw [b.norm_eq_one, mul_one] at hi
      exact (norm_inner_le_norm (𝕜 := ℂ) (b i) (D (b i))).trans (by
        rw [b.norm_eq_one, one_mul]
        exact hi)
    _ = _ := by simp

lemma integrateExpansion {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℝ → X → ℂ) (g : X → ℂ) (a : ℂ) {C δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ t, 0 < t → Integrable (f t) μ)
    (h : ∀ t ∈ Ioc (0 : ℝ) δ, ∀ x, ‖f t x - (a + (t:ℂ) * g x)‖ ≤ C * t^2) :
    Integrable g μ ∧ ∀ t ∈ Ioc (0 : ℝ) δ,
      ‖(∫ x, f t x ∂μ) - (a * (μ.real univ : ℂ) + (t:ℂ) * ∫ x, g x ∂μ)‖ ≤
        C * μ.real univ * t^2 := by
  let q := fun (t : ℝ) x => (f t x - a) / (t : ℂ)
  have hq (t : ℝ) (ht : 0 < t) : Integrable (q t) μ :=
    ((hf t ht).sub (integrable_const a)).div_const _
  have hb (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) δ) (x : X) : ‖q t x - g x‖ ≤ C * t := by
    have hp := ht.1
    rw [show q t x - g x = (f t x - (a + (t:ℂ) * g x)) / (t:ℂ) by
      unfold q
      have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      field_simp [hn]
      ring, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_le_iff₀ hp]
    convert h t ht x using 1
    ring
  have hm : AEStronglyMeasurable g μ := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
      (f := fun t => if 0 < t then q t else fun _ => 0)
    · intro t
      split
      · exact (hq t ‹_›).aestronglyMeasurable
      · exact aestronglyMeasurable_const
    refine ae_of_all _ fun x => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hl : Tendsto (fun t : ℝ => C*t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
    filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
    rw [ite_eq_left ht.1]
    exact hb t ht x
  have hg : Integrable g μ := by
    apply ((hq δ hδ).norm.add (integrable_const (C * δ))).mono' hm
    refine ae_of_all _ fun x => ?_
    calc
      ‖g x‖ = ‖q δ x - (q δ x - g x)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl (hb δ ⟨hδ, le_rfl⟩ x))
  refine ⟨hg, fun t ht => ?_⟩
  have hn := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f t x - (a + (t:ℂ) * g x))
    (ae_of_all _ (h t ht))
  have hi : Integrable (fun x => a + (t:ℂ) * g x) μ := (integrable_const a).add (hg.const_mul (t:ℂ))
  rw [integral_sub (hf t ht.1) hi,
    integral_add (integrable_const a) (hg.const_mul (t:ℂ)), integral_const, Complex.real_smul,
    integral_const_mul, mul_comm _ a] at hn
  exact hn.trans (by ring_nf; exact le_rfl)

open scoped NNReal

lemma countAsymptotic (taub : LaplaceTauberianStatement) {ι : Type} [Countable ι]
    (e : ι → ℝ) (hl : BddBelow (range e)) (hf : ∀ R, {j | e j ≤ R}.Finite)
    (z : ℝ → ℂ) (hz : ∀ t : ℝ, 0 < t → HasSum (fun j => (Real.exp (-t * e j) : ℂ)) (z t))
    {A α : ℝ} (hA : 0 < A) (ha : 0 < α)
    (ht : Tendsto (fun t : ℝ => (z t).re / (A * t ^ (-α))) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun R : ℝ => ({j | e j ≤ R}.ncard : ℝ) /
      (A * R ^ α / Real.Gamma (α + 1))) atTop (𝓝 1) := by
  obtain ⟨b,hb⟩ := hl
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let p : ι → ℝ≥0 := fun j => ⟨e j - b, sub_nonneg.mpr (hb (mem_range_self j))⟩
  have hp : Measurable p := measurable_of_countable p
  let μ := Measure.map p Measure.count
  have mass (R : ℝ) : μ {x : ℝ≥0 | (x : ℝ) ≤ R} = ({j | e j ≤ R+b}.ncard : ENNReal) := by
    have he : p ⁻¹' {x : ℝ≥0 | (x : ℝ) ≤ R} = {j | e j ≤ R+b} := by
      ext j
      change e j - b ≤ R ↔ e j ≤ R + b
      exact sub_le_iff_le_add
    rw [show μ = _ from rfl, Measure.map_apply hp (measurableSet_le (by fun_prop) measurable_const),
      he, Measure.count_apply_finite _ (hf _), ncard_eq_toFinset_card _ (hf _)]
  let : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    refine ⟨{y : ℝ≥0 | (y:ℝ) ≤ (x:ℝ)+1}, ?_, ?_⟩
    · exact (NNReal.continuous_coe.continuousAt.eventually
        (ge_mem_nhds (show (x:ℝ) < (x:ℝ)+1 by linarith)))
    · rw [mass]
      exact ENNReal.natCast_lt_top _
  let f := fun (t : ℝ) (x : ℝ≥0) => Real.exp (-t * (x:ℝ))
  have hm (t : ℝ) : AEStronglyMeasurable (f t) μ :=
    (show Continuous (f t) by unfold f; fun_prop).aestronglyMeasurable
  have hs (t : ℝ) (h : 0 < t) :
      HasSum (f t ∘ p) (Real.exp (t*b) * (z t).re) := by
    convert (Complex.hasSum_re (hz t h)).mul_left (Real.exp (t*b)) using 1
    ext j
    change Real.exp (-t * (e j - b)) = Real.exp (t*b) * Real.exp (-t * e j)
    rw [← Real.exp_add]
    ring_nf
  have hi (t : ℝ) (h : 0 < t) : Integrable (f t ∘ p) Measure.count :=
    integrable_count_iff.mpr (hs t h).summable.norm
  have hta := taub μ A α hA ha
    (fun t h => (integrable_map_measure (hm t) hp.aemeasurable).mpr (hi t h))
  have he : Tendsto (fun t : ℝ => Real.exp (t*b)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun t : ℝ => Real.exp (t*b)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  specialize hta (by
    have hv := he.mul ht
    rw [one_mul] at hv
    apply hv.congr'
    filter_upwards [self_mem_nhdsWithin] with t h
    change _ = (∫ x, f t x ∂Measure.map p Measure.count) / _
    rw [integral_map hp.aemeasurable (hm t)]
    erw [integral_countable (hi t h)]
    simp only [count_real_singleton, one_smul, ← mul_div_assoc]
    rw [(hs t h).tsum_eq])
  have hr : Tendsto (fun R : ℝ => (R + -b) / R) atTop (𝓝 1) := by
    have hu := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).add
      ((tendsto_const_nhds (x := -b)).div_atTop (tendsto_id (α := ℝ)))
    rw [add_zero] at hu
    apply hu.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R h
    simp [add_div, h.ne']
  have hh := (hta.comp (tendsto_atTop_add_const_right atTop (-b) tendsto_id)).mul
    (hr.rpow_const (p := α) (Or.inl one_ne_zero))
  rw [Real.one_rpow, one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (max b 0)] with R h
  obtain ⟨h1,h2⟩ := max_lt_iff.mp h
  have h3 : 0 < R + -b := by linarith
  simp only [Function.comp_apply, id_eq, measureReal_def, mass, ENNReal.toReal_natCast,
    neg_add_cancel_right, Real.div_rpow h3.le h2.le]
  have hg := Real.Gamma_pos_of_pos (show 0 < α+1 by positivity)
  field_simp

lemma leadingLimit (z : ℝ → ℂ) {a α C δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (d : ℂ)
    (h : ∀ t ∈ Ioc (0:ℝ) δ, ‖(((4 * Real.pi * t)^α : ℝ) : ℂ) * z t -
      ((a : ℂ) + (t:ℂ) * d)‖ ≤ C * t^2) :
    Tendsto (fun t : ℝ => (z t).re / (a / (4 * Real.pi)^α * t^(-α))) (𝓝[>] 0) (𝓝 1) := by
  let F := fun t : ℝ => (((4 * Real.pi * t)^α : ℝ) : ℂ) * z t
  have he : Tendsto (fun t : ℝ => F t - ((a : ℂ) + (t:ℂ) * d)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hc : Tendsto (fun t : ℝ => C * t^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => C * t^2) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (by filter_upwards [Ioc_mem_nhdsGT hδ] with t ht; exact h t ht) hc
  have hd : Tendsto (fun t : ℝ => (a:ℂ) + (t:ℂ) * d) (𝓝[>] 0) (𝓝 (a:ℂ)) := by
    simpa using (show Continuous (fun t : ℝ => (a:ℂ) + (t:ℂ) * d) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hl : Tendsto F (𝓝[>] 0) (𝓝 (a:ℂ)) := by simpa using he.add hd
  have hr := (Complex.continuous_re.continuousAt.tendsto.comp hl).div_const a
  simp only [Complex.ofReal_re, div_self ha.ne'] at hr
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [Function.comp_apply, F, Complex.re_ofReal_mul, Real.rpow_neg ht.le,
    Real.mul_rpow (show 0 ≤ 4 * Real.pi by positivity) ht.le]
  field_simp

lemma weylConstant (a R : ℝ) (n : ℕ) :
    let α := (n : ℝ)/2
    a / (4*Real.pi)^α * R^α / Real.Gamma (α+1) =
    a * (Real.pi^α / Real.Gamma (1+α)) / (2*Real.pi)^n * R^α := by
  intro α
  have hp : (4:ℝ)^α = 2^n := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [show (↑(2:ℕ) : ℝ) * α = (n:ℝ) by unfold α; push_cast; ring, Real.rpow_natCast]
  have hq : Real.pi^n = Real.pi^α * Real.pi^α := by
    rw [← Real.rpow_add Real.pi_pos, show α + α = (n:ℝ) by unfold α; ring, Real.rpow_natCast]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) Real.pi_pos.le, hp, mul_pow, hq, add_comm α 1]
  have hg := Real.Gamma_pos_of_pos (show 0 < 1 + α by unfold α; positivity)
  field_simp

open Geometry Sobolev Radial
open ExpandedFA.TraceIdeals.TraceClassDefinitions
attribute [local instance] baseMeas

set_option maxHeartbeats 800000 in
lemma reduceToGeometry (spectral : C03_01.result) (first : C03_05.firstTwoType)
    (taub : LaplaceTauberianStatement)
    (normal : ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E),
      ∃ r, Nonempty (Normal A.g r))
    (volumeFacts : ∀ {M : Manifold} {E : SmoothBundle M ℂ} [Nonempty M]
      (A : Data E) (μ : Volume A.g), IsFiniteMeasure μ.ν.μ ∧ 0 < μ.ν.μ.real univ)
    (cut : ∀ {r}, 0 < r → ∃ χ, cutoff r χ)
    (core : ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (x : M),
      ∃ c : InnerProductSpace.Core ℂ (E.fiber x), letI := c.toNormedAddCommGroup
        ∀ v : E.fiber x, ‖v‖ = size A x v) : result := by
  intro M E _ A μ hr P H _ _ _ Q
  obtain ⟨hfin,hvol⟩ := volumeFacts A μ
  obtain ⟨ι,hι,b,e,φ,T,K,hd,_,hf,ht,_,hk,hev,htr⟩ := spectral A μ P Q
  obtain ⟨r,⟨N⟩⟩ := normal A
  obtain ⟨χ,hχ⟩ := cut N.pos
  obtain ⟨u,_,_,hu,hex⟩ := first A μ N χ hχ
  obtain ⟨C,δ,hC,hδ,hbound⟩ := (hex 1).2.2.2 Q T K hk hev
  let α := (M.dim:ℝ)/2
  let v := μ.ν.μ.real univ
  let a := (E.rank:ℝ) * v
  let s := fun t : ℝ => (((4 * Real.pi * t)^α : ℝ) : ℂ)
  let f := fun t x => s t * diagonal K t x
  have hi (t : ℝ) (h : 0 < t) : Integrable (f t) μ.ν.μ :=
    (htr t h).1.const_mul _
  have hb (t : ℝ) (h : t ∈ Ioc (0:ℝ) δ) (x : M) :
      ‖f t x - ((E.rank:ℂ) + (t:ℂ) * correction A x)‖ ≤ (E.rank:ℝ) * C * t^2 := by
    obtain ⟨c,hc⟩ := core A x
    let := c.toNormedAddCommGroup
    let := c
    let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (E.fiber x))
    let : FiniteDimensional ℂ (E.fiber x) := (E.coord x x).symm.finiteDimensional
    have he : Module.finrank ℂ (E.fiber x) = E.rank := by
      rw [(E.coord x x).finrank_eq, Module.finrank_pi, Fintype.card_fin]
    let D := s t • K t x x - (u 0 x x + (t:ℂ) • u 1 x x)
    have hD (w : E.fiber x) : ‖D w‖ ≤ C * t^2 * ‖w‖ := by
      rw [hc, hc]
      simpa [D, s, α, Finset.sum_range_succ] using (hbound t h).2 x w
    have hh := traceRemainder D hD
    rw [he] at hh
    unfold D at hh
    rw [(hu x).1, (hu x).2, map_sub, map_add, map_smul, map_smul, map_sub, map_smul,
      LinearMap.trace_id, he] at hh
    simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at hh
    unfold f diagonal correction
    rw [mul_assoc (E.rank:ℝ) C]
    convert hh using 2
    ring
  obtain ⟨hg,hi'⟩ := integrateExpansion μ.ν.μ f (correction A) E.rank hδ hi hb
  let B := (E.rank:ℝ) * C * v
  let z := fun t => trace (T t)
  have hz (t : ℝ) (h : t ∈ Ioc (0:ℝ) δ) :
      ‖s t * z t - ((a:ℂ) + (t:ℂ) * ∫ x, correction A x ∂μ.ν.μ)‖ ≤ B * t^2 := by
    unfold z a
    rw [(htr t h.1).2, Complex.ofReal_mul, Complex.ofReal_natCast]
    simpa only [f, integral_const_mul] using hi' t h
  refine ⟨ι,hι,b,e,T,hd,ht,hf,hg,⟨B,δ,by unfold B v; positivity,hδ,?_⟩,?_⟩
  · intro t h
    simpa only [a, Complex.ofReal_mul, Complex.ofReal_natCast] using hz t h
  · have ha : 0 < a := mul_pos (by exact_mod_cast hr) hvol
    have hα : 0 < α := by
      have : 0 < M.dim := A.dim
      unfold α
      positivity
    have hlim := leadingLimit z ha hδ (∫ x, correction A x ∂μ.ν.μ) (α := α) hz
    have hcount := countAsymptotic taub e hd.1 hf z
      (fun t h => (ht.2.2.2.2 t h).2.1) (by positivity) hα hlim
    apply hcount.congr'
    filter_upwards with R
    rw [weylConstant a R M.dim]
    unfold a v
    ring

open private fiberCore from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_01
theorem heatTraceWeyl : result := by
  refine reduceToGeometry C03_01.spectralHeatKernel C03_05.firstTwo laplaceTauberian
    Radial.normal_exists ?_ Radial.cutoff_exists ?_
  · intro M E _ A μ
    letI := Spectrum.finiteDensity A.closed μ.ν
    letI := C03_02.openPositive A.closed μ
    exact ⟨inferInstance, ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ.ν.μ univ_nonempty)
      (measure_ne_top _ _)⟩
  · intro M E A x
    exact ⟨fiberCore A x, fun _ => rfl⟩

end IndexGeometry.GEO12.Heat.C03_07

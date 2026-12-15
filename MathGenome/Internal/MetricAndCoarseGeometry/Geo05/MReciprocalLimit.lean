import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MReciprocalLimit
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace Geo05

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
private theorem integrable_nonneg_rpow {m : Measure X} [IsFiniteMeasure m]
    {f : X → ℝ} (hf : Integrable f m) (hf₀ : ∀ x, 0 ≤ f x)
    {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    Integrable (fun x ↦ f x ^ p) m := by
  have hnorm : Integrable (fun x ↦ ‖f x‖ ^ (1 : ℝ)) m := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hf₀ _)] using hf
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf₀ _)] using
    integrable_norm_rpow_of_le hf.aestronglyMeasurable hp zero_le_one hp₁ hnorm

private theorem mul_rpow_sub_one {a p : ℝ} (hp : 0 < p) :
    a * a ^ (p - 1) = a ^ p := by
  by_cases ha : a = 0
  · simp [ha, Real.zero_rpow hp.ne']
  · rw [Real.rpow_sub_one ha, mul_comm, div_mul_cancel₀ _ ha]

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
private theorem integrable_reciprocalDensity
    (m : ProbabilityMeasure X) {f : X → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) (hfi : Integrable f m.toMeasure)
    {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {r : X → ℝ}
    (hr : r =ᵐ[m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x))]
      (fun x ↦ f x ^ (p - 1))) :
    Integrable r (m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  apply Integrable.congr _ hr.symm
  apply (integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr
  simpa only [ENNReal.toReal_ofReal (hf₀ _), smul_eq_mul, mul_rpow_sub_one hp] using
    integrable_nonneg_rpow hfi hf₀ hp.le hp₁.le

omit [BorelSpace X] [CompactSpace X] in
private theorem integral_abs_reciprocalDensity_sub
    (m : ProbabilityMeasure X) {f : X → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) {r : X → ℝ}
    (hr : r =ᵐ[m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x))]
      (fun x ↦ f x ^ (p - 1))) (g : X →ᵇ ℝ) :
    (∫ x, |r x - g x| ∂(m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x)))) =
    ∫ x, |f x ^ p - g x * f x| ∂m.toMeasure := by
  calc
    _ = ∫ x, |f x ^ (p - 1) - g x| ∂(m.toMeasure.withDensity
        (fun x ↦ ENNReal.ofReal (f x))) :=
      integral_congr_ae (hr.mono fun x hx ↦ by simp [hx])
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (hf₀ x), smul_eq_mul, ← abs_of_nonneg (hf₀ x),
        ← abs_mul, abs_of_nonneg (hf₀ x), mul_sub, mul_rpow_sub_one hp, mul_comm (f x) (g x)]

theorem reciprocalDensity_error_le : Specs.Geo05.MReciprocalLimit.Estimate.{u} := by
  intro X _ _ _ _ m q c p hp hp₁ f hf hf₀ hfi hmap r hr φ g
  have hc : AEMeasurable c q.toMeasure := c.continuous.measurable.aemeasurable
  have hri : Integrable r (q.toMeasure.map c) := by
    rw [hmap] at hr ⊢
    exact integrable_reciprocalDensity m hf hf₀ hfi hp hp₁ hr
  have hgi : Integrable g (q.toMeasure.map c) := by
    let := Measure.isFiniteMeasure_map (μ := q.toMeasure) (f := (c : X × X → X))
    exact g.integrable _
  have hsub := (hri.sub hgi).comp_aemeasurable hc
  refine ⟨(hri.comp_aemeasurable hc).bdd_mul φ.continuous.measurable.aestronglyMeasurable
    (Eventually.of_forall φ.norm_coe_le_norm), ?_⟩
  calc
    _ ≤ ∫ z, ‖φ z * (r (c z) - g (c z))‖ ∂q.toMeasure := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖φ‖ * ‖r (c z) - g (c z)‖ ∂q.toMeasure :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hsub.norm.const_mul _) (Eventually.of_forall fun z ↦ by
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm z) (norm_nonneg _))
    _ = ‖φ‖ * ∫ x, |f x ^ p - g x * f x| ∂m.toMeasure := by
      rw [integral_const_mul]
      simp only [Real.norm_eq_abs]
      have hmeas : AEStronglyMeasurable (fun x ↦ |r x - g x|) (q.toMeasure.map c) :=
        (hri.sub hgi).abs.aestronglyMeasurable
      rw [← integral_map hc hmeas]
      rw [hmap] at hr ⊢
      rw [integral_abs_reciprocalDensity_sub m hf hf₀ hp hr]

private theorem abs_rpow_sub_le {a b p : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    |a ^ p - b ^ p| ≤ |a - b| ^ p := by
  have ordered (x y : ℝ) (hy : 0 ≤ y) (h : y ≤ x) :
      |x ^ p - y ^ p| ≤ |x - y| ^ p := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy h hp)),
      abs_of_nonneg (sub_nonneg.mpr h), sub_le_iff_le_add]
    have hsum := Real.rpow_add_le_add_rpow (sub_nonneg.mpr h) hy hp hp₁
    rwa [sub_add_cancel] at hsum
  rcases le_total b a with h | h
  · exact ordered a b hb h
  · rw [abs_sub_comm (a ^ p), abs_sub_comm a]
    exact ordered b a ha h

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
private theorem abs_integral_sub_le_integral_abs_sub
    {m : Measure X} {a b : X → ℝ} (ha : Integrable a m) (hb : Integrable b m) :
    |(∫ x, a x ∂m) - ∫ x, b x ∂m| ≤ ∫ x, |a x - b x| ∂m := by
  rw [← integral_sub ha hb]
  exact abs_integral_le_integral_abs

theorem tendsto_reciprocalDensity_error : Specs.Geo05.MReciprocalLimit.ErrorConvergence.{u} := by
  intro X _ _ _ _ m p hp hp₁ f ρ hfi hρi hf₀ hρ₀ hL1 g
  let error (v : X → ℝ) (x : X) := |v x ^ p - g x * v x|
  let δ (k : ℕ) (x : X) := |f k x - ρ x|
  have hgi := g.continuous.measurable.aestronglyMeasurable (μ := m.toMeasure)
  have hgb : ∀ᵐ x ∂m.toMeasure, ‖g x‖ ≤ ‖g‖ := Eventually.of_forall g.norm_coe_le_norm
  have herror (v : X → ℝ) (hv : Integrable v m.toMeasure) (hv₀ : ∀ x, 0 ≤ v x) :
      Integrable (error v) m.toMeasure :=
    ((integrable_nonneg_rpow hv hv₀ hp.le hp₁.le).sub (hv.bdd_mul hgi hgb)).abs
  have hδ (k : ℕ) : Integrable (δ k) m.toMeasure := ((hfi k).sub hρi).abs
  have hpδ (k : ℕ) : Integrable (fun x ↦ δ k x ^ p) m.toMeasure :=
    integrable_nonneg_rpow (hδ k) (fun _ ↦ abs_nonneg _) hp.le hp₁.le
  have hJensen (k : ℕ) :
      (∫ x, δ k x ^ p ∂m.toMeasure) ≤ (∫ x, δ k x ∂m.toMeasure) ^ p :=
    (Real.concaveOn_rpow hp.le hp₁.le).le_map_integral
      (Real.continuous_rpow_const hp.le).continuousOn isClosed_Ici
      (Eventually.of_forall fun x ↦ show 0 ≤ δ k x from abs_nonneg _) (hδ k) (hpδ k)
  have hbound (k : ℕ) :
      |(∫ x, error (f k) x ∂m.toMeasure) - ∫ x, error ρ x ∂m.toMeasure| ≤
      (∫ x, δ k x ∂m.toMeasure) ^ p + ‖g‖ * ∫ x, δ k x ∂m.toMeasure := by
    refine (abs_integral_sub_le_integral_abs_sub (herror _ (hfi k) (hf₀ k))
      (herror _ hρi hρ₀)).trans ?_
    calc
      _ ≤ ∫ x, (δ k x ^ p + ‖g‖ * δ k x) ∂m.toMeasure := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((hpδ k).add ((hδ k).const_mul _))
        filter_upwards with x
        dsimp [error, δ]
        refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
        rw [sub_sub_sub_comm, ← mul_sub]
        refine (abs_sub _ _).trans (add_le_add (abs_rpow_sub_le (hf₀ k x) (hρ₀ x)
          hp.le hp₁.le) ?_)
        rw [abs_mul, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (abs_nonneg _)
      _ = (∫ x, δ k x ^ p ∂m.toMeasure) + ‖g‖ * ∫ x, δ k x ∂m.toMeasure := by
        rw [integral_add (hpδ k) ((hδ k).const_mul _), integral_const_mul]
      _ ≤ _ := add_le_add_left (hJensen k) _
  have hpow := ((Real.continuous_rpow_const hp.le).continuousAt (x := (0 : ℝ))).tendsto.comp hL1
  have hlim : Tendsto (fun k ↦ (∫ x, δ k x ∂m.toMeasure) ^ p +
        ‖g‖ * ∫ x, δ k x ∂m.toMeasure) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hp.ne'] using hpow.add (hL1.const_mul ‖g‖)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by simpa [Real.dist_eq] using hbound k) hlim


private theorem dist_integral_mul_sub (q : ProbabilityMeasure (X × X))
    (c : C(X × X, X)) (r : X → ℝ) (φ : (X × X) →ᵇ ℝ) (g : X →ᵇ ℝ)
    (hi : Integrable (fun z ↦ φ z * r (c z)) q.toMeasure) :
    dist (∫ z, φ z * r (c z) ∂q.toMeasure)
      (∫ z, (φ * g.compContinuous c) z ∂q.toMeasure) =
      |∫ z, φ z * (r (c z) - g (c z)) ∂q.toMeasure| := by
  rw [Real.dist_eq, ← integral_sub hi ((φ * g.compContinuous c).integrable _)]
  simp only [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.compContinuous_apply,
    mul_sub]

theorem tendsto_integral_reciprocalDensity : Specs.Geo05.MReciprocalLimit.Convergence.{u} := by
  intro X _ _ _ _ m qk q hq c p hp hp₁ f ρ hf₀ hρ hρ₀ hρi hmapk hmap hL1 rk r hrk hr φ
  have hfi (k : ℕ) : Integrable (f k) m.toMeasure :=
    (f k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have estk (k : ℕ) (g : X →ᵇ ℝ) := reciprocalDensity_error_le m (qk k) c p hp hp₁ (f k)
    (f k).continuous.measurable (fun x ↦ (hf₀ k x).le) (hfi k) (hmapk k) (rk k) (hrk k) φ g
  have est (g : X →ᵇ ℝ) :=
    reciprocalDensity_error_le m q c p hp hp₁ ρ hρ hρ₀ hρi hmap r hr φ g
  have hik (k : ℕ) := (estk k 0).1
  have hi := (est 0).1
  refine ⟨hik, hi, ?_⟩
  have hri : Integrable r (q.toMeasure.map c) := by
    rw [hmap] at hr ⊢
    exact integrable_reciprocalDensity m hρ hρ₀ hρi hp hp₁ hr
  let := Measure.isFiniteMeasure_map q.toMeasure (c : X × X → X)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 4 / (‖φ‖ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, hg, _⟩ := hri.exists_boundedContinuous_integral_sub_le hδ
  let errk (k : ℕ) := ‖φ‖ * ∫ x, |f k x ^ p - g x * f k x| ∂m.toMeasure
  let err := ‖φ‖ * ∫ x, |ρ x ^ p - g x * ρ x| ∂m.toMeasure
  have herr : err ≤ ε / 4 := by
    rw [hmap] at hr hg
    simp only [Real.norm_eq_abs] at hg
    rw [integral_abs_reciprocalDensity_sub m hρ hρ₀ hp hr] at hg
    calc
      err ≤ ‖φ‖ * δ := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
      _ ≤ (‖φ‖ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 4 := by
        dsimp [δ]
        field_simp [show ‖φ‖ + 1 ≠ 0 by positivity]
  have herrlim : Tendsto errk atTop (𝓝 err) :=
    (tendsto_reciprocalDensity_error m p hp hp₁ (fun k ↦ f k) ρ hfi hρi
      (fun k x ↦ (hf₀ k x).le) hρ₀ hL1 g).const_mul ‖φ‖
  have hsmall : ∀ᶠ k in atTop, errk k < ε / 3 :=
    (tendsto_order.mp herrlim).2 _ (by linarith)
  let test := φ * g.compContinuous c
  have hmid := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq) test
  have hmiddle := Metric.tendsto_nhds.mp hmid (ε / 3) (by positivity)
  filter_upwards [hsmall, hmiddle] with k hk hmidk
  let A := ∫ z, φ z * rk k (c z) ∂(qk k).toMeasure
  let B := ∫ z, test z ∂(qk k).toMeasure
  let C := ∫ z, test z ∂q.toMeasure
  let D := ∫ z, φ z * r (c z) ∂q.toMeasure
  have hAB : dist A B ≤ errk k :=
    (dist_integral_mul_sub (qk k) c (rk k) φ g (hik k)).le.trans (estk k g).2
  have hCD : dist C D ≤ err := by
    rw [dist_comm]
    exact (dist_integral_mul_sub q c r φ g hi).le.trans (est g).2
  calc
    dist A D ≤ dist A B + dist B D := dist_triangle _ _ _
    _ ≤ dist A B + (dist B C + dist C D) := add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by
      change dist B C < ε / 3 at hmidk
      linarith

end Geo05

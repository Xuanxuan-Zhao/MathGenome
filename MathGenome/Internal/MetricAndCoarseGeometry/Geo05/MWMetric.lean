import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MGlue
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MOptimal
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The quadratic Wasserstein metric on compact metric spaces. -/

open MeasureTheory
open scoped ENNReal

universe u

namespace Geo05

open private map_probability_map from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MGlue

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

private theorem transportCost_map {A : Type*} [MeasurableSpace A]
    (r : ProbabilityMeasure A) {f : A → X × X} (hf : Measurable f) :
    transportCost (r.map f) = ∫ z, dist (f z).1 (f z).2 ^ (2 : ℕ) ∂r.toMeasure := by
  have hc : Continuous (fun z : X × X ↦ dist z.1 z.2 ^ (2 : ℕ)) :=
    (continuous_fst.dist continuous_snd).pow 2
  exact integral_map hf.aemeasurable hc.measurable.aestronglyMeasurable

theorem w2_nonneg (μ ν : ProbabilityMeasure X) : 0 ≤ W2 μ ν :=
  Real.sqrt_nonneg _

@[simp]
theorem w2_self (μ : ProbabilityMeasure X) : W2 μ μ = 0 := by
  let diagonal : X → X × X := fun x ↦ (x, x)
  have hd : Measurable diagonal := measurable_id.prodMk measurable_id
  have hπ : μ.map diagonal ∈ couplings μ μ := by
    constructor
    · rw [map_probability_map μ hd measurable_fst]
      exact ProbabilityMeasure.toMeasure_injective Measure.map_id
    · rw [map_probability_map μ hd measurable_snd]
      exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hcost : transportCost (μ.map diagonal) = 0 := by
    rw [transportCost_map μ hd]
    simp [diagonal]
  have h := w2_sq_le_transportCost μ μ (μ.map diagonal) hπ
  rw [hcost] at h
  exact (sq_nonpos_iff _).mp h

@[simp]
theorem w2_eq_zero_iff (μ ν : ProbabilityMeasure X) : W2 μ ν = 0 ↔ μ = ν := by
  refine ⟨?_, fun h ↦ h ▸ w2_self μ⟩
  intro h
  obtain ⟨π, hπ⟩ := exists_optimalCoupling μ ν
  have hcost := (isOptimalCoupling_iff_cost_eq_w2_sq μ ν π hπ.1).mp hπ
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hcost
  have hc : Continuous (fun z : X × X ↦ dist z.1 z.2 ^ (2 : ℕ)) :=
    (continuous_fst.dist continuous_snd).pow 2
  have hi : Integrable (fun z : X × X ↦ dist z.1 z.2 ^ (2 : ℕ)) π.toMeasure :=
    hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hz := (integral_eq_zero_iff_of_nonneg (fun z : X × X ↦ sq_nonneg (dist z.1 z.2)) hi).mp hcost
  have hdiag : Prod.fst =ᵐ[π.toMeasure] Prod.snd := by
    filter_upwards [hz] with z hz
    exact eq_of_dist_eq_zero (sq_eq_zero_iff.mp hz)
  have hm : π.map Prod.fst = π.map Prod.snd :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_congr hdiag)
  exact hπ.1.1.symm.trans (hm.trans hπ.1.2)

private theorem w2_reverse_le (μ ν : ProbabilityMeasure X) : W2 ν μ ≤ W2 μ ν := by
  obtain ⟨π, hπ⟩ := exists_optimalCoupling μ ν
  have hs : Measurable (Prod.swap : X × X → X × X) := measurable_snd.prodMk measurable_fst
  have hswap : π.map Prod.swap ∈ couplings ν μ := by
    constructor
    · rw [map_probability_map π hs measurable_fst]
      exact hπ.1.2
    · rw [map_probability_map π hs measurable_snd]
      exact hπ.1.1
  apply (sq_le_sq₀ (w2_nonneg ν μ) (w2_nonneg μ ν)).mp
  calc
    W2 ν μ ^ 2 ≤ transportCost (π.map Prod.swap) := w2_sq_le_transportCost ν μ _ hswap
    _ = transportCost π := by
      rw [transportCost_map π hs, transportCost]
      simp only [Prod.fst_swap, Prod.snd_swap, dist_comm]
    _ = W2 μ ν ^ 2 := (isOptimalCoupling_iff_cost_eq_w2_sq μ ν π hπ.1).mp hπ

theorem w2_comm (μ ν : ProbabilityMeasure X) : W2 μ ν = W2 ν μ :=
  le_antisymm (w2_reverse_le ν μ) (w2_reverse_le μ ν)

private theorem lpNorm_two_eq_sqrt_integral_sq {A : Type*} [MeasurableSpace A]
    {r : Measure A} {f : A → ℝ} (hf : AEStronglyMeasurable f r) (h₀ : ∀ x, 0 ≤ f x) :
    lpNorm f 2 r = Real.sqrt (∫ x, f x ^ (2 : ℕ) ∂r) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf, Real.sqrt_eq_rpow]
  simp [Real.norm_of_nonneg (h₀ _), one_div]

private theorem lpNorm_dist_eq_sqrt_transportCost {A : Type*} [MeasurableSpace A]
    (r : ProbabilityMeasure A) {f : A → X × X} (hf : Measurable f) :
    lpNorm (fun z ↦ dist (f z).1 (f z).2) 2 r.toMeasure =
      Real.sqrt (transportCost (r.map f)) := by
  have hc : Measurable (fun z ↦ dist (f z).1 (f z).2) :=
    (continuous_fst.dist continuous_snd).measurable.comp hf
  rw [lpNorm_two_eq_sqrt_integral_sq hc.aestronglyMeasurable (fun _ ↦ dist_nonneg),
    transportCost_map r hf]

private theorem lpNorm_of_optimal_pair {A : Type*} [MeasurableSpace A]
    (r : ProbabilityMeasure A) {f : A → X × X} (hf : Measurable f)
    {μ ν : ProbabilityMeasure X} (h : IsOptimalCoupling μ ν (r.map f)) :
    lpNorm (fun z ↦ dist (f z).1 (f z).2) 2 r.toMeasure = W2 μ ν := by
  rw [lpNorm_dist_eq_sqrt_transportCost r hf, (isOptimalCoupling_iff_cost_eq_w2_sq μ ν _ h.1).mp h]
  exact Real.sqrt_sq (w2_nonneg μ ν)

theorem w2_triangle (μ ν η : ProbabilityMeasure X) : W2 μ η ≤ W2 μ ν + W2 ν η := by
  obtain ⟨p, hp⟩ := exists_optimalCoupling μ ν
  obtain ⟨q, hq⟩ := exists_optimalCoupling ν η
  obtain ⟨r, hr₀₁, hr₁₂⟩ := exists_glued_couplings hp.1 hq.1
  let pair₀₁ : X × X × X → X × X := fun z ↦ (z.1, z.2.1)
  let pair₀₂ : X × X × X → X × X := fun z ↦ (z.1, z.2.2)
  have hc₀₁ : Continuous pair₀₁ := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hc₀₂ : Continuous pair₀₂ := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have h₀₂ : r.map pair₀₂ ∈ couplings μ η := by
    constructor
    · rw [map_probability_map r hc₀₂.measurable measurable_fst]
      change r.map (Prod.fst ∘ pair₀₁) = μ
      rw [← map_probability_map r hc₀₁.measurable measurable_fst, hr₀₁]
      exact hp.1.1
    · rw [map_probability_map r hc₀₂.measurable measurable_snd]
      change r.map (Prod.snd ∘ Prod.snd) = η
      rw [← map_probability_map r measurable_snd measurable_snd, hr₁₂]
      exact hq.1.2
  let a : X × X × X → ℝ := fun z ↦ dist z.1 z.2.1
  let b : X × X × X → ℝ := fun z ↦ dist z.2.1 z.2.2
  let c : X × X × X → ℝ := fun z ↦ dist z.1 z.2.2
  have ha : Continuous a := continuous_fst.dist (continuous_fst.comp continuous_snd)
  have hb : Continuous b :=
    (continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)
  have ha₂ : MemLp a 2 r.toMeasure :=
    ha.memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hb₂ : MemLp b 2 r.toMeasure :=
    hb.memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have haOpt : IsOptimalCoupling μ ν (r.map pair₀₁) := by rwa [hr₀₁]
  have hbOpt : IsOptimalCoupling ν η (r.map Prod.snd) := by rwa [hr₁₂]
  calc
    W2 μ η ≤ lpNorm c 2 r.toMeasure := by
      change W2 μ η ≤ lpNorm (fun z ↦ dist (pair₀₂ z).1 (pair₀₂ z).2) 2 r.toMeasure
      rw [lpNorm_dist_eq_sqrt_transportCost r hc₀₂.measurable, ← Real.sqrt_sq (w2_nonneg μ η)]
      exact Real.sqrt_le_sqrt (w2_sq_le_transportCost μ η _ h₀₂)
    _ ≤ lpNorm (a + b) 2 r.toMeasure := lpNorm_mono_real (ha₂.add hb₂) (fun z ↦ by
      change ‖dist z.1 z.2.2‖ ≤ dist z.1 z.2.1 + dist z.2.1 z.2.2
      simpa only [Real.norm_of_nonneg dist_nonneg] using dist_triangle z.1 z.2.1 z.2.2)
    _ ≤ lpNorm a 2 r.toMeasure + lpNorm b 2 r.toMeasure := lpNorm_add_le ha₂ (by norm_num)
    _ = W2 μ ν + W2 ν η :=
      congrArg₂ (· + ·) (lpNorm_of_optimal_pair r hc₀₁.measurable haOpt)
        (lpNorm_of_optimal_pair r measurable_snd hbOpt)

namespace WassersteinSpace

noncomputable instance instMetricSpace : MetricSpace (WassersteinSpace X) where
  dist a b := W2 (equivProbabilityMeasure X a) (equivProbabilityMeasure X b)
  dist_self a := w2_self (equivProbabilityMeasure X a)
  dist_comm a b := w2_comm (equivProbabilityMeasure X a) (equivProbabilityMeasure X b)
  dist_triangle a b c := w2_triangle (equivProbabilityMeasure X a)
    (equivProbabilityMeasure X b) (equivProbabilityMeasure X c)
  eq_of_dist_eq_zero h := (equivProbabilityMeasure X).injective ((w2_eq_zero_iff _ _).mp h)

@[simp]
theorem dist_eq_w2 (a b : WassersteinSpace X) :
    dist a b = W2 (equivProbabilityMeasure X a) (equivProbabilityMeasure X b) := rfl

theorem exists_metricSpace (X : Type u) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] :
    ∃ m : MetricSpace (WassersteinSpace X), ∀ a b : WassersteinSpace X,
      @Dist.dist _ m.toPseudoMetricSpace.toDist a b =
        W2 (equivProbabilityMeasure X a) (equivProbabilityMeasure X b) :=
  ⟨instMetricSpace, dist_eq_w2⟩

end WassersteinSpace

end Geo05

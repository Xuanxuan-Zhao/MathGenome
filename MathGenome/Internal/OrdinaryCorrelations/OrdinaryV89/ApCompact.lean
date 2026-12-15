import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCompact
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

namespace OrdinaryV89.ApCompact

universe u v

theorem compactIffSeqCompact (X : Type u) [MetricSpace X] (s : Set X) :
    IsCompact s ↔ IsSeqCompact s :=
  isCompact_iff_isSeqCompact

theorem finiteNet (X : Type u) [MetricSpace X] (s : Set X) (hs : IsCompact s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t ⊆ s, Set.Finite t ∧ s ⊆ ⋃ x ∈ t, Metric.ball x ε :=
  hs.finite_cover_balls hε

theorem lebesgueNumber (X : Type u) [MetricSpace X] (s : Set X) (U : Set (Set X))
    (hs : IsCompact s) (hU : ∀ V ∈ U, IsOpen V) (hcover : s ⊆ ⋃₀ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, ∃ V ∈ U, Metric.ball x δ ⊆ V :=
  lebesgue_number_lemma_of_metric_sUnion hs hU hcover

noncomputable def productDistance {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    (x y : ∀ n, X n) : ℝ :=
  Specs.OrdinaryV89.ApCompact.productDistanceValue x y

private theorem summableWeights : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) :=
  (summable_nat_add_iff 1).2
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem productDistanceSummable (X : ℕ → Type u) [∀ n, MetricSpace (X n)] (x y : ∀ n, X n) :
    Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * min 1 (dist (x n) (y n))) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (le_min zero_le_one dist_nonneg))
    (fun _ => mul_le_of_le_one_right (by positivity) (min_le_left _ _)) summableWeights

variable {X : ℕ → Type u} [∀ n, MetricSpace (X n)]

private theorem productDistanceTriangle (x y z : ∀ n, X n) :
    productDistance x z ≤ productDistance x y + productDistance y z := by
  have hxy := productDistanceSummable X x y
  have hyz := productDistanceSummable X y z
  unfold productDistance Specs.OrdinaryV89.ApCompact.productDistanceValue
  rw [← hxy.tsum_add hyz]
  refine (productDistanceSummable X x z).tsum_le_tsum (fun n => ?_) (hxy.add hyz)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hxy' : dist (x n) (y n) ≤ 1
  · by_cases hyz' : dist (y n) (z n) ≤ 1
    · rw [min_eq_right hxy', min_eq_right hyz']
      exact (min_le_right _ _).trans (dist_triangle _ (y n) _)
    · rw [min_eq_left (le_of_not_ge hyz')]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one dist_nonneg))
  · rw [min_eq_left (le_of_not_ge hxy')]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one dist_nonneg))

private theorem eqOfProductDistanceZero {x y : ∀ n, X n} (h : productDistance x y = 0) :
    x = y := by
  funext n
  have hn := (productDistanceSummable X x y).le_tsum n
    (fun j _ => mul_nonneg (by positivity) (le_min zero_le_one dist_nonneg))
  change (2 : ℝ)⁻¹ ^ (n + 1) * min 1 (dist (x n) (y n)) ≤ productDistance x y at hn
  rw [h] at hn
  have hw : 0 < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
  have hmin := nonpos_of_mul_nonpos_right hn hw
  exact dist_eq_zero.mp (le_antisymm ((min_le_iff.mp hmin).resolve_left (by norm_num)) dist_nonneg)

@[instance_reducible]
private noncomputable def weightedProductMetric : MetricSpace (∀ n, X n) where
  dist := productDistance
  dist_self x := by simp [productDistance, Specs.OrdinaryV89.ApCompact.productDistanceValue]
  dist_comm x y := by simp only [productDistance,
    Specs.OrdinaryV89.ApCompact.productDistanceValue, dist_comm (x _) (y _)]
  dist_triangle := productDistanceTriangle
  eq_of_dist_eq_zero := eqOfProductDistanceZero

private theorem continuousProductDistance :
    Continuous (fun p : (∀ n, X n) × (∀ n, X n) => productDistance p.1 p.2) := by
  unfold productDistance Specs.OrdinaryV89.ApCompact.productDistanceValue
  refine continuous_tsum (fun n => ?_) summableWeights (fun n p => ?_)
  · have hp := (continuous_apply n).comp
        (continuous_fst : Continuous (Prod.fst : (∀ n, X n) × (∀ n, X n) → _))
    have hq := (continuous_apply n).comp
        (continuous_snd : Continuous (Prod.snd : (∀ n, X n) × (∀ n, X n) → _))
    exact continuous_const.mul (continuous_const.min (hp.dist hq))
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (le_min zero_le_one dist_nonneg))]
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

theorem compactProduct (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)] :
    ∃ m : MetricSpace (∀ n, X n),
      (∀ x y, @dist _ m.toDist x y = productDistance x y) ∧
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (∀ n, X n)) ∧
      @CompactSpace (∀ n, X n) m.toUniformSpace.toTopologicalSpace := by
  let m : MetricSpace (∀ n, X n) := weightedProductMetric
  have hcont : @Continuous _ _ inferInstance m.toUniformSpace.toTopologicalSpace id :=
    (@continuous_iff_continuous_dist _ _ m.toPseudoMetricSpace _ id).2 continuousProductDistance
  have heq : m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (∀ n, X n)) := by
    have ht2 : @T2Space _ m.toUniformSpace.toTopologicalSpace := by
      let _ := m
      let _ := m.toUniformSpace.toTopologicalSpace
      exact inferInstance
    have hclosed := @Continuous.isClosedEmbedding _ _ inferInstance
      m.toUniformSpace.toTopologicalSpace inferInstance ht2 id hcont Function.injective_id
    obtain ⟨⟨⟨hind⟩, _⟩, _⟩ := hclosed
    exact (@induced_id _ m.toUniformSpace.toTopologicalSpace).symm.trans hind.symm
  exact ⟨m, fun _ _ => rfl, heq, heq.symm ▸ (inferInstance : CompactSpace (∀ n, X n))⟩

theorem uniformContinuous (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] (f : X → Y) (hf : Continuous f) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous hf

end OrdinaryV89.ApCompact

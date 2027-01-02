import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G3_7
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Samples
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.SampleAverage

namespace PC2D1.TOP01.G3_7
universe u v
open SampleAverage
open scoped Topology

private theorem continuousAt_average {X : Type u} [MetricSpace X] {A : Set X}
    (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A)
    (near : ∀ x (a : A) i, φ i x ≠ 0 →
      dist (sample i).val a.val < (9 / 2 : ℝ) * dist x.val a.val)
    {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    [LocallyConvexSpace ℝ L] (f : C(↥A, L)) (a : A) :
    ContinuousAt (average φ sample f) a.val := by
  rw [ContinuousAt, on_set]
  intro U hU
  obtain ⟨V, hV, hconv, hVU⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset ℝ L).mp inferInstance (f a) U hU
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp
    (f.continuous.continuousAt.preimage_mem_nhds hV)
  change average φ sample f ⁻¹' U ∈ 𝓝 a.val
  refine Metric.mem_nhds_iff.mpr ⟨2 * ρ / 9, by linarith, ?_⟩
  intro x hx
  have hd := Metric.mem_ball.mp hx
  apply hVU
  by_cases h : x ∈ A
  · rw [on_set φ sample f ⟨x, h⟩]
    apply hball
    exact Metric.mem_ball.mpr (show dist x a.val < ρ by linarith)
  · let y : ↥(Aᶜ) := ⟨x, h⟩
    rw [outside φ sample f y]
    refine hconv.sum_mem (fun i _ => φ.nonneg i y)
      (φ.sum_finsupport (Set.mem_univ y)) ?_
    intro i hi
    apply hball
    have hb := near y a i ((φ.mem_finsupport y).mp hi)
    change dist (sample i).val a.val < (9 / 2 : ℝ) * dist x a.val at hb
    exact Metric.mem_ball.mpr (show dist (sample i).val a.val < ρ by linarith)

theorem dugundjiExtension :
  ∀ {X : Type u} [MetricSpace X] (A : Set X), A.Nonempty → IsClosed A →
    ∃ (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A),
      (∀ i, closure {x | φ i x ≠ 0} ⊆ Metric.ball i (Metric.infDist i.val A / 3)) ∧
      ∀ {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
        [T2Space L] [ContinuousAdd L] [ContinuousSMul ℝ L] [LocallyConvexSpace ℝ L]
        (f : C(↥A, L)),
        Continuous (SampleAverage.average φ sample f) ∧
        (∀ a : A, SampleAverage.average φ sample f a.val = f a) ∧
        Set.range (SampleAverage.average φ sample f) ⊆ convexHull ℝ (Set.range f)
    := by
  intro X _ A hne hc
  obtain ⟨φ, sample, _, _, hs, _, _, near⟩ := Samples.exists_samples A hne hc
  refine ⟨φ, sample, hs, ?_⟩
  intro L _ _ _ _ _ _ _ f
  refine ⟨continuous_iff_continuousAt.mpr ?_, on_set φ sample f, range_subset φ sample f⟩
  intro x
  by_cases hx : x ∈ A
  · exact continuousAt_average φ sample near f ⟨x, hx⟩
  · exact (continuous_compl φ sample f x hx).continuousAt (hc.isOpen_compl.mem_nhds hx)

end PC2D1.TOP01.G3_7

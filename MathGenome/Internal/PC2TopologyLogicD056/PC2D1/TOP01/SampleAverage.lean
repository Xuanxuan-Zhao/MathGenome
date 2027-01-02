import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.SampleAverage

namespace PC2D1.TOP01.SampleAverage
universe u v
open scoped Classical Topology

variable {X : Type u} [MetricSpace X] {A : Set X}
    (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A)
    {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]

noncomputable abbrev Impl.average (f : C(↥A, L)) := SampleAverage.average φ sample f

theorem on_set (f : C(↥A, L)) (a : A) : average φ sample f a.val = f a := by
  rw [average, dif_pos a.property]

theorem outside (f : C(↥A, L)) (y : ↥(Aᶜ)) :
    average φ sample f y.val = ∑ i ∈ φ.finsupport y, φ i y • f (sample i) := by
  rw [average, dif_neg (show y.val ∉ A from y.property)]

theorem local_sum (f : C(↥A, L)) (x : ↥(Aᶜ)) :
    ∀ᶠ y in 𝓝 x, average φ sample f y.val =
      ∑ i ∈ φ.fintsupport x, φ i y • f (sample i) := by
  apply (φ.eventually_finsupport_subset x).mono
  intro y hy
  rw [outside]
  apply Finset.sum_subset hy
  intro i _ hi
  have h : φ i y = 0 := by
    by_contra hn
    exact hi ((φ.mem_finsupport y).mpr hn)
  rw [h, zero_smul]

theorem continuous_compl [ContinuousAdd L] [ContinuousSMul ℝ L] (f : C(↥A, L)) :
    ContinuousOn (average φ sample f) Aᶜ := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro x
  have h : Continuous (fun y => ∑ i ∈ φ.fintsupport x, φ i y • f (sample i)) :=
    continuous_finsetSum _ fun i _ => (φ i).continuous.smul continuous_const
  exact h.continuousAt.congr (Filter.EventuallyEq.symm (local_sum φ sample f x))

theorem range_subset (f : C(↥A, L)) :
    Set.range (average φ sample f) ⊆ convexHull ℝ (Set.range f) := by
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ A
  · rw [on_set φ sample f ⟨x, hx⟩]
    exact subset_convexHull ℝ _ (Set.mem_range_self _)
  · let y : ↥(Aᶜ) := ⟨x, hx⟩
    rw [outside φ sample f y]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => φ.nonneg i y)
      (φ.sum_finsupport (Set.mem_univ y))
      (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self (sample i)))

end PC2D1.TOP01.SampleAverage

import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTContinuityCells

open Function MeasureTheory Set Filter Topology Metric

namespace A056.Transport

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma goodRadius (μ : ProbabilityMeasure X) (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Ioo (δ / 4) (δ / 2), (μ : Measure X) (frontier (ball x r)) = 0 := by
  have hc := Measure.countable_meas_level_set_pos (μ := (μ : Measure X))
    (g := fun y => dist y x) (continuous_id.dist continuous_const).measurable
  have he := measure_sdiff_null (s := Ioo (δ / 4) (δ / 2)) (hc.measure_zero volume)
  have hp : 0 < ENNReal.ofReal (δ / 2 - δ / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  rw [← Real.volume_Ioo, ← he] at hp
  obtain ⟨r, hr, hn⟩ := nonempty_of_measure_ne_zero hp.ne'
  exact ⟨r, hr, measure_mono_null frontier_ball_subset_sphere
    (nonpos_iff_eq_zero.mp (le_of_not_gt hn))⟩

omit [BorelSpace X] in
private lemma nullDiff (μ : Measure X) {s t : Set X}
    (hs : μ (frontier s) = 0) (ht : μ (frontier t) = 0) :
    μ (frontier (s \ t)) = 0 := by
  rw [sdiff_eq]
  apply measure_mono_null (frontier_inter_subset s tᶜ)
  rw [frontier_compl]
  exact measure_union_null (measure_mono_null inter_subset_left hs)
    (measure_mono_null inter_subset_right ht)

theorem continuityCells (μ : ProbabilityMeasure X) {K : Set X} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (A : Fin n → Set X),
      K ⊆ ⋃ i, A i ∧ Pairwise (Disjoint on A) ∧
      ∀ i, MeasurableSet (A i) ∧
        (∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ δ) ∧
        (μ : Measure X) (frontier (A i)) = 0 ∧
        ∀ (ν : ℕ → ProbabilityMeasure X), Tendsto ν atTop (𝓝 μ) →
          Tendsto (fun j => ν j (A i)) atTop (𝓝 (μ (A i))) := by
  classical
  choose r hr hn using fun x => goodRadius μ x hδ
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr
      ⟨x, mem_ball_self (lt_trans (by positivity) (hr x).1)⟩)
  let c : Fin s.card → X := fun i => s.equivFin.symm i
  let B := fun i => ball (c i) (r (c i))
  refine ⟨s.card, disjointed B, ?_, disjoint_disjointed B, ?_⟩
  · rw [iUnion_disjointed]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨s.equivFin ⟨y, hy⟩, by simpa [B, c] using hxy⟩
  intro i
  have hm : ∀ j, MeasurableSet (B j) := fun _ => isOpen_ball.measurableSet
  have hz : (μ : Measure X) (frontier (disjointed B i)) = 0 :=
    disjointedRec (f := B) (p := fun t => (μ : Measure X) (frontier t) = 0)
      (fun _ j ht => nullDiff _ ht (hn (c j))) (hn (c i))
  refine ⟨disjointedRec (f := B) (p := MeasurableSet)
    (fun _ j ht => ht.diff (hm j)) (hm i), ?_, hz, ?_⟩
  · intro x hx y hy
    have hx' : dist x (c i) < r (c i) := mem_ball.mp (disjointed_subset B i hx)
    have hy' : dist y (c i) < r (c i) := mem_ball.mp (disjointed_subset B i hy)
    linarith [dist_triangle_right x y (c i), (hr (c i)).2]
  · intro ν hν
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hν
      (by simp [ProbabilityMeasure.coeFn_def, hz])

end A056.Transport

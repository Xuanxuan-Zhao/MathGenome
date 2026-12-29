import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D10.U090.Main

/-! R057-D10-090. Both failures for embeddings into compact cubes. -/
open Filter D10Topology.Ch09 D10Topology.Ch09.MetricComparison
open scoped Topology
namespace NotesR057.D10.U090

private theorem graph_embedding : Topology.IsEmbedding graph := by
  have h : Continuous (fun t : OpenUnitInterval => 1 / t.val) :=
    continuous_const.div continuous_subtype_val (fun t => t.property.1.ne')
  have hg : Continuous graph :=
    (continuous_subtype_val.subtype_mk _).prodMk
      (((continuous_const.add (Real.continuous_sin.comp h)).div_const 2).subtype_mk _)
  exact Topology.IsEmbedding.of_comp (g := fun p : I × I => p.1.val) hg
    (continuous_subtype_val.comp continuous_fst)
    (Topology.IsEmbedding.subtypeVal (X := ℝ) (p := fun x => x ∈ Set.Ioo (0 : ℝ) 1))

private theorem alternating (n : ℕ) :
    (Even n → (graph (sample n)).2.val = 1) ∧
    (Odd n → (graph (sample n)).2.val = 0) := by
  have h : (graph (sample n)).2.val = (1 + (-1 : ℝ) ^ n) / 2 := by
    change (1 + Real.sin (1 / (1 / (Real.pi / 2 + (n : ℝ) * Real.pi)))) / 2 = _
    rw [one_div_one_div, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  rw [h]
  constructor
  · intro he
    norm_num [he.neg_one_pow]
  · intro ho
    norm_num [ho.neg_one_pow]

theorem R057_D10_090_preservation : preservationFailure := by
  have ht : Tendsto (fun n => (sample n).val) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop (Real.pi / 2)
      (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos))
  have hC := Metric.cauchySeq_iff.mp ht.cauchySeq
  refine ⟨inferInstance, graph_embedding, fun _ => ⟨rfl, rfl⟩,
    fun n => (sample n).property, ht,
    Metric.cauchySeq_iff.mpr hC, alternating, ?_⟩
  intro hc
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc 1 zero_lt_one
  have h := hN (2*N) (by omega) (2*N+1) (by omega)
  rw [Prod.dist_eq] at h
  have hs := (max_lt_iff.mp h).2
  change dist (graph (sample (2*N))).2.val (graph (sample (2*N+1))).2.val < 1 at hs
  rw [(alternating _).1 (even_two_mul N), (alternating _).2 (odd_two_mul_add_one N)] at hs
  norm_num [Real.dist_eq] at hs

theorem R057_D10_090_reflection : reflectionFailure := by
  refine ⟨inferInstance, tangentMetric_distance, fun _ => rfl, fun _ => rfl,
    ?_, reciprocal_tangent_not_cauchy, ?_⟩
  · rw [← (topologicallyEquivalent_iff_topology_eq _ _).mp tangent_topology]
    exact cubeContraction_embedding
  · have h := (reciprocal_tendsto_zero.div_const 2).cauchySeq
    have hC := Metric.cauchySeq_iff.mp h
    exact Metric.cauchySeq_iff.mpr hC

end NotesR057.D10.U090

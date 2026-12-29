import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C02_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyRows
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.PolyhedralTangentNormal

open Filter Topology
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma hull_test {s : Set V} {u v : V} (h : ∀ w ∈ s, ⟪u, w⟫ ≤ 0)
    (hv : v ∈ PointedCone.hull ℝ s) : ⟪u, v⟫ ≤ 0 := by
  obtain ⟨c, hs, hc, rfl⟩ := PointedCone.mem_hull_set.mp hv
  rw [Finsupp.sum, inner_sum]
  apply Finset.sum_nonpos
  intro w hw
  rw [inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (hc w) (h w (hs hw))

variable {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {x : V}

private lemma feasible_steps (hx : x ∈ rowPolyhedron a b) (v : V)
    (hv : ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ ≤ 0) :
    ∃ t : ℕ → ℝ, (∀ k, 0 < t k) ∧ Antitone t ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ k, x + t k • v ∈ rowPolyhedron a b := by
  obtain ⟨s, hs, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hlim : Tendsto (fun k => x + s k • v) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := v)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_strict_inactive hx))
  refine ⟨fun k => s (k + N), fun k => hp _, fun _ _ h => hs.antitone (Nat.add_le_add_right h _),
    ht.comp (tendsto_add_atTop_nat N), ?_⟩
  intro k i
  by_cases hi : i ∈ activeIndices a b x
  · change ⟪a i, x⟫ = b i at hi
    rw [inner_add_right, inner_smul_right, hi]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hp _).le (hv i hi))
  · exact (hN (k + N) (Nat.le_add_left _ _) i hi).le

theorem polyhedron_cones :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ) (x : V), x ∈ rowPolyhedron a b →
    tangentCone (rowPolyhedron a b) x =
      (PointedCone.hull ℝ ((fun y => y - x) '' rowPolyhedron a b) : Set V) ∧
    tangentCone (rowPolyhedron a b) x =
      {v | ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ ≤ 0} ∧
    IsClosed (tangentCone (rowPolyhedron a b) x) ∧
    normalCone (rowPolyhedron a b) x =
      (PointedCone.hull ℝ (a '' activeIndices a b x) : Set V) := by
  intro V _ _ _ ι _ a b x hx
  classical
  let D := (fun y => y - x) '' rowPolyhedron a b
  let K : Set V := {v | ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ ≤ 0}
  have hclosed : IsClosed K := by
    have he : K = ⋂ i : activeIndices a b x, {v | ⟪a i.val, v⟫ ≤ 0} := by
      ext v
      simp [K]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const
  have diff (i) (hi : i ∈ activeIndices a b x) : ∀ w ∈ D, ⟪a i, w⟫ ≤ 0 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [inner_sub_right]
    exact sub_nonpos.mpr ((hy i).trans_eq (show ⟪a i, x⟫ = b i from hi).symm)
  have hK : K = (PointedCone.hull ℝ D : Set V) := by
    ext v
    constructor
    · intro hv
      obtain ⟨t, hp, _, _, hf⟩ := feasible_steps hx v hv
      apply ((PointedCone.hull ℝ D).smul_mem_iff (hp 0)).mp
      exact PointedCone.subset_hull (s := D) ⟨_, hf 0, add_sub_cancel_left _ _⟩
    · exact fun hv i hi => hull_test (diff i hi) hv
  have hT : tangentCone (rowPolyhedron a b) x = K := by
    ext v
    constructor
    · rintro ⟨y, t, hy, hp, _, _, hv⟩
      apply hclosed.mem_of_tendsto hv
      apply Eventually.of_forall
      intro k
      rw [hK]
      exact (PointedCone.hull ℝ D).smul_mem (inv_pos.mpr (hp k)).le
        (PointedCone.subset_hull (s := D) ⟨_, hy k, rfl⟩)
    · intro hv
      obtain ⟨t, hp, ha, ht, hf⟩ := feasible_steps hx v hv
      refine ⟨_, t, hf, hp, ha, ht, ?_⟩
      simp only [add_sub_cancel_left, inv_smul_smul₀ (hp _).ne']
      exact tendsto_const_nhds
  refine ⟨hT.trans hK, hT, hT.symm ▸ hclosed, ?_⟩
  ext u
  constructor
  · intro hu
    let g := fun i : activeIndices a b x => a i.val
    have he : a '' activeIndices a b x = Set.range g := by
      ext w
      simp [g]
    rw [he]
    let := Fintype.ofFinite ↥(activeIndices a b x)
    apply VariationalNotes.ConvexGeometry.mem_finite_conicHull_of_polar g u
    intro v hv
    have hvK : v ∈ K := fun i hi => hv ⟨i, hi⟩
    rw [hK] at hvK
    apply hull_test (s := D) _ hvK
    rintro _ ⟨y, hy, rfl⟩
    exact hu y hy
  · intro hu y hy
    rw [real_inner_comm]
    apply hull_test _ hu
    rintro _ ⟨i, hi, rfl⟩
    rw [real_inner_comm]
    exact diff i hi _ ⟨y, hy, rfl⟩

end A056.Geometry

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Simplex
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_11

open D10Topology.Ch17 Specs.PC2D1.TOP01
namespace PC2D1.TOP01

open scoped Topology Classical

/-- A relative interior point can move a small distance away from any
point of the set while staying inside the set. -/
private lemma extend_from_vertex {n : ℕ} {A : Set (Point n)} {x v : Point n}
    (hx : x ∈ intrinsicInterior ℝ A) (hv : v ∈ A) :
    ∃ r : ℝ, r < 0 ∧ AffineMap.lineMap x v r ∈ A := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hx
  let f : ℝ → affineSpan ℝ A := fun r =>
    ⟨AffineMap.lineMap (y : Point n) v r,
      AffineMap.lineMap_mem r y.property (subset_affineSpan ℝ A hv)⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous (fun r : ℝ => AffineMap.lineMap (y : Point n) v r)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hf : f 0 = y := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
  have hm : Subtype.val ⁻¹' A ∈ 𝓝 (f 0) := hf.symm ▸ mem_interior_iff_mem_nhds.mp hy
  have he : ∀ᶠ r in 𝓝[<] (0 : ℝ), f r ∈ Subtype.val ⁻¹' A :=
    (hc.continuousAt.continuousWithinAt hm)
  exact (Filter.Eventually.and (show ∀ᶠ r in 𝓝[<] (0 : ℝ), r < 0 from
    self_mem_nhdsWithin) he).exists

private lemma cell_subset_of_interior {n : ℕ} (K : ComplexIn n)
    {s t : Cell n} (hs : s ∈ K.cells) (ht : t ∈ K.cells) {x : Point n}
    (hx : x ∈ intrinsicInterior ℝ (cellHull s)) (hxt : x ∈ cellHull t) :
    s ⊆ t := by
  intro v hv
  by_contra hvt
  have hi : AffineIndependent ℝ ((↑) : ↥(s : Set (Point n)) → Point n) :=
    K.independent s hs
  obtain ⟨u, hsu, hu, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hi
  let b : AffineBasis u ℝ (Point n) := ⟨Subtype.val, hu, by rw [Subtype.range_coe, hspan]⟩
  let i : u := ⟨v, hsu hv⟩
  let c := b.coord i
  have cv : c v = 1 := b.coord_apply_eq i
  have cz (w : Point n) (hw : w ∈ s) (hne : v ≠ w) : c w = 0 :=
    b.coord_apply_ne (i := i) (j := ⟨w, hsu hw⟩) (fun h => hne (congrArg Subtype.val h))
  have hpos : cellHull s ⊆ c ⁻¹' Set.Ici 0 := by
    refine convexHull_min ?_ ((convex_Ici _).affine_preimage c)
    intro w hw
    change 0 ≤ c w
    by_cases h : v = w
    · rw [← h, cv]
      exact zero_le_one
    · exact (cz w hw h).ge
  have hzero : cellHull (s ∩ t) ⊆ c ⁻¹' ({0} : Set ℝ) := by
    refine convexHull_min ?_ (Convex.affine_preimage c (convex_singleton _))
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw
    exact cz w hw₁ (fun e => hvt (e.symm ▸ hw₂))
  have hcommon : x ∈ cellHull (s ∩ t) := by
    apply Set.mem_of_subset_of_mem (K.inter_eq s hs t ht).subset
    exact ⟨intrinsicInterior_subset hx, hxt⟩
  have cx : c x = 0 := hzero hcommon
  obtain ⟨r, hr, hy⟩ := extend_from_vertex hx (v := v) (subset_convexHull ℝ _ hv)
  have h : 0 ≤ c (AffineMap.lineMap x v r) := hpos hy
  rw [AffineMap.apply_lineMap, cx, cv, AffineMap.lineMap_apply_module] at h
  exact hr.not_ge (by simpa using h)

theorem triangulates_of_support {n : ℕ} (K : ComplexIn n) {A : Set (Point n)}
    (h : complexSupport K = A) : Triangulates K A := by
  refine ⟨h, ?_⟩
  intro s hs t ht hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hne (Finset.Subset.antisymm
    (cell_subset_of_interior K hs ht hx (intrinsicInterior_subset hy))
    (cell_subset_of_interior K ht hs hy (intrinsicInterior_subset hx)))

theorem standard_face_compatible {n : ℕ} (T : Triangulation (standardAffineSimplex n))
    (hT : Subdivision.FaceCompatible T) : FaceCompatible T.complex := by
  exact ⟨triangulates_of_support _ T.covers,
    fun I => triangulates_of_support (restrictFace T.complex I) (hT I).1⟩

theorem small_subdivision : Specs.PC2D1.TOP01.small_subdivision := by
  intro n ε hε
  obtain ⟨T, hT, hmesh⟩ :=
    Subdivision.arbitrarily_fine_triangulation (standardAffineSimplex n) ε hε
  exact ⟨T.complex, standard_face_compatible T hT, hmesh⟩

theorem zero_mesh_subdivision : Specs.PC2D1.TOP01.zero_mesh_subdivision := by
  obtain ⟨T, hT, hmesh, _⟩ :=
    Subdivision.zero_dimensional_fine_triangulations (standardAffineSimplex 0)
  exact ⟨(T 0).complex, standard_face_compatible _ (hT 0), hmesh 0⟩

end PC2D1.TOP01

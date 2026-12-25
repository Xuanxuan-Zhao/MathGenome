import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CoverLower
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Complexes
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CoverComplex
import MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.GeometricBarycentricSubdivision
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13

open Set TopologicalSpace Geometry
open scoped BigOperators Topology

noncomputable section

abbrev FiniteSimplicialComplex.maxFaceDimension {n : ℕ}
    (K : FiniteSimplicialComplex ℝ n) : ℕ :=
  Specs.JointGeometry.CoverComplex.maxFaceDimension K

theorem coveringDimensionLE_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MetrizableSpace X] [MetrizableSpace Y] [CompactSpace X]
    [CompactSpace Y] [Nonempty X] [Nonempty Y] (e : X ≃ₜ Y) {d : ℕ}
    (h : coveringDimensionLE Y d) : coveringDimensionLE X d := by
  classical
  intro n U hU
  let U' i := Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(Y, X)) (U i)
  obtain ⟨m, V, hV, hRef, hMult⟩ := h n U' (fun y ↦ hU (e.symm y))
  refine ⟨m, fun i ↦ Opens.comap (⟨e, e.continuous⟩ : C(X, Y)) (V i), (fun x ↦ hV (e x)), ?_, fun x ↦ hMult (e x)⟩
  intro j
  obtain ⟨i, hi⟩ := hRef j
  exact ⟨i, fun x hx ↦ by simpa [U', Opens.mem_comap] using hi hx⟩

theorem coveringDimension_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MetrizableSpace X] [MetrizableSpace Y] [CompactSpace X]
    [CompactSpace Y] [Nonempty X] [Nonempty Y] (e : X ≃ₜ Y) :
    coveringDimension X = coveringDimension Y := by
  apply le_antisymm
  · by_cases h : coveringDimension Y = ⊤
    · simp [h]
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp h
    rw [← hd, coveringDimension_le_iff]
    exact coveringDimensionLE_of_homeomorph e ((coveringDimension_le_iff Y d).mp hd.ge)
  · by_cases h : coveringDimension X = ⊤
    · simp [h]
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp h
    rw [← hd, coveringDimension_le_iff]
    exact coveringDimensionLE_of_homeomorph e.symm ((coveringDimension_le_iff X d).mp hd.ge)

open Specs.JointGeometry.CoverLower (cubeCompact cubeNonempty)

private theorem cube_embeds_in_simplex {n d : ℕ} {s : Finset (Fin n → ℝ)}
    (hcard : s.card = d + 1) (hind : AffineIndependent ℝ ((↑) : s → (Fin n → ℝ))) :
    ∃ f : Icc (0 : Fin d → ℝ) 1 → (Fin n → ℝ),
      Continuous f ∧ Function.Injective f ∧ range f ⊆ convexHull ℝ (s : Set (Fin n → ℝ)) := by
  let e : Fin (d + 1) ≃ s := (Finset.equivFinOfCardEq hcard).symm
  let v (i : Fin (d + 1)) : Fin n → ℝ := e i
  let w (x : Icc (0 : Fin d → ℝ) 1) : Fin (d + 1) → ℝ :=
    Fin.cons (1 - ∑ i : Fin d, x.val i / (d + 1 : ℝ)) (fun i ↦ x.val i / (d + 1 : ℝ))
  have hden : (0 : ℝ) < d + 1 := by positivity
  have hsum (x) : ∑ i, w x i = 1 := by simp [w, Fin.sum_univ_succ]
  have hnonneg (x) (i) : 0 ≤ w x i := by
    refine Fin.cases ?_ (fun j ↦ div_nonneg (x.property.1 j) hden.le) i
    change 0 ≤ 1 - ∑ j : Fin d, x.val j / (d + 1 : ℝ)
    apply sub_nonneg.mpr
    rw [← Finset.sum_div, div_le_one hden]
    calc
      ∑ j : Fin d, x.val j ≤ ∑ _j : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ x.property.2 j
      _ ≤ (d : ℝ) + 1 := by simp
  let f (x) := ∑ i, w x i • v i
  refine ⟨f, ?_, ?_, ?_⟩
  · apply continuous_finsetSum
    intro i _
    refine (show Continuous (fun a ↦ w a i) from ?_).smul continuous_const
    refine Fin.cases ?_ (fun j ↦ ((continuous_apply j).comp continuous_subtype_val).div_const _) i
    change Continuous (fun x : Icc (0 : Fin d → ℝ) 1 ↦ 1 - ∑ j : Fin d, x.val j / (d + 1 : ℝ))
    exact continuous_const.sub (continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp continuous_subtype_val).div_const _)
  · intro x y hxy
    have hv : AffineIndependent ℝ v := hind.comp_embedding e.toEmbedding
    have hcomb : Finset.univ.affineCombination ℝ v (w x) =
        Finset.univ.affineCombination ℝ v (w y) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (hsum x),
        Finset.affineCombination_eq_linear_combination _ _ _ (hsum y)]
      exact hxy
    apply Subtype.ext
    funext j
    exact (div_left_inj' hden.ne').mp
      ((hv.affineCombination_eq_iff_eq (hsum x) (hsum y)).mp hcomb j.succ (Finset.mem_univ _))
  · rintro _ ⟨x, rfl⟩
    exact mem_convexHull_of_exists_fintype (w x) v (hnonneg x) (hsum x)
      (fun i ↦ (e i).property) rfl

private theorem lower_bound_of_face {n : ℕ} (K : FiniteSimplicialComplex ℝ n)
    [CompactSpace K.realization] [Nonempty K.realization]
    {s : Finset (Fin n → ℝ)} (hs : s ∈ K.faces) :
    ((s.card - 1 : ℕ) : ℕ∞) ≤ coveringDimension K.realization := by
  let d := s.card - 1
  have hc : s.card = d + 1 := by
    have := (K.toSimplicialComplex.nonempty_of_mem_faces hs).card_pos
    dsimp [d]
    omega
  obtain ⟨f, hf, hi, hsub⟩ := cube_embeds_in_simplex hc (K.toSimplicialComplex.indep hs)
  let g : Icc (0 : Fin d → ℝ) 1 → K.realization :=
    fun x ↦ ⟨f x, K.toSimplicialComplex.convexHull_subset_space hs (hsub (mem_range_self x))⟩
  have hg : Continuous g := hf.subtype_mk _
  have hgi : Function.Injective g := fun _ _ h ↦ hi (congrArg Subtype.val h)
  have hcl : IsClosed (range g) := (isCompact_range hg).isClosed
  let : Nonempty (range g) := (range_nonempty g).to_subtype
  let : CompactSpace (range g) := isCompact_iff_compactSpace.mp hcl.isCompact
  let e := (hg.isClosedEmbedding hgi).isEmbedding.toHomeomorph
  exact (le_coveringDimension_cube d).trans ((coveringDimension_homeomorph e).le.trans
    (coveringDimension_closedSubspace_le K.realization (range g) hcl))

open D10Topology.Ch17 (Euclidean GeometricComplex toMathlib toMathlib_faces toMathlib_space
  cellHull cellDiameter mesh mesh_attained dist_le_mesh)
open D10Topology.Ch17.Subdivision

open private withEmptyFace mem_withEmptyFace toMathlib_withEmptyFace imageComplex
  imageComplex_finite imageComplex_space from
    MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.GeometricBarycentricSubdivision

private theorem subdivision_card_le {n d : ℕ} (K : GeometricComplex n)
    (hcard : ∀ s ∈ K.cells, s.card ≤ d + 1) :
    ∀ s ∈ (barycentricComplex K).cells, s.card ≤ d + 1 := by
  intro s hs
  obtain ⟨C, hC, rfl⟩ := (mem_barycentricCells_iff K s).mp hs
  obtain ⟨G, hG, hCG⟩ := faceChain_carrier K C hC
  obtain ⟨D, hCD, hD, _⟩ := exists_saturated_faceChain G C
    (fun F hF ↦ ⟨hCG F hF, (hC.1 F hF).2⟩) hC.2
  exact Finset.card_image_le.trans ((Finset.card_le_card hCD).trans (hD ▸ hcard G hG))

private theorem subdivision_mesh_le {n d : ℕ} (K : GeometricComplex n)
    (hcard : ∀ s ∈ K.cells, s.card ≤ d + 1) :
    mesh (barycentricComplex K) ≤ (d : ℝ) / ((d : ℝ) + 1) * mesh K := by
  obtain ⟨s, hs, heq⟩ := mesh_attained (barycentricComplex K)
  obtain ⟨C, hC, rfl⟩ := (mem_barycentricCells_iff K s).mp hs
  rw [heq]
  exact barycentric_cell_diameter K hcard C hC

private def subdivide {n : ℕ} (K : GeometricComplex n) : ℕ → GeometricComplex n
  | 0 => K
  | k + 1 => barycentricComplex (subdivide K k)

private theorem fine_subdivision {n d : ℕ} (K : GeometricComplex n)
    (hcard : ∀ s ∈ K.cells, s.card ≤ d + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : GeometricComplex n,
      (toMathlib L).space = (toMathlib K).space ∧
      (∀ s ∈ L.cells, s.card ≤ d + 1) ∧ mesh L < ε := by
  let q : ℝ := (d : ℝ) / (d + 1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q < 1 := by dsimp [q]; apply (div_lt_one (by positivity)).mpr; linarith
  have hb (k : ℕ) : (toMathlib (subdivide K k)).space = (toMathlib K).space ∧
      (∀ s ∈ (subdivide K k).cells, s.card ≤ d + 1) ∧ mesh (subdivide K k) ≤ q ^ k * mesh K := by
    induction k with
    | zero => exact ⟨rfl, hcard, by simp [subdivide]⟩
    | succ k ih =>
      refine ⟨?_, subdivision_card_le _ ih.2.1, ?_⟩
      · rw [subdivide, toMathlib_space, barycentricComplex_support, ← toMathlib_space, ih.1]
      · calc
          mesh (subdivide K (k + 1)) ≤ q * mesh (subdivide K k) :=
            subdivision_mesh_le _ ih.2.1
          _ ≤ q * (q ^ k * mesh K) := mul_le_mul_of_nonneg_left ih.2.2 hq
          _ = q ^ (k + 1) * mesh K := by rw [pow_succ]; ring
  have hlim : Filter.Tendsto (fun k : ℕ ↦ q ^ k * mesh K) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (mesh K)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨subdivide K k, (hb k).1, (hb k).2.1, (hb k).2.2.trans_lt hk⟩

private theorem vertex_star_refinement {n d m : ℕ} (K : GeometricComplex n)
    (hcard : ∀ s ∈ K.cells, s.card ≤ d + 1)
    {ε : ℝ} (hmesh : mesh K < ε)
    (U : Fin m → Opens (toMathlib K).space)
    (hU : ∀ x : (toMathlib K).space, ∃ i, Metric.ball x ε ⊆ U i) :
    ∃ (k : ℕ) (V : Fin k → Opens (toMathlib K).space),
      (∀ x : (toMathlib K).space, ∃ j, x ∈ V j) ∧
      (∀ j, ∃ i, V j ≤ U i) ∧
      (∀ x, openCoverMultiplicity (toMathlib K).space V x ≤ d + 1) := by
  classical
  let L := toMathlib K
  let B := K.cells.biUnion id
  have cell {s} (hs : s ∈ L.faces) : s ∈ K.cells := by
    change s ∈ (toMathlib K).faces at hs
    rw [toMathlib_faces] at hs
    exact hs.1
  have memB {s : Finset (Euclidean n)} {v : Euclidean n}
      (hs : s ∈ L.faces) (hv : v ∈ s) : v ∈ B :=
    Finset.mem_biUnion.mpr ⟨s, cell hs, hv⟩
  let e := B.equivFin
  let V : Fin B.card → Opens L.space := fun i ↦
    ⟨(Subtype.val ⁻¹' (⋃ s ∈ {s ∈ L.faces | (e.symm i).val ∉ s},
        convexHull ℝ (s : Set (Euclidean n))))ᶜ,
      ((K.cells.finite_toSet.subset fun _ hs ↦ cell hs.1).isClosed_biUnion
        (fun s _ ↦ (s.finite_toSet.isCompact_convexHull ℝ).isClosed)
        |>.preimage continuous_subtype_val).isOpen_compl⟩
  have star (i : Fin B.card) (x : L.space) :
      x ∈ V i ↔ ∀ s ∈ L.faces, x.val ∈ convexHull ℝ (s : Set (Euclidean n)) →
        (e.symm i).val ∈ s := by
    change (x.val ∉ ⋃ s ∈ {s ∈ L.faces | (e.symm i).val ∉ s},
      convexHull ℝ (s : Set (Euclidean n))) ↔ _
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h s hs hx
      by_contra hv
      exact h ⟨s, ⟨⟨hs, hv⟩, hx⟩⟩
    · rintro h ⟨s, ⟨⟨hs, hv⟩, hx⟩⟩
      exact hv (h s hs hx)
  refine ⟨B.card, V, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp x.property
    let S := K.cells.filter fun t ↦ t ∈ L.faces ∧ x.val ∈ convexHull ℝ (t : Set (Euclidean n))
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨cell hs, hs, hxs⟩
    obtain ⟨t, ht, hmin⟩ := S.exists_min_image Finset.card ⟨s, hsS⟩
    obtain ⟨_, htL, hxt⟩ := Finset.mem_filter.mp ht
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces htL
    refine ⟨e ⟨v, memB htL hv⟩, (star _ _).mpr ?_⟩
    intro u hu hxu
    have hxInter : x.val ∈ convexHull ℝ ((t ∩ u : Finset (Euclidean n)) : Set _) := by
      rw [Finset.coe_inter]
      exact L.inter_subset_convexHull htL hu ⟨hxt, hxu⟩
    have hne : (t ∩ u).Nonempty :=
      Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x.val, hxInter⟩)
    have hface := L.down_closed htL Finset.inter_subset_left hne
    have hle := hmin _ (Finset.mem_filter.mpr ⟨cell hface, hface, hxInter⟩)
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
    simpa only [e.symm_apply_apply] using (Finset.mem_inter.mp (heq.symm ▸ hv)).2
  · intro i
    let v := (e.symm i).val
    obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.mp (e.symm i).property
    have hvL : v ∈ L.space := by
      rw [show L.space = _ from toMathlib_space K]
      exact mem_iUnion₂.mpr ⟨s, hs, subset_convexHull ℝ _ hv⟩
    obtain ⟨j, hj⟩ := hU ⟨v, hvL⟩
    refine ⟨j, fun x hx ↦ hj ?_⟩
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp x.property
    have hvt := (star i x).mp hx t ht hxt
    exact (dist_le_mesh K t (cell ht) x.val hxt v (subset_convexHull ℝ _ hvt)).trans_lt hmesh
  · intro x
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp x.property
    change (Finset.univ.filter fun i ↦ x ∈ V i).card ≤ d + 1
    refine le_trans (Finset.card_le_card_of_injOn (fun i ↦ (e.symm i).val) ?_ ?_) (hcard s (cell hs))
    · intro i hi
      exact (star i x).mp (Finset.mem_filter.mp hi).2 s hs hxs
    · intro i _ j _ h
      exact e.symm.injective (Subtype.ext h)

private theorem coveringDimensionLE_geometricComplex {n d : ℕ} (K : GeometricComplex n)
    [CompactSpace (toMathlib K).space] [Nonempty (toMathlib K).space]
    (hcard : ∀ s ∈ K.cells, s.card ≤ d + 1) :
    coveringDimensionLE (toMathlib K).space d := by
  intro m U hU
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric (s := univ) isCompact_univ
    (fun i ↦ (U i).isOpen) (fun x _ ↦ mem_iUnion.mpr (hU x))
  obtain ⟨L, he, hL, hmesh⟩ := fine_subdivision K hcard hε
  generalize hS : (toMathlib K).space = S at U hU hball ⊢
  rw [← he] at hS
  subst S
  exact vertex_star_refinement L hL hmesh U fun x ↦ hball x (mem_univ _)

private theorem face_card_le {n : ℕ} (K : FiniteSimplicialComplex ℝ n)
    {s : Finset (Fin n → ℝ)} (hs : s ∈ K.faces) :
    s.card ≤ K.maxFaceDimension + 1 := by
  have h : s.card - 1 ≤ K.maxFaceDimension :=
    Finset.le_sup (f := fun t ↦ t.card - 1) (K.finite_faces.mem_toFinset.mpr hs)
  omega

private theorem upper_bound_realization {n : ℕ} (K : FiniteSimplicialComplex ℝ n)
    [CompactSpace K.realization] [Nonempty K.realization] :
    coveringDimensionLE K.realization K.maxFaceDimension := by
  classical
  let φ : (Fin n → ℝ) ≃ᵃ[ℝ] Euclidean n :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv.toAffineEquiv
  let L := imageComplex φ K.toSimplicialComplex
  let hL := imageComplex_finite φ K.finite_faces
  let B := withEmptyFace L hL
  have hspace : (toMathlib B).space = φ '' K.realization := by
    rw [toMathlib_withEmptyFace, imageComplex_space]
    rfl
  let H : (Fin n → ℝ) ≃ₜ Euclidean n := (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm
  let e : K.realization ≃ₜ (toMathlib B).space :=
    (H.image K.realization).trans (Homeomorph.setCongr hspace.symm)
  let : CompactSpace (toMathlib B).space := e.compactSpace
  let : Nonempty (toMathlib B).space := ⟨e (Classical.choice inferInstance)⟩
  apply coveringDimensionLE_of_homeomorph e
  apply coveringDimensionLE_geometricComplex
  intro s hs
  rcases (mem_withEmptyFace hL).mp hs with rfl | ⟨t, ht, rfl⟩
  · simp
  · rw [Finset.card_image_of_injective _ φ.injective]
    exact face_card_le K ht

/-- The covering dimension of a nonempty finite real complex is the largest dimension of a face. -/
theorem coveringDimension_realization {n : ℕ} (K : FiniteSimplicialComplex ℝ n)
    [Nonempty K.realization] :
    letI : CompactSpace K.realization :=
      isCompact_iff_compactSpace.mp (Specs.JointGeometry.CoverComplex.realization_isCompact K)
    coveringDimension K.realization = (K.maxFaceDimension : ℕ∞) := by
  let : CompactSpace K.realization :=
    isCompact_iff_compactSpace.mp (Specs.JointGeometry.CoverComplex.realization_isCompact K)
  have hUpper := (coveringDimension_le_iff K.realization _).mpr (upper_bound_realization K)
  refine le_antisymm hUpper ?_
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty K.realization)
  obtain ⟨s, hs, _⟩ := SimplicialComplex.mem_space_iff.mp x.property
  obtain ⟨t, ht, hmax⟩ := K.finite_faces.toFinset.exists_max_image (fun t ↦ t.card - 1)
    ⟨s, K.finite_faces.mem_toFinset.mpr hs⟩
  have heq : K.maxFaceDimension = t.card - 1 :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun t ↦ t.card - 1) ht)
  rw [heq]
  exact lower_bound_of_face K (K.finite_faces.mem_toFinset.mp ht)

end
end JointGeometry.GEO13

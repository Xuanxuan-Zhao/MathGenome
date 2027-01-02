import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CutTriangulation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_2

noncomputable section
open Classical Set
namespace IndexGeometry.TOP08.CutTriangulation
open Structures Refinement RegularNeighborhood

lemma poly_cut {m : ℕ} (M : Model m) (c : ℝ) : Poly (cut M c) := by
  obtain ⟨b,hb⟩ := (M.compact.image M.height.continuous).bddBelow
  have h : Piecewise M.K.space M.height := ⟨M.K.faces, M.finite, rfl, M.affine⟩
  have hp : Poly (Icc (min b c) c) := by
    rw [← segment_eq_Icc (min_le_right b c), ← convexHull_pair]
    simpa only [hull, Finset.coe_insert, Finset.coe_singleton] using
      poly_hull ({min b c, c} : Finset ℝ)
  have he : cut M c = M.K.space ∩ M.height ⁻¹' Icc (min b c) c := by
    ext x
    exact ⟨fun hx => ⟨hx.1, (min_le_left b c).trans (hb (mem_image_of_mem _ hx.1)), hx.2⟩,
      fun hx => ⟨hx.1, hx.2.2⟩⟩
  rw [he]
  exact inverseImage _ _ _ _ _ h hp

variable {A V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma labels (L : Mesh A) :
    ∃ (V : Type) (_ : Fintype V) (K : Complex V) (p : V ↪ A),
      Finset.map p '' K.faces = L.faces := by
  let S := ⋃ s ∈ L.faces, (s : Set A)
  have hs : S.Finite := L.fin.biUnion fun s _ => s.finite_toSet
  letI := hs.fintype
  let p : ↥S ↪ A := Function.Embedding.subtype (· ∈ S)
  let K : Complex ↥S := {
    faces := {s | s.map p ∈ L.faces}
    empty := by simp [L.empty]
    down := fun ht h => L.down ht (Finset.map_subset_map.mpr h)
    finiteStar := fun _ => Set.toFinite _ }
  refine ⟨↥S, inferInstance, K, p, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s,h,rfl⟩
    exact h
  intro s h
  have e : (s.subtype (· ∈ S)).map p = s :=
    Finset.subtype_map_of_mem fun x hx => mem_iUnion₂.mpr ⟨s,h,hx⟩
  exact ⟨_,show (s.subtype (· ∈ S)).map p ∈ L.faces by rwa [e],e⟩

def unitVec (i j : V) : ℝ := if i = j then 1 else 0

lemma face_eq (s : Finset V) :
    faceSet s = convexHull ℝ (unitVec '' (s : Set V)) := Links.face_hull s

variable [Fintype V]

def evaluate (p : V ↪ A) : (V → ℝ) →ₗ[ℝ] A :=
  ∑ i, (LinearMap.proj i : (V → ℝ) →ₗ[ℝ] ℝ).smulRight (p i)

lemma evaluate_unit (p : V ↪ A) (i : V) : evaluate p (unitVec i) = p i := by
  simp [evaluate, LinearMap.sum_apply, unitVec]

lemma evaluate_face (p : V ↪ A) (s : Finset V) :
    evaluate p '' faceSet s = hull (s.map p) := by
  rw [face_eq, hull, Finset.coe_map]
  change (evaluate p).toAffineMap '' _ = _
  rw [AffineMap.image_convexHull, image_image]
  simp only [LinearMap.coe_toAffineMap, evaluate_unit]

lemma evaluate_bij (L : Mesh A) (K : Complex V) (p : V ↪ A)
    (h : Finset.map p '' K.faces = L.faces) :
    BijOn (evaluate p) (realization K) (space L) := by
  have im : evaluate p '' realization K = space L := by
    rw [realization, space, ← h, biUnion_image]
    simp only [image_iUnion, evaluate_face]
  refine ⟨mapsTo_iff_image_subset.mpr im.le, ?_, im.ge⟩
  let b : A → V → ℝ := fun x i => if p i = x then 1 else 0
  obtain ⟨g,hg⟩ := Links.interpolate L.indep (by
    intro s hs t ht
    rw [← Finset.coe_inter]
    exact L.meet s hs t ht) b
  suffices LeftInvOn g (evaluate p) (realization K) from this.injOn
  intro x hx
  obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨a,ha,he⟩ := hg (s.map p) (h ▸ mem_image_of_mem (Finset.map p) hs)
  have hy := mem_image_of_mem (evaluate p) hx
  rw [evaluate_face] at hy
  rw [he hy]
  have eq : EqOn (a.comp (evaluate p).toAffineMap) (AffineMap.id ℝ (V → ℝ))
      (unitVec '' (s : Set V)) := by
    rintro _ ⟨i,hi,rfl⟩
    change a (evaluate p (unitVec i)) = unitVec i
    rw [evaluate_unit, ha (Finset.mem_map.mpr ⟨i,hi,rfl⟩)]
    ext j
    simp [b,unitVec,eq_comm]
  rw [face_eq] at hx
  exact AffineMap.eqOn_affineSpan eq (convexHull_subset_affineSpan _ hx)

lemma poly_realization (K : Complex V) : Poly (realization K) := by
  refine ⟨Finset.image unitVec '' K.faces, (Set.toFinite _).image _, ?_⟩
  rw [biUnion_image]
  simp only [realization, face_eq, hull, Finset.coe_image]

lemma graph_of_bij (K : Complex V) (p : V ↪ A) {P : Set A}
    (h : BijOn (evaluate p) (realization K) P) :
    ∃ e : Triangulation K ↥P, Poly (range (fun x : ↥(realization K) => (x.val, (e x).val))) := by
  letI : CompactSpace ↥(realization K) := Links.compactRealization (Set.toFinite _)
  have hc : Continuous (h.equiv (evaluate p)) :=
    ((evaluate p).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  refine ⟨hc.homeoOfEquivCompactToT2, ?_⟩
  let G := (LinearMap.id : (V → ℝ) →ₗ[ℝ] (V → ℝ)).prod (evaluate p)
  change Poly (range (G ∘ (Subtype.val : ↥(realization K) → (V → ℝ))))
  rw [range_comp, Subtype.range_coe]
  obtain ⟨T,ht,he⟩ := poly_realization K
  exact Poly.image ⟨T, ht, he, fun _ _ => ⟨G.toAffineMap, fun _ _ => rfl⟩⟩

theorem exists_graph : CutTriangulationSpec.exists_graph := by
  intro m _ M c _ _
  obtain ⟨L,hl,_⟩ := common (E m) (cut M c) ∅
    ⟨poly_cut M c, finite_empty, fun _ h => h.elim⟩
  obtain ⟨V,inst,K,p,hp⟩ := labels L
  refine ⟨V, inst, K, Set.toFinite _, graph_of_bij K p ?_⟩
  rw [← hl]
  exact evaluate_bij L K p hp

end IndexGeometry.TOP08.CutTriangulation

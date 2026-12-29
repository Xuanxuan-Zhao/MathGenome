import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D03_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GDualEdges
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GDualFaces
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GTriangulateComplex
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.D03_01
import Mathlib.Order.Preorder.Finite
import Batteries.Tactic.OpenPrivate

open Set
namespace A056.Geometry.Delaunay
open private faceSites dimHull from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GDualFaces

private lemma dim_mono {S T : Set (E 2)} (h : S ⊆ T) : affineDim S ≤ affineDim T := by
  rw [affineDim, affineDim, direction_affineSpan, direction_affineSpan]
  exact Submodule.finrank_mono (vectorSpan_mono ℝ h)

/-- Assign a maximal simplex of the restriction to each face. A simplex of
the same dimension cannot be contained in a proper face. -/
private lemma count_le {C D : Set (Set (E 2))} (hc : IsPolytopeComplex C)
    (hd : IsPolytopeComplex D)
    (refines : ∀ F ∈ C, ∃ S ∈ D, S ⊆ F ∧ affineDim S = affineDim F)
    (k : ℕ) : complexFaceCount C k ≤ complexFaceCount D k := by
  classical
  choose! f hf using refines
  refine ncard_le_ncard_of_injOn f (fun F hF =>
    ⟨(hf F hF.1).1, (hf F hF.1).2.2.trans hF.2⟩) ?_ (hd.1.sep _)
  have same (F G : Set (E 2)) (a : F ∈ C) (b : G ∈ C) (e : f F = f G) : F ∩ G = F := by
    have sub : f F ⊆ F ∩ G := subset_inter (hf F a).2.1 (e ▸ (hf G b).2.1)
    have ne := (hd.2.1 _ (hf F a).1).2.mono sub
    have face := ((hc.2.2.2 F a G b).resolve_left ne.ne_empty).1
    by_contra h
    exact (face.dim_lt (hc.2.1 F a).1.1.convex ne h).not_ge
      ((hf F a).2.2 ▸ dim_mono sub)
  intro F a G b e
  exact (same F G a.1 b.1 e).symm.trans ((inter_comm F G).trans (same G F b.1 a.1 e.symm))

private lemma orderedExists {V : Type} (C : Set (Set V)) : ∃ r, Pulling.Ordered C r := by
  let _ : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨(· ≤ ·), fun x _ y _ => le_total x y, fun _ _ _ _ => le_antisymm,
    fun _ _ _ _ _ _ => le_trans⟩

private lemma planarBounds {P : Set (E 2)} (h : Admissible P) :
    complexFaceCount (subdivision P) 1 ≤ 3 * P.ncard ∧
    complexFaceCount (subdivision P) 2 ≤ 2 * P.ncard := by
  obtain ⟨hc,hu,hv⟩ := lowerComplex h
  obtain ⟨r,hr⟩ := orderedExists (subdivision P)
  obtain ⟨D,hd,eq,_,restrict⟩ := Pulling.triangulate _ hc hr
  rw [hu] at hd
  have refines : ∀ F ∈ subdivision P, ∃ S ∈ D, S ⊆ F ∧ affineDim S = affineDim F := by
    intro F a
    obtain ⟨ht,_,pureF,_⟩ := restrict F a
    obtain ⟨x,hx⟩ := (hc.2.1 F a).2
    rw [← ht.2.2] at hx
    obtain ⟨S,hs,_⟩ := mem_sUnion.mp hx
    obtain ⟨T,hT,hm⟩ := ht.1.1.exists_maximal ⟨S,hs⟩
    exact ⟨T,hT.1,hT.2,pureF T hT (fun _ hb => hm hb)⟩
  have bounds := (planarTriangulations h.1 h.2.1).2 D hd (eq.trans hv)
  dsimp only at bounds
  have c := count_le hc hd.1 refines
  exact ⟨(c 1).trans (by omega), (c 2).trans (by omega)⟩

private lemma segmentDim {p q : E 2} (ne : p ≠ q) : affineDim (segment ℝ p q) = 1 := by
  rw [← convexHull_pair, dimHull]
  have nz : affineDim ({p,q} : Set (E 2)) ≠ 0 := fun e =>
    ne (Planar.dim_zero.mp e (by simp) (by simp))
  have le : affineDim ({p,q} : Set (E 2)) ≤ 1 := by
    rw [affineDim, direction_affineSpan]
    exact collinear_iff_finrank_le_one.mp (collinear_pair ℝ p q)
  omega

private lemma complexityProof : D03_05Spec.complexity := by
  intro P h C edges regions
  obtain ⟨hc,_,hv⟩ := lowerComplex h
  let sides := {F ∈ C | affineDim F = 1}
  let dual := fun F : Set (E 2) => ⋂ p ∈ P ∩ F, cell P p
  have sub : edges ⊆ dual '' sides := by
    rintro _ ⟨p,q,d,rfl⟩
    obtain ⟨hp,hq,ne,seg⟩ := d
    have hs := (dualEdges h p hp q hq ne).mpr ⟨hp,hq,ne,seg⟩
    refine ⟨segment ℝ p q,⟨hs,segmentDim ne⟩,?_⟩
    have eq : P ∩ segment ℝ p q = {p,q} := by
      refine Subset.antisymm ?_ (insert_subset ⟨hp,left_mem_segment _ _ _⟩
        (singleton_subset_iff.mpr ⟨hq,right_mem_segment _ _ _⟩))
      have e := faceSites hc hs
      rw [hv] at e
      rw [e, ← convexHull_pair]
      exact extremePoints_convexHull_subset
    unfold dual
    rw [eq]
    simp
  have sf : sides.Finite := hc.1.sep _
  have ef := (sf.image dual).subset sub
  have ee : edges.ncard ≤ complexFaceCount C 1 :=
    (ncard_le_ncard sub (sf.image dual)).trans (ncard_image_le sf)
  have bij := (dualFaces h).1
  have vf := bij.finite_iff_finite.mpr (hc.1.sep _)
  have ve : (voronoiVertices P).ncard = complexFaceCount C 2 := bij.ncard_eq
  have re : regions.ncard ≤ P.ncard := ncard_image_le h.1
  have vb : complexVertices C = P := hv
  have b : complexFaceCount C 1 ≤ 3 * P.ncard ∧ complexFaceCount C 2 ≤ 2 * P.ncard :=
    planarBounds h
  refine ⟨?_,vf,ef,h.1.image _,?_⟩
  · rw [vb]
    omega
  · omega

theorem planarDuality : D03_05Spec.planarDuality :=
  ⟨@cells, @lowerComplex, @dualEdges, @vertexCriterion, @dualFaces,
    @emptyCircle, @uniqueTriangulation, complexityProof⟩

end A056.Geometry.Delaunay

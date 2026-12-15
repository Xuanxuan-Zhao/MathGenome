import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSeam
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGlueSegments
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

/-! A geodesic cannot leave one piece and return through the other piece. -/

open Function Metric Set unitInterval
open LinearAlgebraicGroups.Geometry.GeodesicSegment (subpath)

namespace Geo05.KGlueSegments

private theorem segment_mem_of_convex_preimage {M Z : Type*} [MetricSpace M] [MetricSpace Z]
    {f : Z → M} (hf : Isometry f) {C : Set M} (hc : GeodesicConvex (f ⁻¹' C))
    {x y : M} (p : GeodesicSegment x y) (hp : ∀ t : I, p.val t ∈ range f)
    (hx : x ∈ C) (hy : y ∈ C) : ∀ t : I, p.val t ∈ C := by
  classical
  choose g hg using hp
  have h0 : f (g 0) = x := (hg 0).trans p.val.source
  have h1 : f (g 1) = y := (hg 1).trans p.val.target
  let q : Path (g 0) (g 1) :=
    { toFun := g
      continuous_toFun := hf.isEmbedding.continuous_iff.mpr (show Continuous (f ∘ g) by
        have he : f ∘ g = p.val := funext hg
        rw [he]
        exact p.val.continuous)
      source' := rfl
      target' := rfl }
  have hq : LinearAlgebraicGroups.Geometry.IsGeodesicSegment q := by
    intro s t
    change dist (g s) (g t) = dist s t * dist (g 0) (g 1)
    rw [← hf.dist_eq (g s) (g t), ← hf.dist_eq (g 0) (g 1), hg s, hg t, h0, h1]
    exact p.property s t
  intro t
  have ht : f (g t) ∈ C :=
    hc (show f (g 0) ∈ C from h0 ▸ hx) (show f (g 1) ∈ C from h1 ▸ hy) ⟨q, hq⟩ t
  exact hg t ▸ ht

/-- The endpoints of an excursion are the nearest times on each side of the
excursion time at which the segment is in the first piece. -/
private theorem convex_of_closed_cover {M Z : Type*} [MetricSpace M] [MetricSpace Z]
    {f : Z → M} (hf : Isometry f) {C : Set M} (hc : IsClosed C)
    (hr : IsClosed (range f)) (hcover : C ∪ range f = univ)
    (hconv : GeodesicConvex (f ⁻¹' C)) : GeodesicConvex C := by
  intro x y hx hy p t
  by_contra ht
  let T : Set I := p.val ⁻¹' C
  have hT : IsClosed T := hc.preimage p.val.continuous
  have hz : (0 : I) ∈ T := by simpa [T] using hx
  have ho : (1 : I) ∈ T := by simpa [T] using hy
  obtain ⟨a, ha⟩ := (hT.inter isClosed_Iic).isCompact.exists_isGreatest
    (show (T ∩ Iic t).Nonempty from ⟨0, hz, unitInterval.nonneg'⟩)
  obtain ⟨b, hb⟩ := (hT.inter isClosed_Ici).isCompact.exists_isLeast
    (show (T ∩ Ici t).Nonempty from ⟨1, ho, unitInterval.le_one'⟩)
  have hat : a < t := lt_of_le_of_ne ha.1.2 (fun h => ht (h ▸ ha.1.1))
  have htb : t < b := lt_of_le_of_ne hb.1.2 (fun h => ht (h.symm ▸ hb.1.1))
  have hab : a < b := hat.trans htb
  have hinner : Ioo a b ⊆ p.val ⁻¹' range f := by
    intro s hs
    have hc' : s ∉ T := by
      intro h
      rcases le_total s t with hst | hts
      · exact hs.1.not_ge (ha.2 ⟨h, hst⟩)
      · exact hs.2.not_ge (hb.2 ⟨h, hts⟩)
    have hs' : p.val s ∈ C ∪ range f := hcover ▸ mem_univ _
    exact hs'.resolve_left hc'
  have hinterval : Icc a b ⊆ p.val ⁻¹' range f := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal hinner (hr.preimage p.val.continuous)
  have hsub : ∀ r : I, (subpath p a b).val r ∈ range f := by
    intro r
    rw [SegmentLaws.subpath_apply]
    exact hinterval ⟨Icc.le_convexComb hab.le r, Icc.convexComb_le hab.le r⟩
  obtain ⟨r, hr'⟩ : ∃ r : I, t = Icc.convexComb a b r :=
    ⟨_, Icc.eq_convexComb hat.le htb.le⟩
  apply ht
  rw [hr', ← SegmentLaws.subpath_apply]
  exact segment_mem_of_convex_preimage hf hconv (subpath p a b) hsub ha.1.1 hb.1.1 r

variable {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
  [Nonempty A] [CompleteSpace A] {i : A → X} {j : A → Y}
  (hi : Isometry i) (hj : Isometry j)

theorem left_convex (hjc : GeodesicConvex (range j)) :
    GeodesicConvex (range (toGlueL hi hj)) := by
  apply convex_of_closed_cover (Geo05.toGlueR_isometry hi hj)
    (isClosed_range_toGlueL hi hj) (isClosed_range_toGlueR hi hj)
    (range_toGlueL_union_toGlueR hi hj)
  convert hjc using 1
  ext y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨a, _, ha⟩ := (toGlueL_eq_toGlueR_iff hi hj x y).mp hx
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨i a, congrFun (toGlue_commute hi hj) a⟩

theorem right_convex (hic : GeodesicConvex (range i)) :
    GeodesicConvex (range (toGlueR hi hj)) := by
  apply convex_of_closed_cover (Geo05.toGlueL_isometry hi hj)
    (isClosed_range_toGlueR hi hj) (isClosed_range_toGlueL hi hj)
    ((union_comm _ _).trans (range_toGlueL_union_toGlueR hi hj))
  convert hic using 1
  ext x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, ha, _⟩ := (toGlueL_eq_toGlueR_iff hi hj x y).mp hy.symm
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨j a, (congrFun (toGlue_commute hi hj) a).symm⟩

theorem seam_convex (hic : GeodesicConvex (range i)) (hjc : GeodesicConvex (range j)) :
    GeodesicConvex (range (toGlueL hi hj ∘ i)) := by
  rw [← range_toGlueL_inter_toGlueR hi hj]
  intro x y hx hy p t
  exact ⟨left_convex hi hj hjc hx.1 hy.1 p t, right_convex hi hj hic hx.2 hy.2 p t⟩

theorem seam_times (hic : GeodesicConvex (range i)) (hjc : GeodesicConvex (range j))
    {x y : Metric.GlueSpace hi hj} (p : GeodesicSegment x y) :
    let L := range (toGlueL hi hj)
    let R := range (toGlueR hi hj)
    (x ∈ L ∧ y ∈ R ∨ x ∈ R ∧ y ∈ L) →
    ∃ a b : I, a ≤ b ∧ p.val ⁻¹' range (toGlueL hi hj ∘ i) = Icc a b := by
  let L := range (toGlueL hi hj)
  let R := range (toGlueR hi hj)
  change (x ∈ L ∧ y ∈ R ∨ x ∈ R ∧ y ∈ L) → _
  intro h
  have hL : IsClosed (p.val ⁻¹' L) := (isClosed_range_toGlueL hi hj).preimage p.val.continuous
  have hR : IsClosed (p.val ⁻¹' R) := (isClosed_range_toGlueR hi hj).preimage p.val.continuous
  have hcover : (univ : Set I) ⊆ (p.val ⁻¹' L) ∪ (p.val ⁻¹' R) := by
    rw [← preimage_union, range_toGlueL_union_toGlueR hi hj, preimage_univ]
  have hleft : ((univ : Set I) ∩ p.val ⁻¹' L).Nonempty := by
    rcases h with ⟨hx, _⟩ | ⟨_, hy⟩
    · exact ⟨0, mem_univ _, by simpa using hx⟩
    · exact ⟨1, mem_univ _, by simpa using hy⟩
  have hright : ((univ : Set I) ∩ p.val ⁻¹' R).Nonempty := by
    rcases h with ⟨_, hy⟩ | ⟨hx, _⟩
    · exact ⟨1, mem_univ _, by simpa using hy⟩
    · exact ⟨0, mem_univ _, by simpa using hx⟩
  let T := p.val ⁻¹' range (toGlueL hi hj ∘ i)
  have hT : T = p.val ⁻¹' L ∩ p.val ⁻¹' R := by
    rw [← preimage_inter, range_toGlueL_inter_toGlueR hi hj]
  have hne : T.Nonempty := by
    rw [hT]
    simpa only [univ_inter] using
      isPreconnected_closed_iff.mp isPreconnected_univ _ _ hL hR hcover hleft hright
  have hcompact : IsCompact T := by
    rw [hT]
    exact (hL.inter hR).isCompact
  obtain ⟨a, ha⟩ := hcompact.exists_isLeast hne
  obtain ⟨b, hb⟩ := hcompact.exists_isGreatest hne
  refine ⟨a, b, ha.2 hb.1, Subset.antisymm (fun t ht => ⟨ha.2 ht, hb.2 ht⟩) ?_⟩
  intro t ht
  obtain ⟨r, hr⟩ : ∃ r : I, t = Icc.convexComb a b r :=
    ⟨_, Icc.eq_convexComb ht.1 ht.2⟩
  change p.val t ∈ range (toGlueL hi hj ∘ i)
  rw [hr, ← SegmentLaws.subpath_apply]
  exact seam_convex hi hj hic hjc ha.1 hb.1 (subpath p a b) r

end Geo05.KGlueSegments

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.KreinMilman
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPlanarIncidence
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Topology.Baire.Lemmas
open Set Metric Filter Topology
namespace A056.Geometry.Planar
abbrev V := E 2
variable {C : Set (Set V)} {P D G : Set V} {x y : V}

lemma dim_zero : affineDim D = 0 ↔ D.Subsingleton := by
  rw [affineDim, direction_affineSpan, Submodule.finrank_eq_zero,
    vectorSpan_eq_bot_iff_subsingleton]

lemma dim_full (hc : Convex ℝ D) : (interior D).Nonempty ↔ affineDim D = 2 := by
  rw [hc.interior_nonempty_iff_affineSpan_eq_top]
  constructor
  · intro h
    rw [affineDim, h, AffineSubspace.direction_top, finrank_top]; exact finrank_euclideanSpace_fin
  intro h
  have hn : D.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, dim_zero.mpr subsingleton_empty] at h
    contradiction
  have he : (affineSpan ℝ D).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (h.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty
    (hn.mono (subset_affineSpan ℝ D))).mp he

variable (t : IsTriangulation C P)
include t
lemma closed_cell (hd : D ∈ C) : IsClosed D := by
  obtain ⟨ι, _, a, b, rfl⟩ := (t.1.2.1 D hd).1.1
  simp only [rowPolyhedron, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const

lemma cv (hd : D ∈ C) : Convex ℝ D := (t.1.2.1 D hd).1.1.convex

lemma local_star (x : V) : ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ ball x ε, ∀ D ∈ C, y ∈ D → x ∈ D := by
  apply Metric.eventually_nhds_iff.mp
  apply t.1.1.eventually_all.mpr
  intro D hd
  by_cases h : x ∈ D
  · exact Eventually.of_forall fun _ _ => h
  exact ((closed_cell t hd).isOpen_compl.eventually_mem h).mono fun _ hy h' => (hy h').elim

lemma cover (hc : Convex ℝ P) (hn : (interior P).Nonempty) (hx : x ∈ P) :
    ∃ D ∈ C, affineDim D = 2 ∧ x ∈ D := by
  obtain ⟨ε, he, hs⟩ := local_star t x
  have hh : x ∈ closure (interior P) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hn]
    exact subset_closure hx
  have hd : Dense (⋂ D ∈ C, (frontier D)ᶜ) := by
    apply dense_biInter_of_isOpen (fun _ _ => isClosed_frontier.isOpen_compl) t.1.1.countable
    intro D hD
    rw [dense_iff_closure_eq, closure_compl, interior_frontier (closed_cell t hD), compl_empty]
  obtain ⟨y, ⟨hb, hi⟩, hy⟩ := dense_iff_inter_open.mp hd _ (isOpen_ball.inter isOpen_interior)
    (mem_closure_iff.mp hh _ isOpen_ball (mem_ball_self he))
  have hp := interior_subset hi
  rw [← t.2.2] at hp
  obtain ⟨D, hD, h⟩ := mem_sUnion.mp hp
  exact ⟨D, hD, (dim_full (cv t hD)).mp ⟨y, (mem_interior_iff_notMem_frontier h).mpr
    (mem_iInter₂.mp hy D hD)⟩, hs y hb D hD h⟩

lemma meet (hd : D ∈ C) (hg : G ∈ C) (hx : x ∈ D ∩ G) :
    D ∩ G ∈ C ∧ IsFace D (D ∩ G) ∧ IsFace G (D ∩ G) := by
  have hn : (D ∩ G).Nonempty := ⟨x,hx⟩
  have h := (t.1.2.2.2 D hd G hg).resolve_left hn.ne_empty
  exact ⟨t.1.2.2.1 D hd _ h.1 hn, h⟩

lemma face (hd : D ∈ C) (hg : G ∈ C) (h : G ⊆ D) : IsFace D G := by
  obtain ⟨x,hx⟩ := (t.1.2.1 G hg).2
  simpa [inter_eq_right.mpr h] using (meet t hd hg (x := x) ⟨h hx,hx⟩).2.1

lemma cross_dim (hd : D ∈ C) (hg : G ∈ C) (dd : affineDim D = 2)
    (dg : affineDim G = 2) (ne : D ≠ G) (hx : x ∈ D ∩ G) :
    affineDim (D ∩ G) < 2 := by
  obtain ⟨_,f,g⟩ := meet t hd hg hx
  by_cases e : D ∩ G = D
  · exact (g.dim_lt (cv t hg) ⟨x,hx⟩ (fun k => ne (e.symm.trans k))).trans_eq dg
  exact (f.dim_lt (cv t hd) ⟨x,hx⟩ e).trans_eq dd

lemma unique_ray (hd : D ∈ C) (dd : affineDim D = 1) (vx : x ∈ complexVertices C)
    (hx : x ∈ D) {r : ℝ} (hr : 0 < r) : (sphere x r ∩ D).Subsingleton := by
  have h := face t hd (show {x} ∈ C from vx) (singleton_subset_iff.mpr hx)
  rintro y ⟨hy,yd⟩ z ⟨hz,zd⟩
  by_contra ne
  have col : Collinear ℝ D := by
    rw [collinear_iff_finrank_le_one, ← direction_affineSpan]
    exact dd.le
  have k : Collinear ℝ ({y,x,z} : Set V) :=
    col.subset (insert_subset yd (insert_subset hx (singleton_subset_iff.mpr zd)))
  obtain ⟨w, a, b⟩ := k.sbtw_of_dist_eq_of_dist_lt (mem_sphere.mp hy)
    (by simpa using hr : dist x x < r) (mem_sphere.mp hz) ne
  rw [Wbtw, affineSegment_eq_segment, ← insert_endpoints_openSegment,
    mem_insert_iff, mem_insert_iff] at w
  exact a (show y = x from h.2.left_mem_of_mem_openSegment yd zd (mem_singleton x)
    ((w.resolve_left a).resolve_left b)).symm

omit t in
theorem sectors :
  ∀ {C : Set (Set (E 2))} {P : Set (E 2)}, IsTriangulation C P →
    Convex ℝ P → (interior P).Nonempty →
    ∀ x ∈ complexVertices C, ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
    let S := Metric.sphere x r
    let T := {D ∈ C | affineDim D = 2 ∧ x ∈ D}
    (∀ D ∈ C, (S ∩ D).Nonempty → x ∈ D) ∧
    S ∩ P = ⋃ D ∈ T, S ∩ D ∧
    ∀ D ∈ T, ∀ G ∈ T, D ≠ G → (S ∩ (D ∩ G)).Nonempty →
      D ∩ G ∈ C ∧ affineDim (D ∩ G) = 1 ∧ x ∈ D ∩ G ∧
      (S ∩ (D ∩ G)).Subsingleton := by

  intro C P t hc hn x vx
  obtain ⟨ε,he,hs⟩ := local_star t x
  refine ⟨ε, he, ?_⟩
  intro r hr re S T
  have star (D) (hd : D ∈ C) (h : (S ∩ D).Nonempty) : x ∈ D := by
    obtain ⟨y, hy, yd⟩ := h
    exact hs y ((mem_sphere.mp hy).trans_lt re) D hd yd
  refine ⟨star, Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro y ⟨hy,hp⟩
    obtain ⟨D,hd,dd,yd⟩ := cover t hc hn hp
    exact mem_iUnion₂.mpr ⟨D, ⟨hd,dd,star D hd ⟨y,hy,yd⟩⟩,hy,yd⟩
  · intro y hy
    obtain ⟨D,hd,ys,yd⟩ := mem_iUnion₂.mp hy
    exact ⟨ys, t.2.2 ▸ (show y ∈ complexSupport C from mem_sUnion.mpr ⟨D,hd.1,yd⟩)⟩
  rintro D ⟨hd,dd,xd⟩ G ⟨hg,dg,xg⟩ ne ⟨y,hy,yh⟩
  have hx : x ∈ D ∩ G := ⟨xd,xg⟩
  have hm := (meet t hd hg hx).1
  have d := cross_dim t hd hg dd dg ne hx
  have e : affineDim (D ∩ G) ≠ 0 := by
    intro h
    have eq := dim_zero.mp h yh hx
    have k := mem_sphere.mp hy
    rw [eq, dist_self] at k
    exact hr.ne k
  have h1 : affineDim (D ∩ G) = 1 := by omega
  exact ⟨hm,h1,hx,unique_ray t hm h1 vx hx hr⟩

lemma cell_sub (hd : D ∈ C) : D ⊆ P := by
  rw [← t.2.2]
  exact subset_sUnion_of_mem hd

variable {F : Set V}
lemma incident (hf : F ∈ C) (hd : D ∈ C) (hx : x ∈ intrinsicInterior ℝ F)
    (hx' : x ∈ D) : F ⊆ D := by
  have m := meet t hf hd (x := x) ⟨intrinsicInterior_subset hx,hx'⟩
  exact ((show IsFace F F from ⟨cv t hf, IsExtreme.rfl⟩).subset_of_intrinsicInterior_mem m.2.1 hx
    ⟨intrinsicInterior_subset hx,hx'⟩).trans inter_subset_right

lemma away (hf : F ∈ C) (df : affineDim F = 1) (hd : D ∈ C)
    (dd : affineDim D = 2) (s : F ⊆ D) : Disjoint (interior D) F := by
  rw [Set.disjoint_left]
  intro y hy yf
  have h := (show IsFace D D from ⟨cv t hd, IsExtreme.rfl⟩).subset_of_intrinsicInterior_mem (face t hd hf s)
    (interior_subset_intrinsicInterior hy) yf
  rw [Subset.antisymm s h, dd] at df
  contradiction

omit t in
lemma near_interior (hc : Convex ℝ D) (hn : (interior D).Nonempty)
    (hx : x ∈ D) {ε : ℝ} (he : 0 < ε) : (ball x ε ∩ interior D).Nonempty := by
  apply mem_closure_iff.mp _ _ isOpen_ball (mem_ball_self he)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hn]
  exact subset_closure hx

open private mem_openSegment_extension from MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.RelativeInteriorSegments
open VariationalNotes.ConvexGeometry (mem_relativeInterior_iff_extendible)

omit t in
lemma within_or_boundary (hc : Convex ℝ P) (cf : Convex ℝ F) (s : F ⊆ P)
    (hx : x ∈ intrinsicInterior ℝ F) (h : ¬ F ⊆ frontier P) : x ∈ interior P := by
  by_contra hw
  apply h
  intro y hy
  apply (mem_frontier_iff_notMem_interior (s hy)).mpr
  intro hi
  obtain ⟨u,hu,hit⟩ := (mem_relativeInterior_iff_extendible F cf x
    (intrinsicInterior_subset hx)).mp hx y hy
  exact hw (hc.openSegment_interior_self_subset_interior hi (s hit)
    (mem_openSegment_extension x y hu))

def tris (C : Set (Set V)) (F : Set V) := {D ∈ C | affineDim D = 2 ∧ F ⊆ D}

lemma coincident (hf : F ∈ C) (df : affineDim F = 1)
    (hd : D ∈ tris C F) (hg : G ∈ tris C F) (ne : D ≠ G) : D ∩ G = F := by
  obtain ⟨z,hz⟩ := (t.1.2.1 F hf).2
  have h : z ∈ D ∩ G := ⟨hd.2.2 hz,hg.2.2 hz⟩
  have l := cross_dim t hd.1 hg.1 hd.2.1 hg.2.1 ne h
  have hm := (meet t hd.1 hg.1 h).1
  by_contra e
  have k := (face t hm hf (subset_inter hd.2.2 hg.2.2)).dim_lt
    (cv t hm) ⟨z,hz⟩ (Ne.symm e)
  omega

lemma side_unique (hf : F ∈ C) (df : affineDim F = 1)
    {S : Set V} (hs : Convex ℝ S) (sc : S ⊆ ⋃₀ tris C F) (sf : Disjoint S F)
    (hd : D ∈ tris C F) (hg : G ∈ tris C F)
    (hD : (S ∩ D).Nonempty) (hG : (S ∩ G).Nonempty) : D = G := by
  by_contra ne
  let R := tris C F \ {D}
  have rf : R.Finite := t.1.1.subset (fun _ h => h.1.1)
  have h : S ⊆ D ∪ ⋃₀ R := by
    intro z hz
    obtain ⟨A,ha,za⟩ := mem_sUnion.mp (sc hz)
    by_cases e : A = D
    · exact Or.inl (e ▸ za)
    exact Or.inr (mem_sUnion.mpr ⟨A,⟨ha,e⟩,za⟩)
  obtain ⟨z,zs,zd,zr⟩ := isPreconnected_closed_iff.mp hs.isPreconnected _ _
    (closed_cell t hd.1) (rf.isClosed_sUnion fun _ h => closed_cell t h.1.1)
    h hD (hG.mono (inter_subset_inter_right S (subset_sUnion_of_mem (show G ∈ R from ⟨hg,Ne.symm ne⟩))))
  obtain ⟨A,ha,za⟩ := mem_sUnion.mp zr
  exact disjoint_left.mp sf zs ((coincident t hf df hd ha.1 (Ne.symm ha.2)) ▸
    (show z ∈ D ∩ A from ⟨zd,za⟩))

omit t in
lemma off_level (f : StrongDual ℝ V) {u : ℝ} (hl : f y < u)
    (_hc : Convex ℝ D) (hn : (interior D).Nonempty) : ∃ z ∈ interior D, f z ≠ u := by
  obtain ⟨z,hz⟩ := hn
  by_contra! h
  have e := h z hz
  have ev : ∀ᶠ s : ℝ in 𝓝[>] 0, z + s • (z - y) ∈ interior D := by
    have ct : Continuous (fun s : ℝ => z + s • (z - y)) := by fun_prop
    exact (ct.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (isOpen_interior.eventually_mem (by simpa using hz))
  obtain ⟨s,hp,hm⟩ := (Eventually.and (eventually_mem_nhdsWithin) ev).exists
  have k := h _ hm
  rw [map_add,map_smul,map_sub,smul_eq_mul,e] at k
  exact (lt_add_of_pos_right u (mul_pos (show 0 < s from hp) (sub_pos.mpr hl))).ne k.symm

omit t in
theorem edgeIncidence :
  ∀ {C : Set (Set (E 2))} {P : Set (E 2)}, IsTriangulation C P →
    Convex ℝ P → (interior P).Nonempty →
    ∀ F ∈ C, affineDim F = 1 →
    let T := {D ∈ C | affineDim D = 2 ∧ F ⊆ D}
    (F ⊆ frontier P → T.ncard = 1) ∧ (¬ F ⊆ frontier P → T.ncard = 2) := by

  intro C P t hc hn F hf df T
  obtain ⟨x,hx⟩ := relativeInterior_nonempty F (cv t hf) (t.1.2.1 F hf).2
  have xf := intrinsicInterior_subset hx
  obtain ⟨ε,he,hs⟩ := local_star t x
  have sc : ball x ε ∩ P ⊆ ⋃₀ tris C F := by
    rintro y ⟨hb,hp⟩
    obtain ⟨D,hd,dd,yd⟩ := cover t hc hn hp
    exact mem_sUnion.mpr ⟨D,⟨hd,dd,incident t hf hd hx (hs y hb D hd yd)⟩,yd⟩
  have near (D) (hd : D ∈ tris C F) : (ball x ε ∩ interior D).Nonempty :=
    near_interior (cv t hd.1) ((dim_full (cv t hd.1)).mpr hd.2.1) (hd.2.2 xf) he
  obtain ⟨D,hd,_⟩ := mem_sUnion.mp (sc (show x ∈ ball x ε ∩ P from
    ⟨mem_ball_self he,cell_sub t hf xf⟩))
  obtain ⟨d,db,di⟩ := near D hd
  constructor
  · intro bd
    refine ncard_eq_one.mpr ⟨D, Set.Subset.antisymm ?_ (singleton_subset_iff.mpr hd)⟩
    intro G hg
    obtain ⟨g,gb,gi⟩ := near G hg
    exact side_unique t hf df ((convex_ball x ε).inter hc.interior)
      ((inter_subset_inter_right (ball x ε) interior_subset).trans sc)
      (disjoint_left.mpr fun _ h k => (bd k).2 h.2)
      hg hd ⟨g,⟨gb,interior_mono (cell_sub t hg.1) gi⟩,interior_subset gi⟩
      ⟨d,⟨db,interior_mono (cell_sub t hd.1) di⟩,interior_subset di⟩
  intro nb
  have xi := within_or_boundary hc (cv t hf) (cell_sub t hf) hx nb
  have ex : ∃ G ∈ tris C F, D ≠ G := by
    by_contra! k
    apply disjoint_left.mp (away t hf df hd.1 hd.2.1 hd.2.2) _ xf
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (inter_mem (ball_mem_nhds x he) (mem_interior_iff_mem_nhds.mp xi))
    intro z hz
    obtain ⟨G,hg,zh⟩ := mem_sUnion.mp (sc hz)
    exact (k G hg).symm ▸ zh
  obtain ⟨G,hg,ne⟩ := ex
  obtain ⟨g,gb,gi⟩ := near G hg
  have dis : Disjoint (interior D) (interior G) := by
    apply disjoint_left.mpr
    intro y yd yg
    apply disjoint_left.mp (away t hf df hd.1 hd.2.1 hd.2.2) yd
    rw [← coincident t hf df hd hg ne]
    exact ⟨interior_subset yd,interior_subset yg⟩
  obtain ⟨f,u,hl,hr⟩ := geometric_hahn_banach_open_open (cv t hd.1).interior
    isOpen_interior (cv t hg.1).interior isOpen_interior dis
  have level (z) (hz : z ∈ F) : f z = u := by
    have a : closure (interior D) ⊆ {z | f z ≤ u} :=
      closure_minimal (fun _ h => (hl _ h).le) (isClosed_le f.continuous continuous_const)
    have b : closure (interior G) ⊆ {z | u ≤ f z} :=
      closure_minimal (fun _ h => (hr _ h).le) (isClosed_le continuous_const f.continuous)
    rw [(cv t hd.1).closure_interior_eq_closure_of_nonempty_interior ⟨d,di⟩] at a
    rw [(cv t hg.1).closure_interior_eq_closure_of_nonempty_interior ⟨g,gi⟩] at b
    exact le_antisymm (a (subset_closure (hd.2.2 hz))) (b (subset_closure (hg.2.2 hz)))
  refine ncard_eq_two.mpr ⟨D,G,ne, Set.Subset.antisymm ?_ (insert_subset hd (singleton_subset_iff.mpr hg))⟩
  intro A ha
  have ca := (convex_ball x ε).inter (cv t ha.1)
  obtain ⟨z,hz,k⟩ := off_level f (hl d di) ca (by rw [interior_inter, isOpen_ball.interior_eq]; exact near A ha)
  obtain ⟨zb,za⟩ := interior_subset hz
  have sub := cell_sub t ha.1 za
  have base := (convex_ball x ε).inter hc
  rcases lt_or_gt_of_ne k with l|r
  · exact Or.inl (side_unique t hf df (base.inter (convex_halfSpace_lt f.isLinear u))
      (inter_subset_left.trans sc) (disjoint_left.mpr fun _ h h' => (ne_of_lt h.2) (level _ h'))
      ha hd ⟨z,⟨⟨zb,sub⟩,l⟩,za⟩ ⟨d,⟨⟨db,cell_sub t hd.1 (interior_subset di)⟩,hl d di⟩,interior_subset di⟩)
  exact Or.inr (side_unique t hf df (base.inter (convex_halfSpace_gt f.isLinear u))
    (inter_subset_left.trans sc) (disjoint_left.mpr fun _ h h' => (ne_of_gt h.2) (level _ h'))
    ha hg ⟨z,⟨⟨zb,sub⟩,r⟩,za⟩ ⟨g,⟨⟨gb,cell_sub t hg.1 (interior_subset gi)⟩,hr g gi⟩,interior_subset gi⟩)

lemma compact_cell (hd : D ∈ C) : IsCompact D :=
  isCompact_iff_isClosed_bounded.mpr ⟨closed_cell t hd,(t.1.2.1 D hd).1.2⟩

lemma compact_hull : IsCompact P := by
  rw [← t.2.2]
  exact t.1.1.isCompact_sUnion fun _ h => compact_cell t h

lemma endpoints (hf : F ∈ C) (df : affineDim F = 1) :
    (complexVertices C ∩ F).ncard = 2 := by
  have eq : complexVertices C ∩ F = F.extremePoints ℝ := by
    ext z
    rw [← isExtreme_singleton]
    exact ⟨fun h => (face t hf h.1 (singleton_subset_iff.mpr h.2)).2,
      fun h => ⟨t.1.2.2.1 F hf _ ⟨convex_singleton _,h⟩ (singleton_nonempty z),
        h.subset (mem_singleton z)⟩⟩
  rw [eq]
  have nt : (F.extremePoints ℝ).Nontrivial := by
    by_contra hn
    have s := not_nontrivial_iff.mp hn
    have k := closure_convexHull_extremePoints (compact_cell t hf) (cv t hf)
    rw [(s.convex (𝕜 := ℝ)).convexHull_eq, s.isClosed.closure_eq] at k
    have := dim_zero.mpr (show F.Subsingleton by rw [← k]; exact s)
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := nt
  have col : Collinear ℝ F := by
    rw [collinear_iff_finrank_le_one, ← direction_affineSpan]
    exact df.le
  have no {p q r : V} (hp : p ∈ F.extremePoints ℝ) (hq : q ∈ F.extremePoints ℝ)
      (hr : r ∈ F.extremePoints ℝ) (h : Wbtw ℝ p q r) (pq : p ≠ q) (qr : q ≠ r) : False := by
    rw [Wbtw, affineSegment_eq_segment, ← insert_endpoints_openSegment,
      mem_insert_iff, mem_insert_iff] at h
    exact pq ((isExtreme_singleton.mpr hq).left_mem_of_mem_openSegment
      (extremePoints_subset hp) (extremePoints_subset hr) (mem_singleton q)
      ((h.resolve_left pq.symm).resolve_left qr))
  refine ncard_eq_two.mpr ⟨a,b,ne, Set.Subset.antisymm ?_ (insert_subset ha (singleton_subset_iff.mpr hb))⟩
  intro z hz
  by_contra hn
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hn
  have c : Collinear ℝ ({a,b,z} : Set V) := col.subset (insert_subset (extremePoints_subset ha)
    (insert_subset (extremePoints_subset hb) (singleton_subset_iff.mpr (extremePoints_subset hz))))
  rcases c.wbtw_or_wbtw_or_wbtw with h|h|h
  · exact no ha hb hz h ne (Ne.symm hn.2)
  · exact no hb hz ha h (Ne.symm hn.2) hn.1
  · exact no hz ha hb h hn.1 ne

lemma chart (hc : Convex ℝ P) (hn : (interior P).Nonempty) (hx : x ∈ frontier P) :
    ∃ (f : V → ℝ) (δ : ℝ), 0 < δ ∧ ContinuousOn f (ball x δ ∩ frontier P) ∧
    InjOn f (ball x δ ∩ frontier P) ∧
    ∀ ε : ℝ, 0 < ε → f '' (ball x ε ∩ frontier P) ∈ 𝓝 (f x) := by
  classical
  obtain ⟨h,_,_,eq⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc hn (compact_hull t).isBounded
  let e := (h.image (frontier P)).trans (Homeomorph.setCongr eq)
  let i : E 1 ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  let : Fact (Module.finrank ℝ V = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let z : frontier P := ⟨x,hx⟩
  let c : OpenPartialHomeomorph (frontier P) ℝ :=
    (e.toOpenPartialHomeomorph.trans (chartAt (E 1) (e z))).trans i.toHomeomorph.toOpenPartialHomeomorph
  have cz : z ∈ c.source := by
    simp [c, mem_chart_source]
  let f : V → ℝ := fun y => if hy : y ∈ frontier P then c ⟨y,hy⟩ else 0
  have fe (y : frontier P) : f y = c y := by simp [f,y.property]
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (c.open_source.mem_nhds cz)
  have sub (y : V) (hy : y ∈ ball x δ ∩ frontier P) : (⟨y,hy.2⟩ : frontier P) ∈ c.source :=
    hs (show (⟨y,hy.2⟩ : frontier P) ∈ ball z δ from hy.1)
  refine ⟨f,δ,hδ,?_,?_,?_⟩
  · let g : (ball x δ ∩ frontier P : Set V) → frontier P := fun y => ⟨y,y.2.2⟩
    apply continuousOn_iff_continuous_domRestrict.mpr
    have cg : Continuous g := continuous_subtype_val.subtype_mk _
    exact (c.continuousOn.comp_continuous cg (fun y => sub _ y.2)).congr (fun y => (fe (g y)).symm)
  · intro y hy w hw he
    have k := c.injOn (sub y hy) (sub w hw) (by rw [← fe, ← fe]; exact he)
    exact congrArg Subtype.val k
  · intro ε he
    rw [show f x = c z from fe z]
    apply mem_of_superset (c.image_mem_nhds cz (ball_mem_nhds z he))
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,⟨hy,y.2⟩,fe y⟩

def edges (C : Set (Set V)) (P : Set V) := {F ∈ C | affineDim F = 1 ∧ F ⊆ frontier P}

lemma frontier_cases (hc : Convex ℝ P) (hn : (interior P).Nonempty) (hx : x ∈ frontier P) :
    x ∈ complexVertices C ∨ x ∈ ⋃₀ edges C P := by
  obtain ⟨D,hd,dd,xd⟩ := cover t hc hn ((compact_hull t).isClosed.frontier_eq ▸ hx :
    x ∈ P \ interior P).1
  obtain ⟨ι,_,a,b,rfl⟩ := (t.1.2.1 D hd).1.1
  let A := activeFace a b x
  have h := activeFace_interior xd
  have xa : x ∈ A := intrinsicInterior_subset h
  have ha := activeFace_isFace xd
  have ac : A ∈ C := t.1.2.2.1 _ hd _ ha ⟨x,xa⟩
  have bd : A ⊆ frontier P := by
    by_contra e
    exact hx.2 (within_or_boundary hc (cv t ac) (cell_sub t ac) h e)
  have ne : A ≠ rowPolyhedron a b := by
    intro e
    obtain ⟨z,hz⟩ := (dim_full (cv t hd)).mpr dd
    exact (bd (e.symm ▸ interior_subset hz)).2 (interior_mono (cell_sub t hd) hz)
  have lt : affineDim A < 2 := (ha.dim_lt (cv t hd) ⟨x,xa⟩ ne).trans_eq dd
  by_cases k : affineDim A = 0
  · have eq : A = {x} := Set.Subset.antisymm (fun _ hy => dim_zero.mp k hy xa)
      (singleton_subset_iff.mpr xa)
    exact Or.inl (show {x} ∈ C from eq ▸ ac)
  exact Or.inr (mem_sUnion.mpr ⟨A,⟨ac,by omega,bd⟩,xa⟩)

lemma edges_equal (hd : D ∈ edges C P) (hg : G ∈ edges C P)
    (xd : x ∈ D) (xg : x ∈ G) (yd : y ∈ D) (yg : y ∈ G) (ne : y ≠ x) : D = G := by
  have hx : x ∈ D ∩ G := ⟨xd,xg⟩
  obtain ⟨_,a,b⟩ := meet t hd.1 hg.1 hx
  have pos : affineDim (D ∩ G) ≠ 0 := fun e => ne (dim_zero.mp e ⟨yd,yg⟩ hx)
  have eq : D ∩ G = D := by
    by_contra e
    have l := (a.dim_lt (cv t hd.1) ⟨x,hx⟩ e).trans_eq hd.2.1
    omega
  apply eq.symm.trans
  by_contra e
  have l := (b.dim_lt (cv t hg.1) ⟨x,hx⟩ e).trans_eq hg.2.1
  omega

lemma degree (hc : Convex ℝ P) (hn : (interior P).Nonempty)
    (hx : x ∈ frontier P) (vx : x ∈ complexVertices C) :
    {D ∈ edges C P | x ∈ D}.ncard = 2 := by
  obtain ⟨f,δ,hδ,cf,inj,nh⟩ := chart t hc hn hx
  obtain ⟨ε,he,star⟩ := local_star t x
  let U := ball x δ ∩ frontier P
  have xu : x ∈ U := ⟨mem_ball_self hδ,hx⟩
  have get (v : ℝ) (hv : v ∈ f '' (ball x (min δ ε) ∩ frontier P)) (ne : v ≠ f x) :
      ∃ D ∈ edges C P, x ∈ D ∧ ∃ y ∈ ball x δ ∩ D, f y = v := by
    obtain ⟨y,⟨yb,yp⟩,rfl⟩ := hv
    obtain ⟨d,e⟩ := lt_min_iff.mp (mem_ball.mp yb)
    rcases frontier_cases t hc hn yp with vy|hy
    · have eq : x = y := star y e {y} vy rfl
      exact (ne (congrArg f eq.symm)).elim
    obtain ⟨D,hd,yd⟩ := mem_sUnion.mp hy
    exact ⟨D,hd,star y e D hd.1 yd,y,⟨d,yd⟩,rfl⟩
  have ev := eventually_mem_set.mpr (nh (min δ ε) (lt_min hδ he))
  obtain ⟨l,hl,ml⟩ := ev.exists_lt
  obtain ⟨r,hr,mr⟩ := ev.exists_gt
  obtain ⟨D,hd,xd,a,ad,rfl⟩ := get l ml hl.ne
  obtain ⟨G,hg,xg,b,bg,rfl⟩ := get r mr hr.ne'
  have sub (A) (h : A ∈ edges C P) : ball x δ ∩ A ⊆ U :=
    inter_subset_inter_right _ h.2.2
  have ne : D ≠ G := by
    intro e
    subst G
    have k := (face t hd.1 (show {x} ∈ C from vx) (singleton_subset_iff.mpr xd)).2
    have co := (convex_ball x δ).inter (k.convex_sdiff (cv t hd.1))
    obtain ⟨z,hz,eq⟩ := co.isPreconnected.intermediate_value
      (show a ∈ ball x δ ∩ (D \ {x}) from ⟨ad.1,ad.2,fun h => hl.ne (congrArg f h)⟩)
      (show b ∈ ball x δ ∩ (D \ {x}) from ⟨bg.1,bg.2,fun h => hr.ne' (congrArg f h)⟩)
      (cf.mono (fun _ h => sub D hd ⟨h.1,h.2.1⟩)) (show f x ∈ Icc (f a) (f b) from ⟨hl.le,hr.le⟩)
    exact hz.2.2 (inj (sub D hd ⟨hz.1,hz.2.1⟩) xu eq)
  refine ncard_eq_two.mpr ⟨D,G,ne, Set.Subset.antisymm ?_
    (insert_subset ⟨hd,xd⟩ (singleton_subset_iff.mpr ⟨hg,xg⟩))⟩
  rintro A ⟨ha,xa⟩
  have cl : x ∈ closure (intrinsicInterior ℝ A) := by
    rw [closure_relativeInterior A (cv t ha.1) ⟨x,xa⟩]
    exact subset_closure xa
  obtain ⟨z,zb,zi⟩ := mem_closure_iff.mp cl _ isOpen_ball (mem_ball_self hδ)
  have za : z ∈ ball x δ ∩ A := ⟨zb,intrinsicInterior_subset zi⟩
  have nz : f z ≠ f x := by
    intro eq
    have h := incident t ha.1 (show {x} ∈ C from vx) zi (inj (sub A ha za) xu eq)
    have h0 := dim_zero.mpr (subsingleton_singleton.anti h)
    exact zero_ne_one (h0.symm.trans ha.2.1)
  have iv (B) (hb : B ∈ edges C P) {y w : V} (hy : y ∈ ball x δ ∩ B)
      (hw : w ∈ ball x δ ∩ B) : Icc (f y) (f w) ⊆ f '' (ball x δ ∩ B) :=
    ((convex_ball x δ).inter (cv t hb.1)).isPreconnected.intermediate_value hy hw
      (cf.mono (sub B hb))
  have same (B) (hb : B ∈ edges C P) (xb : x ∈ B) {u : ℝ} (hu : u ≠ f x)
      (ua : u ∈ f '' (ball x δ ∩ A)) (ub : u ∈ f '' (ball x δ ∩ B)) : A = B := by
    obtain ⟨y,ya,rfl⟩ := ua
    obtain ⟨w,wb,eq⟩ := ub
    have e := inj (sub B hb wb) (sub A ha ya) eq
    exact edges_equal t ha hb xa xb ya.2 (e ▸ wb.2) (fun k => hu (congrArg f k))
  rcases lt_or_gt_of_ne nz with l|r
  · exact Or.inl (same D hd xd (max_lt l hl).ne
      (iv A ha za ⟨xu.1,xa⟩ ⟨le_max_left _ _,(max_lt l hl).le⟩)
      (iv D hd ad ⟨xu.1,xd⟩ ⟨le_max_right _ _,(max_lt l hl).le⟩))
  exact Or.inr (same G hg xg (lt_min r hr).ne'
    (iv A ha ⟨xu.1,xa⟩ za ⟨(lt_min r hr).le,min_le_left _ _⟩)
    (iv G hg ⟨xu.1,xg⟩ bg ⟨(lt_min r hr).le,min_le_right _ _⟩))

omit t in
lemma count_rows {α β : Type} {S : Set α} {T : Set β} (s : S.Finite) (u : T.Finite)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (h : ∀ a ∈ S, {b ∈ T | R a b}.ncard = 2) :
    (∑ a ∈ s.toFinset, ∑ b ∈ u.toFinset, if R a b then 1 else 0) = S.ncard * (2 : ℕ) := by
  rw [ncard_eq_toFinset_card S s, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.card_filter, ← ncard_coe_finset]
  simpa using h a (s.mem_toFinset.mp ha)

omit t in
theorem boundaryEdges :
  ∀ {C : Set (Set (E 2))} {P : Set (E 2)}, IsTriangulation C P →
    Convex ℝ P → (interior P).Nonempty →
    let B := {F ∈ C | affineDim F = 1 ∧ F ⊆ frontier P}
    ⋃₀ B = frontier P ∧ B.ncard = (complexVertices C ∩ frontier P).ncard := by

  classical
  intro C P t hc hn B
  constructor
  · apply Set.Subset.antisymm (sUnion_subset fun _ h => h.2.2)
    intro x hx
    rcases frontier_cases t hc hn hx with vx|h
    · obtain ⟨D,G,_,e⟩ := ncard_eq_two.mp (degree t hc hn hx vx)
      have k : D ∈ {D ∈ edges C P | x ∈ D} := by rw [e]; simp
      exact mem_sUnion.mpr ⟨D,k.1,k.2⟩
    exact h
  let W := complexVertices C ∩ frontier P
  have wf : W.Finite := Set.Finite.of_injOn (f := fun x => {x})
    (fun _ h => h.1) (fun _ _ _ _ e => singleton_injective e) t.1.1
  have bf : B.Finite := t.1.1.subset fun _ h => h.1
  have k (D) (hd : D ∈ B) : {x ∈ W | x ∈ D}.ncard = 2 := by
    have e : {x ∈ W | x ∈ D} = complexVertices C ∩ D :=
      Set.Subset.antisymm (fun _ h => ⟨h.1.1,h.2⟩) (fun _ h => ⟨⟨h.1,hd.2.2 h.2⟩,h.2⟩)
    rw [e]
    exact endpoints t hd.1 hd.2.1
  have h := count_rows bf wf (fun D x => x ∈ D) k
  rw [Finset.sum_comm] at h
  have g := count_rows wf bf (fun x D => x ∈ D) (fun _ v => degree t hc hn v.2 v.1)
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (h.symm.trans g)

end A056.Geometry.Planar

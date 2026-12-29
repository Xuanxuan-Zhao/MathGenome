import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFacetConnected
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFanData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_07
import Batteries.Tactic.OpenPrivate

open Filter Topology Module
open scoped RealInnerProductSpace Pointwise
universe u
namespace A056.Geometry
open private eventually_feasible_line from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_02
open private hull_test from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_05
open private radial_point from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBodyPolar
open private full_dim polarFacts point_iff from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C02_07
namespace FacetPath
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {x y : V} {P : Set V}

private theorem slice_edge (u : V) (r : ℝ) (hx : x ∈ rowPolyhedron a b)
    (hy : y ∈ (rowPolyhedron a b ∩ {z | ⟪u,z⟫ = r}).extremePoints ℝ)
    (hr : r < ⟪u,x⟫) (hs : activeIndices a b y ⊆ activeIndices a b x) :
    IsEdge (rowPolyhedron a b) (activeFace a b y) ∧
    x ∈ activeFace a b y ∧ y ∈ activeFace a b y := by
  have he : ⟪u,y⟫ = r := hy.1.2
  have hpy := hy.1.1
  have hfx : x ∈ activeFace a b y := ⟨hx, fun _ hi => hs hi⟩
  obtain ⟨hf,hfy,_⟩ := activeFace_least hpy
  have ker (v : V) (hv : v ∈ affineDirection (activeFace a b y)) (hu : ⟪u,v⟫ = 0) :
      v = 0 := by
    have ht := ((activeFace_direction hpy v).mp hv).2
    have hp := eventually_feasible_line hpy ht
    have hn := eventually_feasible_line hpy (v := -v) (by
      intro i hi
      rw [inner_neg_right, ht i hi, neg_zero])
    obtain ⟨t,ht',hp',hn'⟩ := (hp.and hn).exists_gt
    have eq : y + t • v = y := by
      apply @hy.2 (y + t • v) ⟨hp', by
        change ⟪u, _⟫ = r
        rw [inner_add_right, real_inner_smul_right, hu, mul_zero, add_zero, he]⟩
        (y + t • -v) ⟨hn', by
          change ⟪u, _⟫ = r
          rw [inner_add_right, real_inner_smul_right, inner_neg_right, hu, neg_zero,
            mul_zero, add_zero, he]⟩
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      rw [← smul_add, smul_neg, add_add_add_comm, add_neg_cancel, add_zero,
        ← two_smul ℝ y, smul_smul]
      norm_num
    exact (smul_eq_zero.mp (add_left_cancel (eq.trans (add_zero y).symm))).resolve_left ht'.ne'
  have hd : x - y ∈ affineDirection (activeFace a b y) :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hfx) (subset_affineSpan ℝ _ hfy)
  have hn : ⟪u,x-y⟫ ≠ 0 := by rw [inner_sub_right, he]; exact (sub_pos.mpr hr).ne'
  have eq : affineDirection (activeFace a b y) = ℝ ∙ (x-y) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd))
    intro v hv
    let c := ⟪u,v⟫ / ⟪u,x-y⟫
    have hz := ker (v - c • (x-y)) (Submodule.sub_mem _ hv (Submodule.smul_mem _ c hd))
      (by rw [inner_sub_right, real_inner_smul_right, show c = ⟪u,v⟫ / ⟪u,x-y⟫ from rfl, div_mul_cancel₀ _ hn, sub_self])
    rw [sub_eq_zero.mp hz]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨⟨hf, ⟨y,hfy⟩, ?_⟩, hfx, hfy⟩
  change finrank ℝ (affineDirection _) = 1
  rw [eq, finrank_span_singleton (show x-y ≠ 0 by intro h; exact hn (by rw [h,inner_zero_right]))]

private theorem expose (hp : IsPolyhedron P) (hx : x ∈ P.extremePoints ℝ) :
    ∃ u : V, ∀ z ∈ P, z ≠ x → ⟪u,z⟫ < ⟪u,x⟫ := by
  obtain ⟨u,hu⟩ := face_exposed hp ((isFace_singleton _ _).mpr hx) (Set.singleton_nonempty x)
  have hm : x ∈ exposedFace P u := hu ▸ Set.mem_singleton x
  refine ⟨u, fun z hz hn => (hm.2 z hz).lt_of_not_ge fun h => hn ?_⟩
  change z ∈ ({x} : Set V)
  rw [hu]
  exact ⟨hz, fun w hw => (hm.2 w hw).trans h⟩

private theorem generate (hp : IsPolytope (rowPolyhedron a b))
    (hx : x ∈ (rowPolyhedron a b).extremePoints ℝ) (hy : y ∈ rowPolyhedron a b)
    (C : PointedCone ℝ V)
    (hC : ∀ E z, IsEdge (rowPolyhedron a b) E → x ∈ E → z ∈ E → z-x ∈ C) :
    y-x ∈ C := by
  by_cases h : y = x
  · rw [h, sub_self]; exact C.zero_mem
  obtain ⟨u,hu⟩ := expose hp.1 hx
  have hc : IsCompact (rowPolyhedron a b) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.1.isClosed,hp.2⟩
  obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp (eventually_strict_inactive hx.1)
  have cf : Continuous (fun z : V => ⟪u,z⟫) := continuous_const.inner continuous_id
  have he : ⟪u,x⟫ ∉ (fun z => ⟪u,z⟫) '' (rowPolyhedron a b \ U) := by
    rintro ⟨z,⟨hz,hzU⟩,hzx⟩
    exact (hu z hz (by rintro rfl; contradiction)).ne hzx
  have ht : Tendsto (fun t : ℝ => x + t • (y-x)) (𝓝 0) (𝓝 x) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  obtain ⟨t,htp,ht1,htU⟩ := ((gt_mem_nhds (show (0:ℝ) < 1 by norm_num) :
    ∀ᶠ t : ℝ in 𝓝 0, t < 1).and ((cf.continuousAt.tendsto.comp ht).eventually
      (((hc.diff ho).image cf).isClosed.isOpen_compl.mem_nhds he))).exists_gt
  let w := x + t • (y-x)
  have hw : w ∈ rowPolyhedron a b := by
    have eq : w = (1-t) • x + t • y := by
      simp only [w, sub_smul, one_smul, smul_sub]; abel
    rw [eq]
    exact hp.1.convex hx.1 hy (sub_nonneg.mpr ht1.le) htp.le (by ring)
  let r := ⟪u,w⟫
  have hr : r < ⟪u,x⟫ := by
    unfold r w
    rw [inner_add_right, real_inner_smul_right, inner_sub_right]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg htp (sub_neg.mpr (hu y hy h)))
  let S := rowPolyhedron a b ∩ {z | ⟪u,z⟫ = r}
  have hwS : w ∈ S := ⟨hw,rfl⟩
  have hs : IsCompact S := hc.inter_right (isClosed_eq cf continuous_const)
  have hv : Convex ℝ S := hp.1.convex.inter (convex_hyperplane
    (f := fun z => ⟪u,z⟫) ⟨inner_add_right u, fun c z => real_inner_smul_right _ _ _⟩ r)
  have hconv : Convex ℝ {z | z-x ∈ C} := by
    intro p hp' q hq s t hs' ht' hst
    change s • p + t • q - x ∈ C
    have eq : s • p + t • q - x = s • (p-x) + t • (q-x) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
    rw [eq]
    exact C.convex (show p-x ∈ C from hp') (show q-x ∈ C from hq) hs' ht' hst
  have hsub : S ⊆ {z | z-x ∈ C} := by
    rw [VariationalNotes.ConvexGeometry.extremePoint_representation S ⟨w,hwS⟩ hs hv]
    apply convexHull_min _ hconv
    intro z hz
    have hzU : z ∈ U := by
      by_contra ho'
      exact htU ⟨z,⟨hz.1.1,ho'⟩,hz.1.2⟩
    have hinc : activeIndices a b z ⊆ activeIndices a b x := by
      intro i hi
      by_contra hix
      exact (hU hzU i hix).ne hi
    obtain ⟨hed,hx',hz'⟩ := slice_edge u r hx.1 hz hr hinc
    exact hC _ z hed hx' hz'
  have hm : w-x ∈ C := hsub hwS
  rw [show w-x = t • (y-x) from add_sub_cancel_left _ _] at hm
  exact (C.smul_mem_iff htp).mp hm

end FacetPath
open FacetPath

theorem tangentCone_edges {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {P : Set V} {x : V} (hp : IsFullPolytope P)
    (hx : x ∈ P.extremePoints ℝ) :
    tangentCone P x = (PointedCone.hull ℝ
      {d | ∃ E y, IsEdge P E ∧ x ∈ E ∧ y ∈ E ∧ d = y - x} : Set V) := by
  obtain ⟨ι,_,a,b,rfl⟩ := hp.1.1
  rw [(polyhedron_cones a b x hx.1).1]
  apply congrArg (fun C : PointedCone ℝ V => (C : Set V))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    apply generate hp.1 hx hy
    exact fun E z he h1 h2 => PointedCone.subset_hull ⟨E,z,he,h1,h2,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨E,y,he,_,hy,rfl⟩
    exact PointedCone.subset_hull ⟨y,he.1.2.subset hy,rfl⟩

namespace FacetPath
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {x y : V} {P : Set V}

/-- Propagate a predicate along the edges by maximizing an exposing objective
on the finite set of vertices where it already holds. -/
private theorem propagate (hp : IsFullPolytope P) (hx : x ∈ P.extremePoints ℝ)
    (hy : y ∈ P.extremePoints ℝ) (W : V → Prop) (hw : W x)
    (step : ∀ p q E, p ∈ P.extremePoints ℝ → q ∈ P.extremePoints ℝ →
      IsEdge P E → p ∈ E → q ∈ E → p ≠ q → W p → W q) : W y := by
  obtain ⟨u,hu⟩ := expose hp.1.1 hy
  let S := {z ∈ P.extremePoints ℝ | W z}
  have hs : S.Finite := (finite_vertices hp.1.1).subset (fun _ h => h.1)
  obtain ⟨p,⟨hpv,hwp⟩,hm⟩ := hs.isCompact.exists_isMaxOn ⟨x,hx,hw⟩
    (show Continuous (fun z : V => ⟪u,z⟫) from continuous_const.inner continuous_id).continuousOn
  by_cases h : p = y
  · exact h ▸ hwp
  exfalso
  have hd : y-p ∈ tangentCone P p := by
    obtain ⟨ι,_,a,b,he⟩ := hp.1.1
    rw [he] at hpv hy ⊢
    rw [(polyhedron_cones a b p hpv.1).1]
    exact PointedCone.subset_hull ⟨y,hy.1,rfl⟩
  rw [tangentCone_edges hp hpv] at hd
  apply (sub_pos.mpr (hu p hpv.1 h)).not_ge
  rw [← inner_sub_right]
  refine hull_test ?_ hd
  rintro _ ⟨E,z,he,hpe,hze,rfl⟩
  rw [inner_sub_right,sub_nonpos]
  have het : IsPolytope E := ⟨face_polyhedral hp.1.1 he.1, hp.1.2.subset he.1.2.subset⟩
  have hb : E ⊆ {q | ⟪u,q⟫ ≤ ⟪u,p⟫} := by
    rw [polytope_eq_convexHull_vertices het he.2.1]
    apply convexHull_min _ (convex_halfSpace_le (f := fun q => ⟪u,q⟫)
      ⟨inner_add_right u, fun c z => real_inner_smul_right _ _ _⟩ _)
    intro q hq
    have hqv := he.1.2.extremePoints_subset_extremePoints hq
    apply hm
    refine ⟨hqv, ?_⟩
    by_cases heq : p = q
    · exact heq ▸ hwp
    exact step p q E hpv hqv he hpe hq.1 heq hwp
  exact hb hze

omit [FiniteDimensional ℝ V] in
private theorem shift_dim (c : V) (F : Set V) : affineDim (c +ᵥ F) = affineDim F := by
  apply congrArg (fun D : Submodule ℝ V => finrank ℝ D)
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_vadd]

omit [FiniteDimensional ℝ V] in
private theorem shift_facet (c : V) {F : Set V} (h : IsFacet P F) :
    IsFacet (c +ᵥ P) (c +ᵥ F) := by
  obtain ⟨⟨hc,he⟩,⟨z,hz⟩,hne,hd⟩ := h
  refine ⟨⟨hc.vadd c, Set.image_mono he.subset, ?_⟩,
    ⟨c+z,z,hz,rfl⟩, ?_, by rw [shift_dim, shift_dim, hd]⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩ ⟨s,t,hs,ht,hst,eq⟩
    change s • (c+p) + t • (c+q) = c+r at eq
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hst,one_smul] at eq
    exact ⟨p, he.2 hp hq hr ⟨s,t,hs,ht,hst,add_left_cancel eq⟩,rfl⟩
  · intro eq
    apply hne
    simpa using congrArg (fun S : Set V => -c +ᵥ S) eq

private theorem shift_poly (c : V) (hp : IsPolytope P) : IsPolytope (c +ᵥ P) := by
  obtain ⟨ι,_,a,b,rfl⟩ := hp.1
  refine ⟨⟨ι,inferInstance,a,fun i => ⟪a i,c⟫ + b i,?_⟩,
    ((Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.1.isClosed,hp.2⟩).image
      (continuous_const.add continuous_id : Continuous (fun z : V => c + z))).isBounded⟩
  ext z
  constructor
  · rintro ⟨p,hp',rfl⟩ i
    change ⟪a i,c+p⟫ ≤ _
    rw [inner_add_right]
    exact add_le_add_right (hp' i) _
  · intro hz
    refine ⟨z-c, fun i => ?_, show c + (z-c) = z by abel⟩
    rw [inner_sub_right]
    exact sub_le_iff_le_add'.mpr (hz i)

variable [Nontrivial V]

private theorem vertex_dual (hn : 2 ≤ finrank ℝ V) (hp : IsPolytope P)
    (h0 : (0:V) ∈ interior P) (hx : x ∈ P.extremePoints ℝ) :
    IsFacet (diamondPolar P) (dualFace P {x}) := by
  have hne : ({x} : Set V) ≠ P := by
    intro h
    have hd := full_dim h0
    rw [← h] at hd
    have hz : affineDim ({x} : Set V) = 0 := (point_iff (Set.singleton_nonempty x)).mp ⟨_,rfl⟩
    omega
  exact ((face_duality hp h0).2.2.2.2.2 _ ((isFace_singleton _ _).mpr hx)
    (Set.singleton_nonempty _) hne).2.2.2.1.mp ⟨_,rfl⟩

private theorem edge_dual (hn : 2 ≤ finrank ℝ V) (hp : IsPolytope P)
    (h0 : (0:V) ∈ interior P) (hx : x ∈ P.extremePoints ℝ) (hy : y ∈ P.extremePoints ℝ)
    {E : Set V} (he : IsEdge P E) (hxe : x ∈ E) (hye : y ∈ E) (hne : x ≠ y) :
    let R := dualFace P {x} ∩ dualFace P {y}
    R.Nonempty ∧ affineDim R + 2 = finrank ℝ V := by
  have hneE : E ≠ P := by
    intro h
    have hd := he.2.2
    rw [h,full_dim h0] at hd
    omega
  obtain ⟨hneD,_,hd,_⟩ := (face_duality hp h0).2.2.2.2.2 E he.1 he.2.1 hneE
  let F := dualFace P {x}
  let G := dualFace P {y}
  have hf := vertex_dual hn hp h0 hx
  have hg := vertex_dual hn hp h0 hy
  have hfne : F ≠ G := by
    intro eq
    have h := (face_duality hp h0).1.2.1
      (show IsFace P {x} from (isFace_singleton _ _).mpr hx)
      (show IsFace P {y} from (isFace_singleton _ _).mpr hy) eq
    exact hne (Set.singleton_injective h)
  have hfg : IsFace (diamondPolar P) (F ∩ G) :=
    ⟨hf.1.1.inter hg.1.1, hf.1.2.inter hg.1.2⟩
  have hle : dualFace P E ⊆ F ∩ G :=
    Set.subset_inter ((face_duality hp h0).2.1 (Set.singleton_subset_iff.mpr hxe))
      ((face_duality hp h0).2.1 (Set.singleton_subset_iff.mpr hye))
  have hfi : F ∩ G ≠ F := by
    intro h
    have hsub : F ⊆ G := h ▸ (Set.inter_subset_right : F ∩ G ⊆ G)
    have hl := (face_nested hg.1 hf.1 hsub).dim_lt hg.1.1 hf.2.1 hfne
    have h1 := hf.2.2.2
    have h2 := hg.2.2.2
    omega
  have hu := (face_nested hf.1 hfg Set.inter_subset_left).dim_lt hf.1.1 (hneD.mono hle) hfi
  have hl : affineDim (dualFace P E) ≤ affineDim (F ∩ G) :=
    Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hle))
  have h1 : affineDim F + 1 = finrank ℝ V :=
    hf.2.2.2.trans (full_dim (polarFacts hp h0).1)
  change affineDim (F ∩ G) < affineDim F at hu
  rw [he.2.2] at hd
  exact ⟨hneD.mono hle, show affineDim (F ∩ G) + 2 = _ by omega⟩

omit [FiniteDimensional ℝ V] [Nontrivial V] in
private theorem support_le (K : ConvexBody V) (u : V) {p : V} (hp : p ∈ K) :
    ⟪p,u⟫ ≤ bodySupport K u :=
  le_csSup (K.isCompact.image (show Continuous (fun z : V => ⟪z,u⟫) from
    continuous_id.inner continuous_const)).bddAbove ⟨p,hp,rfl⟩

private theorem normal_of_vertex (K : ConvexBody V) (c : V) (hk : c +ᵥ P = (K : Set V))
    (hn : 2 ≤ finrank ℝ V) (hp : IsPolytope P) (h0 : (0:V) ∈ interior P)
    (hx : x ∈ (diamondPolar P).extremePoints ℝ) :
    ∃ i : unitFacetNormals K, i.val = ‖x‖⁻¹ • x ∧
      supportFace K i.val = c +ᵥ dualFace (diamondPolar P) {x} := by
  obtain ⟨hq,he⟩ := polarFacts hp h0
  have hf := vertex_dual hn (IsPolytope_diamondPolar hp h0) hq hx
  rw [he] at hf
  obtain ⟨z,hz⟩ := hf.2.1
  have hzx : ⟪z,x⟫ = 1 := hz.2 x rfl
  have hnz : 0 < ‖x‖ := norm_pos_iff.mpr (by
    intro h; rw [h,inner_zero_right] at hzx; norm_num at hzx)
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnz),
      inv_mul_cancel₀ hnz.ne']
  have hm : bodySupport K u = ⟪c,u⟫ + ‖x‖⁻¹ := by
    apply le_antisymm
    · apply csSup_le (K.nonempty.image _)
      rintro _ ⟨p,hp',rfl⟩
      change p ∈ (K : Set V) at hp'
      rw [← hk] at hp'
      obtain ⟨q,hq',rfl⟩ := hp'
      change ⟪c+q,u⟫ ≤ _
      rw [inner_add_left]
      apply add_le_add le_rfl
      change ⟪q,‖x‖⁻¹ • x⟫ ≤ _
      rw [real_inner_smul_right, real_inner_comm]
      exact mul_le_of_le_one_right (inv_pos.mpr hnz).le (hx.1 q hq')
    · have hmem : c+z ∈ (K : Set V) := hk ▸ (show c+z ∈ c +ᵥ P from ⟨z,by rw [← he]; exact hz.1,rfl⟩)
      have h := support_le K u hmem
      rw [inner_add_left, show ⟪z,u⟫ = ‖x‖⁻¹ by
        unfold u; rw [real_inner_smul_right,hzx,mul_one]] at h
      exact h
  have eq : supportFace K u = c +ᵥ dualFace (diamondPolar P) {x} := by
    ext p
    constructor
    · rintro ⟨hpk,hpu⟩
      change p ∈ (K : Set V) at hpk
      rw [← hk] at hpk
      obtain ⟨q,hq',rfl⟩ := hpk
      change ⟪c+q,u⟫ = _ at hpu
      rw [inner_add_left,hm,add_right_inj] at hpu
      refine ⟨q,⟨by rw [he]; exact hq',?_⟩,rfl⟩
      rintro _ rfl
      unfold u at hpu
      rw [real_inner_smul_right] at hpu
      exact mul_left_cancel₀ (inv_pos.mpr hnz).ne' (hpu.trans (mul_one _).symm)
    · rintro ⟨q,hq',rfl⟩
      refine ⟨?_,?_⟩
      · change c+q ∈ (K : Set V)
        rw [← hk]
        exact ⟨q,by rw [← he]; exact hq'.1,rfl⟩
      · change ⟪c+q,u⟫ = _
        rw [inner_add_left,hm]
        unfold u
        rw [real_inner_smul_right q, hq'.2 x rfl, mul_one]
  have hfac := shift_facet c hf
  rw [hk,← eq] at hfac
  exact ⟨⟨u,hu,hfac⟩,rfl,eq⟩

private theorem vertex_of_normal (K : ConvexBody V) (c : V) (hk : c +ᵥ P = (K : Set V))
    (hp : IsPolytope P) (h0 : (0:V) ∈ interior P) (i : unitFacetNormals K) :
    ∃ x ∈ (diamondPolar P).extremePoints ℝ, i.val = ‖x‖⁻¹ • x := by
  let F := -c +ᵥ supportFace K i.val
  have hf : IsFacet P F := by
    have h := shift_facet (-c) i.property.2
    rw [← hk,neg_vadd_vadd] at h
    exact h
  have hd := face_duality hp h0
  obtain ⟨x,hx⟩ := (hd.2.2.2.2.2 F hf.1 hf.2.1 hf.2.2.1).2.2.2.2.mp hf
  have hxv : IsFace (diamondPolar P) {x} := hx ▸
    (show IsFace (diamondPolar P) (dualFace P F) from hd.1.1 hf.1)
  refine ⟨x,(isFace_singleton _ _).mp hxv,?_⟩
  let b := bodySupport K i.val - ⟪c,i.val⟫
  have hb (z : V) (hz : z ∈ P) : ⟪i.val,z⟫ ≤ b := by
    have h : c+z ∈ (K : Set V) := by rw [← hk]; exact ⟨z,hz,rfl⟩
    have hh := support_le K i.val h
    rw [inner_add_left] at hh
    rw [real_inner_comm]
    exact le_sub_iff_add_le'.mpr hh
  have hn := i.property.1
  have hpos : 0 < b := by
    obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (mem_interior_iff_mem_nhds.mp h0)
    have hn' : 0 < ‖i.val‖ := hn.symm ▸ zero_lt_one
    obtain ⟨z,hz,he⟩ := radial_point hr hn'
    exact (mul_pos hn' hr).trans_le (he.ge.trans (hb z (hi hz)))
  have he : b⁻¹ • i.val ∈ dualFace P F := by
    constructor
    · intro z hz
      rw [real_inner_smul_left, inv_mul_le_one₀ hpos]
      exact hb z hz
    · rintro _ ⟨z,hz,rfl⟩
      change ⟪b⁻¹ • i.val, -c+z⟫ = 1
      rw [real_inner_smul_left,real_inner_comm,inner_add_left,inner_neg_left,hz.2,
        neg_add_eq_sub,inv_mul_cancel₀ hpos.ne']
  rw [hx] at he
  rw [← (show b⁻¹ • i.val = x from he), norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), hn,mul_one,inv_inv,smul_inv_smul₀ hpos.ne']

end FacetPath

theorem facet_connected {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (K : ConvexBody V) (hn : 2 ≤ finrank ℝ V)
    (hp : IsFullPolytope (K : Set V)) :
    (unitFacetNormals K).Nonempty ∧
    ∀ i j : unitFacetNormals K, Relation.ReflTransGen (RidgeAdjacent K) i j := by
  let _ : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank ℝ V by omega)
  obtain ⟨c,hc⟩ := hp.2
  let P := -c +ᵥ (K : Set V)
  have hk : c +ᵥ P = (K : Set V) := vadd_neg_vadd _ _
  have ht := shift_poly (-c) hp.1
  have h0 : (0:V) ∈ interior P := by
    unfold P
    rw [interior_vadd]
    exact ⟨c,hc,neg_add_cancel _⟩
  let Q := diamondPolar P
  have hq : IsFullPolytope Q :=
    ⟨IsPolytope_diamondPolar ht h0,0,(polarFacts ht h0).1⟩
  have hv : (Q.extremePoints ℝ).Nonempty := by
    by_contra h
    have he := polytope_eq_convexHull_vertices hq.1 (hq.2.mono interior_subset)
    rw [Set.not_nonempty_iff_eq_empty.mp h,convexHull_empty] at he
    exact (hq.2.mono interior_subset).ne_empty he
  have norm {v : V} (hv : v ∈ Q.extremePoints ℝ) := normal_of_vertex K c hk hn ht h0 hv
  constructor
  · obtain ⟨x,hx⟩ := hv
    obtain ⟨i,_⟩ := norm hx
    exact ⟨i,i.property⟩
  intro i j
  obtain ⟨x,hx,hix⟩ := vertex_of_normal K c hk ht h0 i
  obtain ⟨y,hy,hjy⟩ := vertex_of_normal K c hk ht h0 j
  let W : V → Prop := fun p => ∀ k : unitFacetNormals K, k.val = ‖p‖⁻¹ • p →
    Relation.ReflTransGen (RidgeAdjacent K) i k
  suffices W y from this j hjy
  apply propagate hq hx hy W
  · intro k hk'
    have h : i = k := Subtype.ext (hix.trans hk'.symm)
    rw [h]
  intro p q E hpv hqv he hpe hqe hne hw k hk'
  obtain ⟨l,hl,hlf⟩ := norm hpv
  obtain ⟨m,hm,hmf⟩ := norm hqv
  have h : k = m := Subtype.ext (hk'.trans hm.symm)
  rw [h]
  apply (hw l hl).tail
  have hd := edge_dual hn hq.1 (polarFacts ht h0).1 hpv hqv he hpe hqe hne
  unfold RidgeAdjacent
  rw [hlf,hmf,← Set.vadd_set_inter]
  obtain ⟨⟨z,hz⟩,hr⟩ := hd
  exact ⟨⟨c+z,z,hz,rfl⟩,by rw [shift_dim]; exact hr⟩

end A056.Geometry

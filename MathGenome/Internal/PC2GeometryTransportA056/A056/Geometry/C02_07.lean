import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C02_07
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarRows
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets

open scoped RealInnerProductSpace
open Module
universe u
namespace A056.Geometry

theorem polarity : C02_07Spec.polarity.{u} :=
  ⟨@diamondPolar_body, @IsPolytope_diamondPolar, @diamondPolar_convexHull,
   @normalize_rows, @diamondPolar_rows⟩

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {P F : Set V} {x : V}

abbrev C02_07.dualFace (P F : Set V) := A056.Geometry.dualFace P F

private theorem equalityFace (hc : Convex ℝ P) (h : x ∈ diamondPolar P) :
    IsFace P {z ∈ P | ⟪x,z⟫ = 1} := by
  constructor
  · intro y hy z hz r s hr hs hrs
    refine ⟨hc hy.1 hz.1 hr hs hrs, ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hy.2, hz.2, mul_one, mul_one, hrs]
  · refine ⟨fun _ hy => hy.1, ?_⟩
    rintro y hy z hz _ hw ⟨r,s,hr,hs,hrs,rfl⟩
    refine ⟨hy, (h y hy).eq_or_lt.resolve_right fun lt => ?_⟩
    have e := hw.2
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at e
    have k := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt hr)
      (mul_le_mul_of_nonneg_left (h z hz) hs.le)
    rw [e, mul_one, mul_one, hrs] at k
    exact lt_irrefl _ k

private theorem atPoint (hc : Convex ℝ P) (hf : IsFace P F)
    (hx : x ∈ intrinsicInterior ℝ F) :
    dualFace P F = {y ∈ diamondPolar P | ⟪x,y⟫ = 1} := by
  ext y
  constructor
  · intro hy
    exact ⟨hy.1, (real_inner_comm _ _).trans (hy.2 x (intrinsicInterior_subset hx))⟩
  · intro hy
    have hs := hf.subset_of_intrinsicInterior_mem (equalityFace hc hy.1) hx
      ⟨hf.2.subset (intrinsicInterior_subset hx), (real_inner_comm _ _).trans hy.2⟩
    exact ⟨hy.1, fun z hz => (hs hz).2⟩

private theorem dual_isFace (hc : Convex ℝ P) (hf : IsFace P F) :
    IsFace (diamondPolar P) (dualFace P F) := by
  rcases F.eq_empty_or_nonempty with rfl|hn
  · simpa [dualFace] using isFace_self (convex_diamondPolar P)
  obtain ⟨x,hx⟩ := relativeInterior_nonempty _ hf.1 hn
  rw [atPoint hc hf hx]
  apply equalityFace (convex_diamondPolar P)
  intro y hy
  rw [real_inner_comm]
  exact hy x (hf.2.subset (intrinsicInterior_subset hx))

variable {ι : Type} [Finite ι]

private theorem row_data (a : ι → V) (he : P = rowPolyhedron a (fun _ => 1))
    (hf : IsFace P F) (hp : F ≠ P) (hx : x ∈ intrinsicInterior ℝ F) :
    (dualFace P F).Nonempty ∧ a '' activeIndices a (fun _ => 1) x ⊆ dualFace P F ∧
    ∀ z ∈ P, (∀ y ∈ dualFace P F, ⟪z,y⟫ = 1) → z ∈ F := by
  subst P
  have eq := face_eq_activeFace hf hx
  have hs : a '' activeIndices a (fun _ => 1) x ⊆
      dualFace (rowPolyhedron a (fun _ => 1)) F := by
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨fun z hz => hz i, fun z hz => ?_⟩
    rw [eq] at hz
    exact hz.2 i hi
  refine ⟨?_, hs, ?_⟩
  · by_contra hn
    apply hp
    refine Set.Subset.antisymm hf.2.subset ?_
    intro z hz
    rw [eq]
    exact ⟨hz, fun i hi => False.elim (hn ⟨_, hs ⟨i,hi,rfl⟩⟩)⟩
  · intro z hz h
    rw [eq]
    exact ⟨hz, fun i hi => (real_inner_comm _ _).trans (h _ (hs ⟨i,hi,rfl⟩))⟩

theorem dualFace_active : C02_07Spec.dualFace_active.{u} := by
  intro V _ _ _ _ ι _ a P F x he ht h0 hf hp hx
  obtain ⟨hn,hs,_⟩ := row_data a he hf hp hx
  have hd := dual_isFace ht.1.convex hf
  have hq := IsPolytope_diamondPolar ht h0
  have hxf := intrinsicInterior_subset hx
  constructor
  · obtain ⟨w,hw⟩ := hn
    have ew := hw.2 x hxf
    rw [real_inner_comm] at ew
    rw [atPoint ht.1.convex hf hx]
    have bound : ∀ y ∈ diamondPolar P, ⟪x,y⟫ ≤ 1 := by
      intro y hy
      rw [real_inner_comm]
      exact hy x (hf.2.subset hxf)
    ext y
    exact ⟨fun hy => ⟨hy.1, fun z hz => (bound z hz).trans_eq hy.2.symm⟩,
      fun hy => ⟨hy.1, le_antisymm (bound y hy.1) (ew.ge.trans (hy.2 w hw.1))⟩⟩
  · refine Set.Subset.antisymm ?_ (convexHull_min hs hd.1)
    have hb : IsPolytope (dualFace P F) :=
      ⟨face_polyhedral hq.1 hd, hq.2.subset hd.2.subset⟩
    rw [polytope_eq_convexHull_vertices hb hn]
    apply convexHull_mono
    intro y hy
    have hv := hd.2.extremePoints_subset_extremePoints hy
    have er : diamondPolar P = convexHull ℝ (Set.range a) := by
      rw [he]
      exact (diamondPolar_rows a (he ▸ ht.2)).2
    rw [er] at hv
    obtain ⟨i,rfl⟩ := extremePoints_convexHull_subset hv
    exact ⟨i,hy.1.2 x hxf,rfl⟩

private theorem ambient (h0 : (0 : V) ∈ interior P) : affineDirection P = ⊤ := by
  have ha : affineSpan ℝ P = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior ⟨0, interior_mono (subset_convexHull ℝ P) h0⟩
  simp [affineDirection,ha]

private theorem annihilate {v : V} (h : ∀ z ∈ F, ⟪x,z⟫ = 1)
    (hv : v ∈ affineDirection F) : ⟪x,v⟫ = 0 := by
  have hs : affineDirection F ≤ LinearMap.ker (innerSL ℝ x).toLinearMap := by
    rw [affineDirection,direction_affineSpan,vectorSpan_def,Submodule.span_le]
    intro w hw
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_vsub.mp hw
    change ⟪x,y-z⟫ = 0
    rw [inner_sub_right,h _ hy,h _ hz,sub_self]
  exact hs hv

private theorem rank_one (hn : F.Nonempty) (h : ∀ z ∈ F, ⟪x,z⟫ = 1) :
    finrank ℝ (Submodule.span ℝ F) = affineDim F + 1 := by
  obtain ⟨y,hy⟩ := hn
  have ny : y ∉ affineDirection F := fun hv => zero_ne_one
    ((annihilate h hv).symm.trans (h y hy))
  have eq : Submodule.span ℝ F = affineDirection F ⊔ Submodule.span ℝ {y} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro z hz
      exact Submodule.mem_sup.mpr ⟨z-y, by
        rw [affineDirection,direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hz hy, y, Submodule.mem_span_singleton_self _,
        sub_add_cancel _ _⟩
    · refine sup_le ?_ (Submodule.span_mono (Set.singleton_subset_iff.mpr hy))
      rw [affineDirection,direction_affineSpan,vectorSpan_def,Submodule.span_le]
      intro w hw
      obtain ⟨z,hz,t,ht,rfl⟩ := Set.mem_vsub.mp hw
      exact Submodule.sub_mem _ (Submodule.subset_span hz) (Submodule.subset_span ht)
  rw [eq,Submodule.finrank_sup_span_singleton ny]
  rfl

private theorem normalized (ht : IsPolytope P) (h0 : (0 : V) ∈ interior P) :
    ∃ (J : Type) (_ : Finite J) (a : J → V), P = rowPolyhedron a (fun _ => 1) := by
  obtain ⟨J,_,a,b,rfl⟩ := ht.1
  exact ⟨{i // a i ≠ 0}, inferInstance, _, (normalize_rows a b h0).2⟩

private theorem dimension (ht : IsPolytope P) (h0 : (0 : V) ∈ interior P)
    (hf : IsFace P F) (hn : F.Nonempty) (hp : F ≠ P) :
    (dualFace P F).Nonempty ∧
    affineDim F + affineDim (dualFace P F) + 1 = finrank ℝ V := by
  obtain ⟨J,_,a,he⟩ := normalized ht h0
  obtain ⟨x,hx⟩ := relativeInterior_nonempty _ hf.1 hn
  obtain ⟨hd,hs,_⟩ := row_data a he hf hp hx
  refine ⟨hd,?_⟩
  have hxf := intrinsicInterior_subset hx
  have eq : affineDirection F = (Submodule.span ℝ (dualFace P F))ᗮ := by
    ext v
    constructor
    · intro hv
      rw [Submodule.mem_orthogonal']
      have hk : Submodule.span ℝ (dualFace P F) ≤
          LinearMap.ker (innerSL ℝ v).toLinearMap := by
        rw [Submodule.span_le]
        intro z hz
        change ⟪v,z⟫ = 0
        rw [real_inner_comm]
        exact annihilate hz.2 hv
      exact fun z hz => hk hz
    · intro hv
      subst P
      rw [face_eq_activeFace hf hx,activeFace_direction (hf.2.subset hxf)]
      refine ⟨by rw [ambient h0]; trivial, fun i hi => ?_⟩
      exact (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span (hs ⟨i,hi,rfl⟩))
  have r := (Submodule.span ℝ (dualFace P F)).finrank_add_finrank_orthogonal
  rw [← eq, rank_one hd (x := x) (fun z hz =>
    (real_inner_comm _ _).trans (hz.2 x hxf))] at r
  change affineDim (dualFace P F) + 1 + affineDim F = _ at r
  omega

private theorem polarFacts (ht : IsPolytope P) (h0 : (0 : V) ∈ interior P) :
    (0 : V) ∈ interior (diamondPolar P) ∧ diamondPolar (diamondPolar P) = P :=
  (diamondPolar_body (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨ht.1.isClosed,ht.2⟩) ht.1.convex h0).2.2.2.2

private theorem dual_empty (P : Set V) : dualFace P ∅ = diamondPolar P := by
  simp [dualFace]

private theorem dual_whole (h0 : (0 : V) ∈ interior P) : dualFace P P = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  simpa using hy.2 0 (interior_subset h0)

private theorem twice (ht : IsPolytope P) (h0 : (0 : V) ∈ interior P)
    (F : Set V) (hf : IsFace P F) :
    dualFace (diamondPolar P) (dualFace P F) = F := by
  obtain ⟨hq,he⟩ := polarFacts ht h0
  rcases F.eq_empty_or_nonempty with rfl|hn
  · rw [dual_empty,dual_whole hq]
  by_cases hp : F = P
  · rw [hp,dual_whole h0,dual_empty,he]
  obtain ⟨J,_,a,ha⟩ := normalized ht h0
  obtain ⟨x,hx⟩ := relativeInterior_nonempty _ hf.1 hn
  have h := (row_data a ha hf hp hx).2.2
  unfold dualFace
  rw [he]
  exact Set.Subset.antisymm (fun z hz => h z hz.1 hz.2)
    (fun z hz => ⟨hf.2.subset hz, fun y hy => (real_inner_comm _ _).trans (hy.2 z hz)⟩)

private theorem point_iff (hn : F.Nonempty) :
    (∃ x : V, F = {x}) ↔ affineDim F = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    simp [affineDim,direction_affineSpan]
  · intro h
    obtain ⟨x,hx⟩ := hn
    refine ⟨x,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hx)⟩
    intro y hy
    have hd : affineDirection F = ⊥ := Submodule.finrank_eq_zero.mp h
    have hm : y - x ∈ affineDirection F :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F hy) (subset_affineSpan ℝ F hx)
    rw [hd,Submodule.mem_bot] at hm
    exact sub_eq_zero.mp hm

private theorem full_dim (h0 : (0 : V) ∈ interior P) : affineDim P = finrank ℝ V := by
  change finrank ℝ (affineDirection P) = _
  rw [ambient h0,finrank_top]

theorem face_duality : C02_07Spec.face_duality.{u} := by
  intro V _ _ _ _ P ht h0
  obtain ⟨hq,he⟩ := polarFacts ht h0
  have hqt := IsPolytope_diamondPolar ht h0
  refine ⟨⟨fun F hf => dual_isFace ht.1.convex hf, ?_, ?_⟩, ?_,
    dual_empty P, dual_whole h0, twice ht h0, ?_⟩
  · intro F hf G hg eq
    exact (twice ht h0 F hf).symm.trans
      ((congrArg (dualFace (diamondPolar P)) eq).trans (twice ht h0 G hg))
  · intro G hg
    have hs := dual_isFace hqt.1.convex (show IsFace (diamondPolar P) G from hg)
    have hi := twice hqt hq G hg
    rw [he] at hs hi
    exact ⟨_,hs,hi⟩
  · intro F G h y hy
    exact ⟨hy.1,fun z hz => hy.2 z (h hz)⟩
  · intro F hf hn hp
    obtain ⟨hd,hr⟩ := dimension ht h0 hf hn hp
    have hd' : dualFace P F ≠ diamondPolar P := by
      intro eq
      have hi := twice ht h0 F hf
      rw [eq,dual_whole hq] at hi
      exact hn.ne_empty hi.symm
    refine ⟨hd,hd',hr,?_,?_⟩
    · rw [point_iff hn]
      unfold IsFacet
      rw [full_dim hq]
      exact ⟨fun h => ⟨dual_isFace ht.1.convex hf,hd,hd',by omega⟩,
        fun ⟨_,_,_,h⟩ => by omega⟩
    · rw [point_iff hd]
      unfold IsFacet
      rw [full_dim h0]
      exact ⟨fun ⟨_,_,_,h⟩ => by omega,fun h => ⟨hf,hn,hp,by omega⟩⟩

end A056.Geometry

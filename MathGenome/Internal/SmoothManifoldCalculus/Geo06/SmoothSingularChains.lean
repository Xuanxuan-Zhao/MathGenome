import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothSingularChains
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedFaceOrientation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Comparison.AmbientSimplexStokes

noncomputable section

namespace Geo06.SmoothSingularChains

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.CornerData SmoothManifolds.CornerOrientationData
  SmoothManifolds.OrientationData SmoothManifolds.AmbientSimplexData
open Specs.Geo06.SmoothSingularChains Set Filter
open scoped ContDiff Topology

universe u v w

abbrev Simplex := @SmoothManifolds.SmoothSingularData.Simplex
abbrev faceAmbient := @SmoothManifolds.SmoothSingularData.faceAmbient
abbrev face := @SmoothManifolds.SmoothSingularData.face
abbrev vertex := @SmoothManifolds.SmoothSingularData.vertex
abbrev SimplexSmooth := @SmoothManifolds.SmoothSingularData.SimplexSmooth
abbrev SingularSimplex := @SmoothManifolds.SmoothSingularData.SingularSimplex
abbrev Chains := @SmoothManifolds.SmoothSingularData.Chains
abbrev generate := @SmoothManifolds.SmoothSingularData.generate
abbrev boundary := @SmoothManifolds.SmoothSingularData.boundary
abbrev boundaryZero := @SmoothManifolds.SmoothSingularData.boundaryZero
abbrev Cochains := @SmoothManifolds.SmoothSingularData.Cochains
abbrev coboundary := @SmoothManifolds.SmoothSingularData.coboundary
abbrev cocycles := @SmoothManifolds.SmoothSingularData.cocycles
abbrev previousCoboundary := @SmoothManifolds.SmoothSingularData.previousCoboundary
abbrev coboundaries := @SmoothManifolds.SmoothSingularData.coboundaries
abbrev Cohomology := @SmoothManifolds.SmoothSingularData.Cohomology
abbrev chainMap := @SmoothManifolds.SmoothSingularData.chainMap
abbrev cochainMap := @SmoothManifolds.SmoothSingularData.cochainMap

private theorem freeBarycentricSum {q : ℕ} (x : Euclidean q) :
    ∑ i, simplexBarycentric x i = 1 := by
  rw [Fin.sum_univ_succ]
  simp

theorem simplexModel : simplexModelType := by
  intro q
  refine ⟨SmoothManifolds.AmbientSimplexStokes.simplex_isCompact q, ?_⟩
  let toBarycentric : Simplex q →
      {b : Euclidean (q+1) // (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1} :=
    fun x => ⟨simplexBarycentric x.val,
      SmoothManifolds.CornerExamples.barycentric_nonneg.mp x.property,
      freeBarycentricSum x.val⟩
  let fromBarycentric := fun b : {b : Euclidean (q+1) // (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1} =>
    SmoothManifolds.SmoothSingularData.fromBarycentric b.val b.property.1 b.property.2
  refine ⟨{
    toFun := toBarycentric
    invFun := fromBarycentric
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun _ => rfl⟩
  · intro x
    apply Subtype.ext
    funext i
    rfl
  · intro b
    apply Subtype.ext
    exact SmoothManifolds.CornerExamples.barycentric_tail_of_sum b.val b.property.2
  · exact ((SmoothManifolds.CornerExamples.contDiff_barycentric q).continuous.comp
      continuous_subtype_val).subtype_mk _
  · exact (continuous_pi (fun i => (continuous_apply i.succ).comp
      continuous_subtype_val)).subtype_mk _

theorem simplexGeometry : simplexGeometryType :=
  SmoothManifolds.SmoothSingular.simplex_geometry

theorem zeroResolvedBoundary : zeroResolvedBoundaryType := by
  intro S
  exact (Geo06.ResolvedCornerBoundary.resolved_boundary_zero S.atlas).1

theorem orderedFaces : orderedFacesType :=
  SmoothManifolds.SmoothSingular.ordered_faces

theorem outwardFrame : outwardFrameType :=
  SmoothManifolds.AmbientSimplexStokes.face_outward

theorem faceDerivative : faceDerivativeType :=
  SmoothManifolds.AmbientSimplexStokes.face_derivative

theorem faceOrientation : faceOrientationType :=
  SmoothManifolds.AmbientSimplexStokes.face_orientation

theorem smoothClosure : smoothClosureType.{u,v} :=
  SmoothManifolds.SmoothSingular.smooth_closure

theorem complexIdentities : complexIdentitiesType.{u} :=
  SmoothManifolds.SmoothSingular.complex_identities

theorem naturality : naturalityType.{u,v,w} :=
  SmoothManifolds.SmoothSingular.naturality

theorem freeChains : freeChainsType.{u,v} :=
  SmoothManifolds.SmoothSingular.free_chains

private theorem face_omit_index {q : ℕ} (k : Fin (q+2)) (i : Fin (q+1)) :
    (k.succAbove i).succAbove (i.predAbove k) = k :=
  Fin.succAbove_succAbove_predAbove k i

theorem resolvedSimplex : resolvedSimplexType := by
  intro q S c o h ho
  obtain ⟨E, hbase, hgerm⟩ := SmoothManifolds.AmbientSimplexStokes.resolved_faces q S c h
  obtain ⟨T, b, hb, _⟩ := Geo06.ResolvedFaceOrientation.resolved_orientation o
  have hconstraint (k : Fin (q+2)) (i : Fin (q+1)) : i.val < (c k).1.val := by
    rw [h.constraints]
    exact i.isLt
  refine ⟨E, T, b, hb.1, fun j y => ⟨hbase j y, hgerm j y⟩, ?_⟩
  intro k i
  constructor
  · let p := vertex k
    have hp : p ∈ (c k).2.source := by
      rw [h.source]
      change 0 < simplexBarycentric (vertex k).val k
      simp
    have hp0 : ((c k).2 p).val i = 0 := by
      rw [h.apply k p hp]
      change simplexBarycentric (vertex k).val (k.succAbove i) = 0
      simp [Fin.succAbove_ne]
    obtain ⟨e, hes, hec⟩ := SmoothManifolds.Corners.exists_resolvedFaceChart
      S (c k) (h.mem_atlas k) i (hconstraint k i) ⟨p,hp,hp0⟩
    refine ⟨⟨_,e⟩, ?_, rfl, hes, hec⟩
    have hmem : (⟨_,e⟩ : CornerChart q (ResolvedFaceSpace S)) ∈ T.atlas := by
      rw [hb.1.1]
      exact SmoothManifolds.Corners.cornerAtlas_subset_maximalExtension
        (SmoothManifolds.Corners.resolved_face_atlas S)
        ⟨c k, h.mem_atlas k, i, hconstraint k i, rfl, hes, hec⟩
    exact hmem
  · intro j l e he hcount hsource hcoords y
    let z : ResolvedFaceSpace S := E (j,y)
    have hzbase : z.1 = face j y := hbase j y
    have hpositive : z.1 ∈ (c k).2.source ↔ 0 < simplexBarycentric y.val l := by
      rw [h.source, hzbase]
      change 0 < simplexBarycentric (face j y).val k ↔ _
      rw [SmoothManifolds.SmoothSingular.face_barycentric]
      rw [← face_omit_index k i]
      change 0 < (j.insertNth 0 (simplexBarycentric y.val) : Euclidean (q+2))
        (j.succAbove l) ↔ _
      rw [Fin.insertNth_apply_succAbove]
    have hzface (hp : z.1 ∈ (c k).2.source) : ((c k).2 z.1).val i = 0 := by
      rw [h.apply k z.1 hp, hzbase]
      simp [simplexOmitBarycentric, Fin.removeNth, j]
    refine ⟨?_, ?_⟩
    · constructor
      · intro hy
        exact hpositive.mp (show z.1 ∈ (c k).2.source from (hsource ▸ hy).2.1)
      · intro hy
        have hp := hpositive.mpr hy
        rw [hsource]
        exact ⟨mem_univ _, hp, hzface hp,
          (hgerm j y).trans
            (SmoothManifolds.AmbientSimplexStokes.chart_germ_eq h k z.1 hp i).symm⟩
    · intro hy
      have hp : z.1 ∈ (c k).2.source := (hsource ▸ hy).2.1
      constructor
      · change (e.2 z).val = simplexOmitBarycentric l y.val
        rw [hcoords z hy, h.apply k z.1 hp, hzbase]
        change i.removeNth (k.removeNth (simplexBarycentric (face j y).val)) =
          l.removeNth (simplexBarycentric y.val)
        rw [Fin.removeNth_removeNth_eq_swap, SmoothManifolds.SmoothSingular.face_barycentric]
        change l.removeNth (j.removeNth (j.insertNth 0 (simplexBarycentric y.val) : Euclidean (q+2))) = _
        rw [Fin.removeNth_insertNth]
      · calc
          _ = faceSign (signValue (o.sign (c k) (h.mem_atlas k) ⟨z.1,hp⟩)) i :=
            hb.1.2 (c k) (h.mem_atlas k) i (hconstraint k i) e he hcount hsource hcoords z hy hp
          _ = _ := by
            rw [ho k ⟨z.1,hp⟩]
            exact SmoothManifolds.AmbientSimplexStokes.face_chart_sign k i


private theorem orthantContDiffOn_iff {q n : ℕ} {k : Fin (q+1)}
    {D : Set (Orthant q k)} (hD : IsOpen D) (g : Orthant q k → Euclidean n) :
    OrthantContDiffOn (⊤ : ℕ∞) D (fun x => g x.val) ↔
      ∀ x ∈ D, LocalCoordinateExtension (⊤ : ℕ∞) Subtype.val g x := by
  constructor
  · intro h x hx
    obtain ⟨U, hU, hxU, G, hG, heq⟩ := h ⟨x,hx⟩
    refine ⟨U, hU, hxU, G, hG, ?_⟩
    filter_upwards [hD.mem_nhds hx,
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)] with y hy hyU
    exact heq ⟨y,hy⟩ hyU
  · intro h x
    obtain ⟨U, hU, hxU, G, hG, heq⟩ := h x.val x.property
    obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp heq
    obtain ⟨W, hWopen, rfl⟩ := isOpen_induced_iff.mp hVopen
    exact ⟨U ∩ W, hU.inter hWopen, ⟨hxU,hxV⟩, G, hG.mono inter_subset_left,
      fun y hy => hVsub hy.2⟩

private theorem simplexChartCover {q : ℕ} {C : CornerManifold q (Simplex q)}
    {c : Fin (q+1) → CornerChart q (Simplex q)}
    (h : IsSimplexChartFamily C c) (x : Simplex q) : ∃ k, x ∈ (c k).2.source := by
  obtain ⟨k,hk⟩ := SmoothManifolds.CornerExamples.simplexCornerChart_cover x
  refine ⟨k, ?_⟩
  rw [h.source]
  rw [SmoothManifolds.CornerExamples.simplexCornerChart_source] at hk
  exact hk

set_option maxHeartbeats 600000 in
theorem activeDifferentials : activeDifferentialsType := by
  classical
  intro q x
  obtain ⟨k,hk⟩ := SmoothManifolds.CornerExamples.simplexCornerChart_cover x
  rw [SmoothManifolds.CornerExamples.simplexCornerChart_source] at hk
  have hkpos : 0 < simplexBarycentric x.val k := hk
  let A := SmoothManifolds.CornerExamples.omitBarycentricAffineEquiv k
  let d := fun i : Fin (q+1) =>
    (fderiv ℝ (fun y : Euclidean q => simplexBarycentric y i) x.val).toLinearMap
  have hfull : LinearIndependent ℝ (fun i : Fin q => d (k.succAbove i)) := by
    have heval (i j : Fin q) : d (k.succAbove i) (A.linear.symm (Pi.single j 1)) =
        (Pi.single j (1 : ℝ) : Euclidean q) i := by
      let proj : Euclidean q →L[ℝ] ℝ := ContinuousLinearMap.proj i
      let coordinates := SmoothManifolds.AmbientSimplexStokes.omitAffine k
      have hd : fderiv ℝ (fun y : Euclidean q => simplexBarycentric y (k.succAbove i)) x.val =
          proj.comp coordinates.contLinear := by
        change fderiv ℝ (proj ∘ coordinates) x.val = _
        exact (proj.hasFDerivAt.comp x.val coordinates.hasFDerivAt).fderiv
      unfold d
      rw [hd]
      change A.linear (A.linear.symm (Pi.single j 1)) i = _
      rw [LinearEquiv.apply_symm_apply]
    refine Fintype.linearIndependent_iff.mpr (fun a ha j => ?_)
    have hj := congrArg (fun f : Euclidean q →ₗ[ℝ] ℝ =>
      f (A.linear.symm (Pi.single j 1))) ha
    simpa [LinearMap.sum_apply, heval, Pi.single_apply, eq_comm (a := j)] using hj
  let e := finSuccAboveEquiv k
  let ι : {i : Fin (q+1) // simplexBarycentric x.val i = 0} → {i : Fin (q+1) // i ≠ k} :=
    fun i => ⟨i.val, fun h => hkpos.ne' (h ▸ i.property)⟩
  have hι : Function.Injective ι := fun _ _ h =>
    Subtype.ext (congrArg (fun j : {j : Fin (q+1) // j ≠ k} => j.val) h)
  have heq : (fun i : Fin q => d (k.succAbove i)) ∘ (e.symm ∘ ι) =
      (fun i => d i.val) := by
    funext i
    exact congrArg (fun j : {j : Fin (q+1) // j ≠ k} => d j.val) (e.apply_symm_apply (ι i))
  change LinearIndependent ℝ (fun i : {i : Fin (q+1) // simplexBarycentric x.val i = 0} =>
    d i.val)
  exact heq ▸ hfull.comp (e.symm ∘ ι) (e.symm.injective.comp hι)

/-- A general maximal-atlas chart inherits its inverse extension by factoring
through an affine barycentric chart around the given point. -/
private theorem inverseCoordinates {q : ℕ} {C : CornerManifold q (Simplex q)}
    {c : Fin (q+1) → CornerChart q (Simplex q)} (h : IsSimplexChartFamily C c)
    (a : CornerChart q (Simplex q)) (ha : a ∈ C.atlas)
    (x : Orthant q a.1) (hx : x ∈ a.2.target) :
    LocalCoordinateExtension (⊤ : ℕ∞) Subtype.val (fun y => (a.2.symm y).val) x := by
  obtain ⟨k,hk⟩ := simplexChartCover h (a.2.symm x)
  let e := a.2.symm.trans (c k).2
  have he : x ∈ e.source := ⟨hx,hk⟩
  have htrans : OrthantContDiffOn (⊤ : ℕ∞) e.source
      (fun y => (e y.val).val) := (C.maximal.1.2 a ha (c k) (h.mem_atlas k)).1
  obtain ⟨U,hU,hxU,F,hF,hEq⟩ :=
    (orthantContDiffOn_iff e.open_source (fun y => (e y).val)).mp htrans x he
  refine ⟨U,hU,hxU,simplexRestoreBarycentric k ∘ F,
    (SmoothManifolds.CornerExamples.contDiff_restoreBarycentric k).comp_contDiffOn hF, ?_⟩
  filter_upwards [hEq, e.open_source.mem_nhds he] with y hy hyE
  change simplexRestoreBarycentric k (F y.val) = (a.2.symm y).val
  rw [hy]
  change simplexRestoreBarycentric k (((c k).2 (a.2.symm y)).val) = _
  rw [h.apply k (a.2.symm y) hyE.2, SmoothManifolds.CornerExamples.restore_omit]

theorem chartSmooth_iff : chartSmooth_iffType.{u} := by
  intro n q a M _ C c hc S f
  constructor
  · rintro ⟨hf, h⟩
    refine ⟨hf, ?_⟩
    intro e he d hd
    let D := {x | x ∈ e.2.target ∧ f (e.2.symm x) ∈ d.source}
    have hD : IsOpen D :=
      (hf.comp_continuousOn e.2.symm.continuousOn).isOpen_inter_preimage
        e.2.open_target d.open_source
    apply (orthantContDiffOn_iff hD (fun x => (d (f (e.2.symm x))).val)).mpr
    intro x hx
    have hpost := SmoothManifolds.LocalCoordinateExtension.precomp
      (h (e.2.symm x) d hd hx.2) (e.2.continuousAt_symm hx.1) rfl
    exact SmoothManifolds.LocalCoordinateExtension.comp hpost
      (inverseCoordinates hc e he x hx.1)
  · rintro ⟨hf, h⟩
    refine ⟨hf, ?_⟩
    intro x d hd hx
    obtain ⟨k,hk⟩ := simplexChartCover hc x
    let e := c k
    let D := {y | y ∈ e.2.target ∧ f (e.2.symm y) ∈ d.source}
    have hD : IsOpen D :=
      (hf.comp_continuousOn e.2.symm.continuousOn).isOpen_inter_preimage
        e.2.open_target d.open_source
    have hxD : e.2 x ∈ D := ⟨e.2.map_source hk, by
      rwa [e.2.left_inv hk]⟩
    have hlocal := (orthantContDiffOn_iff hD (fun y => (d (f (e.2.symm y))).val)).mp
      (h e (hc.mem_atlas k) d hd) (e.2 x) hxD
    have hpost := SmoothManifolds.LocalCoordinateExtension.precomp hlocal
      (e.2.continuousAt hk) rfl
    have hpre : LocalCoordinateExtension (⊤ : ℕ∞) Subtype.val
        (fun y => (e.2 y).val) x := by
      refine ⟨univ, isOpen_univ, mem_univ _, simplexOmitBarycentric k,
        (SmoothManifolds.CornerExamples.contDiff_omitBarycentric k).contDiffOn, ?_⟩
      filter_upwards [e.2.open_source.mem_nhds hk] with y hy
      exact (hc.apply k y hy).symm
    apply SmoothManifolds.LocalCoordinateExtension.congr
      (SmoothManifolds.LocalCoordinateExtension.comp hpost hpre)
    filter_upwards [e.2.open_source.mem_nhds hk] with y hy
    change (d (f (e.2.symm (e.2 y)))).val = (d (f y)).val
    rw [e.2.left_inv hy]

end Geo06.SmoothSingularChains

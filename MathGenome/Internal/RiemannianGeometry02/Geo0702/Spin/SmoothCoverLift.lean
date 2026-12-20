import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SmoothCoverLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverLift
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace Geo0702.Spin.SmoothCoverLift

open Set Function
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.CoverLift
open _root_.SmoothManifolds (ModelKind differential_product)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.LieBracketData

open private smooth_of_local_inverse restrictChart restrictChart_laws multiplyCoordinates
  multiplyCoordinates_laws markOffset continuous_offset mark_formula smooth_restrictedChart
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverLift
open private smoothComp open_incl_smooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.MarkedLift
open private coords coords_apply smooth_coords smooth_of_restrictions smooth_pair
  point_coord coord_point point_transition inducedCocycle induced_transition inducedCocycle_smooth
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

universe u

variable {G H Y P Q R : Type u} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  {κ : G →* H} {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {Pₛ : SmoothPrincipalBundle S LH HH P}

abbrev forget := @Specs.Geo0702.Spin.SmoothCoverLift.forget

theorem markedIsoSmooth :
    Specs.Geo0702.Spin.SmoothCoverLift.MarkedIsoSmooth.{u} := by
  intro G H Y P Q R _ _ _ _ _ _ _ _ κ n d r a S LG LH GG HH Pₛ hk L D e
  have hL := CoverLift.smoothLocalInverse L hk
  have hD := CoverLift.smoothLocalInverse D hk
  exact ⟨smooth_of_local_inverse hD e.toHomeomorph.continuous L.smooth_mark e.preserves_mark,
    smooth_of_local_inverse hL e.toHomeomorph.symm.continuous D.smooth_mark
      (Geo0702.MarkedIso.symm e).preserves_mark⟩

section AdaptedCharts

variable {P₀ : PrincipalBundle H Y P} (L : MarkedLift κ P₀ Q)

private def chartOfCoordinates {K E : Type u} [Group K] [TopologicalSpace K]
    [TopologicalSpace E] (B : PrincipalBundle K Y E) {U : Set Y} (hU : IsOpen U)
    (e : (B.proj ⁻¹' U) ≃ₜ U × K) (he : CoordinateLaws B U e) :
    PrincipalChart B.proj B.action where
  baseSet := U
  isOpen_baseSet := hU
  trivialization := e
  over_base := he.1
  equivariant p g _ := he.2 p g

private structure AdaptedChart (y : Y) where
  U : Set Y
  isOpen : IsOpen U
  mem : y ∈ U
  target : PrincipalChart P₀.proj P₀.action
  target_mem : target ∈ P₀.charts
  subset : U ⊆ target.baseSet
  sourceCoords : (L.bundle.proj ⁻¹' U) ≃ₜ U × G
  sourceLaws : CoordinateLaws L.bundle U sourceCoords
  aligned : ∀ q, restrictChart target subset (markInCoordinates L U q) =
    ((sourceCoords q).1, κ (sourceCoords q).2)

private theorem exists_adaptedChart (hk : SmoothLocalInverse LG LH κ)
    (hsurj : Surjective κ) (y : Y) : Nonempty (AdaptedChart L y) := by
  let := L.bundle.group_topology
  obtain ⟨c, _, hc⟩ := L.bundle.covers y
  obtain ⟨b, hb, hyb⟩ := P₀.covers y
  let U := c.baseSet ∩ b.baseSet
  let hU := c.isOpen_baseSet.inter b.isOpen_baseSet
  let e := restrictChart c (U := U) inter_subset_left
  let f := restrictChart b (U := U) inter_subset_right
  let offset := markOffset L e f
  obtain ⟨g, hg⟩ := hsurj (offset ⟨y, hc, hyb⟩)
  obtain ⟨j, hj, hjκ, _⟩ := hk g
  let V := Subtype.val '' (offset ⁻¹' j.target)
  have hV : IsOpen V := hU.isOpenEmbedding_subtypeVal.isOpenMap _
    (j.open_target.preimage (continuous_offset L e f))
  have hVU : V ⊆ U := fun _ ⟨z, _, hz⟩ => hz ▸ z.property
  have hyV : y ∈ V := by
    refine ⟨⟨y, hc, hyb⟩, ?_, rfl⟩
    change offset ⟨y, hc, hyb⟩ ∈ j.target
    rw [← hg, ← hjκ hj]
    exact j.map_source hj
  let k (x : V) := j.symm (offset (inclusion hVU x))
  have hkcont : Continuous k := j.continuousOn_symm.comp_continuous
    ((continuous_offset L e f).comp (continuous_subtype_val.subtype_mk _)) (by
      rintro ⟨x, z, hz, rfl⟩
      exact hz)
  have hκ (x : V) : κ (k x) = offset (inclusion hVU x) := by
    have hx : offset (inclusion hVU x) ∈ j.target := by
      rcases x with ⟨x, z, hz, rfl⟩
      exact hz
    exact (hjκ (j.map_target hx)).symm.trans (j.right_inv hx)
  let hVc : V ⊆ c.baseSet := hVU.trans inter_subset_left
  let hVb : V ⊆ b.baseSet := hVU.trans inter_subset_right
  let eV := restrictChart c hVc
  let fV := restrictChart b hVb
  let e' := eV.trans (multiplyCoordinates k hkcont)
  refine ⟨⟨V, hV, hyV, b, hb, hVb, e',
    multiplyCoordinates_laws eV (restrictChart_laws c hVc) k hkcont, ?_⟩⟩
  intro q
  have ho : markOffset L eV fV (eV q).1 = offset (inclusion hVU (eV q).1) := rfl
  rw [mark_formula L eV fV (restrictChart_laws c hVc) (restrictChart_laws b hVb)]
  change ((eV q).1, markOffset L eV fV (eV q).1 * κ (eV q).2) =
    ((eV q).1, κ (k (eV q).1 * (eV q).2))
  rw [map_mul, hκ, ho]

private def AdaptedChart.targetChart {y : Y} (C : AdaptedChart L y) :
    PrincipalChart P₀.proj P₀.action :=
  chartOfCoordinates P₀ C.isOpen (restrictChart C.target C.subset)
    (restrictChart_laws C.target C.subset)

private def AdaptedChart.sourceChart {y : Y} (C : AdaptedChart L y) :
    PrincipalChart L.bundle.proj L.bundle.action :=
  chartOfCoordinates L.bundle C.isOpen C.sourceCoords C.sourceLaws

private def adaptedCover (C : ∀ y, AdaptedChart L y) : Cover Y Y :=
  ⟨fun y => (C y).U, fun y => (C y).isOpen, fun y => ⟨y, (C y).mem⟩⟩

end AdaptedCharts

open private coord_congr from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

private def adaptedTarget (L : MarkedLift κ Pₛ.toPrincipalBundle Q)
    (C : ∀ y, AdaptedChart L y) : SmoothPrincipalBundle S LH HH P where
  toPrincipalBundle := withCharts Pₛ.toPrincipalBundle (adaptedCover L C)
    (fun y => (C y).targetChart L) (fun _ => rfl)
  totalManifold := Pₛ.totalManifold
  smooth_proj := Pₛ.smooth_proj
  actionProduct := Pₛ.actionProduct
  smooth_action := Pₛ.smooth_action
  smooth_charts := by
    rintro c ⟨y, rfl⟩
    exact smooth_restrictedChart Pₛ (C y).target (C y).target_mem _ (C y).isOpen (C y).subset

private theorem aligned_points (L : MarkedLift κ Pₛ.toPrincipalBundle Q)
    (C : ∀ y, AdaptedChart L y) :
    let A := prescribedCharts L.bundle (adaptedCover L C) (fun y => (C y).sourceChart L)
      (fun _ => rfl)
    let F := prescribedCharts Pₛ.toPrincipalBundle (adaptedCover L C)
      (fun y => (C y).targetChart L) (fun _ => rfl)
    ∀ i x g, L.mark (A.point i x g) = F.point i x (κ g) := by
  intro A F i x g
  let q := (C i).sourceCoords.symm (x, g)
  have h := (C i).aligned q
  rw [(C i).sourceCoords.apply_symm_apply] at h
  have he := (restrictChart (C i).target (C i).subset).symm_apply_eq.mpr h.symm
  exact (congrArg Subtype.val he).symm

private theorem map_transitions
    {I : Type u} {U : Cover I Y} {B : PrincipalBundle G Y Q} {E : PrincipalBundle H Y P}
    (A : Charts U B) (F : Charts U E) (C : Cocycle U G) (D : Cocycle U H)
    (hC : A.Realizes C) (hD : F.Realizes D)
    (f : Q → P) (hf : ∀ i x g, f (A.point i x g) = F.point i x (κ g)) :
    ∀ i j x, κ (C.g i j x) = D.g i j x := by
  intro i j x
  rcases x with ⟨x, hi, hj⟩
  have h₁ := congrArg f (point_transition A C hC i j x hi hj 1)
  simp only [hf, map_one, mul_one] at h₁
  have h₂ := point_transition F D hD i j x hi hj 1
  rw [mul_one] at h₂
  exact (coord_point F i ⟨x, hi⟩ _).symm.trans
    ((coord_congr F i (h₁.symm.trans h₂)
      (by rw [F.proj_point]; exact hi) (by rw [F.proj_point]; exact hi)).trans
        (coord_point F i ⟨x, hi⟩ _))

private theorem smooth_aligned_map
    {I : Type u} {U : Cover I Y}
    {B : SmoothPrincipalBundle S LG GG Q} {E : SmoothPrincipalBundle S LH HH P}
    (A : Charts U B.toPrincipalBundle) (F : Charts U E.toPrincipalBundle)
    (hκ : IsSmoothMap LG LH κ) (f : Q → P)
    (hf : ∀ i x g, f (A.point i x g) = F.point i x (κ g)) :
    IsSmoothMap B.totalManifold E.totalManifold f := by
  let V i := B.proj ⁻¹' U.U i
  let hV i : IsOpen (V i) := (U.isOpen_U i).preimage B.continuous_proj
  apply smooth_of_restrictions V hV (fun p => U.covers (B.proj p))
  intro i
  obtain ⟨Z, hZ, _⟩ := smooth_coords B A i
  obtain ⟨W, _, hW⟩ := smooth_coords E F i
  have hproj := differential_product _ _ Z.coordinates Z.manifold Z.atlas_eq
  have hpair := smooth_pair W _ _ hproj.1 (smoothComp hproj.2.1 hκ)
  have hloc := smoothComp hZ (smoothComp hpair (smoothComp hW
    (open_incl_smooth E.totalManifold _ ((U.isOpen_U i).preimage E.continuous_proj))))
  convert hloc using 1
  funext p
  simp only [Function.comp_apply, coords_apply A i]
  exact (congrArg f (point_coord A i p.val p.property)).symm.trans (hf i _ _)

theorem smoothModel :
    Specs.Geo0702.Spin.SmoothCoverLift.SmoothModel.{u} := by
  intro G H Y P Q _ _ _ _ _ _ _ κ n d r a S LG LH GG HH Pₛ hκ hk hcover L
  have hκsurj : Surjective κ := by
    intro h
    let g := (hcover h).fiberHomeomorph 0
    exact ⟨g.val, g.property⟩
  let C (y : Y) := Classical.choice (exists_adaptedChart L hk hκsurj y)
  let U := adaptedCover L C
  let A := prescribedCharts L.bundle U (fun y => (C y).sourceChart L) (fun _ => rfl)
  let E := adaptedTarget L C
  let F : Charts U E.toPrincipalBundle :=
    prescribedCharts Pₛ.toPrincipalBundle U (fun y => (C y).targetChart L) (fun _ => rfl)
  have hpoint : ∀ i x g, L.mark (A.point i x g) = F.point i x (κ g) :=
    aligned_points L C
  let cg := inducedCocycle A
  let ch := inducedCocycle F
  have hg : A.Realizes cg := induced_transition A
  have hh : F.Realizes ch := induced_transition F
  have hc : cg.IsSmooth S LG := by
    intro i j
    exact smooth_of_local_inverse hk (cg.continuous_g i j) (inducedCocycle_smooth E F i j)
      (map_transitions A F cg ch hg hh L.mark hpoint i j)
  obtain ⟨T, t, B, A', hA'⟩ := Geo0702.PrincipalGluing.smoothGluing GG cg hc
  let := t
  obtain ⟨φ, hφ⟩ := (Geo0702.PrincipalGluing.changeOfSections
    A' A cg cg hA' hg (fun _ _ => 1)).mp
      ⟨fun _ => continuous_const, fun _ _ _ => by simp⟩
  let f := L.mark ∘ φ.toHomeomorph
  have hf : ∀ i x g, f (A'.point i x g) = F.point i x (κ g) := by
    intro i x g
    dsimp [f]
    rw [hφ, one_mul, hpoint]
  let D : SmoothMarkedLift κ Pₛ LG GG T :=
    ⟨B, hκ, f, L.continuous_mark.comp φ.toHomeomorph.continuous,
      smooth_aligned_map A' F hκ f hf,
      fun p => (L.over_base _).trans (φ.over_base p),
      fun p g => by
        dsimp [f]
        rw [φ.equivariant]
        exact L.equivariant (φ.toHomeomorph p) g⟩
  refine ⟨T, t, D, ⟨Geo0702.MarkedIso.symm ?_⟩⟩
  exact ⟨⟨φ.toHomeomorph, φ.over_base, φ.equivariant⟩, fun _ => rfl⟩

theorem forgetBijective :
    Specs.Geo0702.Spin.SmoothCoverLift.ForgetBijective.{u} := by
  intro G H Y P _ _ _ _ _ _ κ n d r a S LG LH GG HH Pₛ hκ hk hcover
  constructor
  · intro x y
    refine Quot.inductionOn x (fun X => Quot.inductionOn y (fun Y => ?_))
    intro he
    change Geo0702.LiftObject.isoClass (Specs.Geo0702.Spin.SmoothCoverLift.forgetObject X) =
      Geo0702.LiftObject.isoClass (Specs.Geo0702.Spin.SmoothCoverLift.forgetObject Y) at he
    change Geo0702.SmoothLiftObject.isoClass X = Geo0702.SmoothLiftObject.isoClass Y
    obtain ⟨e⟩ := (Geo0702.LiftObject.isoClass_eq_iff _ _).mp he
    let := X.topology
    let := Y.topology
    obtain ⟨hf, hi⟩ := markedIsoSmooth hk X.lift Y.lift e
    exact (Geo0702.SmoothLiftObject.isoClass_eq_iff _ _).mpr ⟨⟨e, hf, hi⟩⟩
  · intro x
    refine Quot.inductionOn x ?_
    intro X
    let := X.topology
    obtain ⟨T, t, D, ⟨e⟩⟩ := smoothModel hκ hk hcover X.lift
    let Y : SmoothLiftObject κ Pₛ LG GG := ⟨T, t, D⟩
    refine ⟨Geo0702.SmoothLiftObject.isoClass Y, ?_⟩
    change Geo0702.LiftObject.isoClass (Specs.Geo0702.Spin.SmoothCoverLift.forgetObject Y) = Geo0702.LiftObject.isoClass X
    apply (Geo0702.LiftObject.isoClass_eq_iff _ _).mpr
    let := t
    change Nonempty (MarkedIso D.toMarkedLift X.lift)
    exact ⟨Geo0702.MarkedIso.symm e⟩

end Geo0702.Spin.SmoothCoverLift

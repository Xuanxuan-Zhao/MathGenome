import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCGroup
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
noncomputable section

namespace Geo0702.Spin.SpinCLift

open Specs.Geo0702.Spin.SpinCLift Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.PrincipalGluing Specs.Geo0702.Spin.Lines
open _root_.SmoothManifolds (ModelKind manifoldContDiff_comp)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.LieBracketData _root_.SmoothManifolds.BundleData
open Set
open scoped Topology Manifold ContDiff
open _root_.SmoothManifolds.ModelData

universe u v

abbrev FrameIdentification := Specs.Geo0702.Spin.SpinCLift.FrameIdentification
abbrev frameProjection := @Specs.Geo0702.Spin.SpinCLift.frameProjection
abbrev determinantCharacter := Specs.Geo0702.Spin.SpinCLift.determinantCharacter
abbrev jointProjection := @Specs.Geo0702.Spin.SpinCLift.jointProjection
abbrev DeterminantPresentation := @Specs.Geo0702.Spin.SpinCLift.DeterminantPresentation
abbrev Structure := @Specs.Geo0702.Spin.SpinCLift.Structure
abbrev SmoothStructure := @Specs.Geo0702.Spin.SpinCLift.SmoothStructure
abbrev UnitaryIso := @Specs.Geo0702.Spin.SpinCLift.UnitaryIso
abbrev SmoothUnitaryIso := @Specs.Geo0702.Spin.SpinCLift.SmoothUnitaryIso
abbrev PrescribedDeterminant := @Specs.Geo0702.Spin.SpinCLift.PrescribedDeterminant
abbrev SmoothPrescribedDeterminant := @Specs.Geo0702.Spin.SpinCLift.SmoothPrescribedDeterminant
abbrev JointTarget := @Specs.Geo0702.Spin.SpinCLift.JointTarget
abbrev UnitFrameBundle := @Specs.Geo0702.Spin.SpinCLift.UnitFrameBundle
abbrev SmoothUnitFrameBundle := @Specs.Geo0702.Spin.SpinCLift.SmoothUnitFrameBundle

open private continuous_matrixJoint from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCGroup

theorem continuous_jointProjection {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n) :
    Continuous (jointProjection.{u} hn e) := by
  let h := (continuous_matrixJoint hn e.property).comp Homeomorph.ulift.continuous
  exact (Homeomorph.ulift.symm.continuous.comp (continuous_fst.comp h)).prodMk
    (Homeomorph.ulift.symm.continuous.comp (continuous_snd.comp h))

theorem jointProjection_onRepresentatives : JointProjectionOnRepresentatives.{u} := by
  intro n hn e s z
  obtain ⟨hf, hd⟩ := Geo0702.Spin.SpinCGroup.representativeFormulas n hn s z
  exact Prod.ext (congrArg (fun x => ULift.up (e.val x)) hf) (congrArg ULift.up hd)

open private totalTransition from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines

private theorem continuous_det (n : ℕ) :
    Continuous (determinantCharacter.{u} n) := by
  have h : Continuous (SpinCSpec.determinant n) := by
    apply (QuotientGroup.isQuotientMap_mk (SpinCSpec.diagonal n)).continuous_iff.mpr
    change Continuous (fun p : SpinCSpec.Product n => p.2 ^ 2)
    exact continuous_snd.pow 2
  exact Homeomorph.ulift.symm.continuous.comp (h.comp Homeomorph.ulift.continuous)

def determinantLine : DeterminantLineType.{u} := by
  intro n Y Q _ _ B
  let T := (Geo0702.Spin.Lines.presentPrincipal B).val
  have hT := (Geo0702.Spin.Lines.presentPrincipal B).property
  let χ := (MulEquiv.ulift.toMonoidHom : UnitGroup.{u} →* Circle).comp
    (determinantCharacter n)
  have hχ : Continuous χ := Homeomorph.ulift.continuous.comp (continuous_det n)
  refine ⟨{
    baseSet := T.baseSet
    isOpen_baseSet := T.isOpen_baseSet
    covers := T.covers
    g := fun i j x => χ (T.g i j x)
    continuousOn_g := fun i j => hχ.comp_continuousOn (T.continuousOn_g i j)
    self := fun i x hx => by rw [T.self i x hx, map_one]
    comp := fun i j k x hi hj hk => by rw [← map_mul, T.comp i j k x hi hj hk]
  }, hT.1, ?_, ?_⟩
  · intro i j x hi hj
    exact congrArg χ (hT.2 i j x hi hj)
  · intro i j x hx
    classical
    change χ (totalTransition B i.val j.val x) = 1
    rw [totalTransition, dite_eq_right hx, map_one]

private theorem chart_mem_of_maximalExtension {k : ℕ} {X : Type u} [TopologicalSpace X]
    (M : SmoothManifold k .euclidean X) {T : Set (ModelChart k .euclidean X)}
    (hT : M.smoothStructure.val = maximalExtension (⊤ : ℕ∞) T) :
    T ⊆ M.smoothStructure.val := by
  intro c hc
  have hmax := M.smoothStructure.property
  have heq := hmax.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hmax.1)
    (SmoothManifolds.subset_maximalExtension hmax.1)
  rw [← heq]
  intro d hd
  apply And.symm
  have hd' : d ∈ maximalExtension (⊤ : ℕ∞) T := hT ▸ hd
  exact hd' c hc

/-- The Mathlib smooth determinant character on the standard Spin-c atlas
also has the intrinsic smoothness used by principal bundle charts. -/
theorem smooth_determinantCharacter {n : ℕ}
    [ChartedSpace (SpinCSpec.Coord n) (SpinCSpec.SpinC n)]
    [IsManifold (SpinCSpec.Model n) ∞ (SpinCSpec.SpinC n)]
    (LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n))
    (LU : SmoothManifold 1 .euclidean UnitGroup.{u})
    (hG : LG.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (transportAtlas Homeomorph.ulift.symm (SpinCSpec.standardAtlas n)))
    (hU : LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas)
    (h : ContMDiff (SpinCSpec.Model n) (𝓡 1) ∞ (SpinCSpec.determinant n)) :
    IsSmoothMap LG LU (determinantCharacter n) := by
  let f := SpinCSpec.determinant n
  let A := transportAtlas (Homeomorph.ulift.symm : SpinCSpec.SpinC n ≃ₜ SpinCGroup.{u} n)
    (SpinCSpec.standardAtlas n)
  intro x
  let e := chartAt (SpinCSpec.Coord n) x.down
  let d := chartAt (EuclideanSpace ℝ (Fin 1)) (f x.down)
  let E := (Homeomorph.ulift : SpinCGroup.{u} n ≃ₜ SpinCSpec.SpinC n).toOpenPartialHomeomorph.trans
    (e.trans (SpinCSpec.standardCoordinates n).toOpenPartialHomeomorph)
  let D := (Homeomorph.ulift : UnitGroup.{u} ≃ₜ Circle).toOpenPartialHomeomorph.trans
    (d.trans Specs.Geo0702.Spin.UnitCircle.coordinates.toOpenPartialHomeomorph)
  have he : x.down ∈ e.source := mem_chart_source _ _
  have hd : f x.down ∈ d.source := mem_chart_source _ _
  have hE : E ∈ A :=
    ⟨_, ⟨e, chart_mem_atlas _ _, rfl⟩, rfl⟩
  have hD : D ∈ circleFrameAtlas :=
    ⟨_, ⟨d, chart_mem_atlas _ _, rfl⟩, rfl⟩
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    LG.smoothStructure.property.1 LU.smoothStructure.property.1 _ x).mpr
  refine ⟨(continuous_det n).continuousAt, E, chart_mem_of_maximalExtension LG hG hE,
    D, chart_mem_of_maximalExtension LU hU hD, ⟨mem_univ _, he, mem_univ _⟩,
    ⟨mem_univ _, hd, mem_univ _⟩, ?_⟩
  let Z : Set (Euclidean (SpinCoverSpec.MatrixGroup.dim n) × EuclideanSpace ℝ (Fin 1)) :=
    e.target ∩ e.symm ⁻¹' (f ⁻¹' d.source)
  have hZ : IsOpen Z := e.continuousOn_invFun.isOpen_inter_preimage e.open_target
      (d.open_source.preimage h.continuous)
  have hxZ : e x.down ∈ Z := ⟨e.mapsTo he, by
    change f (e.symm (e x.down)) ∈ d.source
    rwa [e.left_inv he]⟩
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Euclidean (SpinCoverSpec.MatrixGroup.dim n) × EuclideanSpace ℝ (Fin 1) =>
        d (f (e.symm z))) Z := by
    let V := e.source ∩ f ⁻¹' d.source
    have hs : V ⊆ e.source := inter_subset_left
    have hmaps : MapsTo f V d.source := fun _ hx => hx.2
    have hh := (contMDiffOn_iff_of_mem_maximalAtlas'
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x.down))
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (f x.down))) hs hmaps).mp
      h.contMDiffOn
    rw [show Z = e '' V from (e.image_source_inter_eq' _).symm]
    exact hh
  let C := SpinCSpec.linearCoordinates n
  let C' := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)
  refine ⟨C.symm ⁻¹' Z, hZ.preimage C.symm.continuous, ?_,
    C' ∘ d ∘ f ∘ e.symm ∘ C.symm, ?_, ?_⟩
  · change C.symm (C (e x.down)) ∈ Z
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hxZ
  · exact C'.contDiff.comp_contDiffOn
      (hdiff.comp C.symm.contDiff.contDiffOn (fun _ hz => hz))
  · filter_upwards [Homeomorph.ulift.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds he)] with y hy
    change (C' (d (f (e.symm (C.symm (C (e y.down))))))) = C' (d (f y.down))
    change y.down ∈ e.source at hy
    rw [C.symm_apply_apply, e.left_inv hy]

/-- The accepted smooth joint covering supplies the determinant character
in the intrinsic, universe-lifted group atlases. -/
theorem exists_smoothDeterminantCharacter {n : ℕ} (hn : 2 ≤ n)
    (e : FrameIdentification n)
    (K : SpinCoverSpec.MatrixGroup.CayleyGroupAtlas n
      (Matrix.specialOrthogonalGroup (Fin n) ℝ)) :
    ∃ (LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n))
      (LU : SmoothManifold 1 .euclidean UnitGroup.{u}),
      LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas ∧
      IsSmoothMap LG LU (determinantCharacter n) := by
  let := SpinCSpec.cayleyCharts K
  obtain ⟨chart, ht, hc, hm, _, _, _, _, hAtlas, _, hdet, _, _, _⟩ :=
    Geo0702.Spin.SpinCGroup.smoothJointCover n hn e.val e.property K
  let := chart
  let := ht
  let := hc
  let := hm
  obtain ⟨M, _, hM⟩ := hAtlas
  let A₀ := SpinCSpec.standardAtlas n
  have hin : A₀ ⊆ M.smoothStructure.val := chart_mem_of_maximalExtension M hM
  have hA₀ : IsContDiffAtlas (⊤ : ℕ∞) A₀ := by
    refine ⟨?_, fun c hc d hd => M.smoothStructure.property.1.2 c (hin hc) d (hin hd)⟩
    intro p
    exact ⟨_, ⟨chartAt (SpinCSpec.Coord n) p, chart_mem_atlas _ _, rfl⟩,
      mem_chart_source _ _, mem_univ _⟩
  let w : SpinCSpec.SpinC n ≃ₜ SpinCGroup.{u} n := Homeomorph.ulift.symm
  let A := transportAtlas w A₀
  have hA := SmoothManifolds.transportAtlas_isContDiffAtlas (⊤ : ℕ∞) A₀ w hA₀
  let LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n) :=
    ⟨⟨w.t2Space, w.symm.secondCountableTopology, A, hA.1⟩,
      ⟨_, SmoothManifolds.maximalExtension_isMaximal hA⟩⟩
  obtain ⟨LU, _, hLU⟩ := Geo0702.Spin.Lines.circleFrameManifold.{u}
  exact ⟨LG, LU, hLU, smooth_determinantCharacter LG LU rfl hLU hdet⟩

open private inducedG inducedCocycle inducedCocycle_smooth from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

def smoothDeterminantLine : SmoothDeterminantLineType.{u} := by
  intro n m a Y Q _ _ S LG GG B LU hLU hχ
  let T := determinantLine B.toPrincipalBundle
  refine ⟨⟨T.val, ?_⟩, T.property⟩
  let C : Cover (↥B.charts) Y :=
    ⟨fun i => i.val.baseSet, fun i => i.val.isOpen_baseSet, fun x => by
      obtain ⟨c, hc, hx⟩ := B.covers x
      exact ⟨⟨c, hc⟩, hx⟩⟩
  let A : Charts C B.toPrincipalBundle := ⟨Subtype.val, Subtype.property, fun _ => rfl⟩
  intro i j
  let V := i.val.baseSet ∩ j.val.baseSet
  change SmoothOnBase S (fun x => (T.val.g i j x : ℂ)) (T.val.baseSet i ∩ T.val.baseSet j)
  rw [T.property.1]
  have hV : IsOpen V := i.val.isOpen_baseSet.inter j.val.isOpen_baseSet
  have hs : IsSmoothMap (openManifold S V hV) LG (i.val.transition j.val) := by
    have hs := inducedCocycle_smooth B A i j
    change IsSmoothMap (openManifold S V hV) LG (inducedG A i j) at hs
    exact hs
  have ht : IsSmoothMap (openManifold S V hV) LU
      (fun x => determinantCharacter n (i.val.transition j.val x)) :=
    manifoldContDiff_comp _ _ _ _ LG.smoothStructure.property.1.1 _ _ hs hχ
  obtain ⟨F, hF, he⟩ :=
    (Geo0702.Spin.Lines.circleOverlapSmooth S LU hLU V hV _).mpr ht
  intro x hx
  have hEq : F =ᶠ[𝓝 x] fun y => (T.val.g i j y : ℂ) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact (he ⟨y, hy⟩).trans
      (congrArg (fun z : Circle => (z : ℂ)) (T.property.2.1 i j y hy.1 hy.2)).symm
  refine ⟨(hF x hx).1.congr hEq, ?_⟩
  intro c hc hcx
  obtain ⟨W, hW, hxW, f, hf, hef⟩ := (hF x hx).2 c hc hcx
  exact ⟨W, hW, hxW, f, hf, hef.trans hEq⟩

/-- The unit-frame realization of a Hermitian line supplied in unitary charts. -/
def unitFrameBundle {Y : Type u} [TopologicalSpace Y] {J : Type v}
    (L : HermitianLine Y J) : UnitFrameBundle L :=
  ⟨(Geo0702.Spin.Lines.unitFrames L).val, (Geo0702.Spin.Lines.unitFrames L).property.1⟩

open private induced_transition transportBundle from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

/-- Equip the actual unit-frame core with the smooth atlas of its prescribed
unitary trivializations. -/
def smoothUnitFrameBundle {Y : Type u} [TopologicalSpace Y] {J : Type u}
    {m : ℕ} {a : ModelKind} {S : SmoothManifold m a Y}
    (L : SmoothHermitianLine S J) (LU : SmoothManifold 1 .euclidean UnitGroup.{u})
    (UU : LieGroupStructure LU)
    (hLU : LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas) :
    SmoothUnitFrameBundle L LU UU := by
  classical
  apply Classical.choice
  let T := liftTransitions L.toUnitTransitions
  let := (frameCore T).toTopologicalSpace
  let B := (unitFrameBundle L.toUnitTransitions).val
  have hB := (unitFrameBundle L.toUnitTransitions).property
  obtain ⟨hp, ha, c, hc, hb, ht, htrans⟩ := hB
  let V : Cover J Y := ⟨L.baseSet, L.isOpen_baseSet, L.covers⟩
  let A : Charts V B := ⟨c, fun i => hc.symm ▸ mem_range_self i, hb⟩
  let C := inducedCocycle A
  have hC : A.Realizes C := induced_transition A
  have hs : C.IsSmooth S LU := by
    intro i j
    let U := L.baseSet i ∩ L.baseSet j
    have hU : IsOpen U := (L.isOpen_baseSet i).inter (L.isOpen_baseSet j)
    apply (Geo0702.Spin.Lines.circleOverlapSmooth S LU hLU U hU _).mp
    refine ⟨fun x => (L.g i j x : ℂ), L.smooth_g i j, ?_⟩
    intro x
    have hi : x.val ∈ (c i).baseSet := (hb i).symm ▸ x.property.1
    have hj : x.val ∈ (c j).baseSet := (hb j).symm ▸ x.property.2
    exact (congrArg (fun z : UnitGroup.{u} => (z.down : ℂ))
      (htrans i j x.val hi hj)).symm
  obtain ⟨D, t, E, F, hF⟩ := Geo0702.PrincipalGluing.smoothGluing UU C hs
  let := t
  let f : (i : J) → V.U i → UnitGroup.{u} := fun _ _ => 1
  have hf : Compatible C C f := by
    intro i j x hi hj
    simp [f]
  obtain ⟨e, he⟩ := (Geo0702.PrincipalGluing.changeOfSections F A C C hF hC f).mp
    ⟨fun _ => continuous_const, hf⟩
  have he' : ∀ i x g, e.toHomeomorph (F.point i x g) = A.point i x g := by
    intro i x g
    simpa [f] using he i x g
  let R := transportBundle E F A hc e he'
  exact ⟨⟨R, (unitFrameBundle L.toUnitTransitions).property⟩⟩

section Product

variable {Y P D G H : Type u} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace D]
  [TopologicalSpace G] [TopologicalSpace H] [Group G] [Group H]
  (B : PrincipalBundle G Y P) (C : PrincipalBundle H Y D)

private def jointAction : RightAction (G × H) (JointTarget B C) where
  act z g :=
    ⟨(B.action.act z.val.1 g.1, C.action.act z.val.2 g.2),
      (B.proj_act _ _).trans (z.property.trans (C.proj_act _ _).symm)⟩
  act_one _z := Subtype.ext (Prod.ext (B.action.act_one _) (C.action.act_one _))
  act_mul _z _g _h := Subtype.ext (Prod.ext (B.action.act_mul _ _ _) (C.action.act_mul _ _ _))

private def jointChart (b : PrincipalChart B.proj B.action)
    (c : PrincipalChart C.proj C.action) :
    PrincipalChart (fun z : JointTarget B C => B.proj z.val.1) (jointAction B C) := by
  let V := b.baseSet ∩ c.baseSet
  let X := (fun z : JointTarget B C => B.proj z.val.1) ⁻¹' V
  let p : X → B.proj ⁻¹' b.baseSet := fun z => ⟨z.val.val.1, z.property.1⟩
  let q : X → C.proj ⁻¹' c.baseSet := fun z =>
    ⟨z.val.val.2, by
      change C.proj z.val.val.2 ∈ c.baseSet
      exact z.val.property ▸ z.property.2⟩
  let pb : V × (G × H) → B.proj ⁻¹' b.baseSet := fun x =>
    b.trivialization.symm (⟨x.1.val, x.1.property.1⟩, x.2.1)
  let qc : V × (G × H) → C.proj ⁻¹' c.baseSet := fun x =>
    c.trivialization.symm (⟨x.1.val, x.1.property.2⟩, x.2.2)
  have hpb (x : V × (G × H)) : B.proj (pb x).val = x.1.val := by
    rw [← b.over_base (pb x)]
    simp [pb]
  have hqc (x : V × (G × H)) : C.proj (qc x).val = x.1.val := by
    rw [← c.over_base (qc x)]
    simp [qc]
  refine
    { baseSet := V
      isOpen_baseSet := b.isOpen_baseSet.inter c.isOpen_baseSet
      trivialization := {
        toFun := fun z : X => (⟨B.proj z.val.val.1, z.property⟩,
          (b.trivialization (p z)).2, (c.trivialization (q z)).2)
        invFun := fun x => ⟨⟨((pb x).val, (qc x).val), (hpb x).trans (hqc x).symm⟩,
          by
            change B.proj (pb x).val ∈ V
            exact (hpb x).symm ▸ x.1.property⟩
        left_inv := ?_
        right_inv := ?_
        continuous_toFun := ?_
        continuous_invFun := ?_ }
      over_base := fun _ => rfl
      equivariant := ?_ }
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have eq : (⟨B.proj z.val.val.1, z.property.1⟩ : b.baseSet) =
          (b.trivialization (p z)).1 := Subtype.ext (b.over_base (p z)).symm
      change (b.trivialization.symm (_, (b.trivialization (p z)).2)).val = _
      rw [eq, Prod.eta, b.trivialization.symm_apply_apply]
    · have eq : (⟨B.proj z.val.val.1, z.property.2⟩ : c.baseSet) =
          (c.trivialization (q z)).1 :=
        Subtype.ext (z.val.property.trans (c.over_base (q z)).symm)
      change (c.trivialization.symm (_, (c.trivialization (q z)).2)).val = _
      rw [eq, Prod.eta, c.trivialization.symm_apply_apply]
  · intro x
    apply Prod.ext
    · exact Subtype.ext (hpb x)
    · change ((b.trivialization (pb x)).2, (c.trivialization (qc x)).2) = x.2
      simp [pb, qc]
  · have hp : Continuous p :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have hq : Continuous q :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    exact ((B.continuous_proj.comp (continuous_subtype_val.comp hp)).subtype_mk _).prodMk
      ((continuous_snd.comp (b.trivialization.continuous.comp hp)).prodMk
        (continuous_snd.comp (c.trivialization.continuous.comp hq)))
  · have hp : Continuous pb := b.trivialization.symm.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        (continuous_fst.comp continuous_snd))
    have hq : Continuous qc := c.trivialization.symm.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        (continuous_snd.comp continuous_snd))
    exact ((((continuous_subtype_val.comp hp).prodMk
      (continuous_subtype_val.comp hq)).subtype_mk _).subtype_mk _)
  · intro z g h
    exact Prod.ext (b.equivariant (p z) g.1 h.1)
      (c.equivariant (q z) g.2
        (by
          change C.proj (C.action.act z.val.val.2 g.2) ∈ c.baseSet
          exact ((jointAction B C).act z.val g).property ▸ h.2))

end Product

def jointTargetBundle : JointTargetBundleType.{u} := by
  intro Y P D G H _ _ _ _ _ _ _ B C
  letI := B.group_topology
  letI := C.group_topology
  refine ⟨{
    group_topology := inferInstance
    proj := fun z => B.proj z.val.1
    continuous_proj := B.continuous_proj.comp (continuous_fst.comp continuous_subtype_val)
    action := jointAction B C
    continuous_action := ?_
    proj_act := fun z g => B.proj_act z.val.1 g.1
    charts := {c | ∃ b ∈ B.charts, ∃ d ∈ C.charts, c = jointChart B C b d}
    covers := ?_
  }, fun _ => rfl, fun _ _ => rfl⟩
  · have hz : Continuous (fun z : JointTarget B C × (G × H) => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact ((B.continuous_action.comp
        ((continuous_fst.comp hz).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (C.continuous_action.comp
        ((continuous_snd.comp hz).prodMk (continuous_snd.comp continuous_snd)))).subtype_mk _
  · intro x
    obtain ⟨b, hb, hx⟩ := B.covers x
    obtain ⟨c, hc, hy⟩ := C.covers x
    exact ⟨jointChart B C b c, ⟨b, hb, c, hc, rfl⟩, hx, hy⟩

abbrev JointStructure := @Specs.Geo0702.Spin.SpinCLift.JointStructure
abbrev SmoothJointStructure := @Specs.Geo0702.Spin.SpinCLift.SmoothJointStructure

end Geo0702.Spin.SpinCLift

import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

set_option autoImplicit false
noncomputable section

namespace Geo0702

abbrev RightAction : Specs.Geo0702.Core.Principal.RightActionType := @Specs.Geo0702.Core.Principal.RightAction
abbrev PrincipalChart : Specs.Geo0702.Core.Principal.PrincipalChartType := @Specs.Geo0702.Core.Principal.PrincipalChart
abbrev PrincipalBundle : Specs.Geo0702.Core.Principal.PrincipalBundleType := @Specs.Geo0702.Core.Principal.PrincipalBundle
abbrev PrincipalChart.section := @Specs.Geo0702.Core.Principal.PrincipalChart.section
abbrev PrincipalChart.transition := @Specs.Geo0702.Core.Principal.PrincipalChart.transition
abbrev PrincipalSection : Specs.Geo0702.Core.Principal.PrincipalSectionType := @Specs.Geo0702.Core.Principal.PrincipalSection
abbrev PrincipalIso : Specs.Geo0702.Core.Principal.PrincipalIsoType := @Specs.Geo0702.Core.Principal.PrincipalIso
abbrev PullbackTotal : Specs.Geo0702.Core.Principal.PullbackTotalType := @Specs.Geo0702.Core.Principal.PullbackTotal
abbrev pullbackAction : Specs.Geo0702.Core.Principal.pullbackActionType := @Specs.Geo0702.Core.Principal.pullbackAction
abbrev pullbackChart : Specs.Geo0702.Core.Principal.pullbackChartType := @Specs.Geo0702.Core.Principal.pullbackChart
abbrev pullback : Specs.Geo0702.Core.Principal.pullbackType := @Specs.Geo0702.Core.Principal.pullback
abbrev associatedSetoid : Specs.Geo0702.Core.Principal.associatedSetoidType := @Specs.Geo0702.Core.Principal.associatedSetoid
abbrev AssociatedTotal : Specs.Geo0702.Core.Principal.AssociatedTotalType := @Specs.Geo0702.Core.Principal.AssociatedTotal
abbrev associatedMk : Specs.Geo0702.Core.Principal.associatedMkType := @Specs.Geo0702.Core.Principal.associatedMk
abbrev associatedProj : Specs.Geo0702.Core.Principal.associatedProjType := @Specs.Geo0702.Core.Principal.associatedProj
abbrev ContinuousRepresentation : Specs.Geo0702.Core.Principal.ContinuousRepresentationType := @Specs.Geo0702.Core.Principal.ContinuousRepresentation
abbrev associatedChart : Specs.Geo0702.Core.Principal.associatedChartType := @Specs.Geo0702.Core.Principal.associatedChart
abbrev PrincipalProduct : Specs.Geo0702.Core.Principal.PrincipalProductType := @Specs.Geo0702.Core.Principal.PrincipalProduct
abbrev principalProduct : Specs.Geo0702.Core.Principal.principalProductType := @Specs.Geo0702.Core.Principal.principalProduct
abbrev openManifold : Specs.Geo0702.Core.Principal.openManifoldType := @Specs.Geo0702.Core.Principal.openManifold
abbrev SmoothPrincipalBundle : Specs.Geo0702.Core.Principal.SmoothPrincipalBundleType := @Specs.Geo0702.Core.Principal.SmoothPrincipalBundle
abbrev SmoothPrincipalSection : Specs.Geo0702.Core.Principal.SmoothPrincipalSectionType := @Specs.Geo0702.Core.Principal.SmoothPrincipalSection
abbrev SmoothPrincipalIso : Specs.Geo0702.Core.Principal.SmoothPrincipalIsoType := @Specs.Geo0702.Core.Principal.SmoothPrincipalIso
abbrev SmoothRepresentation : Specs.Geo0702.Core.Principal.SmoothRepresentationType := @Specs.Geo0702.Core.Principal.SmoothRepresentation
abbrev linearRepresentationAction : Specs.Geo0702.Core.Principal.linearRepresentationActionType := @Specs.Geo0702.Core.Principal.linearRepresentationAction
abbrev SmoothPrincipalPullback : Specs.Geo0702.Core.Principal.SmoothPrincipalPullbackType := @Specs.Geo0702.Core.Principal.SmoothPrincipalPullback
abbrev SmoothAssociatedBundle : Specs.Geo0702.Core.Principal.SmoothAssociatedBundleType := @Specs.Geo0702.Core.Principal.SmoothAssociatedBundle
abbrev PrincipalLieAlgebra : Specs.Geo0702.Core.Principal.PrincipalLieAlgebraType := @Specs.Geo0702.Core.Principal.PrincipalLieAlgebra
abbrev principalLieBracket : Specs.Geo0702.Core.Principal.principalLieBracketType := @Specs.Geo0702.Core.Principal.principalLieBracket
abbrev principalLieCoordinates : Specs.Geo0702.Core.Principal.principalLieCoordinatesType := @Specs.Geo0702.Core.Principal.principalLieCoordinates
abbrev principalAdjoint : Specs.Geo0702.Core.Principal.principalAdjointType := @Specs.Geo0702.Core.Principal.principalAdjoint
abbrev principalFundamental : Specs.Geo0702.Core.Principal.principalFundamentalType := @Specs.Geo0702.Core.Principal.principalFundamental
abbrev principalRightDifferential : Specs.Geo0702.Core.Principal.principalRightDifferentialType := @Specs.Geo0702.Core.Principal.principalRightDifferential
abbrev PrincipalForm : Specs.Geo0702.Core.Principal.PrincipalFormType := @Specs.Geo0702.Core.Principal.PrincipalForm
abbrev principalFormEval : Specs.Geo0702.Core.Principal.principalFormEvalType := @Specs.Geo0702.Core.Principal.principalFormEval
abbrev PrincipalConnection : Specs.Geo0702.Core.Principal.PrincipalConnectionType := @Specs.Geo0702.Core.Principal.PrincipalConnection
abbrev principalOneForm : Specs.Geo0702.Core.Principal.principalOneFormType := @Specs.Geo0702.Core.Principal.principalOneForm
abbrev horizontalSpace : Specs.Geo0702.Core.Principal.horizontalSpaceType := @Specs.Geo0702.Core.Principal.horizontalSpace
abbrev connectionFormBracket : Specs.Geo0702.Core.Principal.connectionFormBracketType := @Specs.Geo0702.Core.Principal.connectionFormBracket
abbrev principalCurvature : Specs.Geo0702.Core.Principal.principalCurvatureType := @Specs.Geo0702.Core.Principal.principalCurvature

open Set

universe u

variable {G M P F : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace M]
  [TopologicalSpace P]
theorem sectionTransition : Specs.Geo0702.Core.Principal.sectionTransitionType := by
  intro M P G _ _ _ _ B i j x
  let pj : B.proj ⁻¹' i.baseSet := ⟨j.section ⟨x.val, x.property.2⟩, by
    change B.proj (j.section _) ∈ i.baseSet
    have hj : x.val ∈ j.baseSet := x.property.2
    have hi : x.val ∈ i.baseSet := x.property.1
    exact (Specs.Geo0702.Core.Principal.PrincipalChart.section_proj j ⟨x.val, hj⟩).symm ▸ hi⟩
  let t := i.trivialization pj
  let pi : B.proj ⁻¹' i.baseSet := i.trivialization.symm (⟨x.val, x.property.1⟩, 1)
  have hpi : i.trivialization pi = (⟨x.val, x.property.1⟩, 1) :=
    i.trivialization.apply_symm_apply _
  have hmem : B.proj (B.action.act pi.val t.2) ∈ i.baseSet := by
    rw [B.proj_act]
    exact pi.property
  change pj.val = B.action.act pi.val t.2
  apply congrArg Subtype.val
    (i.trivialization.injective (a₁ := pj) (a₂ := ⟨_, hmem⟩) ?_)
  apply Prod.ext
  · apply Subtype.ext
    rw [i.over_base, i.over_base, B.proj_act]
    change B.proj (j.section ⟨x.val, x.property.2⟩) =
      B.proj (i.section ⟨x.val, x.property.1⟩)
    exact (j.section_proj ⟨x.val, x.property.2⟩).trans
      (i.section_proj ⟨x.val, x.property.1⟩).symm
  · rw [i.equivariant pi t.2 hmem, hpi, one_mul]

theorem transitionCocycle : Specs.Geo0702.Core.Principal.transitionCocycleType := by
  intro M P G _ _ _ _ B i j k x hi hj hk
  let pi : P := i.section ⟨x, hi⟩
  have h₁ := sectionTransition B i j ⟨x, hi, hj⟩
  have h₂ := sectionTransition B j k ⟨x, hj, hk⟩
  have h₃ := sectionTransition B i k ⟨x, hi, hk⟩
  have h : B.action.act pi (i.transition j ⟨x, hi, hj⟩ * j.transition k ⟨x, hj, hk⟩) =
      B.action.act pi (i.transition k ⟨x, hi, hk⟩) := by
    rw [← B.action.act_mul, ← h₁, ← h₂, ← h₃]
  let p : B.proj ⁻¹' i.baseSet := i.trivialization.symm (⟨x, hi⟩, 1)
  have pp : (i.trivialization p).2 = 1 := by simp [p]
  have cancel (g g' : G) (he : B.action.act p.val g = B.action.act p.val g') : g = g' := by
    have hm (a : G) : B.proj (B.action.act p.val a) ∈ i.baseSet := by
      rw [B.proj_act]
      exact p.property
    have hc := congrArg (fun z : B.proj ⁻¹' i.baseSet => (i.trivialization z).2)
      (Subtype.ext (a1 := ⟨B.action.act p.val g, hm g⟩)
        (a2 := ⟨B.action.act p.val g', hm g'⟩) he)
    rw [i.equivariant p g (hm g), i.equivariant p g' (hm g'), pp, one_mul, one_mul] at hc
    exact hc
  exact cancel _ _ h

theorem associatedRelation : Specs.Geo0702.Core.Principal.associatedRelationType := by
  intro M P G F _ _ _ _ B ρ p g v
  symm
  apply Quotient.sound
  refine ⟨g, rfl, ?_⟩
  change v = ρ g⁻¹ (ρ g v)
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl


variable {G M P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace M]
  [TopologicalSpace P]

theorem continuous_chartSection {π : P → M} {A : RightAction G P}
    (c : PrincipalChart π A) : Continuous (Specs.Geo0702.Core.Principal.PrincipalChart.section c) :=
  continuous_subtype_val.comp
    (c.trivialization.symm.continuous.comp (continuous_id.prodMk continuous_const))

theorem continuous_principalTransition {π : P → M} {A : RightAction G P}
    (i j : PrincipalChart π A) : Continuous (Specs.Geo0702.Core.Principal.PrincipalChart.transition i j) := by
  let s : ↥(i.baseSet ∩ j.baseSet) → j.baseSet := fun x => ⟨x.val, x.property.2⟩
  have hs : Continuous s := continuous_subtype_val.subtype_mk _
  exact continuous_snd.comp (i.trivialization.continuous.comp
    (((continuous_chartSection j).comp hs).subtype_mk _))

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData (SmoothManifold)
open SmoothManifolds.TangentData (TangentSpace)
open SmoothManifolds.LieBracketData (LieGroupStructure)

theorem lieGroup_isTopologicalGroup {d : ℕ} {L : SmoothManifold d .euclidean G}
    (H : LieGroupStructure L) : IsTopologicalGroup G where
  continuous_mul := continuous_iff_continuousAt.mpr fun p => (H.multiplication_smooth p).1
  continuous_inv := continuous_iff_continuousAt.mpr fun p => (H.inversion_smooth p).1

theorem principalOneForm_apply {n d : ℕ} {a : ModelKind} {S : SmoothManifold n a M}
    {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (ω : PrincipalForm D 1) (p : P)
    (v : TangentSpace D.totalManifold p) :
    principalOneForm D ω p v = principalFormEval D ω p (fun _ => v) :=
  rfl

end Geo0702

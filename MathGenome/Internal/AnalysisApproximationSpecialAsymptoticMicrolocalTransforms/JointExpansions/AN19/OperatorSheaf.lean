import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.OperatorSheaf

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19

abbrev below := @OperatorSpec.below.{u}
abbrev Germ := @OperatorSpec.Germ.{u}
abbrev Action := @OperatorSpec.Action.{u}
abbrev constant := @OperatorSpec.constant.{u}
abbrev germScalar := @OperatorSpec.germScalar.{u}
abbrev Fields := @OperatorSpec.Fields.{u}
abbrev regular := @OperatorSpec.regular.{u}
abbrev bounded := @OperatorSpec.bounded.{u}
abbrev operators := @OperatorSpec.operators.{u}
abbrev restrictOp := @OperatorSpec.restrictOp.{u}
abbrev operatorPresheaf := @OperatorSpec.operatorPresheaf.{u}
abbrev operatorSheaf := @OperatorSpec.operatorSheaf.{u}
abbrev composeOp := @OperatorSpec.composeOp.{u}
abbrev filtration := @OperatorSpec.filtration.{u}
abbrev weight := @OperatorSpec.weight.{u}
abbrev rees := @OperatorSpec.rees.{u}
abbrev lower := @OperatorSpec.lower.{u}
abbrev gradedRing := @OperatorSpec.gradedRing.{u}
abbrev restrictRees := @OperatorSpec.restrictRees.{u}
abbrev restrictGraded := @OperatorSpec.restrictGraded.{u}
abbrev gradedPresheaf := @OperatorSpec.gradedPresheaf.{u}
abbrev associatedGraded := @OperatorSpec.associatedGraded.{u}
abbrev principalClass := @OperatorSpec.principalClass.{u}
abbrev principalSection := @OperatorSpec.principalSection.{u}
abbrev homogeneousClass := @OperatorSpec.homogeneousClass.{u}

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {U V : Opens X}

/-- The local section condition in D glues to an action on every open. -/
theorem operator_regular (P : operators O U) : P.val ∈ regular O U := by
  constructor
  · intro x
    obtain ⟨W,hx,i,h⟩ := P.property x
    exact h.1.1 ⟨x.val,hx⟩
  intro V i s
  let F : X.Presheaf RingCat.{u} := O.ring.obj
  have local_action (x : V) : ∃ (W : Opens X) (_ : x.val ∈ W) (j : W ⟶ V)
      (t : Scalars O.ring W), ∀ y : W, P.val (i (j y)) (F.germ V y.val (j.le y.property) s) =
        F.germ W y.val y.property t := by
    obtain ⟨B,hx,b,h⟩ := P.property (i x)
    let j := V.infLELeft B
    obtain ⟨t,ht⟩ := h.1.2 (V.infLERight B) (F.map j.op s)
    refine ⟨V ⊓ B, ⟨x.property,hx⟩, j, t, fun y => ?_⟩
    rw [← F.germ_res_apply j y.val y.property s]
    exact ht y
  choose W m j t ht using local_action
  have cover : V ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩, m ⟨x,hx⟩⟩
  have compat : TopCat.Presheaf.IsCompatible F W t := by
    intro x y
    apply TopCat.Presheaf.section_ext O.ring
    intro z hz
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact (ht x ⟨z,hz.1⟩).symm.trans (ht y ⟨z,hz.2⟩)
  obtain ⟨u,hu,-⟩ := TopCat.Sheaf.existsUnique_gluing' O.ring W V j cover t compat
  refine ⟨u, fun x => ?_⟩
  have e := ht x ⟨x.val,m x⟩
  rw [← hu x, TopCat.Presheaf.germ_res_apply] at e
  exact e
end JointExpansions.AN19

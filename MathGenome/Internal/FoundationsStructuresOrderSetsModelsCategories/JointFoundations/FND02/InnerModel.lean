import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.InnerModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDefs

universe w
namespace JointFoundations.FND02

abbrev transitiveClass := @Core.transitiveClass
abbrev ordinalAt := @Core.ordinalAt
abbrev innerModel := @Core.innerModel
abbrev definableInnerModel := @Core.definableInnerModel
abbrev stageAt := @Core.stageAt
abbrev continuousExhaustion := @Core.continuousExhaustion
abbrev membershipGraph := @Core.membershipGraph
abbrev elementaryMembership := @Core.elementaryMembership

theorem definableInnerModel_iff :
    Specs.JointFoundations.FND02.definableInnerModel_iff_type.{w} := by
  intro M _ E T c
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro σ
  apply forall_congr'
  intro _
  have h := classInterpretation E c σ default
  rw [show Subtype.val ∘ (default : Empty → Core.classSet E c) = Empty.elim from
    Subsingleton.elim _ _] at h
  exact h.symm

theorem innerOrdinalInduction :
    Specs.JointFoundations.FND02.innerOrdinalInduction_type.{w} := by
  intro M E T W hW wf Q step a ha
  exact wf.induction (C := fun x => Q x.val) ⟨a, ha⟩ fun x ih =>
    step x.val x.property (hW.2.1 _ x.property) fun b hb hbx => ih ⟨b, hb⟩ hbx

theorem elementaryMembership_iff :
    Specs.JointFoundations.FND02.elementaryMembership_iff_type.{w} := by
  intro M _ E zf o ho D P hd hp m l
  have agree := elementaryTruth E zf o ho D P hd hp false
  constructor
  · rintro ⟨e, f, he, hf, h⟩
    obtain ⟨sub, ht⟩ := (agree m e m l f l).mp h
    exact ⟨sub.2.2.1, e, f, he, hf, ht⟩
  · rintro ⟨inc, e, f, he, hf, ht⟩
    refine ⟨e, f, he, hf, (agree m e m l f l).mpr ⟨⟨he.1, hf.1, inc, ?_⟩, ht⟩⟩
    intro x hx
    refine ⟨by simp, ?_⟩
    intro y hy
    exact (he.2 x y hx hy).trans (hf.2 x y (inc x hx) (inc y hy)).symm

end JointFoundations.FND02

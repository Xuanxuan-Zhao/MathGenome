import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HOD
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RelativeInner

universe w
namespace JointFoundations.FND02
open Core Core.ClassRec

theorem hodAndRelativeConstructibility :
    Specs.JointFoundations.FND02.hodAndRelativeConstructibility_type.{w} := by
  obtain ⟨_,Q,_,_,od,_,_,hod,H⟩ := hodModel.{w}
  obtain ⟨P,_,_,R⟩ := relativeInner.{w}
  refine ⟨hod,Q,P,?_⟩
  intro M _ E Z W B K
  obtain ⟨_,desc,form,model,_,⟨o,ho,hQ⟩,inc⟩ := H E Z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,char,_⟩ := desc o ho
  have eqOD : OD.definedFrom E (isOrdSet E) = point E od Fin.elim0 :=
    funext fun x => propext (char x).symm
  have eqW : W = hereditaryOD E (point E od Fin.elim0) :=
    congrArg (hereditaryOD E) eqOD
  obtain ⟨machine,_,rel⟩ := R E Z
  obtain ⟨D,laws,rep,codes⟩ := machine o ho
  rw [eqW]
  refine ⟨⟨o,ho,hQ,D,laws,rep,codes⟩,form,model,inc,?_⟩
  intro a
  obtain ⟨_,_,_,base,pred⟩ := constructibleHierarchy E Z o ho D P laws rep a
  obtain ⟨⟨zf,mem,least⟩,zfc,_,_,⟨t,ht,trace,_,eq⟩,ord⟩ := rel a
  exact ⟨base,pred,zf,mem,least,zfc,ord,t,ht,trace,eq⟩

end JointFoundations.FND02

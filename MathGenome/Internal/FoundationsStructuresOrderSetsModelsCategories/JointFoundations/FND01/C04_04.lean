import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C04_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.TupleLists
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.TreeEvaluation

namespace JointFoundations.FND01.C04_04
open UniversalAlgebra

universe a b s x u

theorem structuralRecursion : StructuralRecursion.{a,b,s,x,u} := by
  refine ⟨?_, TupleLists.correspondence, TupleLists.decomposition,
    TupleLists.recursion, Tree.finiteTree, ?_, ?_⟩
  · exact fun _ _ _ h eq => h (congrArg Sigma.fst eq)
  · intro B
    exact ⟨Fin.elim0, trivial, fun _ _ => funext fun i => Fin.elim0 i⟩
  · intro S X B v β
    let M : UniversalAlgebra.Algebra S B := ⟨β⟩
    obtain ⟨eqns, unique⟩ := Tree.evaluation S X B M v
    exact ⟨Term.eval M v, eqns, unique⟩

end JointFoundations.FND01.C04_04

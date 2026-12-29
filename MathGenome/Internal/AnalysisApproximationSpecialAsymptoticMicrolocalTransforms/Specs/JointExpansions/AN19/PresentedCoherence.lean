import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.UniformColumns

open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.Columns
open AnalyticSpec OperatorSpec

def matrixKernelType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {U : Opens X} {r m : ℕ} (a : Fin m → Vec O U r) (x : X), x ∈ U →
    ∃ (V : Opens X) (l : V ≤ U), x ∈ V ∧
      ∃ (p : ℕ) (v : Fin p → Vec O V m),
        (∀ j, comb O (res O l ∘ a) (v j) = 0) ∧ spansKernel O (res O l ∘ a) v

def presentedCoherenceType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    (M : Modules (operatorSheaf O)), finitelyPresented M → coherent M

end JointExpansions.AN19.Columns

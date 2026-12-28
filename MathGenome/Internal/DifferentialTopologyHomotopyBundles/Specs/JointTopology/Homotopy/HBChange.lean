import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalData
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFreeCone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

open CategoryTheory HomologicalComplex P202Specs.SingularChains P202Specs.CohomologyPairs
universe u v w
namespace JointTopology.Homotopy.HBChange.Spec

/-- TOP-04, lines 8801–8808 and 8878–8882. The premise is the underlying
map condition of HLocalData.homologyEquivalence. The cone uses cohomological
grading, with ordinary chains in degrees -n and zero in positive degrees. -/
def comparison : Prop :=
  ∀ (B : Type u) [CommRing B] {X Y : TopCat.{w}} (f : X ⟶ Y),
    (∀ n : ℤ, IsIso ((P202Specs.SingularChains.homologyFunctor B B n).map f)) →
    (let C := CochainComplex.mappingCone
       (extendMap (chainMap B B f) ComplexShape.embeddingDownNat)
     Nonempty (Homotopy (𝟙 C) 0)) ∧
    ∀ (M : Type v) [AddCommGroup M] [Module B M] (n : ℤ),
      IsIso ((ordinaryCohomologyFunctor B M n).map f.op) ∧
      IsIso ((P202Specs.SingularChains.homologyFunctor B M n).map f)

end JointTopology.Homotopy.HBChange.Spec

import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.RelativeCohomologyKunneth

noncomputable section
open P202Specs.TopologicalKunneth P202Specs.AlexanderWhitney
open Top03Specs.AbsoluteProductAlgebra Top03Specs.RelativeCohomologyKunneth

namespace JointTopology.ProductsSpec
universe u v

abbrev externalProduct_type := P202Specs.EilenbergZilber.externalProduct_type.{u,v}
abbrev kunneth_type := P202Specs.TopologicalKunneth.kunneth_type.{u,v}
abbrev relativeKunneth_type :=
  Top03Specs.RelativeHomologyKunneth.relativeHomologyKunneth_type.{u,v}
abbrev relativeCohomologyKunneth_type :=
  Top03Specs.RelativeCohomologyKunneth.relativeCohomologyKunneth_type.{u,v}
abbrev crossCup_type := Top03Specs.AbsoluteProductAlgebra.cross_cup_type.{u,v}

/-- Every natural sequence has invertible shuffle map over a field. -/
def fieldHomology_type : Prop :=
  ∀ (k : Type u) [Field k] (M : Models.{u,v} k)
    (T : P103.Specs.Ch11.ExtTorDefinitions.TorMaps.{u,max u v,max u v} k 1)
    (s : NaturalSequence k M T) (X Y : TopCat.{v}) (n : ℕ),
    Subsingleton (TorSum k M T X Y n) ∧ Function.Bijective (s.α X Y n)

def FiniteDegrees (k : Type u) [Field k] (X : TopCat.{v}) : Prop :=
  ∀ n : ℕ, FiniteDimensional k (H k X n) ∨ FiniteDimensional k (P202Specs.CupProduct.H k X n)

def fieldCohomology_type : Prop :=
  ∀ (k : Type u) [Field k] (X Y : TopCat.{v}),
    FiniteDegrees k X ∨ FiniteDegrees k Y →
    (∀ n, Function.Bijective (crossGrade k X Y n)) ∧ Absolute.IsGradedEquivalence k X Y

end JointTopology.ProductsSpec

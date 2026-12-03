import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Devissage.LayerContraction
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.Whitehead

/-! Quillen dévissage for small abelian models with their standard exact structures. -/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.Devissage.DevissageSpec

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A fully faithful exact inclusion closed under subquotients induces a homotopy
equivalence on the canonical Q-based K-spaces when every object has a finite
filtration with factors in its essential image. -/
def QuillenDevissage : Prop :=
  ∀ {A B : Type u} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]
    {S : ExactStructureData A} {T : ExactStructureData B}
    (_ : IsAbelianExactStructure S) (_ : IsAbelianExactStructure T)
    {F : A ⥤ B} [F.Full] [F.Faithful] (_ : ClosedUnderSubquotients F)
    (hF : Specs.C01.isExactFunctorValue S T F),
    (∀ M : B, FilteredBy F M ⊤) →
    ∀ maps : Specs.C04.ExactMaps hF,
      P202Specs.Topology.HasHomotopyInverse maps.space.map

end KTheoryFoundations.Devissage.DevissageSpec

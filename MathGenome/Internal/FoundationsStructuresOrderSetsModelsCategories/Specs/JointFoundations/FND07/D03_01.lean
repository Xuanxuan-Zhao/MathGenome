import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.BirkhoffObjects
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.LowerSetArrows
import Mathlib.Data.Fintype.Powerset

universe u v w
namespace Specs.JointFoundations.FND07

def birkhoffRepresentationsType : Prop :=
  birkhoffLatticeType.{u} ∧ birkhoffPosetType.{u} ∧
  downPullFiniteType.{u,v} ∧ downPullBijectiveType.{u,v} ∧
  downEmptySourceType.{u,v} ∧ downEmptyTargetType.{u,v}

def downPullLawsType : Prop :=
  (∀ (P : Type u) [PartialOrder P],
    downPull (OrderHom.id : P →o P) = CompleteLatticeHom.id (Down P)) ∧
  (∀ {P : Type u} {Q : Type v} {R : Type w} [PartialOrder P] [PartialOrder Q]
    [PartialOrder R] (f : P →o Q) (g : Q →o R),
    downPull (g.comp f) = (downPull f).comp (downPull g))

theorem finiteDown (P : Type u) [PartialOrder P] [Finite P] : Finite (Down P) :=
  Finite.of_injective (fun A : Down P => (A : Set P)) SetLike.coe_injective

attribute [local instance] finiteDown

/-- The first law is naturality of the lattice representation, tested by
membership of j. The last is naturality of the principal lower set isomorphism. -/
def finiteBirkhoffDualityType : Prop :=
  ∃ act : ∀ {D E : Type u} [DistribLattice D] [DistribLattice E]
      [BoundedOrder D] [BoundedOrder E] [Finite D] [Finite E],
      BoundedLatticeMap D E → (J E →o J D),
    (∀ {D E : Type u} [DistribLattice D] [DistribLattice E]
      [BoundedOrder D] [BoundedOrder E] [Finite D] [Finite E]
      (h : BoundedLatticeMap D E) (j : J E) (a : D),
      (act h j).val ≤ a ↔ j.val ≤ h a) ∧
    (∀ (D : Type u) [DistribLattice D] [BoundedOrder D] [Finite D],
      act (BoundedLatticeHom.id D) = OrderHom.id) ∧
    (∀ {D E F : Type u} [DistribLattice D] [DistribLattice E] [DistribLattice F]
      [BoundedOrder D] [BoundedOrder E] [BoundedOrder F] [Finite D] [Finite E] [Finite F]
      (h : BoundedLatticeMap D E) (k : BoundedLatticeMap E F),
      act (k.comp h) = (act h).comp (act k)) ∧
    (∀ {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
      (f : P →o Q) (p : P),
      act (downPull f).toBoundedLatticeHom (OrderIso.supIrredLowerSet p) =
        OrderIso.supIrredLowerSet (f p))

end Specs.JointFoundations.FND07

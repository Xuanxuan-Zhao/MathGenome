import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.SConstruction
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialAxisInclusion
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The object presentation of the degree-zero group of the Waldhausen K-space. -/

noncomputable section

open CategoryTheory
open scoped Simplicial unitInterval

universe u v

namespace KTheoryFoundations.Waldhausen.DegreeZeroSpec

open SConstructionSpec TopologyModelSpec

variable {C : Type u} [Category.{v} C]

/-- The zero-object, weak-equivalence and cofibration-sequence relators. -/
def objectRelators (W : WaldhausenStructure C) : Set (FreeAbelianGroup C) :=
  {FreeAbelianGroup.of W.zero} ∪
    {r | ∃ (A B : C) (f : A ⟶ B), W.weakEquivalences f ∧
      r = FreeAbelianGroup.of B - FreeAbelianGroup.of A} ∪
    {r | ∃ (A B Q : C) (i : A ⟶ B) (q : B ⟶ Q),
      _root_.Specs.KTheoryFoundations.Waldhausen.isCofibrationSequence W i q ∧
      r = FreeAbelianGroup.of B - (FreeAbelianGroup.of A + FreeAbelianGroup.of Q)}

/-- The abelian group on objects modulo the three families of relations. -/
abbrev ObjectGroup (W : WaldhausenStructure C) :=
  FreeAbelianGroup C ⧸ AddSubgroup.closure (objectRelators W)

/-- The generator represented by an object. -/
def objectClass (W : WaldhausenStructure C) (A : C) : ObjectGroup W :=
  QuotientAddGroup.mk' _ (FreeAbelianGroup.of A)

/-- The diagonal edge representing the horizontal one-dimensional flag cell. -/
def flagEdge (W : WaldhausenStructure C) (A : S W 1) :
    (bisimplicialDiagonal.obj (doubleNerve W)) _⦋1⦌ :=
  BisimplicialAxisSpec.biDiagonalEdge (doubleNerve W)
    (.inl (nerveEquiv.symm (⟨A⟩ : wS W 1)))

/-- The actual path components of the Waldhausen K-space form the presented
abelian group under concatenation. The sole off-diagonal entry of a
length-one flag represents the component of its oriented edge loop. -/
def degreeZeroPresentation : Prop :=
  ∀ {C : Type u} [Category.{v} C] (W : WaldhausenStructure C),
    ∃ group : AddCommGroup (PiZero (KSpace W)),
      letI := group
      ∃ e : ObjectGroup W ≃+ PiZero (KSpace W),
        (∀ p q : KSpace W, ZerothHomotopy.mk (p.trans q) =
          ZerothHomotopy.mk q + ZerothHomotopy.mk p) ∧
        ∀ A : S W 1, ∃ p : KSpace W,
          (∀ t : unitInterval, p t = edgePathMap (SSet.Edge.mk' (flagEdge W A)) (ULift.up t)) ∧
          e (objectClass W ((evalOne W).obj A)) = ZerothHomotopy.mk p

set_option linter.checkUnivs false

def ObjectGroupType := type_of% (@ObjectGroup)
def objectRelatorsType := type_of% (@objectRelators)
def objectClassType := type_of% (@objectClass)
def flagEdgeType := type_of% (@flagEdge)

end KTheoryFoundations.Waldhausen.DegreeZeroSpec

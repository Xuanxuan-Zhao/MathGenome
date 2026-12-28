import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Acl
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Dim

open FirstOrder
universe u v w

namespace JointFoundations.FND03

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}

/-- The strongly minimal locus of δ(x;b) has dimension κ over C.
Only the locus is restricted, so C may also contain points outside it. -/
def HasDimOver (δ : TupleFormula L (n + 1)) (b : Fin n → M) (C : Set M)
    (κ : Cardinal.{w}) : Prop :=
  StronglyMinimal δ b ∧ Set.range b ⊆ C ∧
  ∃ B : Set M, ClBasis (fun X => acl L (X ∪ C) ∩ unarySolutions δ b)
    (unarySolutions δ b) B ∧ Cardinal.mk B = κ

/-- Dimension over the coordinates of b alone. -/
def HasDim (δ : TupleFormula L (n + 1)) (b : Fin n → M) (κ : Cardinal.{w}) : Prop :=
  HasDimOver δ b (Set.range b) κ

end JointFoundations.FND03

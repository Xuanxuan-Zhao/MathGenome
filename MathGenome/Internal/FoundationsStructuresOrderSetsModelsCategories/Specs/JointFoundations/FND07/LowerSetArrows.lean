import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.UpperLower.Principal

universe u v

namespace Specs.JointFoundations.FND07

def downPullType := ∀ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q],
  (P →o Q) → CompleteLatticeHom (Down Q) (Down P)

def downPull {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) : CompleteLatticeHom (Down Q) (Down P) where
  toFun U := ⟨f ⁻¹' (U : Set Q), U.lower.preimage f.monotone⟩
  map_sSup' S := by
    ext p
    change f p ∈ sSup S ↔ _
    simp [LowerSet.mem_sSup_iff]
  map_sInf' S := by
    ext p
    change f p ∈ sInf S ↔ _
    simp [LowerSet.mem_sInf_iff]

def downPullBijectiveType : Prop :=
  ∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q],
    Function.Bijective (downPull (P := P) (Q := Q))

def downPullFiniteType : Prop :=
  ∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] [Finite Q],
    Function.Bijective (fun f : P →o Q => (downPull f).toBoundedLatticeHom)

def downEmptySourceType : Prop :=
  ∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] [IsEmpty P],
    Nonempty (Unique (P →o Q)) ∧
    Nonempty (Unique (CompleteLatticeHom (Down Q) (Down P))) ∧
    Nonempty (Unique (BoundedLatticeMap (Down Q) (Down P)))

def downEmptyTargetType : Prop :=
  ∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] [Nonempty P] [IsEmpty Q],
    IsEmpty (P →o Q) ∧ IsEmpty (CompleteLatticeHom (Down Q) (Down P)) ∧
    IsEmpty (BoundedLatticeMap (Down Q) (Down P))

end Specs.JointFoundations.FND07

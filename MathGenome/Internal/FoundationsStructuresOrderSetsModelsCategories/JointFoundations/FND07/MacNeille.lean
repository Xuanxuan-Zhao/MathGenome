import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.MacNeille

universe u
namespace JointFoundations.FND07

abbrev MacNeille (P : Type u) [PartialOrder P] := Specs.JointFoundations.FND07.MacNeille P

abbrev macNeilleLattice (P : Type u) [PartialOrder P] : CompleteLattice (MacNeille P) :=
  Specs.JointFoundations.FND07.macNeilleLattice P

def principalCut (P : Type u) [PartialOrder P] : P ↪o MacNeille P :=
  Specs.JointFoundations.FND07.principalCut P

variable {P : Type u} [PartialOrder P]

theorem cut_sInf (S : Set (MacNeille P)) :
    (sInf S).val = ⋂₀ (Subtype.val '' S) := rfl

theorem cut_sSup (S : Set (MacNeille P)) :
    (sSup S).val = cutClosure P (⋃₀ (Subtype.val '' S)) := rfl

theorem cut_fixed (C : MacNeille P) : lowerBounds (upperBounds C.val) = C.val :=
  C.property.closure_eq

theorem principalCut_le_iff (C : MacNeille P) (p : P) :
    principalCut P p ≤ C ↔ p ∈ C.val := by
  constructor
  · intro h
    exact h (show p ∈ principalLower p from le_rfl)
  · intro hp x hx
    rw [← cut_fixed C]
    exact fun _ hq => le_trans (show x ≤ p from hx) (hq hp)

theorem principalCut_join {A : Set P} {s : P} (hs : IsJoin A s) :
    IsJoin (principalCut P '' A) (principalCut P s) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact (principalCut P).monotone (hs.1 ha)
  · intro C hC
    apply (principalCut_le_iff C s).2
    rw [← cut_fixed C]
    intro q hq
    apply hs.2
    intro a ha
    exact hq ((principalCut_le_iff C a).1 (hC ⟨a, ha, rfl⟩))

theorem principalCut_meet {A : Set P} {s : P} (hs : IsMeet A s) :
    IsMeet (principalCut P '' A) (principalCut P s) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact (principalCut P).monotone (hs.1 ha)
  · intro C hC x hx
    change x ≤ s
    apply hs.2
    intro a ha
    have h : C ≤ principalCut P a := hC ⟨a, ha, rfl⟩
    exact h hx

theorem cut_join_dense (C : MacNeille P) :
    sSup (principalCut P '' {p | principalCut P p ≤ C}) = C := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨p, hp, rfl⟩
    exact hp
  · intro p hp
    apply (principalCut_le_iff _ p).1
    exact le_sSup ⟨p, (principalCut_le_iff C p).2 hp, rfl⟩

theorem cut_meet_dense (C : MacNeille P) :
    sInf (principalCut P '' {p | C ≤ principalCut P p}) = C := by
  apply le_antisymm
  · intro p hp
    rw [← cut_fixed C]
    intro q hq
    have h : C ≤ principalCut P q := fun _ hx => hq hx
    have hl : sInf (principalCut P '' {p | C ≤ principalCut P p}) ≤ principalCut P q :=
      sInf_le ⟨q, h, rfl⟩
    exact hl hp
  · apply le_sInf
    rintro _ ⟨p, hp, rfl⟩
    exact hp

theorem cut_empty (P : Type u) [PartialOrder P] [IsEmpty P] :
    ∃! _C : MacNeille P, True := by
  refine ⟨⊤, trivial, fun C _ => Subtype.ext ?_⟩
  exact Set.ext fun x => isEmptyElim x

end JointFoundations.FND07

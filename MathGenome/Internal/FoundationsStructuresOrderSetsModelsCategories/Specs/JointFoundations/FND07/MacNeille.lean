import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C01_03
import Mathlib.Order.Bounds.Basic

universe u
namespace Specs.JointFoundations.FND07

abbrev MacNeille (P : Type u) [PartialOrder P] := (cutClosure P).Closeds

def MacNeilleType := ∀ (P : Type u) [PartialOrder P], Type u

instance macNeilleLattice (P : Type u) [PartialOrder P] : CompleteLattice (MacNeille P) :=
  (cutClosure P).gi.liftCompleteLattice

def macNeilleLatticeType := ∀ (P : Type u) [PartialOrder P], CompleteLattice (MacNeille P)

def principalCut (P : Type u) [PartialOrder P] : P ↪o MacNeille P where
  toFun p := ⟨principalLower p, (cutClosure P).isClosed_iff.mpr (by
    apply le_antisymm _ ((cutClosure P).le_closure _)
    intro x hx
    exact hx (show p ∈ upperBounds (principalLower p) from fun _ h => h))⟩
  inj' := by
    intro p q h
    have e : Set.Iic p = Set.Iic q := congrArg Subtype.val h
    exact le_antisymm (Set.Iic_subset_Iic.mp e.le) (Set.Iic_subset_Iic.mp e.ge)
  map_rel_iff' := Set.Iic_subset_Iic

def principalCutType := ∀ (P : Type u) [PartialOrder P], P ↪o MacNeille P

def cut_sInfType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (S : Set (MacNeille P)),
    (sInf S).val = ⋂₀ (Subtype.val '' S)

def cut_sSupType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (S : Set (MacNeille P)),
    (sSup S).val = cutClosure P (⋃₀ (Subtype.val '' S))

def principalCut_joinType : Prop :=
  ∀ {P : Type u} [PartialOrder P] {A : Set P} {s : P}, IsJoin A s →
    IsJoin (principalCut P '' A) (principalCut P s)

def principalCut_meetType : Prop :=
  ∀ {P : Type u} [PartialOrder P] {A : Set P} {s : P}, IsMeet A s →
    IsMeet (principalCut P '' A) (principalCut P s)

def cut_join_denseType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (C : MacNeille P),
    sSup (principalCut P '' {p | principalCut P p ≤ C}) = C

def cut_meet_denseType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (C : MacNeille P),
    sInf (principalCut P '' {p | C ≤ principalCut P p}) = C

def cut_emptyType : Prop :=
  ∀ (P : Type u) [PartialOrder P] [IsEmpty P], ∃! _C : MacNeille P, True

end Specs.JointFoundations.FND07

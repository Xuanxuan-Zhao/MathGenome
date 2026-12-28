import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData

/-! FND-07 D01. Quantifying over existing joins gives the relation on any
poset. In a dcpo every directed set has such a join. -/

universe u

namespace Specs.JointFoundations.FND07

def WayBelow {P : Type u} [PartialOrder P] (a x : P) : Prop :=
  ∀ D : Set P, Dir D → ∀ s : P, IsJoin D s → x ≤ s → ∃ d ∈ D, a ≤ d

def wayBelowSet {P : Type u} [PartialOrder P] (x : P) : Set P :=
  {a | WayBelow a x}

def wayAboveSet {P : Type u} [PartialOrder P] (a : P) : Set P :=
  {x | WayBelow a x}

def IsContinuousDcpo (P : Type u) [PartialOrder P] : Prop :=
  IsDcpo P ∧ ∀ x : P, Dir (wayBelowSet x) ∧ IsJoin (wayBelowSet x) x

def basisBelow {P : Type u} [PartialOrder P] (B : Set P) (x : P) : Set P :=
  B ∩ wayBelowSet x

def IsDcpoBasis {P : Type u} [PartialOrder P] (B : Set P) : Prop :=
  IsContinuousDcpo P ∧ ∀ x : P, Dir (basisBelow B x) ∧ IsJoin (basisBelow B x) x

def OrderCompact {P : Type u} [PartialOrder P] (k : P) : Prop :=
  WayBelow k k

def compactBelow {P : Type u} [PartialOrder P] (x : P) : Set P :=
  {k | OrderCompact k ∧ k ≤ x}

def IsAlgebraicDcpo (P : Type u) [PartialOrder P] : Prop :=
  IsDcpo P ∧ ∀ x : P, Dir (compactBelow x) ∧ IsJoin (compactBelow x) x

def WayBelowType := ∀ {P : Type u} [PartialOrder P], P → P → Prop
def wayBelowSetType := ∀ {P : Type u} [PartialOrder P], P → Set P
def wayAboveSetType := ∀ {P : Type u} [PartialOrder P], P → Set P
def IsContinuousDcpoType := ∀ (P : Type u) [PartialOrder P], Prop
def basisBelowType := ∀ {P : Type u} [PartialOrder P], Set P → P → Set P
def IsDcpoBasisType := ∀ {P : Type u} [PartialOrder P], Set P → Prop
def OrderCompactType := ∀ {P : Type u} [PartialOrder P], P → Prop
def compactBelowType := ∀ {P : Type u} [PartialOrder P], P → Set P
def IsAlgebraicDcpoType := ∀ (P : Type u) [PartialOrder P], Prop

end Specs.JointFoundations.FND07

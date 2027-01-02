import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GroundDyadic
universe u
namespace PC2D1.FND06.GroundSandwich
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open Core.Recursion FirstOrder.Language
open PC2D1.FND06.GroundCodes
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s2" x:max => some (some (x))
local notation "s3" x:max => some (some (some (x)))
local notation "s4" x:max => some (some (some (some (x))))
open PC2D1.FND06.GroundDyadic

def Gap {M : Type u} (E : M → M → Prop) (o a X n U : M) : Prop :=
  OpenTable E o a U ∧ ∃ V G, OpenTable E o a V ∧ OpenTable E o a G ∧
    MassBound E o a G n ∧ ∀ x, finiteSeq E a o x →
      (E x X → Inside E U x) ∧ (¬ E x X → Inside E V x) ∧
      (Inside E U x → Inside E V x → Inside E G x)

def Regular {M : Type u} (E : M → M → Prop) (o a X : M) : Prop :=
  ∀ n, E n o → ∃ U, Gap E o a X n U

variable {α : Type}
def tableF (o a U : α) :=
  Core.ball U (Core.bex (some o) (seqForm (s2 a) v0 v1))

def gapF (o a X n U : α) :=
  tableF o a U ⊓ Core.exist (Core.exist
    (tableF (s2 o) (s2 a) v1 ⊓ (tableF (s2 o) (s2 a) v0 ⊓
    (massForm (s2 o) (s2 a) v0 (s2 n) ⊓
      Core.univ ((seqForm (s3 a) (s3 o) v0).imp
        (((Core.mem v0 (s3 X)).imp (insideF (s3 U) v0)) ⊓
        (((Core.mem v0 (s3 X)).not.imp (insideF v2 v0)) ⊓
        ((insideF (s3 U) v0).imp ((insideF v2 v0).imp (insideF v1 v0))))))))))

def regularForm (o a X : α) :=
  Core.ball o (Core.exist (gapF (s2 o) (s2 a) (s2 X) v1 v0))

namespace Expected
def predicate := ∀ {M : Type u}, (M → M → Prop) → M → M → M → Prop
def formula := ∀ {α : Type}, α → α → α → Form α
def regularReal : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {α : Type} (v : α → M) (o a X : α),
    Core.satisfies E (regularForm o a X) v ↔ Regular E (v o) (v a) (v X)

def openRegular : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o a X U : M},
    SetTheory.models E Core.ZFC → leastInductive E o → Two E a → OpenTable E o a U →
    (∀ x, finiteSeq E a o x → (E x X ↔ Inside E U x)) → Regular E o a X

def complRegular : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o a X Y : M},
    SetTheory.models E Core.ZFC → leastInductive E o → Two E a → Regular E o a X →
    (∀ x, finiteSeq E a o x → (E x Y ↔ ¬ E x X)) → Regular E o a Y

def unionRegular : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o a X f : M},
    SetTheory.models E Core.ZFC → leastInductive E o → Two E a → graphOn E f o →
    (∀ i, E i o → ∀ Y, graphValue E f i Y → Regular E o a Y) →
    (∀ x, finiteSeq E a o x → (E x X ↔ ∃ i, E i o ∧ ∃ Y, graphValue E f i Y ∧ E x Y)) →
    Regular E o a X
end Expected
end PC2D1.FND06.GroundSandwich

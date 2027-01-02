import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GroundCodes
universe u
namespace PC2D1.FND06.GroundDyadic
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
def insideF {α : Type} (U x : α) : Form α :=
  Core.bex U (Core.subset v0 (some x))
variable {α : Type}
def cpF (a n k U p : α) :=
  Core.exist (seqForm (some a) (some n) v0 ⊓
    Core.exist ((seqForm (s2 a) (s2 k) v0 ⊓ insideF (s2 U) v0) ⊓
      Core.pair v1 v0 (s2 p)))

def countF (a n k U : α) :=
  Core.exist (Core.univ ((cpF (s2 a) (s2 n) (s2 k) (s2 U) v0).imp
    (Core.exist (seqForm (s3 a) (s3 k) v0 ⊓ Core.eval v2 v1 v0))) ⊓
    Core.univ (Core.univ (Core.univ
      ((cpF (s4 a) (s4 n) (s4 k) (s4 U) v2).imp
        ((cpF (s4 a) (s4 n) (s4 k) (s4 U) v1).imp
          ((Core.eval v3 v2 v0).imp ((Core.eval v3 v1 v0).imp (Core.eq v2 v1))))))))

def massForm (o a U n : α) :=
  Core.ball o (countF (some a) (some n) v0 (some U))

namespace Expected
def massReal : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {α : Type} (v : α → M) (o a U n : α),
    Core.satisfies E (massForm o a U n) v ↔ MassBound E (v o) (v a) (v U) (v n)

def compareFits : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop}, SetTheory.models E Core.ZFC →
    ∀ {P Q : M → Prop} {X Y : M}, (∀ x, E x X ↔ P x) → (∀ y, E y Y ↔ Q y) →
    Fits E P Q ∨ Fits E Q P

def liftBound : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o a U n k : M},
    SetTheory.models E Core.ZFC → leastInductive E o → E n o → E k o →
    (∀ x, E x U → finiteSeq E a k x) →
    Fits E (Copies E a n (fun x => E x U)) (finiteSeq E a k) → MassBound E o a U n

def unionBound : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o a n b U V : M},
    SetTheory.models E Core.ZFC → leastInductive E o → Two E a → E n o → nextSet E n b →
    OpenTable E o a U → OpenTable E o a V → MassBound E o a U b → MassBound E o a V b →
    ∃ W, OpenTable E o a W ∧ MassBound E o a W n ∧
      ∀ x, finiteSeq E a o x → Inside E U x ∨ Inside E V x → Inside E W x

def thinCover : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o a V n : M},
    SetTheory.models E Core.ZFC → leastInductive E o → OpenTable E o a V →
    ¬ Thick E o a V → E n o →
    ∃ W, OpenTable E o a W ∧ MassBound E o a W n ∧
      ∀ x, finiteSeq E a o x → ¬ Inside E V x → Inside E W x
end Expected
end PC2D1.FND06.GroundDyadic

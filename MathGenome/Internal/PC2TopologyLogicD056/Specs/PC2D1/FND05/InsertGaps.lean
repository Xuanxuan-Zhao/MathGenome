import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_01

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.InsertGaps
open EffectiveSyntax Presentation Enumeration

inductive Symbol : ℕ → Type
  | lt : Symbol 2

def lang : Language := ⟨fun _ => Empty, Symbol⟩

def structureOf {D : Type} (r : D → D → Prop) : lang.Structure D where
  funMap g := Empty.elim g
  RelMap | .lt => fun a => r (a 0) (a 1)

def usual := structureOf (fun a b : ℕ => a < b)

def key (k : ℕ → ℕ) (x : ℕ) :=
  if x % 2 = 0 then x else 2 * k (x / 2) + 1

def before (k : ℕ → ℕ) (a b : ℕ) := key k a < key k b

def DistinctEnumeration (k : ℕ → ℕ) : Prop :=
  Computable k ∧ Function.Injective k ∧ Set.range k = K ∧
  ∃ f t : ℕ → ℕ, Computable f ∧ Set.range f = K ∧ Computable t ∧
    ∀ s, k s = f (t s) ∧ ∀ m < t s, ∃ i < s, k i = f m

namespace Expected
def enumeration : Prop := K.Infinite ∧ ∃ k, DistinctEnumeration k

def construction : Prop := ∀ k, DistinctEnumeration k →
  (∀ n, key k (2*n) = 2*n) ∧ (∀ s, key k (2*s+1) = 2*k s+1) ∧
  (∀ x, {y | before k y x}.Finite) ∧
  (∀ n, (¬ ∃ x, before k (2*n) x ∧ before k x (2*n+2)) ↔ n ∉ K) ∧
  copy (structureOf (before k)) usual ∧
  (∀ S : Signature lang, fullComputable S (structureOf (before k))) ∧
  ¬ ∃ e : Iso (structureOf (before k)) usual, Computable (C04_01.isoFn e)

def obstruction : Prop := Nonempty (Signature lang) ∧
  ∀ S : Signature lang, fullComputable S usual ∧ ¬ computablyCategorical S usual
end Expected
end PC2D1.FND05.InsertGaps

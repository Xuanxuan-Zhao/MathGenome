import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Peano
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Logic.Function.Iterate

namespace Specs.JointFoundations.FND01.Counting

universe u

def succType := ZFSet.{u} → ZFSet.{u}
def succ (x : ZFSet) := insert x x

def inductiveSetType := ZFSet.{u} → Prop
def inductiveSet (I : ZFSet) : Prop := ∅ ∈ I ∧ ∀ x ∈ I, succ x ∈ I

def leastType := ZFSet.{u} → ZFSet.{u}
/-- Intersection of all inductive subsets, by separation inside I. -/
def least (I : ZFSet) := ZFSet.sep (fun x => ∀ J : ZFSet, J ⊆ I → inductiveSet J → x ∈ J) I

def numeralType := ℕ → ZFSet.{u}
def numeral (n : ℕ) : ZFSet.{u} := succ^[n] ∅

def infinity : Prop := inductiveSet ZFSet.omega.{u}

def construction : Prop :=
  ∀ I : ZFSet.{u}, inductiveSet I →
    inductiveSet (least I) ∧
    (∀ J : ZFSet, inductiveSet J → least I ⊆ J ∧ least I = least J) ∧
    ∀ x : ZFSet, x ∈ least I ↔ ∃ n, numeral n = x

def setLaws : Prop :=
  (∀ m n : ZFSet.{u}, m ∈ succ n ↔ m = n ∨ m ∈ n) ∧
  (∀ n : ZFSet.{u}, (∀ m ∈ n, m ⊆ n) → ZFSet.sUnion (succ n) = n) ∧
  ∀ I : ZFSet.{u}, inductiveSet I → ∀ n ∈ least I,
    n ⊆ least I ∧ (∀ m ∈ n, m ⊆ n) ∧ n ∉ n ∧
    (n ≠ ∅ → ∅ ∈ n ∧ ∃ m ∈ least I, succ m = n) ∧
    (∀ m ∈ n, succ m ∈ n ∨ succ m = n) ∧
    ∀ m ∈ least I, (m ∈ n ∨ m = n ∨ n ∈ m) ∧ (m ∈ n → m ≠ n ∧ n ∉ m)

def model : Prop :=
  ∀ I : ZFSet.{u}, inductiveSet I →
    let P := {x : ZFSet // x ∈ least I}
    ∃ (z : P) (s : P → P) (f : ℕ → P),
      z.val = ∅ ∧ (∀ x, (s x).val = succ x.val) ∧ Peano P z s ∧
      (∀ n, (f n).val = numeral n) ∧ Function.Bijective f ∧
      ∀ m n, m < n ↔ (f m).val ∈ (f n).val

end Specs.JointFoundations.FND01.Counting

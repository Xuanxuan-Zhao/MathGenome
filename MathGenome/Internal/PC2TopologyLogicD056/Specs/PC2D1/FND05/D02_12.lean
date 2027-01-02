import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.UniversalMachine
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Kraft
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CylinderWeight
import Mathlib.Data.ENat.Monoid

namespace PC2D1.FND05.D02_12
open BinaryTrees WordWeight PrefixMachine
open scoped ENat

def numeral (n : ℕ) : BitWord := List.replicate n true ++ [false]

def Optimal (U : Machine) : Prop :=
  Universal U ∧
  (∀ M : Machine, ∃ c : ℕ, ∀ u, complexity U u ≤ complexity M u + (c : ℕ∞)) ∧
  ∀ u, complexity U u < ⊤

def Description (U : Machine) : Prop :=
  ∃ (D : Machine) (t : BitWord),
    (∀ w u, u ∈ D.val w ↔ ∃ p, w = p ++ u ∧ numeral u.length ∈ U.val p) ∧
    (∀ w, U.val (t ++ w) = D.val w) ∧
    ∀ (n : ℕ) (u : BitWord), u.length = n →
      (∀ p : BitWord, numeral n ∈ U.val p →
        u ∈ U.val (t ++ p ++ u) ∧
        complexity U u ≤ (n : ℕ∞) + p.length + t.length) ∧
      complexity U u ≤ (n : ℕ∞) + complexity U (numeral n) + t.length

def PrefixWeight : Prop :=
  ∀ S : Set BitWord, PrefixFree S →
    openWeight (⋃ p : S, cylinder p.val) = ∑' p : S, wordWeight p.val

def Spec : Prop :=
  (∃ U : Machine, Optimal U ∧ Description U) ∧
  Function.Injective numeral ∧ Primrec (fun n => code (numeral n)) ∧
  Kraft.Spec ∧ PrefixWeight ∧ CylinderWeight.Expected.single ∧
  CylinderWeight.Expected.refinement ∧ CylinderWeight.Expected.presentation ∧
  CylinderWeight.Expected.subadditive ∧ CylinderWeight.Expected.disjointSum

end PC2D1.FND05.D02_12

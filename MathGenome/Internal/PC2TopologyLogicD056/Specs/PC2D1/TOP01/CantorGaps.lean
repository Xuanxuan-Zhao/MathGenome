import Mathlib.Topology.Instances.CantorSet
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open Set
namespace PC2D1.TOP01.CantorGaps

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Index := Σ n, Word n

def left {n : ℕ} (w : Word n) : ℝ :=
  ∑ j : Fin n, (if w j then (2 : ℝ) else 0) / 3 ^ (j.val + 1)

def width (n : ℕ) : ℝ := 1 / 3 ^ n

def retained {n : ℕ} (w : Word n) := Icc (left w) (left w + width n)

def lo (i : Index) := left i.2 + width (i.1 + 1)
def hi (i : Index) := left i.2 + 2 * width (i.1 + 1)
def gap (i : Index) := Ioo (lo i) (hi i)

namespace Specs

def base : Prop := (∀ w : Word 0, retained w = Icc 0 1) ∧ preCantorSet 0 = Icc 0 1
def stages : Prop := ∀ n, preCantorSet n = ⋃ w : Word n, retained w
def separated : Prop := ∀ n, Pairwise (fun u v : Word n => Disjoint (retained u) (retained v))
def intersection : Prop := cantorSet = (⋂ n, preCantorSet n) ∧
  cantorSet ⊆ Icc 0 1 ∧ IsClosed cantorSet
def complement : Prop := Icc 0 1 \ cantorSet = ⋃ i : Index, gap i
def disjointGaps : Prop := Pairwise (fun i j : Index => Disjoint (gap i) (gap j))
def endpoints : Prop := ∀ i, lo i ∈ cantorSet ∧ hi i ∈ cantorSet
def lengths : Prop := ∀ i, hi i - lo i = width (i.1 + 1) ∧ lo i < hi i
def finiteLarge : Prop := ∀ t : ℝ, 0 < t → {i : Index | t ≤ hi i - lo i}.Finite

end Specs
end PC2D1.TOP01.CantorGaps

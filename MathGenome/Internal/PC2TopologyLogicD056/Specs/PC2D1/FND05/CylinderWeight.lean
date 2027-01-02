import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.WordWeight
import Mathlib.Computability.Primrec.List
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace PC2D1.FND05.CylinderWeight
open BinaryTrees WordWeight
open SequenceTrees (Cantor)
open scoped ENNReal

def refineWords (L : List BitWord) (n : ℕ) : List BitWord :=
  (level n).filter (fun v => decide (∃ u ∈ L, v.take u.length = u))

def depth (L : List BitWord) : ℕ := L.foldl (fun n u => n + u.length) 0

def dyadic (L : List BitWord) : ℕ × ℕ :=
  ((refineWords L (depth L)).length, depth L)

namespace Expected
def refineWordsType := List BitWord → ℕ → List BitWord
def depthType := List BitWord → ℕ
def dyadicType := List BitWord → ℕ × ℕ

def single : Prop := ∀ u : BitWord, openWeight (cylinder u) = wordWeight u

def refinement : Prop := ∀ (L : List BitWord) (n : ℕ), (∀ u ∈ L, u.length ≤ n) →
  openWeight (⋃ u ∈ L, cylinder u) = (refineWords L n).length * lengthWeight n

def effective : Prop := Primrec dyadic ∧ Primrec₂ refineWords ∧
  ∀ L : List BitWord, openWeight (⋃ u ∈ L, cylinder u) =
    (dyadic L).1 * lengthWeight (dyadic L).2

def presentation : Prop := ∀ (ι : Type) (w : ι → BitWord),
  openWeight (⋃ i, cylinder (w i)) =
    ⨆ F : Finset ι, openWeight (⋃ i ∈ F, cylinder (w i))

def subadditive : Prop := ∀ (ι : Type) [Countable ι] (V : ι → Set Cantor),
  (∀ i, IsOpen (V i)) → openWeight (⋃ i, V i) ≤ ∑' i, openWeight (V i)

def disjointSum : Prop := ∀ (ι : Type) [Countable ι] (w : ι → BitWord),
  Pairwise (fun i j => Disjoint (cylinder (w i)) (cylinder (w j))) →
  openWeight (⋃ i, cylinder (w i)) = ∑' i, wordWeight (w i)
end Expected
end PC2D1.FND05.CylinderWeight

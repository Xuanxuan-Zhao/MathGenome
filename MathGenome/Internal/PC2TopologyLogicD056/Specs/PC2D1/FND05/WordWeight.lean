import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BinaryTrees
import Mathlib.Basic.ENNReal.BigOperators

namespace PC2D1.FND05.WordWeight
open BinaryTrees
open scoped ENNReal
noncomputable section

def lengthWeight (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ n

def wordWeight (u : BitWord) : ℝ≥0∞ := lengthWeight u.length

/-- On open sets, take all finite disjoint cylinder families inside the set. -/
def openWeight (V : Set SequenceTrees.Cantor) : ℝ≥0∞ :=
  ⨆ (F : Finset BitWord) (_ : (F : Set BitWord).PairwiseDisjoint BinaryTrees.cylinder)
    (_ : ∀ u ∈ F, BinaryTrees.cylinder u ⊆ V), ∑ u ∈ F, wordWeight u

abbrev Request := ℕ × BitWord

/-- A stage may issue one request or stay silent, including forever after a finite list. -/
abbrev RequestStream := ℕ → Option Request

def requestPartialWeight (r : RequestStream) (N : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, ((r i).elim 0 fun p => lengthWeight p.1)

/-- Summing by stage retains every occurrence, even for identical requests. -/
def requestWeight (r : RequestStream) : ℝ≥0∞ :=
  ⨆ N : ℕ, requestPartialWeight r N

namespace Expected
def lengthWeightType := ℕ → ℝ≥0∞
def wordWeightType := BitWord → ℝ≥0∞
def openWeightType := Set SequenceTrees.Cantor → ℝ≥0∞
def RequestType := Type
def RequestStreamType := Type
def requestPartialWeightType := RequestStream → ℕ → ℝ≥0∞
def requestWeightType := RequestStream → ℝ≥0∞
end Expected
end
end PC2D1.FND05.WordWeight

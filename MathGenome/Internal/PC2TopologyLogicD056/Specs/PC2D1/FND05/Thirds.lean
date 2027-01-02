import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CompactExamples
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RealOperations

namespace PC2D1.FND05.Thirds
open SequenceTrees MetricNames RationalCodes CompactExamples
noncomputable section
attribute [local instance] PiNat.metricSpace

def width (n : ℕ) : ℚ := (1/3 : ℚ)^n
def low (w : List Bool) : ℚ :=
  w.foldr (fun b r => ((if b then 2 else 0) + r) / 3) 0
def interval (w : List Bool) : Set ℝ :=
  Set.Icc (low w : ℝ) ((low w : ℝ) + width w.length)
def embed (x : Cantor) : ℝ := ⨆ n : ℕ, (low (initial x n) : ℝ)
def layer (T : BinaryTrees.BitTree) (n : ℕ) : Set ℝ :=
  {z | ∃ w ∈ T.val, w.length = n ∧ z ∈ interval w}

def geometrySpec : Prop :=
  (∀ (x : Cantor) n, low (initial x n) =
    ∑ i ∈ Finset.range n, (if x i then 2 else 0) * width (i+1)) ∧
  (∀ (w : List Bool) b, low (w ++ [b]) =
    low w + (if b then 2 else 0) * width (w.length+1)) ∧
  (∀ u v : List Bool, u.length = v.length → u ≠ v →
    ∀ a ∈ interval u, ∀ b ∈ interval v, (width u.length : ℝ) ≤ |a-b|) ∧
  (∀ x n, embed x ∈ interval (initial x n)) ∧
  (∀ x, embed x ∈ Set.Icc (0 : ℝ) 1) ∧ Topology.IsEmbedding embed

def treeSpec : Prop := ∀ T : BinaryTrees.BitTree,
  (∀ n, IsCompact (layer T n)) ∧ Antitone (layer T) ∧
  (⋂ n, layer T n) = embed '' SequenceTrees.body T

def effectiveSpec : Prop :=
  (∃ e, ∀ x p, Valid point p x → ∃ q, Oracle.computes e (graph p) q ∧
    Valid center q (embed x) ∧ ∀ h, Valid unitCenter q ⟨embed x,h⟩) ∧
  (∃ e, ∀ x p, Valid center p (embed x) →
    ∃ q, Oracle.computes e (graph p) q ∧ Valid point q x) ∧
  (∃ e, ∀ x p h, Valid unitCenter p ⟨embed x,h⟩ →
    ∃ q, Oracle.computes e (graph p) q ∧ Valid point q x)

end
end PC2D1.FND05.Thirds

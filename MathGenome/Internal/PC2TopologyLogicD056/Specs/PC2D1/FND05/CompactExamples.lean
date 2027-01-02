import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CompactData
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BinaryTrees

namespace PC2D1.FND05.CompactExamples
open MetricNames SequenceTrees CompactData
noncomputable section

attribute [local instance] PiNat.metricSpace

def pad (w : List Bool) : Cantor := fun i => w.getD i false

def point (i : ℕ) : Cantor := pad ((Encodable.decode (α := List Bool) i).getD [])

def intervalSpec : Prop := ComputablyCompact RationalCodes.unitCenter

def cantorSpec : Prop :=
  ComputablyCompact point ∧
  (∀ x : Cantor, dist x x = 0) ∧
  ∀ x y : Cantor, x ≠ y → dist x y = MetricNames.error (PiNat.firstDiff x y)

-- Finite input for every output coordinate, uniform in the coordinate.
def conversionSpec : Prop :=
  Computable₂ point ∧ Computable (@Encodable.encode (List Bool) _) ∧
  (∀ (x : Cantor) p, Valid point p x → ∀ n, point (p n) n = x n) ∧
  ∀ x : Cantor, Valid point (fun n => Encodable.encode (initial x (n+1))) x

def openSpec : Prop :=
  ∃ (ball : List Bool → ℕ) (word : ℕ → List Bool),
    Computable ball ∧ Computable word ∧
    (∀ w, basic point (ball w) = cylinder w) ∧
    (∀ k, cylinder (word k) = basic point k) ∧
    (∀ (s : ℕ → Option (List Bool)) U,
      OpenName point (fun t => ((s t).map (fun w => ball w + 1)).getD 0) U ↔
        ∀ x, x ∈ U ↔ ∃ t w, s t = some w ∧ x ∈ cylinder w) ∧
    ∀ (p : Name) U, OpenName point p U ↔
      ∀ x, x ∈ U ↔ ∃ t k, p t = k + 1 ∧ x ∈ cylinder (word k)

end
end PC2D1.FND05.CompactExamples

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic
import Mathlib.Data.PNat.Basic

namespace PC2D1.FND06.Projective

open PC2D1.FND06.Analytic
open PC2D1.FND05.SequenceTrees

universe u

/-- At depth k we have k projections of dual classes above the analytic base.
The ambient Polish space varies in the recursion. -/
private def sigmaDepth : ℕ → {X : Type u} → [TopologicalSpace X] →
    [PolishSpace X] → Set X → Prop
  | 0, _, _, _, A => analytic A
  | k + 1, X, _, _, A => project (dual (sigmaDepth k (X := X × Baire))) A

variable {X : Type u} [TopologicalSpace X] [PolishSpace X]

/-- Boldface Σ¹ₙ. The analytic base admits arbitrary closed witnesses,
so real parameters are unrestricted. -/
def sigma (n : ℕ+) (A : Set X) : Prop := sigmaDepth (n.val - 1) A

/-- Boldface Π¹ₙ. -/
def pi (n : ℕ+) (A : Set X) : Prop := dual (sigma n) A

/-- Boldface Δ¹ₙ. -/
def delta (n : ℕ+) (A : Set X) : Prop := sigma n A ∧ pi n A

/-- Membership on either side of some finite positive level. -/
def projective (A : Set X) : Prop := ∃ n : ℕ+, sigma n A ∨ pi n A

namespace Expected
def levelType := {X : Type u} → [TopologicalSpace X] → [PolishSpace X] → ℕ+ → Set X → Prop
def projectiveType := {X : Type u} → [TopologicalSpace X] → [PolishSpace X] → Set X → Prop
end Expected

end PC2D1.FND06.Projective

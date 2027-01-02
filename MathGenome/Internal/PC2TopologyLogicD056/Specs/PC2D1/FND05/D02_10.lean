import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Weihrauch

namespace PC2D1.FND05.D02_10
open MetricNames RationalCodes Weihrauch FND04.PairData

/-- The sequence of Baire points is stored by columns, at (coordinate, stage). -/
def settles (p : Name) (i v : ℕ) : Prop :=
  ∃ s, ∀ t ≥ s, p (pairT i t) = v

def limProblem : Problem :=
  ⟨{p | ∀ i, ∃ v, settles p i v}, fun p q => ∀ i, settles p i (q i)⟩

def supProblem : Problem :=
  ⟨{p | Monotone (fun s => rat (p s)) ∧ ∀ s, rat (p s) ∈ Set.Icc (0 : ℚ) 1},
   fun p q => ∃ x : ℝ, IsLUB (Set.range fun s => center (p s)) x ∧ Valid center q x⟩

def expected : Prop := Equivalent limProblem supProblem
end PC2D1.FND05.D02_10

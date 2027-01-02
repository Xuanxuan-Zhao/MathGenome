import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Specs.PC2D1.TOP01

def realIntervalCompact : Prop :=
  ∀ a b : ℝ, IsCompact (Set.Icc a b)

def euclideanClosedBoundedCompact : Prop :=
  ∀ (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))),
    IsClosed s → Bornology.IsBounded s → IsCompact s

end Specs.PC2D1.TOP01

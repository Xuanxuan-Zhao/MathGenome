import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Admissible

namespace Specs.JointGeometry.GEO13

/-- Every finitely supported family of nonnegative differences comes from
exactly one admissible sequence. -/
def DifferencesBijective : Prop :=
  Function.Bijective differences

def ExcessEqSumDifferences : Prop :=
  ∀ i : AdmissibleSequence, excess i = (differences i).sum (fun _ a => a)

def WeightEqWeightedDifferences : Prop :=
  ∀ i : AdmissibleSequence, weight i = (differences i).sum (fun k a => steenrodPart k * a)

/-- The degree of a partition associated to the difference family is its weight. -/
def AdmissibleWeightCard : Prop :=
  ∀ d : ℕ, Nat.card {i : AdmissibleSequence // weight i = d} =
    Nat.card (RestrictedPartition steenrodParts d)

/-- The coefficient counts multisets of allowed positive parts, including the
empty multiset in degree zero. -/
def CoeffHilbertProductEqPartitionCard : Prop :=
  ∀ (allowed : Set ℕ) (d : ℕ), PowerSeries.coeff d (hilbertProduct allowed) =
    (Nat.card (RestrictedPartition allowed d) : ℤ)

def HilbertProductUnion : Prop :=
  ∀ (A B : Set ℕ), Disjoint A B →
    hilbertProduct (A ∪ B) = hilbertProduct A * hilbertProduct B

def HilbertProductCancel : Prop :=
  ∀ (A B : Set ℕ), Disjoint A B → ∀ q : PowerSeries ℤ,
    hilbertProduct (A ∪ B) = hilbertProduct A * q ↔ q = hilbertProduct B

/-- The quotient in the bordism calculation removes precisely the Steenrod parts. -/
def HilbertProductBordismCancel : Prop :=
  ∀ q : PowerSeries ℤ,
    hilbertProduct Set.univ = hilbertProduct steenrodParts * q ↔
      q = hilbertProduct bordismParts

end Specs.JointGeometry.GEO13

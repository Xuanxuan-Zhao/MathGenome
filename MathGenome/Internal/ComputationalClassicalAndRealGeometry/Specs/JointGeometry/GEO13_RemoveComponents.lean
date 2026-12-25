import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RealAffine
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.Topology.MetricSpace.Basic

namespace Specs.GEO13_RemoveComponents

open Specs.JointGeometry.RealAffine

/-- A clopen real algebraic subset of a pure-dimensional nonsingular real
affine algebraic set has a nonsingular real algebraic complement. Purity
means every minimal prime of the real vanishing ideal has dimension `d`. -/
def RemoveComponents : Prop :=
  ∀ {n d : ℕ} {X P : Set (Point n)},
    isAlgebraic X →
    (∀ I ∈ (vanishingIdeal X).minimalPrimes,
      ringKrullDim (Poly n ⧸ I) = (d : WithBot ℕ∞)) →
    isNonsingular X →
    P ⊆ X → isAlgebraic P →
    IsClopen (Subtype.val ⁻¹' P : Set X) →
    isAlgebraic (X \ P) ∧ isNonsingular (X \ P)

end Specs.GEO13_RemoveComponents

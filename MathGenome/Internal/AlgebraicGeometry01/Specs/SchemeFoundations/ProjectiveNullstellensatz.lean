import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveSets
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Specs.SchemeFoundations.ProjectiveNullstellensatz

open ClassicalProjectiveSets
open ProjectiveDehomogenization (PolynomialRing)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous ideal of the projective zero locus is the radical of the saturation. -/
def VanishingIdealZeroLocusEqRadicalSaturation : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} (J : ProjectiveIdeal k n),
    (vanishingIdeal (zeroLocus J)).toIdeal = (saturation J.toIdeal).radical

/-- The radical after saturation is homogeneous for the total-degree grading. -/
def RadicalSaturationIsHomogeneous : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} (J : ProjectiveIdeal k n),
    (saturation J.toIdeal).radical.IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

/-- Projective vanishing ideals are saturated and radical. -/
def VanishingIdealIsSaturatedRadical : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} (W : Set (Point k n)),
    IsSaturated (vanishingIdeal W).toIdeal ∧ (vanishingIdeal W).toIdeal.IsRadical

/-- The actual projective assignments restrict to inverse inclusion-reversing maps. -/
def ClosedSetCorrespondence : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ},
    (∀ W : Set (Point k n), @IsClosed _ (zariskiTopology k n) W →
      IsSaturated (vanishingIdeal W).toIdeal ∧ (vanishingIdeal W).toIdeal.IsRadical ∧
        zeroLocus (vanishingIdeal W) = W) ∧
    (∀ J : ProjectiveIdeal k n, IsSaturated J.toIdeal → J.toIdeal.IsRadical →
      @IsClosed _ (zariskiTopology k n) (zeroLocus J) ∧ vanishingIdeal (zeroLocus J) = J) ∧
    (∀ W Z : Set (Point k n),
      @IsClosed _ (zariskiTopology k n) W → @IsClosed _ (zariskiTopology k n) Z →
      (W ⊆ Z ↔ vanishingIdeal Z ≤ vanishingIdeal W)) ∧
    (∀ I J : ProjectiveIdeal k n,
      IsSaturated I.toIdeal → I.toIdeal.IsRadical →
      IsSaturated J.toIdeal → J.toIdeal.IsRadical →
      (I ≤ J ↔ zeroLocus J ⊆ zeroLocus I))

/-- The empty classical projective closed set has the unit ideal. -/
def VanishingIdealEmpty : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ},
    vanishingIdeal (∅ : Set (Point k n)) = ⊤

/-- A homogeneous ideal presents the empty locus exactly when its saturation has unit radical. -/
def ZeroLocusEmptyIff : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} (J : ProjectiveIdeal k n),
    zeroLocus J = ∅ ↔ (saturation J.toIdeal).radical = ⊤

end Specs.SchemeFoundations.ProjectiveNullstellensatz

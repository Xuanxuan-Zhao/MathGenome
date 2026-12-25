import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ConjugationParity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CompactEuler
import Mathlib.Analysis.Normed.Lp.PiLp

namespace Specs.JointGeometry.GEO13_D02_06

open RealAffine GEO13_ConjugationParity GEO13_EulerIntegral
open _root_.JointGeometry.Homology.Specs

/-- The ambient coordinates carry the Euclidean norm for the radius. -/
def link {n : ℕ} (X : Set (Point n)) (a : Point n) (r : ℝ) : Set (Point n) :=
  {x ∈ X | ‖WithLp.toLp 2 (x - a)‖ = r}

/-- Small positive levels of a nonnegative regular function have even
compactly supported Euler characteristic under the compact sublevel hypothesis. -/
def regularFiberParityStatement : Prop :=
  ∀ {n : ℕ} {X : Set (Point n)} (f : X → ℝ), isAlgebraic X → isRegular f →
    (∀ x, 0 ≤ f x) →
    (∃ ε₀ > 0, IsCompact (f ⁻¹' Set.Icc 0 ε₀)) →
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → Even (eulerCharacteristic (realFiber f ε))

universe u

/-- Ordinary Euler parity for all sufficiently small Euclidean links. -/
def linkParityStatement : Prop :=
  ∀ {n : ℕ} {X : Set (Point n)} (a : Point n), isAlgebraic X → a ∈ X →
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ (F : Type u) [Field F],
      ∃ h : FiniteType F (fun j : ℕ => H F (TopCat.of (link X a r)) (j : ℤ)),
        Even (ordinaryEuler F (TopCat.of (link X a r)) h)

end Specs.JointGeometry.GEO13_D02_06

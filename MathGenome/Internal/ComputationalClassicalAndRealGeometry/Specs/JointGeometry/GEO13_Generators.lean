import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Characteristic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ProjectiveTangent

namespace JointGeometry.Generators.Specs

open JointGeometry.Smooth (Manifold IsClosedManifold)
open JointGeometry.ProjectiveTangent.Specs (RP orthogonalPairs)
open JointGeometry.Characteristic.Specs (characteristicNumber)
open _root_.Specs.JointGeometry.GEO13 (bordismParts)
open SmoothManifolds.Projective (projectiveManifold)

/-- The least nonzero binary digit is a power of two dividing
 `e + 1` with odd quotient. The remaining digits give the second projective dimension. -/
def oddDimensions_type : Prop :=
  ∀ e : ℕ, e ∈ bordismParts → Odd e →
    ∃ a b j : ℕ, e + 1 = a + b ∧ a = 2 ^ j ∧ a ∣ (e + 1) ∧ Odd ((e + 1) / a) ∧
      2 ≤ a ∧ a ≤ b ∧ a < e ∧ b < e ∧ Odd ((a + b).choose a)

/-- The projective-space representative in positive even dimension. -/
def projectiveNumber_type : Prop :=
  ∀ e : ℕ, 0 < e → Even e →
    ∃ h : IsClosedManifold (projectiveManifold e),
      characteristicNumber (projectiveManifold e) h (Nat.Partition.indiscrete e) = 1

/-- The mod-two top power-sum number of the actual orthogonal-pairs hypersurface. -/
def hypersurfaceNumber_type : Prop :=
  ∀ (a b : ℕ), 2 ≤ a → ∀ h : a ≤ b,
    ∃ (T : Manifold (a + b - 1) .euclidean (orthogonalPairs h))
      (hT : IsClosedManifold T),
      characteristicNumber T hT (Nat.Partition.indiscrete (a + b - 1)) =
        ((a + b).choose a : ZMod 2)

/-- Every permitted positive degree has a closed smooth representative with
top power-sum number one. -/
def existsGenerator_type : Prop :=
  ∀ e : ℕ, e ∈ bordismParts →
    ∃ (M : Type) (t : TopologicalSpace M) (S : @Manifold e .euclidean M t)
      (hS : IsClosedManifold S),
      characteristicNumber S hS (Nat.Partition.indiscrete e) = 1

end JointGeometry.Generators.Specs

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ComplexEuler

namespace Specs.JointGeometry.GEO13_D02_A03

open GEO13_ComplexEuler

/-- A complex constructible family over the first complex coordinate has
constant compactly supported Euler characteristic away from finitely many parameters. -/
def FiberEulerGenericConstancy : Prop :=
  ∀ {m : ℕ} {Z : Set (Fin (m + 1) → ℂ)}, IsComplexConstructible Z →
    ∃ (F : Set ℂ) (e : ℤ), F.Finite ∧
      ∀ t ∉ F, complexEulerCharacteristic {z : Fin m → ℂ | Fin.cons t z ∈ Z} = e

end Specs.JointGeometry.GEO13_D02_A03

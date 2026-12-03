import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DeterminantAndSKOne
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DualNumbers

/-! The dual-number calculation in B06. -/

universe u

namespace KTheoryFoundations.Specs.DualNumberKOne

open AbsoluteKOne (KOne)
open DeterminantAndSKOne (det)

local notation "Dual" => _root_.Specs.KTheoryFoundations.DualNumbers.ringValue
local notation "eps" => _root_.Specs.KTheoryFoundations.DualNumbers.epsValue

/-- A unit has unique coordinates `a * (1 + b * ε)`. The isomorphism on
`K₁` sends a class to the coordinates of its determinant. -/
def Calculation : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ units : (Dual k)ˣ ≃* (kˣ × Multiplicative k),
      ∃ kOne : KOne (Dual k) ≃* (kˣ × Multiplicative k),
        (∀ (a : kˣ) (b : k),
          (units.symm (a, Multiplicative.ofAdd b) : Dual k) =
            algebraMap k (Dual k) (a : k) * (1 + algebraMap k (Dual k) b * eps k)) ∧
        ∀ x : KOne (Dual k), kOne x = units (det (Dual k) x)

end KTheoryFoundations.Specs.DualNumberKOne

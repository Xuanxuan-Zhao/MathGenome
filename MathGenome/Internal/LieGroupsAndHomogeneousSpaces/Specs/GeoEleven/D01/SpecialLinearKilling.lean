import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.SpecialLinear
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanData

namespace Specs.GeoEleven.D01.SpecialLinearKilling

open Specs.GeoEleven.SpecialLinear

/-- The real Lie algebra of the determinant-one group in its matrix realization. -/
abbrev SLAlgebra (n : ℕ) := ↥(traceZeroValue n ℝ)

def killingFormType : Prop :=
  ∀ (n : ℕ) (_ : 1 ≤ n) (X Y : SLAlgebra n),
    killingForm ℝ (SLAlgebra n) X Y =
      2 * (n : ℝ) * Matrix.trace (X.val * Y.val)

def semisimpleType : Prop :=
  ∀ (n : ℕ), 1 ≤ n → LieAlgebra.radical ℝ (SLAlgebra n) = ⊥

/-- Negative transpose is a Cartan involution whose fixed space consists of skew matrices. -/
def cartanDataType : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∃ d : CartanData.Data (SLAlgebra n),
      (∀ X : SLAlgebra n, (d.theta X).val = -X.val.transpose) ∧
      ∀ X : SLAlgebra n, X ∈ CartanData.kValue (SLAlgebra n) d ↔ X.val.transpose = -X.val

end Specs.GeoEleven.D01.SpecialLinearKilling

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WittRelations
import Mathlib.NumberTheory.Padics.RingHoms

namespace IndexGeometry.TOP08.Witt
noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- The rational unit a / p^v viewed in the p-adic integers and reduced mod p. -/
def ReducedUnits (r : Line ℚ → Line (ZMod p)) : Prop :=
  ∀ a, ∃ u : ℤ_[p], IsUnit u ∧
    (u : ℚ_[p]) = (a.val : ℚ_[p]) / (p : ℚ_[p]) ^ padicValRat p a.val ∧
    (r a).val = PadicInt.toZMod u

def residueLine (r : Line ℚ → Line (ZMod p)) (a : Line ℚ) : List (Line (ZMod p)) :=
  if padicValRat p a.val % 2 = 0 then [] else [r a]

def residue (r : Line ℚ → Line (ZMod p)) (l : List (Line ℚ)) :=
  l.flatMap (residueLine p r)

/-- Homomorphism in the diagonal presentation, with equality of classes given by Stable. -/
def ResidueSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∃ r : Line ℚ → Line (ZMod p), ReducedUnits p r ∧
      (∀ l m, residue p r (l ++ m) = residue p r l ++ residue p r m) ∧
      ∀ l m, Stable l m → Stable (residue p r l) (residue p r m)

/-- The determinant in diagonal coordinates is the product of the lengths. -/
def detParity (l : List (Line ℚ)) : ZMod 2 :=
  (padicValRat 2 (l.map Subtype.val).prod : ℤ)

def DetParitySpec : Prop :=
  (∀ l m, detParity (l ++ m) = detParity l + detParity m) ∧
  ∀ l m, Stable l m → detParity l = detParity m

end
end IndexGeometry.TOP08.Witt

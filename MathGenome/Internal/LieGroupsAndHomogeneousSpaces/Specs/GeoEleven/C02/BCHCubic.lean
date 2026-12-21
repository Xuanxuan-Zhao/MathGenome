import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHPolynomials

/-! The first three homogeneous BCH terms in C02.05. -/

namespace Specs.GeoEleven.C02.BCHCubic

open Specs.GeoEleven.C02.BCHPolynomials (B)

universe u

def oneExpected : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (X Y : L),
    B 1 X Y = X + Y

def twoExpected : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (X Y : L),
    B 2 X Y = (1 / 2 : ℝ) • ⁅X, Y⁆

def threeExpected : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (X Y : L),
    B 3 X Y = (1 / 12 : ℝ) • ⁅X, ⁅X, Y⁆⁆ + (1 / 12 : ℝ) • ⁅Y, ⁅Y, X⁆⁆

end Specs.GeoEleven.C02.BCHCubic

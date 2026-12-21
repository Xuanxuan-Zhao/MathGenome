import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanData

/-! Lie algebra identities for the Cartan decomposition in GEO-11, D01.09. -/

namespace Specs.GeoEleven.D01.CartanAlgebra

open CartanData

universe u

def EigenspacesComplementary : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L),
    IsCompl (kValue L d) (pValue L d)

def KillingOrthogonal : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L)
    {x y : L}, x ∈ kValue L d → y ∈ pValue L d → killingFormValue L x y = 0

def KillingNegativeOnK : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L)
    {x : L}, x ∈ kValue L d → x ≠ 0 → killingFormValue L x x < 0

def KillingPositiveOnP : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L)
    {x : L}, x ∈ pValue L d → x ≠ 0 → 0 < killingFormValue L x x

def BracketKK : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L)
    {x y : L}, x ∈ kValue L d → y ∈ kValue L d → ⁅x, y⁆ ∈ kValue L d

def BracketKP : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L)
    {x y : L}, x ∈ kValue L d → y ∈ pValue L d → ⁅x, y⁆ ∈ pValue L d

def BracketPK : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L)
    {x y : L}, x ∈ pValue L d → y ∈ kValue L d → ⁅x, y⁆ ∈ pValue L d

def BracketPP : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L)
    {x y : L}, x ∈ pValue L d → y ∈ pValue L d → ⁅x, y⁆ ∈ kValue L d

def AutomorphismPreservesKilling : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (A : L ≃ₗ⁅ℝ⁆ L) (x y : L),
    killingFormValue L (A x) (A y) = killingFormValue L x y

def AutomorphismAdjoint : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L)
    (A : L ≃ₗ⁅ℝ⁆ L),
    adjointValue L d A.toLinearEquiv.toLinearMap =
      d.theta.toLinearEquiv.toLinearMap.comp
        (A.symm.toLinearEquiv.toLinearMap.comp d.theta.toLinearEquiv.toLinearMap)

def AdAdjoint : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] (d : Data L) (x : L),
    adjointValue L d (LieAlgebra.ad ℝ L x) = -LieAlgebra.ad ℝ L (d.theta x)

end Specs.GeoEleven.D01.CartanAlgebra

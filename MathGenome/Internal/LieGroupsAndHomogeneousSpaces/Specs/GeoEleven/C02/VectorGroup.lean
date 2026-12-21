import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential

open scoped ContDiff Manifold

namespace Specs.GeoEleven.VectorGroup

/-- Pull the coordinate norm back along a basis of an algebraic real vector space. -/
@[instance_reducible]
noncomputable def basisNormValue (E : Type*) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup E :=
  let e := (Module.finBasis ℝ E).equivFun
  NormedAddCommGroup.induced E (Fin (Module.finrank ℝ E) → ℝ) e e.injective

def basisNormType : Type _ :=
  ∀ (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    NormedAddCommGroup E

def basisNormedSpaceType : Type _ :=
  ∀ (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E],
    letI := basisNormValue E
    NormedSpace ℝ E

noncomputable def basisNormedSpaceValue : basisNormedSpaceType :=
  fun E _ _ _ => NormedSpace.induced ℝ E _ (Module.finBasis ℝ E).equivFun

/-- The global chart of the vector group is the identity in the underlying coordinates. -/
@[instance_reducible]
def chartedSpaceValue (E : Type*) [TopologicalSpace E] : ChartedSpace E (Multiplicative E) :=
  chartedSpaceSelf E

def chartedSpaceType : Type _ :=
  ∀ (E : Type*) [TopologicalSpace E], ChartedSpace E (Multiplicative E)

attribute [local instance] chartedSpaceValue


def isManifoldType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
    IsManifold 𝓘(ℝ, E) ∞ (Multiplicative E)

def lieGroupType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
    LieGroup 𝓘(ℝ, E) ∞ (Multiplicative E)

def topologyType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    T2Space (Multiplicative E) ∧ SecondCountableTopology (Multiplicative E)

def simplyConnectedType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E],
    ContractibleSpace (Multiplicative E) ∧ SimplyConnectedSpace (Multiplicative E)

def tangentCoordinatesType : Type _ :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Multiplicative E), TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E

/-- The identity chart identifies each tangent fiber with the original vector space. -/
noncomputable def tangentCoordinatesValue : tangentCoordinatesType :=
  fun {_} _ _ _ => ContinuousLinearEquiv.refl ℝ _

def bracket_eq_zeroType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : GroupLieAlgebra 𝓘(ℝ, E) (Multiplicative E)), ⁅v, w⁆ = 0

def exp_eqType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : GroupLieAlgebra 𝓘(ℝ, E) (Multiplicative E)),
    Exponential.expValue v = Multiplicative.ofAdd (tangentCoordinatesValue 1 v)

def linearMapType : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F),
    let g := fun x : Multiplicative E => Multiplicative.ofAdd (f x.toAdd)
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g ∧
    ∀ (x : Multiplicative E) (v : TangentSpace 𝓘(ℝ, E) x),
      tangentCoordinatesValue (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x v) =
        f (tangentCoordinatesValue x v)

end Specs.GeoEleven.VectorGroup

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusLattices

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.PeriodNormalization
set_option linter.overlappingInstances false
set_option linter.checkUnivs false

open CharacterDefs

local notation "τ" => (2 * Real.pi)

/-- The circle with parameter measured modulo one. -/
def circleNormalizationType : Prop :=
  ∃ e : UnitAddCircle ≃+ Additive Circle,
    (∀ t : ℝ, (e (t : UnitAddCircle)).toMul = Circle.exp (τ * t)) ∧
    Continuous e ∧ Continuous e.symm

section

variable (E T : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup T] [TopologicalSpace T] [ChartedSpace E T]

local notation "expT" => (fun x : E => Exponential.expValue (G := T) x)

/-- The integral span of the periods, equal to the set of periods for a torus. -/
def periodLatticeValue : Submodule ℤ E :=
  Submodule.span ℤ {x : E | expT x = 1}

variable {E T}

/-- The real character form in units of full turns. -/
noncomputable def realCharacterValue (χ : SmoothCharacterValue E T) : E →ₗ[ℝ] ℝ :=
  τ⁻¹ • (Complex.imLm.comp (characterDifferentialValue χ).toLinearMap)

end

def periodLatticeType := type_of% @periodLatticeValue
def realCharacterType := type_of% @realCharacterValue

section

variable (E T : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [hfin : FiniteDimensional ℝ E] [CommGroup T] [TopologicalSpace T] [ht2 : T2Space T]
  [hcount : SecondCountableTopology T] [ChartedSpace E T] [hman : IsManifold 𝓘(ℝ, E) ∞ T]
  [hlie : LieGroup 𝓘(ℝ, E) ∞ T] [hconn : ConnectedSpace T] [hcomp : CompactSpace T]
include hfin ht2 hcount hman hlie hconn hcomp

local notation "expT" => (fun x : E => Exponential.expValue (G := T) x)
local notation "Λ" => periodLatticeValue E T

def memPeriodLatticeFor : Prop :=
  ∀ x : E, x ∈ Λ ↔ expT x = 1

def periodRealificationFor : Prop :=
  ∃ e : ℝ ⊗[ℤ] Λ ≃ₗ[ℝ] E, ∀ (r : ℝ) (x : Λ), e (r ⊗ₜ[ℤ] x) = r • (x : E)

def realCharacterFormulaFor : Prop :=
  ∀ (χ : SmoothCharacterValue E T) (x : E),
    characterHomValue χ (expT x) = Circle.exp (τ * realCharacterValue χ x) ∧
    characterDifferentialValue χ x = (τ : ℂ) * Complex.I * (realCharacterValue χ x : ℂ)

/-- Cocharacters correspond to periods by their full-turn velocity.
Characters correspond to integer-valued linear maps on the period lattice. -/
def latticeIdentificationsFor : Prop :=
  ∃ (c : SmoothCocharacterValue E T ≃+ Λ)
    (a : SmoothCharacterValue E T ≃+ (Λ →ₗ[ℤ] ℤ)),
    (∀ (cochar : SmoothCocharacterValue E T) (t : ℝ),
      cocharacterHomValue cochar (Circle.exp (τ * t)) = expT (t • (c cochar : E))) ∧
    (∀ χ : SmoothCharacterValue E T,
      (∀ x : Λ, realCharacterValue χ (x : E) = (a χ x : ℝ)) ∧
      (∀ l : E →ₗ[ℝ] ℝ, (∀ x : Λ, l (x : E) = (a χ x : ℝ)) → l = realCharacterValue χ)) ∧
    (∀ (χ : SmoothCharacterValue E T) (cochar : SmoothCocharacterValue E T),
      a χ (c cochar) = characterPairingValue χ cochar ∧
      complexCharacterDifferentialValue χ
        (((τ : ℂ) * Complex.I)⁻¹ ⊗ₜ[ℝ] (show TangentSpace 𝓘(ℝ, E) (1 : T) from (c cochar : E))) =
          (a χ (c cochar) : ℂ))

end

def memPeriodLatticeType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T], memPeriodLatticeFor E T

def periodRealificationType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T], periodRealificationFor E T

def realCharacterFormulaType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T], realCharacterFormulaFor E T

def latticeIdentificationsType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T], latticeIdentificationsFor E T

end Specs.GeoEleven.PeriodNormalization

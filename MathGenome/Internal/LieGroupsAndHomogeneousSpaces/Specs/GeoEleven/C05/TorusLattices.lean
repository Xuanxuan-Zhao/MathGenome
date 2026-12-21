import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CharacterDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential
import Mathlib.LinearAlgebra.Basis.Basic

open scoped Manifold ContDiff
open Module
open Specs.GeoEleven.CharacterDefs

namespace Specs.GeoEleven.TorusLattices
set_option linter.overlappingInstances false


section

variable (E T : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [hfin : FiniteDimensional ℝ E] [CommGroup T] [TopologicalSpace T] [ht2 : T2Space T]
  [hcount : SecondCountableTopology T] [ChartedSpace E T] [hman : IsManifold 𝓘(ℝ, E) ∞ T]
  [hlie : LieGroup 𝓘(ℝ, E) ∞ T] [hconn : ConnectedSpace T] [hcomp : CompactSpace T]
include hfin ht2 hcount hman hlie hconn hcomp

local notation "expT" => (fun x : E => Exponential.expValue (G := T) x)
local notation "τ" => (2 * Real.pi)

/-- The differential and the pullback of every character, in radians. -/
def characterLinearFormFor : Prop :=
  ∀ χ : SmoothCharacterValue E T, ∃! l : E →ₗ[ℝ] ℝ,
    (∀ x : E, expT x = 1 → ∃ n : ℤ, l x = (n : ℝ) * τ) ∧
    (∀ x : E, characterHomValue χ (expT x) = Circle.exp (l x)) ∧
    ∀ x : E, characterDifferentialValue χ x = (l x : ℂ) * Complex.I

/-- Every real form integral in radians on the period lattice descends uniquely. -/
def characterDescentFor : Prop :=
  ∀ l : E →ₗ[ℝ] ℝ, (∀ x : E, expT x = 1 → ∃ n : ℤ, l x = (n : ℝ) * τ) →
    ∃! χ : SmoothCharacterValue E T,
      ∀ x : E, characterHomValue χ (expT x) = Circle.exp (l x)

/-- Every smooth cocharacter has a unique velocity in the rescaled period lattice. -/
def cocharacterVelocityFor : Prop :=
  ∀ c : SmoothCocharacterValue E T, ∃! v : E,
    expT (τ • v) = 1 ∧ ∀ t : ℝ, cocharacterHomValue c (Circle.exp t) = expT (t • v)

/-- Every vector in the rescaled period lattice descends uniquely. -/
def cocharacterDescentFor : Prop :=
  ∀ v : E, expT (τ • v) = 1 →
    ∃! c : SmoothCocharacterValue E T,
      ∀ t : ℝ, cocharacterHomValue c (Circle.exp t) = expT (t • v)

def pairingIntegerFor : Prop :=
  ∀ (χ : SmoothCharacterValue E T) (c : SmoothCocharacterValue E T)
    (l : E →ₗ[ℝ] ℝ) (v : E),
    (∀ x : E, characterHomValue χ (expT x) = Circle.exp (l x)) →
    (∀ t : ℝ, cocharacterHomValue c (Circle.exp t) = expT (t • v)) →
    (∃! n : ℤ, IsCharacterPairingValue χ c n) ∧
      (characterPairingValue χ c : ℝ) = l v

/-- In integral coordinates the canonical pairing is the dot product.
This exhibits both groups as free lattices of the torus dimension and
identifies each with the full integral dual of the other. -/
def perfectPairingFor : Prop :=
  ∃ (a : SmoothCharacterValue E T ≃+ (Fin (finrank ℝ E) → ℤ))
    (b : SmoothCocharacterValue E T ≃+ (Fin (finrank ℝ E) → ℤ)),
    ∀ χ c, characterPairingValue χ c = ∑ i, a χ i * b c i

end

def characterLinearFormType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T], characterLinearFormFor E T

def characterDescentType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T], characterDescentFor E T

def cocharacterVelocityType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T], cocharacterVelocityFor E T

def cocharacterDescentType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T], cocharacterDescentFor E T

def pairingIntegerType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T], pairingIntegerFor E T

def perfectPairingType : Prop :=
  ∀ {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] [LieGroup 𝓘(ℝ, E) ∞ T]
    [ConnectedSpace T] [CompactSpace T], perfectPairingFor E T

end Specs.GeoEleven.TorusLattices

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions
import Mathlib.RepresentationTheory.Irreducible

namespace Specs.GeoEleven.D03.UnitarySchur

open AN06.Groups
open ComplexActions

universe u v w

/-- A nonzero intertwiner of finite-dimensional irreducible complex representations
is a linear isomorphism. -/
def intertwinerBijectiveProp : Prop :=
  ∀ {G : Type u} {V : Type v} {W : Type w} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (T : Hom ρ σ), T ≠ 0 → Function.Bijective T

/-- Every intertwining endomorphism is scalar. -/
def intertwinerScalarProp : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [Representation.IsIrreducible ρ] (T : Hom ρ ρ),
    ∃ c : ℂ, ∀ x : V, T x = c • x

/-- Closed-subspace and algebraic irreducibility agree in finite dimension. -/
def unitaryIrreducibleIffProp : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : UnitaryRepresentation G V),
    ρ.IsIrreducible ↔ Representation.IsIrreducible (unitaryToRepresentation ρ)

/-- Algebraic equivalence between finite-dimensional irreducible unitary
representations is equivalent to unitary equivalence. -/
def unitaryEquivalentIffProp : Prop :=
  ∀ {G : Type u} {V : Type v} {W : Type w} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : UnitaryRepresentation G V) (σ : UnitaryRepresentation G W),
    ρ.IsIrreducible → σ.IsIrreducible →
    (Nonempty (RepresentationEquiv (unitaryToRepresentation ρ) (unitaryToRepresentation σ)) ↔
      ρ.Equivalent σ)

/-- The Hom space has dimension one for equal unitary types and dimension zero
for distinct unitary types. -/
def unitaryHomFinrankProp : Prop :=
  ∀ {G : Type u} {V : Type v} {W : Type w} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : UnitaryRepresentation G V) (σ : UnitaryRepresentation G W),
    ρ.IsIrreducible → σ.IsIrreducible →
    let n := Module.finrank ℂ (Hom (unitaryToRepresentation ρ) (unitaryToRepresentation σ))
    (ρ.Equivalent σ → n = 1) ∧ (¬ ρ.Equivalent σ → n = 0)

end Specs.GeoEleven.D03.UnitarySchur

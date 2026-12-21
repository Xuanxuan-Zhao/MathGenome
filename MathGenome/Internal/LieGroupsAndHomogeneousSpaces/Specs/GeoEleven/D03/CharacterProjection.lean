import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.BochnerTranslations
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.FixedProjection

namespace Specs.GeoEleven.D03.CharacterProjection

open _root_.AN06.Groups (UnitaryRepresentation)
open _root_.AN06.Groups.Haar (compactHaar)
open MeasureTheory
open BochnerTranslations ComplexActions

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

/-- Conjugation pullback, expressed on almost-everywhere classes. -/
def IsConjugationRepresentation (U : UnitaryRepresentation G (HaarL2 G ℂ)) : Prop :=
  ∀ (a : G) (f : HaarL2 G ℂ),
    (U a f : G → ℂ) =ᵐ[compactHaar G] fun g => f (a⁻¹ * g * a)

set_option linter.checkUnivs false in
def isConjugationRepresentationType := type_of% (@IsConjugationRepresentation)

def conjugationRepresentationExists : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G],
    ∃ U : UnitaryRepresentation G (HaarL2 G ℂ), IsConjugationRepresentation U

/-- The fixed closed subspace consists of the conjugation-invariant classes. -/
def mem_classFunctions : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    ∀ (U : UnitaryRepresentation G (HaarL2 G ℂ)), IsConjugationRepresentation U →
    ∀ f : HaarL2 G ℂ, f ∈ FixedProjection.fixedSubmodule U ↔
      ∀ a : G, (fun g => f (a⁻¹ * g * a)) =ᵐ[compactHaar G] f

/-- The orthogonal projection is the Hilbert-space Haar average. -/
def conjugationProjection_apply : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    ∀ (U : UnitaryRepresentation G (HaarL2 G ℂ)), IsConjugationRepresentation U →
    ∀ f : HaarL2 G ℂ,
      FixedProjection.fixedProjection U f = ∫ a, U a f ∂compactHaar G

/-- On continuous vectors the projection has the pointwise conjugation-average representative. -/
def conjugationProjection_continuous : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G],
    ∀ (U : UnitaryRepresentation G (HaarL2 G ℂ)), IsConjugationRepresentation U →
    ∀ f : C(G, ℂ), ∃ F : C(G, ℂ),
      (∀ g : G, F g = ∫ a, f (a⁻¹ * g * a) ∂compactHaar G) ∧
      FixedProjection.fixedProjection U (continuousToL2 G ℂ f) = continuousToL2 G ℂ F

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ι : Type*} [Fintype ι]

/-- Coefficients in an orthonormal basis as continuous functions. -/
def coefficient (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis ι ℂ V)
    (i j : ι) : C(G, ℂ) :=
  ⟨matrixCoefficient ρ b i j,
    continuous_const.inner (ρ.continuous_orbit (b j))⟩

set_option linter.checkUnivs false in
def coefficientType := type_of% (@coefficient)

/-- Each coefficient projects to its normalized diagonal character, as an L² class. -/
def conjugationProjection_coefficient : Prop := by
  classical
  exact
    ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
      {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      {ι : Type*} [Fintype ι],
    ∀ (U : UnitaryRepresentation G (HaarL2 G ℂ)), IsConjugationRepresentation U →
    ∀ (ρ : UnitaryRepresentation G V), ρ.IsIrreducible →
    ∀ (b : OrthonormalBasis ι ℂ V) (i j : ι), ∃ F : C(G, ℂ),
      (∀ g : G, F g = if i = j then
        character (unitaryToRepresentation ρ) g / (Module.finrank ℂ V : ℂ) else 0) ∧
      FixedProjection.fixedProjection U (continuousToL2 G ℂ (coefficient ρ b i j)) =
        continuousToL2 G ℂ F

end

end Specs.GeoEleven.D03.CharacterProjection

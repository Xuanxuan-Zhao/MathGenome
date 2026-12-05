import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.PeterWeyl
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CharacterData

namespace AN06.Groups.CompactAbelianCharacterSpecs

universe u v

/-- The circle character viewed as a complex-valued continuous function. -/
noncomputable def characterContinuous {G : Type u} [TopologicalSpace G] [Monoid G]
    (χ : PontryaginDual G) : C(G, ℂ) :=
  ⟨fun x => (χ x : ℂ), continuous_subtype_val.comp (map_continuous χ)⟩

def characterContinuousType :=
  {G : Type u} → [TopologicalSpace G] → [Monoid G] → PontryaginDual G → C(G, ℂ)

def irreducibleMatrixDimension : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [CommGroup G] (π : IrreducibleMatrixModel G), π.dim = 1

/-- The scalar of a one-dimensional irreducible is a continuous circle character. -/
def modelCharacter : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [CommGroup G] (π : IrreducibleMatrixModel G),
    ∃ χ : PontryaginDual G, ∀ x,
      (π.representation x).val = (χ x : ℂ) • (1 : Matrix (Fin π.dim) (Fin π.dim) ℂ)

/-- Conversely every character gives an actual one-dimensional irreducible model. -/
def characterModel : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Monoid G] (χ : PontryaginDual G),
    ∃ π : IrreducibleMatrixModel G, π.dim = 1 ∧ ∀ x,
      (π.representation x).val = (χ x : ℂ) • (1 : Matrix (Fin π.dim) (Fin π.dim) ℂ)

def irreducibleDimension : Prop :=
  ∀ {G : Type u} {V : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : UnitaryRepresentation G V),
    ρ.IsIrreducible → Module.finrank ℂ V = 1

/-- The unitary dual identifies with the actual character group, with no choice
of phase in the identification of the matrix coefficients. -/
def unitaryDualEquivCharacters : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [CommGroup G],
    ∃ e : UnitaryDual G ≃ PontryaginDual G, ∀ (π : UnitaryDual G) (i j : Fin π.dim),
      compactMatrixCoefficient (⟨π, i, j⟩ : CoefficientIndex G) = characterContinuous (e π)

/-- The same identification on the Peter–Weyl basis indices. -/
def coefficientIndexEquivCharacters : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [CommGroup G],
    ∃ e : CoefficientIndex G ≃ PontryaginDual G, ∀ i,
      compactMatrixCoefficient i = characterContinuous (e i)

def uniformDensity : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G],
    Dense (Submodule.span ℂ (Set.range (characterContinuous (G := G))) : Set C(G, ℂ))

def l2Density : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    Dense (Submodule.span ℂ (Set.range fun χ : PontryaginDual G =>
      compactContinuousToLp G 2 (characterContinuous χ)) : Set (CompactL2 G))

def orthonormalCharacters : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    Orthonormal ℂ (fun χ : PontryaginDual G => compactContinuousToLp G 2 (characterContinuous χ))

def hilbertBasis : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    ∃ b : HilbertBasis (PontryaginDual G) ℂ (CompactL2 G), ∀ χ,
      b χ = compactContinuousToLp G 2 (characterContinuous χ)

def charactersSeparatePoints : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] ⦃x y : G⦄, x ≠ y →
    ∃ χ : PontryaginDual G, χ x ≠ χ y

def discreteDual : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [CommGroup G] [CompactSpace G],
    Nonempty (DiscreteTopology (PontryaginDual G))

end AN06.Groups.CompactAbelianCharacterSpecs

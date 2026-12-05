import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactContinuousSmoothing
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.SchurOrthogonality
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace AN06.Groups.PeterWeylSpecs

universe u v

open SchurOrthogonalitySpecs (modelCoefficient)

section Representatives

variable {G : Type u} [TopologicalSpace G] [Group G] {I : Type v}

/-- Rows and columns in the coordinates of a family of irreducible models. -/
abbrev RepresentativeCoefficientIndex (rep : I → IrreducibleMatrixModel G) :=
  Σ p : I, Fin (rep p).dim × Fin (rep p).dim

/-- Every irreducible model is unitarily equivalent to a member of the family. -/
def Exhaustive (rep : I → IrreducibleMatrixModel G) : Prop :=
  ∀ π : IrreducibleMatrixModel G,
    ∃ p : I, UnitarilyEquivalent π.representation.act (rep p).representation.act

end Representatives

/-- The finite complex span of the chosen matrix coefficients is uniformly dense. -/
def uniformDensity : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    Dense (Submodule.span ℂ (Set.range (compactMatrixCoefficient (G := G))) : Set C(G, ℂ))

/-- The same matrix coefficients, as classes for Haar probability, span a dense subspace of L². -/
def l2Density : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    Dense (Submodule.span ℂ
      (Set.range fun i : CoefficientIndex G => compactContinuousToLp G 2 (compactMatrixCoefficient i))
        : Set (CompactL2 G))

/-- The Hilbert basis is the Schur family, with each coefficient scaled by the
square root of the dimension of its representation. -/
def hilbertBasis : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    ∃ b : HilbertBasis (CoefficientIndex G) ℂ (CompactL2 G),
      ∀ i, b i = compactContinuousToLp G 2
        ((Real.sqrt (i.1.dim : ℝ) : ℂ) • compactMatrixCoefficient i)

/-- For any exhaustive choice of irreducible models, the coefficients span a
uniformly dense subspace of the continuous functions. -/
def uniformDensityRepresentatives : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (I : Type v) (rep : I → IrreducibleMatrixModel G), Exhaustive rep →
    Dense (Submodule.span ℂ (Set.range fun i : RepresentativeCoefficientIndex rep =>
      modelCoefficient (rep i.1) i.2.1 i.2.2) : Set C(G, ℂ))

/-- The coefficients of any exhaustive choice also have dense span in Haar L². -/
def l2DensityRepresentatives : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (I : Type v) (rep : I → IrreducibleMatrixModel G), Exhaustive rep →
    Dense (Submodule.span ℂ (Set.range fun i : RepresentativeCoefficientIndex rep =>
      compactContinuousToLp G 2 (modelCoefficient (rep i.1) i.2.1 i.2.2)) : Set (CompactL2 G))

/-- For every choice of one irreducible model per class, the normalized
coefficients are a Hilbert basis of Haar L². -/
def hilbertBasisRepresentatives : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (I : Type v) (rep : I → IrreducibleMatrixModel G), Exhaustive rep →
    (∀ ⦃p q⦄, p ≠ q →
      ¬ UnitarilyEquivalent (rep p).representation.act (rep q).representation.act) →
    ∃ b : HilbertBasis (RepresentativeCoefficientIndex rep) ℂ (CompactL2 G),
      ∀ i, b i = compactContinuousToLp G 2
        ((Real.sqrt ((rep i.1).dim : ℝ) : ℂ) • modelCoefficient (rep i.1) i.2.1 i.2.2)

end AN06.Groups.PeterWeylSpecs

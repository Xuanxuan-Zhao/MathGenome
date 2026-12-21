import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactRightRegular
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace Specs.GeoEleven.D03.CompactHarmonics

open _root_.AN06.Groups MeasureTheory
open scoped ComplexConjugate ContDiff Manifold

universe u v w e

section Coefficients

variable {G : Type u} [Group G] [TopologicalSpace G]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}

/-- The paper's matrix coefficient as a continuous function. -/
noncomputable def continuousCoefficient (ρ : UnitaryRepresentation G V)
    (b : OrthonormalBasis (Fin d) ℂ V) (i j : Fin d) : C(G, ℂ) :=
  ⟨ComplexActions.matrixCoefficient ρ b i j,
    continuous_const.inner (ρ.continuous_orbit (b j))⟩

set_option linter.checkUnivs false in
def continuousCoefficientType := type_of% (@continuousCoefficient)

end Coefficients

/-- Haar probability on a compact Lie group agrees with the compact-group normalization. -/
def haarProbability_eq : Prop :=
  ∀ {E : Type e} {G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [CompactSpace G]
    (hG : LieGroups.RealLieGroupValue E G),
    letI : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    ∀ μ : Measure G, Specs.D11.Ch21.HaarDefinition.leftHaarValue μ → μ Set.univ = 1 →
      μ = compactHaarMeasure G

def selfOrthogonality : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (ρ : UnitaryRepresentation G V), ρ.IsIrreducible →
    ∀ (b : OrthonormalBasis (Fin d) ℂ V) (i j k l : Fin d),
      (∫ g, continuousCoefficient ρ b i j g * conj (continuousCoefficient ρ b k l g)
        ∂compactHaarMeasure G) = if i = k ∧ j = l then (d : ℂ)⁻¹ else 0

def inequivalentOrthogonality : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} {W : Type w}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {d f : ℕ}
    (ρ : UnitaryRepresentation G V) (σ : UnitaryRepresentation G W),
    ρ.IsIrreducible → σ.IsIrreducible → ¬ ρ.Equivalent σ →
    ∀ (b : OrthonormalBasis (Fin d) ℂ V) (c : OrthonormalBasis (Fin f) ℂ W)
      (i j : Fin d) (k l : Fin f),
      (∫ g, continuousCoefficient ρ b i j g * conj (continuousCoefficient σ c k l g)
        ∂compactHaarMeasure G) = 0

/-- An arbitrary unitary model and orthonormal basis for each class in the dual. -/
def uniformDensity : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (V : UnitaryDual G → Type v)
    [_nV : ∀ p, NormedAddCommGroup (V p)] [_iV : ∀ p, InnerProductSpace ℂ (V p)]
    (d : UnitaryDual G → ℕ) (ρ : ∀ p, UnitaryRepresentation G (V p))
    (b : ∀ p, OrthonormalBasis (Fin (d p)) ℂ (V p)),
    (∀ p, UnitarilyEquivalent (fun g x => ρ p g x) p.representation.act) →
    Dense (Submodule.span ℂ (Set.range fun a : Σ p : UnitaryDual G, Fin (d p) × Fin (d p) =>
      continuousCoefficient (ρ a.1) (b a.1) a.2.1 a.2.2) : Set C(G, ℂ))

/-- The normalized coefficient classes themselves are the Hilbert basis vectors. -/
def hilbertBasis : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (V : UnitaryDual G → Type v)
    [_nV : ∀ p, NormedAddCommGroup (V p)] [_iV : ∀ p, InnerProductSpace ℂ (V p)]
    (d : UnitaryDual G → ℕ) (ρ : ∀ p, UnitaryRepresentation G (V p))
    (b : ∀ p, OrthonormalBasis (Fin (d p)) ℂ (V p)),
    (∀ p, UnitarilyEquivalent (fun g x => ρ p g x) p.representation.act) →
    ∃ B : HilbertBasis (Σ p : UnitaryDual G, Fin (d p) × Fin (d p)) ℂ (CompactL2 G),
      ∀ a, B a = compactContinuousToLp G 2
        ((Real.sqrt (d a.1 : ℝ) : ℂ) • continuousCoefficient (ρ a.1) (b a.1) a.2.1 a.2.2)


end Specs.GeoEleven.D03.CompactHarmonics

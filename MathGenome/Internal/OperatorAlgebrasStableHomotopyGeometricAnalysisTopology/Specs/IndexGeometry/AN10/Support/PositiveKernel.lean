import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Haar
import Mathlib.Analysis.InnerProductSpace.Completion

namespace IndexGeometry.AN10.PositiveKernel.Spec
open Haar.Spec
open scoped ComplexConjugate ComplexOrder InnerProductSpace
universe u v w

def PositiveType {G : Type u} [Group G] [TopologicalSpace G] (b : G → ℂ) : Prop :=
  Continuous b ∧ ∀ (ι : Type u) [Fintype ι] (s : ι → G) (c : ι → ℂ),
    0 ≤ ∑ i, ∑ j, conj (c i) * c j * b ((s i)⁻¹ * s j)

def realization : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (b : G → ℂ),
    PositiveType b ↔ ∃ (H : Type u) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (U : UnitaryRep G H) (ξ : H),
      StronglyContinuous U ∧ Cyclic U ξ ∧ ∀ s, b s = ⟪ξ, U s ξ⟫_ℂ

def coefficient : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : UnitaryRep G H) (ξ : H), StronglyContinuous U →
    PositiveType (fun s => ⟪ξ, U s ξ⟫_ℂ)

def uniqueness : Prop :=
  ∀ {G : Type u} [Group G]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : UnitaryRep G H) (ξ : H) (V : UnitaryRep G K) (η : K),
    Cyclic U ξ → Cyclic V η → (∀ s, ⟪ξ, U s ξ⟫_ℂ = ⟪η, V s η⟫_ℂ) →
    ∃ T : H ≃ₗᵢ[ℂ] K, T ξ = η ∧ ∀ s x, T (U s x) = V s (T x)

end IndexGeometry.AN10.PositiveKernel.Spec

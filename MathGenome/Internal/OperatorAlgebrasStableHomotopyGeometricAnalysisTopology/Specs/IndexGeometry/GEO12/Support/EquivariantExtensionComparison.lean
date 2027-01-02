import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantPatchComparison
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open ExpandedFA.Fredholm Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}



namespace ComparisonSpec

def identityExtension : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold}
    [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
    {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} (p : Seam a b),
    ∃ i : D01_02.Inclusion U U, i.f = id ∧
      (∀ (g : G) x, i.f (g • x) = g • i.f x) ∧ Nonempty (Extension i p p)

def extensionComparison : Prop :=
  cutoffSpec → splittingSpec → bundleSpec → additiveSpec → unitarizeSpec →
  strongAverageSpec → pathInvariantSpec → compactInvariantSpec →
  ∀ {L H G ι : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [Fintype ι] (ρ : G → Matrix ι ι ℝ), (∀ i j, Continuous (fun g => ρ g i j)) →
    (∀ g h, ρ (g*h) = ρ g * ρ h) → Function.Injective ρ →
    ∀ {U : Manifold} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
      {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
      {b : SummandAction (G := G) I T} (p₀ p₁ : Seam a b), Path p₀ p₁ →
    ∀ {M N : Manifold} [MulAction G M] [MulAction G N]
      [ContMDiffSMul I M.model ∞ G M] [ContMDiffSMul I N.model ∞ G N]
      {A B : Psi.Summand M} {C E : Psi.Summand N}
      {α : SummandAction (G := G) I A} {β : SummandAction (G := G) I B}
      {γ : SummandAction (G := G) I C} {δ : SummandAction (G := G) I E}
      (hm : Closed M) (hn : Closed N) (i : D01_02.Inclusion U M) (j : D01_02.Inclusion U N)
      (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
      (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
      (q₀ : Seam α β) (q₁ : Seam γ δ), Extension i p₀ q₀ → Extension j p₁ q₁ →
    ∀ k₀ k₁, ClosedValue q₀ k₀ → ClosedValue q₁ k₁ → k₀ = k₁

end ComparisonSpec
end IndexGeometry.GEO12.Equivariant.Relative

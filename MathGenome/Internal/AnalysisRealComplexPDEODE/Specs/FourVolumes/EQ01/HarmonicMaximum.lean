import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

open Set FourVolumes.EQ01.Spatial.Spec
namespace FourVolumes.EQ01.HarmonicMaximum.Spec

def strongMaximum : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (u : Space n → ℝ),
    ContDiffOn ℝ 2 u Ω → (∀ y ∈ Ω, laplacian u y = 0) →
    ∀ x ∈ Ω, (∀ y ∈ connectedComponentIn (Ω : Set (Space n)) x, u y ≤ u x) →
      ∀ y ∈ connectedComponentIn (Ω : Set (Space n)) x, u y = u x

def boundaryExtrema : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Domain n) (u : Space n → ℝ),
    Bornology.IsBounded (Ω : Set (Space n)) → (Ω : Set (Space n)).Nonempty →
    ContDiffOn ℝ 2 u Ω → (∀ y ∈ Ω, laplacian u y = 0) →
    ContinuousOn u (closure (Ω : Set (Space n))) →
    (∃ a ∈ frontier (Ω : Set (Space n)), ∀ y ∈ closure (Ω : Set (Space n)), u y ≤ u a) ∧
    (∃ b ∈ frontier (Ω : Set (Space n)), ∀ y ∈ closure (Ω : Set (Space n)), u b ≤ u y)

end FourVolumes.EQ01.HarmonicMaximum.Spec

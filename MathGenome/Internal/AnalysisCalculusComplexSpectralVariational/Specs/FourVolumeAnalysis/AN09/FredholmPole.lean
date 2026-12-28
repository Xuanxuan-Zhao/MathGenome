import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.FredholmSchur

open Filter
open scoped Topology
namespace FourVolumeAnalysis.AN09.FredholmPole

def Pole {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : ℂ → X →L[ℂ] X) (a : ℂ) : Prop :=
  let G := fun z => Ring.inverse (F z)
  (∀ᶠ z in 𝓝[≠] a, IsUnit (F z) ∧ AnalyticAt ℂ G z) ∧
  (¬ ∃ T, Tendsto G (𝓝[≠] a) (𝓝 T)) ∧
  ∃ (m : ℕ) (c : ℕ → X →L[ℂ] X) (H : ℂ → X →L[ℂ] X),
    AnalyticAt ℂ H a ∧ (∀ k < m, FiniteDimensional ℂ (c k).range) ∧
    ∀ᶠ z in 𝓝[≠] a, G z = H z +
      ∑ k ∈ Finset.range m, ((z - a) ^ (k+1))⁻¹ • c k

def Spec.pole : Prop :=
  ∀ {X M N : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    {F : ℂ → X →L[ℂ] X} {s : Set ℂ} {a : ℂ} {p q : (M × N) ≃L[ℂ] X},
    IsOpen s → a ∈ s → FredholmSchur.Reduced F s p q → AnalyticAt ℂ F a →
    ¬ IsUnit (F a) → (∃ᶠ z in 𝓝 a, IsUnit (F z)) → Pole F a

end FourVolumeAnalysis.AN09.FredholmPole

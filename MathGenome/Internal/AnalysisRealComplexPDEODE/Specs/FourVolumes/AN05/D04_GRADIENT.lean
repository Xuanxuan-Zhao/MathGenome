import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GradientLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_PRODUCTS

open TopologicalSpace Filter MeasureTheory
open scoped Topology
namespace FourVolumes.AN05.Gradient

/-- Both top currents are integrated on the whole domain by testing against
any scalar unit cutoff near the compact set containing the differences. -/
def IntegrationByParts : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {S : Current Ω},
    PositiveCurrent (n-1) S → ClosedCurrent S →
    ∀ (a : Path n) (b : Rep n), SmoothPath Ω a → Valid Ω b →
    ∀ K : Set (Cn n), IsCompact K → K ⊆ Ω →
    (∀ k, Set.EqOn (stage a k).1 (stage a k).2 ((Ω : Set _) \ K)) →
    (∃ φ : TestForm Ω, ∀ z ∈ K, ∀ᶠ y in 𝓝 z, testAt φ y = unitForm n) ∧
    ∀ φ : TestForm Ω, (∀ z ∈ K, ∀ᶠ y in 𝓝 z, testAt φ y = unitForm n) →
      term S (limit a) b φ = -grad S (limit a) b φ

/-- Uniform with respect to the potentials and to the initial positive
closed current, with its local trace as a multiplicative factor. -/
def LocalEnergy : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} (p q : ℕ), p + q + 1 = n →
    ∀ L K : Set (Cn n), IsCompact L → IsCompact K → K ⊆ Ω → L ⊆ interior K →
    ∃ C : ℝ, 0 < C ∧
      ∀ {T S : Current Ω}, PositiveCurrent p T → ClosedCurrent T →
      ∀ us : List (Cn n → ℝ), us.length = q → (∀ u ∈ us, BoundedPSH Ω u) →
      RecursiveProduct T us S →
      ∀ τ, IsTraceMeasure p T τ →
      ∀ b : Cn n → ℝ, IsPlurisubharmonicOn Ω (fun z => ↑(b z)) →
      (∀ z ∈ Ω, b z ∈ Set.Icc (0 : ℝ) 1) →
      PositiveCurrent n (grad S (b,0) (b,0)) ∧
      (∃ μ, IsTraceMeasure n (grad S (b,0) (b,0)) μ) ∧
      ∀ μ, IsTraceMeasure n (grad S (b,0) (b,0)) μ →
        μ.real L ≤ C * (us.map (compactSup K)).prod * τ.real K

def GradientProducts : Prop :=
  Construction ∧ Convergence ∧ Laws ∧ IntegrationByParts ∧ LocalEnergy
end FourVolumes.AN05.Gradient

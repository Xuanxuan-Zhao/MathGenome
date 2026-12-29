import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.OscillatoryRemainder
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set Filter Topology Complex Asymptotics ContDiff
namespace JointExpansions.AN15
noncomputable section

def endpointSeries (g : ℝ → ℂ) (γ : ℕ → ℝ) (s : ℝ) (N : ℕ) (L : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, (iteratedDerivWithin j g (Icc 0 1) 0 / ↑j.factorial) *
    (↑(Real.Gamma (γ j)) * exp (↑s * I * ↑Real.pi * ↑(γ j) / 2) * ↑(L ^ (-γ j)))

def linearEndpointSpec : Prop :=
  ∀ (β : ℝ) (g : ℝ → ℂ), 0 < β → ContDiffOn ℝ ∞ g (Ici 0) →
    (∀ᶠ t in atTop, g t = 0) → ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ N : ℕ, 1 ≤ N →
    (fun L : ℝ => (∫ t in Ioi (0:ℝ), exp (↑s * I * ↑L * ↑t) * (t ^ (β-1) • g t)) -
      endpointSeries g (fun j => β + j) s N L) =O[atTop] (fun L : ℝ => L ^ (-(β + N)))

def finiteEndpointSpec : Prop :=
  ∀ (m : ℕ) (ν r : ℝ) (q : ℝ → ℝ) (A : ℝ → ℂ),
    0 < m → 0 < ν → 0 < r → 0 < q 0 →
    ContDiffOn ℝ ∞ q (Icc 0 r) → ContDiffOn ℝ ∞ A (Icc 0 r) →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ ε ∈ Ioc 0 δ,
      let U := fun x => x * q x ^ (1 / (m : ℝ))
      let S := Icc 0 ε
      let T := Icc 0 (U ε)
      StrictMonoOn U S ∧ 0 < U ε ∧
      ∃ X R : ℝ → ℝ, MapsTo X T S ∧ MapsTo U S T ∧ LeftInvOn X U S ∧ LeftInvOn U X T ∧
        X 0 = 0 ∧ ContDiffOn ℝ ∞ X T ∧ ContDiffOn ℝ ∞ R T ∧
        (∀ u ∈ T, 0 < R u ∧ X u = u * R u) ∧
        ∀ χ : ℝ → ℂ, ContDiffOn ℝ ∞ χ S → (∀ᶠ x in 𝓝[≥] (0:ℝ), χ x = 1) →
          (∀ᶠ x in 𝓝[S] ε, χ x = 0) →
          ∃ B : ℝ → ℂ, ContDiffOn ℝ ∞ B (Ici 0) ∧
            (∀ u ∈ T, B u = (R u ^ (ν-1) * derivWithin X T u / m : ℝ) •
              A (X u) * χ (X u)) ∧
            ∀ (c s : ℝ), s = 1 ∨ s = -1 → ∀ N : ℕ, 1 ≤ N →
              (fun L : ℝ => exp (-(I * ↑L * ↑c)) *
                (∫ x in S, exp (I * ↑L * ↑(c + s * (x ^ m * q x))) *
                  (x ^ (ν-1) • (A x * χ x))) -
                endpointSeries B (fun j => (ν + j) / m) s N L) =O[atTop]
                  (fun L : ℝ => L ^ (-((ν + N) / m)))
end
end JointExpansions.AN15

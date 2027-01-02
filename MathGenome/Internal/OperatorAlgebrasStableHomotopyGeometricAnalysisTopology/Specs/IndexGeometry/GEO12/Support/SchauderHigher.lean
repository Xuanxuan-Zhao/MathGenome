import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalSchauder

noncomputable section
open Set
open scoped ENNReal
namespace IndexGeometry.GEO12.Localization
open Sobolev Parabolic.Systems Flat

def baseEstimate : Prop :=
  ∀ (N : Manifold) (V : Type) [RCLike V] (m : ℕ) (α l L H T₀ : ℝ),
  0 < α → α < 1 → 0 < l → l ≤ L → 0 ≤ H → 0 < T₀ →
  ∃ C : ℝ, ∃ n : ℕ, 0 < C ∧
  ∀ (x : X N) (r R a b c δ : ℝ), 0 < r → δ ∈ Ioc 0 1 → r + δ ≤ R →
  a ≤ c → c < b → b - a ≤ T₀ → (c = a ∨ a + δ^2 ≤ c) →
  let D := Metric.ball x R
  let U := Metric.ball x r
  let I := Icc a b
  let J := Icc c b
  ∀ A : Coeff N V m, bounds D I 0 α l L H A →
  ∀ v f : Unknown N V m, solves (M := N) D I A v f →
  ∀ F S Z : ℝ, 0 ≤ F → 0 ≤ S → 0 ≤ Z →
  (∀ i, controlled (M := N) D I 0 α F (f i)) →
  (∀ i, Regular (M := N) D I 2 (v i) ∧ localNorm (M := N) D I 2 α (v i) < ⊤ ∧
    supCost (M := N) (D ×ˢ I) (v i) ≤ ENNReal.ofReal S) →
  (c = a → ∀ i, controlled (M := N) D I (0+2) α Z (fun p => v i (p.1,a))) →
  ∀ i, controlled (M := N) U J (0+2) α
    (C * (δ⁻¹)^n * (F + S + if c = a then Z else 0)) (v i)

def higherStatement : Prop := baseEstimate → cylinderEstimate

end IndexGeometry.GEO12.Localization

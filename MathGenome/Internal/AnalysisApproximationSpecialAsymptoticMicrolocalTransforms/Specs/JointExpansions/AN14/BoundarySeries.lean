import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GeneralSeries

open Filter Topology Complex Asymptotics
namespace JointExpansions.AN14.Expected

def boundaryAsymptotic : Prop :=
  ∀ {q : ℕ} (a : Fin (q+1) → ℂ) (b : Fin q → ℂ),
    (∀ i, allowed (a i)) → (∀ j, allowed (b j)) →
    let σ := (∑ j, b j) - ∑ i, a i
    let C := (∏ j, Gamma (b j)) / ∏ i, Gamma (a i)
    C ≠ 0 ∧ ∃ e : ℕ → ℂ, e =O[atTop] (fun n => (n : ℝ)⁻¹) ∧
      ∀ᶠ n in atTop, generalCoeff a b n = C * (n : ℂ) ^ (-1 - σ) * (1 + e n)

def boundaryAbsolute : Prop :=
  ∀ {q : ℕ} (a : Fin (q+1) → ℂ) (b : Fin q → ℂ),
    (∀ i, allowed (a i)) → (∀ j, allowed (b j)) →
    ∀ z : ℂ, ‖z‖ = 1 →
    (Summable (fun n => ‖generalCoeff a b n * z ^ n‖) ↔
      0 < ((∑ j, b j) - ∑ i, a i).re)

def boundaryOrdinary : Prop :=
  ∀ {q : ℕ} (a : Fin (q+1) → ℂ) (b : Fin q → ℂ),
    (∀ i, allowed (a i)) → (∀ j, allowed (b j)) →
    ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 →
    ((∃ L : ℂ, Tendsto (fun N => ∑ n ∈ Finset.range N, generalCoeff a b n * z ^ n)
      atTop (𝓝 L)) ↔ -1 < ((∑ j, b j) - ∑ i, a i).re)

end JointExpansions.AN14.Expected

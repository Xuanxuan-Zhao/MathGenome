import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.SpecialFunctions.Exp

open Set FourVolumes.EQ02
namespace Specs.FourVolumes.EQ02
universe u

def tubePersistenceType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f g : ℝ → E → E} {x : ℝ → E} {a b ρ L σ : ℝ} {η : E},
    IsOpen U → ContinuousOn (Function.uncurry f) U → ContinuousOn (Function.uncurry g) U →
    ClassicalSolution U f (Icc a b) x → 0 < ρ → 0 ≤ L → σ ∈ Icc a b →
    let K := {p : ℝ × E | p.1 ∈ Icc a b ∧ ‖p.2 - x p.1‖ ≤ ρ}
    let δ := sSup ((fun p : ℝ × E => ‖g p.1 p.2 - f p.1 p.2‖) '' K)
    let B := Real.exp (L * (b-a)) * (‖η - x σ‖ + (b-a) * δ)
    K ⊆ U →
    (∀ t z w, (t,z) ∈ K → (t,w) ∈ K → ‖f t z - f t w‖ ≤ L * ‖z - w‖) →
    B < ρ / 2 →
    (∃ I y, MaximalClassicalSolution U g I y ∧ BasedAt I y σ η) ∧
    ∀ I y, MaximalClassicalSolution U g I y → BasedAt I y σ η →
      Icc a b ⊆ I ∧ ∀ t ∈ Icc a b, ‖y t - x t‖ ≤ B

end Specs.FourVolumes.EQ02

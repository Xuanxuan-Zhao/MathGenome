import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.CommutatorBound

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace FourVolumes.EQ01.Friedrichs
open Spatial.Spec (Space)
open CommutatorBound

def comm {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Space n → ℝ) (A : Fin n → Space n → E →L[ℝ] E)
    (C : Space n → E →L[ℝ] E) (ε : ℝ) (u : Space n → E) :=
  lower (dilate ε ρ) C u +
    ∑ i, first (dilate ε ρ) (EuclideanSpace.single i 1) (A i) u

def Spec.friedrichs : Prop :=
  ∀ {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ : Space n → ℝ}, kernel ρ →
    ∀ {A : Fin n → Space n → E →L[ℝ] E} {C : Space n → E →L[ℝ] E},
    (∀ i, ContDiff ℝ 1 (A i)) → (∀ i, HasCompactSupport (A i)) →
    Continuous C → HasCompactSupport C →
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {u : Space n → E}, MemLp u 2 volume →
      (∀ {ε : ℝ}, 0 < ε → estimate u (comm ρ A C ε u) B) ∧
      Tendsto (fun ε => eLpNorm (comm ρ A C ε u) 2 volume) (𝓝[>] 0) (𝓝 0)
end FourVolumes.EQ01.Friedrichs

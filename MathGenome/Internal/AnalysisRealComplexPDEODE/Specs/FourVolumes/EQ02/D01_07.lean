import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Modulus
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_10

open Set
namespace FourVolumes.EQ02.Barrier.Types
universe u

def firstContact : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t v : ℝ} {w : ℝ → E} {a : E} {ρ : ℝ → ℝ},
    s < t → HasDerivWithinAt w a (Icc s t) t → HasDerivWithinAt ρ v (Icc s t) t →
    ‖w t‖ = ρ t → (∀ r ∈ Ico s t, ‖w r‖ ≤ ρ r) → v ≤ ‖a‖

/-- The estimate on any initial segment in the region. A pointwise derivative
witness suffices even without continuity of the approximate velocity. -/
def estimate : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s T b ε δ : ℝ} {ρ : ℝ → ℝ} {ω : ℝ → ℝ → ℝ} {U V : Set (ℝ × E)}
    {f : ℝ → E → E} {I : Set ℝ} {y z : ℝ → E},
    PointwiseStateModulusBound s T U f ω → StrictErrorBarrier s T ω ε δ ρ →
    ClassicalSolution V f I y → b ∈ Icc s T → Icc s b ⊆ I →
    GraphIn U (Icc s b) y → GraphIn U (Icc s b) z →
    ‖z s - y s‖ ≤ δ →
    (∀ t ∈ Icc s b, ∃ a, HasDerivWithinAt z a (Icc s b) t ∧ ‖a - f t (z t)‖ ≤ δ) →
    ‖z b - y b‖ < ρ b ∧ ρ b < ε

def forwardUnique : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s T : ℝ} {ω : ℝ → ℝ → ℝ} {U V W : Set (ℝ × E)}
    {f : ℝ → E → E} {I J : Set ℝ} {y z : ℝ → E},
    PointwiseStateModulusBound s T U f ω → HasErrorBarriers s T ω →
    ClassicalSolution V f I y → ClassicalSolution W f J z → z s = y s →
    ∀ b ∈ Icc s T, Icc s b ⊆ I → Icc s b ⊆ J →
    GraphIn U (Icc s b) y → GraphIn U (Icc s b) z → z b = y b

def persistence : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s T ε δ R : ℝ} {ρ : ℝ → ℝ} {ω : ℝ → ℝ → ℝ} {U V W : Set (ℝ × E)}
    {f g : ℝ → E → E} {I J : Set ℝ} {y z : ℝ → E},
    PointwiseStateModulusBound s T U f ω → StrictErrorBarrier s T ω ε δ ρ →
    ε < R → ClassicalSolution V f I y → Icc s T ⊆ I →
    IsOpen W → ContinuousOn (Function.uncurry g) W →
    (∀ t ∈ Icc s T, ∀ x, ‖x - y t‖ ≤ R →
      (t,x) ∈ U ∧ (t,x) ∈ W ∧ ‖g t x - f t x‖ ≤ δ) →
    MaximalClassicalSolution W g J z → s ∈ J → ‖z s - y s‖ ≤ δ →
    Icc s T ⊆ J ∧ ∀ t ∈ Icc s T, ‖z t - y t‖ < ε

end FourVolumes.EQ02.Barrier.Types

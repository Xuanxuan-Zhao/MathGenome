import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Caratheodory

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.ACMaximal
universe u

def exists_extensionType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    LocalCaratheodory U f → ACSolution U f I x →
    ∃ J y, MaximalACSolution U f J y ∧ ExtendsCurve I x J y ∧ IsOpen J

def exists_throughType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E},
    LocalCaratheodory U f → ∀ s ξ, (s, ξ) ∈ U →
    ∃ I x, MaximalACSolution U f I x ∧ BasedAt I x s ξ ∧ IsOpen I

def isOpen_intervalType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    LocalCaratheodory U f → MaximalACSolution U f I x → IsOpen I

def escapeType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    LocalCaratheodory U f → MaximalACSolution U f I x →
    ∀ b : ℝ, (b ∈ upperBounds I ∨ b ∈ lowerBounds I) →
    ∀ K : Set (ℝ × E), IsCompact K → K ⊆ U →
    ∀ᶠ t in 𝓝[I] b, (t, x t) ∉ K

end FourVolumes.EQ02.ACMaximal

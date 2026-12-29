import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Caratheodory

noncomputable section
namespace FourVolumes.EQ02.Caratheodory

abbrev CaratheodoryOn := @FourVolumes.EQ02.CaratheodoryOn
abbrev IntegrableStateLipschitzOn := @FourVolumes.EQ02.IntegrableStateLipschitzOn
abbrev LocallyOnCylinders := @FourVolumes.EQ02.LocallyOnCylinders
abbrev LocalCaratheodory := @FourVolumes.EQ02.LocalCaratheodory
abbrev LocalCaratheodoryLipschitz := @FourVolumes.EQ02.LocalCaratheodoryLipschitz
abbrev RelativeCaratheodory := @FourVolumes.EQ02.RelativeCaratheodory
abbrev RelativeCaratheodoryLipschitz := @FourVolumes.EQ02.RelativeCaratheodoryLipschitz

/-- The same AC solution predicate works in both settings. On a relative
domain the graph condition already imposes the time restriction. -/
theorem solutionInterval_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T I : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E}
    {x : ℝ → E} (hU : RelativelyOpenDomain T U) (hx : ACSolution U f I x) :
    I ⊆ T :=
  fun t ht => (hU.1 (hx.2.1 t ht)).1

end FourVolumes.EQ02.Caratheodory

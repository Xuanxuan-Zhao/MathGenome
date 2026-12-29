import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set
open scoped Topology
namespace FourVolumes.EQ02.MaximalTypes
universe u

def MaximalClassicalSolution.isOpen : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    MaximalClassicalSolution U f I x → IsOpen U → ContinuousOn (Function.uncurry f) U →
    IsOpen I

def ClassicalSolution.exists_maximal_extension : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    ClassicalSolution U f I x → IsOpen U → ContinuousOn (Function.uncurry f) U →
    ∃ J y, MaximalClassicalSolution U f J y ∧ ExtendsCurve I x J y ∧ IsOpen J

def TwoSidedLocalUniqueness.exists_unique_maximal : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {s : ℝ} {ξ : E},
    TwoSidedLocalUniqueness U f →
    (∀ t z, (t, z) ∈ U → ∃ J ∈ 𝓝 t, ∃ y, ClassicalIVP U f J y t z) →
    (s, ξ) ∈ U →
    ∃ I x, MaximalClassicalSolution U f I x ∧ BasedAt I x s ξ ∧ IsOpen I ∧
      (∀ J y, ClassicalIVP U f J y s ξ → ExtendsCurve J y I x) ∧
      ∀ t ∈ I, ∀ J y, MaximalClassicalSolution U f J y → BasedAt J y t (x t) →
        SameCurve I x J y

end FourVolumes.EQ02.MaximalTypes

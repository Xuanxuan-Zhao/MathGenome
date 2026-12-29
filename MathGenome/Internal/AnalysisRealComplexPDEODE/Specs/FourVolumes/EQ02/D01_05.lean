import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACCurves
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set MeasureTheory FourVolumes.EQ02
open scoped RealInnerProductSpace
namespace Specs.FourVolumes.EQ02.Radial
universe u

def forcedType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {I : Set ℝ} {f : ℝ → E → E} {x y r : ℝ → E} {l : ℝ → ℝ},
    ACSolution U f I x → ACSolution U (fun u z => f u z + r u) I y →
    LocallyIntegrableOn l I → LocallyIntegrableOn r I →
    (∀ᵐ u ∂volume.restrict I, ∀ a b : E, (u, a) ∈ U → (u, b) ∈ U →
      ⟪a - b, f u a - f u b⟫ ≤ l u * ‖a - b‖ ^ 2) →
    ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      ‖x t - y t‖ ≤ Real.exp (∫ v in s..t, l v) * ‖x s - y s‖ +
        ∫ u in s..t, Real.exp (∫ v in u..t, l v) * ‖r u‖

def contractionType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {I : Set ℝ} {f : ℝ → E → E} {x y : ℝ → E} {l : ℝ → ℝ} {α : ℝ},
    ACSolution U f I x → ACSolution U f I y →
    LocallyIntegrableOn l I →
    (∀ᵐ u ∂volume.restrict I, ∀ a b : E, (u, a) ∈ U → (u, b) ∈ U →
      ⟪a - b, f u a - f u b⟫ ≤ l u * ‖a - b‖ ^ 2) →
    0 < α → (∀ᵐ u ∂volume.restrict I, l u ≤ -α) →
    ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      ‖x t - y t‖ ≤ Real.exp (-α * (t - s)) * ‖x s - y s‖

end Specs.FourVolumes.EQ02.Radial

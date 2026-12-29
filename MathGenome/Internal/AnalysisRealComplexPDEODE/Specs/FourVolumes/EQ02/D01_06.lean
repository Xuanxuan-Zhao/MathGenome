import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Modulus
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace FourVolumes.EQ02.Radial.Types
universe u

def forward : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E},
    (∀ z ∈ U, z.1 ∈ T ∧
      ∃ A ∈ 𝓝[T] z.1, ∃ B ∈ 𝓝 z.2,
      ∃ k ω, NonnegLocallyIntegrableOn A k ∧ OsgoodModulus ω ∧
      AEForAllStates A (B ×ˢ B) (fun t p =>
        ⟪p.1 - p.2, f t p.1 - f t p.2⟫ ≤ k t * ‖p.1 - p.2‖ * ω ‖p.1 - p.2‖)) →
    ∀ {I J : Set ℝ} {x y : ℝ → E} {s t : ℝ},
    ACSolution U f I x → ACSolution U f J y →
    s ∈ I ∩ J → x s = y s → t ∈ I ∩ J → s ≤ t → x t = y t

def logarithmic : Prop :=
  let g := fun x : ℝ => -x * Real.log |x|
  Continuous g ∧ g 0 = 0 ∧
  (∀ {I J : Set ℝ} {x y : ℝ → ℝ} {s t : ℝ},
    ACSolution univ (fun _ => g) I x → ACSolution univ (fun _ => g) J y →
    s ∈ I ∩ J → x s = y s → t ∈ I ∩ J → x t = y t) ∧
  ∀ δ : ℝ, 0 < δ → ∀ L : ℝ, ∃ x : ℝ, 0 < x ∧ x < δ ∧ x < 1/2 ∧
    L < (g x - g 0) / (x - 0)

end FourVolumes.EQ02.Radial.Types

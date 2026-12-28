import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SobolevCutoff
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ConcentrationFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Metric
open scoped NNReal Topology
namespace FourVolumeAnalysis.AN17.AnnularPartition

abbrev Whole (d : ℕ) := H1 (⊤ : Opens (Domain d)) 1
variable {d : ℕ}
abbrev valFn (u : Whole d) := value ⊤ 1 Exponent.two u
abbrev gradFn (u : Whole d) := gradient ⊤ 1 Exponent.two u
def density (u : Whole d) (x : Domain d) := ‖valFn u x‖ ^ 2
def kinetic (u : Whole d) (x : Domain d) := ‖gradFn u x‖ ^ 2

structure Cut (y : Domain d) (r R : ℝ) (u v w : Whole d)
    (θ χ η : Domain d → ℝ) (L : ℝ≥0) : Prop where
  rate : (L : ℝ) = (Real.pi / 2) / (R - r)
  radial : ∀ x z, dist x y = dist z y → θ x = θ z
  range : ∀ x, θ x ∈ Set.Icc 0 (Real.pi / 2)
  angleLip : LipschitzWith L θ
  cos_eq : χ = Real.cos ∘ θ
  sin_eq : η = Real.sin ∘ θ
  lip : LipschitzWith L χ ∧ LipschitzWith L η
  partition : ∀ x, 0 ≤ χ x ∧ 0 ≤ η x ∧ χ x ^ 2 + η x ^ 2 = 1
  inner : ∀ x, dist x y ≤ r → θ x = 0 ∧ χ x = 1 ∧ η x = 0
  outer : ∀ x, R ≤ dist x y → θ x = Real.pi / 2 ∧ χ x = 0 ∧ η x = 1
  derivatives : ∀ᵐ x, DifferentiableAt ℝ χ x ∧ DifferentiableAt ℝ η x ∧
    ‖fderiv ℝ χ x‖ ≤ L ∧ ‖fderiv ℝ η x‖ ≤ L
  products : ∀ᵐ x, valFn v x = χ x • valFn u x ∧ valFn w x = η x • valFn u x

def Partition : Prop :=
  ∀ {d : ℕ} (u : ℕ → Whole d) (y : ℕ → Domain d) (r R : ℕ → ℝ) (m a : ℝ),
    (∀ j, r j < R j) → Tendsto (fun j => R j - r j) atTop atTop →
    Tendsto (fun j => ∫ x in ball (y j) (r j), density (u j) x) atTop (𝓝 a) →
    Tendsto (fun j => ∫ x in ball (y j) (R j) \ ball (y j) (r j), density (u j) x)
      atTop (𝓝 0) →
    Tendsto (fun j => ∫ x in (ball (y j) (R j))ᶜ, density (u j) x) atTop (𝓝 (m - a)) →
    ∃ (v w : ℕ → Whole d) (θ χ η : ℕ → Domain d → ℝ) (L : ℕ → ℝ≥0),
      (∀ j, Cut (y j) (r j) (R j) (u j) (v j) (w j) (θ j) (χ j) (η j) (L j)) ∧
      Tendsto (fun j => ∫ x, density (v j) x) atTop (𝓝 a) ∧
      Tendsto (fun j => ∫ x, density (w j) x) atTop (𝓝 (m - a)) ∧
      Tendsto (fun j => (∫ x, kinetic (v j) x) + (∫ x, kinetic (w j) x) -
        (∫ x, kinetic (u j) x)) atTop (𝓝 0)

end FourVolumeAnalysis.AN17.AnnularPartition

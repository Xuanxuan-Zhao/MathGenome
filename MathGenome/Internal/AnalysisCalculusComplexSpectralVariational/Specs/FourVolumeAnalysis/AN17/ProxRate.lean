import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_01

open Specs.FourVolumeAnalysis.AN09
namespace FourVolumeAnalysis.AN17
universe u

def Specs.strong_support : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ) (μ : ℝ), 0 < μ →
    IsConvex (fun z => f z + ((-(μ / 2 * ‖z‖ ^ 2) : ℝ) : WithTop ℝ)) →
    ∀ u a : H, (u,a) ∈ hilbertSubdifferential f → ∀ v : H,
      f u + ((inner ℝ a (v-u) + μ / 2 * ‖u-v‖ ^ 2 : ℝ) : WithTop ℝ) ≤ f v

def Specs.strong_support_monotone : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ) (μ : ℝ), 0 < μ →
    IsConvex (fun z => f z + ((-(μ / 2 * ‖z‖ ^ 2) : ℝ) : WithTop ℝ)) →
    ∀ u a v b : H, (u,a) ∈ hilbertSubdifferential f →
      (v,b) ∈ hilbertSubdifferential f → μ * ‖u-v‖ ^ 2 ≤ inner ℝ (a-b) (u-v)

def Specs.proximal_contraction : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ), Proper f → IsConvex f → IsLowerSemicontinuous f →
    ∀ μ : ℝ, 0 < μ →
    IsConvex (fun z => f z + ((-(μ / 2 * ‖z‖ ^ 2) : ℝ) : WithTop ℝ)) →
    ∀ h : ℝ, 0 < h → ∀ x y : H,
      ‖proximalMap f h x - proximalMap f h y‖ ≤ (1 + h * μ)⁻¹ * ‖x-y‖

def Specs.proximal_rate : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ), Proper f → IsConvex f → IsLowerSemicontinuous f →
    ∀ μ : ℝ, 0 < μ →
    IsConvex (fun z => f z + ((-(μ / 2 * ‖z‖ ^ 2) : ℝ) : WithTop ℝ)) →
    ∀ h : ℝ, 0 < h → ∀ s : H, (∀ z, f s ≤ f z) →
      (∀ t, (∀ z, f t ≤ f z) → t = s) ∧
      ∀ x : ℕ → H, (∀ n, x (n+1) = proximalMap f h (x n)) →
        ∀ n, ‖x n - s‖ ≤ ((1 + h * μ)⁻¹) ^ n * ‖x 0 - s‖

end FourVolumeAnalysis.AN17

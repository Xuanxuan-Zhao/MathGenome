import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.RadialParseval

noncomputable section
open MeasureTheory Filter
open scoped Real Topology
open ExpandedFA.PartIV.HardyDiskSpec (BoundaryL2 nonnegativeFourier)

namespace FourVolumeAnalysis.AN04.D01_03Spec
open HardySpec RadialParsevalSpec

def coefficients : Prop :=
  ∀ (f : Disk → ℂ) (a : ℕ → ℂ), holomorphic f → Represents f a →
    (f ∈ Hp 2 ↔ Summable (fun n => ‖a n‖ ^ 2)) ∧
    (f ∈ Hp 2 → HasSum (fun n => ‖a n‖ ^ 2) (hpNorm 2 f ^ 2))

/-- The domain carries the radial supremum norm. All three boundary
descriptions refer to the same image under one complex linear equivalence. -/
def boundaryModel : Prop :=
  IsClosed (nonnegativeFourier : Set BoundaryL2) ∧
  ∃ (S : Submodule ℂ (Disk → ℂ)) (B : S ≃ₗ[ℂ] nonnegativeFourier),
    (S : Set (Disk → ℂ)) = Hp 2 ∧
    ∀ f : S, let g := (B f).val
      ‖g‖ = hpNorm 2 f.val ∧
      (∀ a, Represents f.val a →
        HasSum (fun n : ℕ => a n • fourierLp (T := 2 * π) 2 (n : ℤ)) g) ∧
      (∃ u : ℝ → BoundaryL2,
        (∀ r, 0 ≤ r → r < 1 → (u r : HardySpec.Circle → ℂ) =ᵐ[dm] radial f.val r) ∧
        Tendsto u (𝓝[<] (1 : ℝ)) (𝓝 g)) ∧
      ∀ z : Disk, f.val z =
        ∫ t, ((1 - ‖z.val‖ ^ 2) / ‖η t - z.val‖ ^ 2) • g t ∂dm

end FourVolumeAnalysis.AN04.D01_03Spec

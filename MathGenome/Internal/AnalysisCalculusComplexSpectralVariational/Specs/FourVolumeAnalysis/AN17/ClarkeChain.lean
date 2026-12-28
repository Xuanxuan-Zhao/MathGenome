import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_06
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Filter Topology
namespace FourVolumeAnalysis.AN17
local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

/-- Composition on its natural open domain. The inverse identities are local. -/
def clarkeChainStatement : Prop :=
  ∀ {m n : ℕ} (U : Set (V n)) (hU : IsOpen U) (f : V n → ℝ)
    (hf : LocallyLipschitzOn U f) (W : Set (V m)) (hW : IsOpen W)
    (g : V m → V n) (hg : ContDiffOn ℝ 1 g W),
    ∃ (ho : IsOpen (W ∩ g ⁻¹' U)) (hl : LocallyLipschitzOn (W ∩ g ⁻¹' U) (f ∘ g)),
    ∀ (x : V m) (hx : x ∈ W) (hy : g x ∈ U),
      let C := clarkeSubdiff _ ho (f ∘ g) hl x ⟨hx, hy⟩
      let S := (fderiv ℝ g x).adjoint '' clarkeSubdiff U hU f hf (g x) hy
      C ⊆ S ∧ (∀ h : V n → V m, ContDiffAt ℝ 1 h (g x) →
        h ∘ g =ᶠ[𝓝 x] id → g ∘ h =ᶠ[𝓝 (g x)] id → C = S)

end FourVolumeAnalysis.AN17

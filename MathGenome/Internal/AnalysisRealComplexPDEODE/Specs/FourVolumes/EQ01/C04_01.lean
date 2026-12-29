import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ConvolutionRules

open FourVolumes.EQ01.Spatial.Spec FourVolumes.EQ01.Fundamental.Spec
open P102.U4 (relativeSupport translatedKernel)
open scoped ContDiff
namespace FourVolumes.EQ01.C04_01.Spec

def rightInverse : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (P : MvPolynomial (Fin n) 𝕜)
    (E : WholeDist n 𝕜), IsFundamentalSolution P E →
    ∀ F : WholeDist n 𝕜, IsCompact (relativeSupport F) →
      (∃! u, IsProperConvolution E F u) ∧
      ∀ u, IsProperConvolution E F u → Operator P u = F

def homogeneousDifference : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (P : MvPolynomial (Fin n) 𝕜)
    (E E' : WholeDist n 𝕜), IsFundamentalSolution P E → IsFundamentalSolution P E' →
      Operator P (E - E') = 0

def smoothSolution : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (P : MvPolynomial (Fin n) 𝕜)
    (E : WholeDist n 𝕜), IsFundamentalSolution P E →
    ∀ f : Test 𝕜 (⊤ : Domain n),
      let g := fun x => E (translatedKernel f x)
      ContDiff ℝ ∞ g ∧
      IsProperConvolution E (P201.regularDistribution ⊤ f) (P201.regularDistribution ⊤ g) ∧
      Operator P (P201.regularDistribution ⊤ g) = P201.regularDistribution ⊤ f

end FourVolumes.EQ01.C04_01.Spec

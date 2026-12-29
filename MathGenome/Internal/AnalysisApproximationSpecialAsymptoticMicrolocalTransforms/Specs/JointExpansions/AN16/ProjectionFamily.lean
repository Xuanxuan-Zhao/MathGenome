import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactTransform

noncomputable section
open JointExpansions.AN19 MeasureTheory TopologicalSpace
open JointAnalysis.AN11 (compactExtension)
open P102.U4 (SmoothFunctions IsSupportCutoff smoothCutoffProduct)
namespace JointExpansions.AN16.ProjectionFamily

abbrev Smooth (n : ℕ) := SmoothFunctions ℂ (⊤ : Opens (E n))
abbrev Dist (n : ℕ) := DistributionSpace (n := n) ⊤

/-- The single coordinate of the offset line is the signed distance. -/
def line (s : ℝ) : E 1 := WithLp.toLp 2 (fun _ => s)

def project {n : ℕ} (ω : Direction n) (x : E n) := line (dot x ω.val)

def Expected.pullback : Prop :=
  ∀ {n : ℕ} (ω : Direction n), ∃ L : Smooth 1 →L[ℂ] Smooth n,
    ∀ φ x, (L φ).val x = φ.val (project ω x)

def Data {n : ℕ} (T : Dist n) (h : IsCompact (relativeSupport T))
    (D : Direction n → Dist 1) : Prop :=
  ∀ ω, ∃ k : IsCompact (relativeSupport (D ω)),
    relativeSupport (D ω) ⊆ project ω '' relativeSupport T ∧
    (∀ φ : Smooth 1, ∃ ψ : Smooth n, (∀ x, ψ.val x = φ.val (project ω x)) ∧
      compactExtension (D ω) k φ = compactExtension T h ψ ∧
      ∀ χ, IsSupportCutoff T χ →
        compactExtension (D ω) k φ = T (smoothCutoffProduct χ ψ)) ∧
    ∀ σ : ℝ, compactFourier (D ω) k (line σ) = compactFourier T h (σ • ω.val)

def Expected.family : Prop :=
  ∀ {n : ℕ} (T : Dist n) (h : IsCompact (relativeSupport T)),
    ∃ D : Direction n → Dist 1, Data T h D ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ ω, relativeSupport (D ω) ⊆ line '' Set.Icc (-B) B

def Expected.regular : Prop :=
  ∀ {n : ℕ} (f : E n → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    ∃ (T : Dist n) (h : IsCompact (relativeSupport T)),
      (∀ ψ : Smooth n, compactExtension T h ψ = ∫ x, f x * ψ.val x ∂euclideanVolume n) ∧
      ∀ D, Data T h D → ∀ ω (k : IsCompact (relativeSupport (D ω))) (φ : Smooth 1),
        compactExtension (D ω) k φ = ∫ s, R f ω s * φ.val (line s) ∂offsetVolume

end JointExpansions.AN16.ProjectionFamily

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.SmoothDistributionPullback

open TopologicalSpace
open P102.U4 (SmoothChart)
open scoped ContDiff
namespace JointExpansions.AN19.CoordinateSobolev

/-- F maps V to U. The operator on ordinary functions is
a(t) b(F(t)) u(F(t)). The input multiplier may in particular be a
compact cutoff or identically one. The transpose uses bilinear tests. -/
def BoundedPullback {n : ℕ} {U V : Opens (E n)} (F : SmoothChart U V) (s : ℝ) : Prop :=
  ∀ (a : TestSpace V) (b : E n → ℂ), ContDiffOn ℝ ∞ b U →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SobolevSpace n s, ∃ v : SobolevSpace n s,
      sobolevNorm v ≤ C * sobolevNorm u ∧
      ∀ φ : SchwartzTests n, ∃ ψ : SchwartzTests n,
        (∀ y, ψ y = b y * F.transportFunction (fun t => a t * φ t) y) ∧
        v.val φ = u.val ψ

def Expected.coordinates : Prop :=
  ∀ (n : ℕ) (U V : Opens (E n)) (F : SmoothChart U V) (s : ℝ),
    BoundedPullback F s ∧ BoundedPullback F.symm s

end JointExpansions.AN19.CoordinateSobolev

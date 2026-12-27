import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatJets
import MathGenome.Internal.FourierSobolev.P102.Trace.FlatTrace

noncomputable section
open P102.Trace P102.U4 MeasureTheory TopologicalSpace
open scoped ENNReal
namespace JointAnalysis.AN11.Expected

/-- Identify the transverse product with Euclidean space in castSucc order. -/
def boundaryEuclidean (n : ℕ) (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BoundaryLp n 𝕜 p →ₗᵢ[𝕜] DomainLp (d := n) 𝕜 ⊤ p :=
  Lp.compMeasurePreservingₗᵢ 𝕜 (fun x : Space n => boundaryCoordinates n x.ofLp)
    (by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact (boundaryCoordinates_measurePreserving n).comp (PiLp.volume_preserving_ofLp (Fin n)))

def FlatMixedTrace : Prop :=
  ∀ {n m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : HalfSobolev n 𝕜 p →L[𝕜] BoundaryLp n 𝕜 p) (hT : IsFlatTrace T)
    (u : Sobolev 𝕜 (halfSpace n) m p) (b : Fin m) (α : MultiIndex n)
    (h : α.card + b.val < m),
    ∃ v : HalfSobolev n 𝕜 p,
      sobolevUnderlying v = sobolevDerivative u
        ⟨α.map Fin.castSucc + (normalIndexValue n b).val, by
          simpa [normalIndexValue] using h.le⟩ ∧
      distributionPartial α (regularDistribution ⊤
        (boundaryEuclidean n 𝕜 p (flatJetValue hp T hT b u))) =
        regularDistribution ⊤ (boundaryEuclidean n 𝕜 p (T v))

def FlatJetKernel : Prop :=
  ∀ {n m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 ≤ m →
    ∀ (hp : p ≠ ∞) (T : HalfSobolev n 𝕜 p →L[𝕜] BoundaryLp n 𝕜 p)
      (hT : IsFlatTrace T) (u : Sobolev 𝕜 (halfSpace n) m p),
      (∀ j : Fin m, flatJetValue hp T hT j u = 0) ↔
      ∃ w : Sobolev (d := n+1) 𝕜 ⊤ m p,
        sobolevUnderlying w = lpZeroExtension (halfSpace n) p (sobolevUnderlying u)

end JointAnalysis.AN11.Expected

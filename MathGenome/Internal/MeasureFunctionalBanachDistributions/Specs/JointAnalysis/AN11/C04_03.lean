import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.ChainProduct
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.DifferenceQuotientConverse

/-! AN11-C04-03, paper.tex 11241–11256. -/
open Set TopologicalSpace MeasureTheory P102.U4 P102.U4.DifferenceQuotient
open scoped ENNReal

namespace JointAnalysis.AN11.Expected

/-- In each direction a representative is AC on all compact subintervals
of almost every fiber, with the graph derivative as line derivative. -/
def SobolevACL : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ (u : Sobolev 𝕜 Ω 1 p) (j : Fin d),
      ACL.HasRepresentative Ω j (sobolevUnderlying u) (firstWeakDerivative u j)

/-- The margin is imposed on the closure, but the derivative norm uses
only the open neighborhood of V. No boundedness of V is assumed. -/
def SobolevQuotientEstimate : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ (u : Sobolev 𝕜 Ω 1 p) (j : Fin d) (V : Opens (Space d)) (h : ℝ),
      V ≤ Ω → h ≠ 0 → neighborhood (closure (V : Set (Space d))) h ⊆ Ω →
      MemLp (quotient (sobolevUnderlying u) j h) p (volume.restrict (V : Set (Space d))) ∧
      eLpNorm (quotient (sobolevUnderlying u) j h) p (volume.restrict (V : Set (Space d))) ≤
        eLpNorm (firstWeakDerivative u j) p (volume.restrict (neighborhood V h))

/-- Both converses use only local Lp membership of the input and 1 < p < ∞. -/
def QuotientLocalConverse : Prop := DifferenceQuotientConverseExpected.LocalConverse
def QuotientGlobalConverse : Prop := DifferenceQuotientConverseExpected.GlobalConverse

end JointAnalysis.AN11.Expected

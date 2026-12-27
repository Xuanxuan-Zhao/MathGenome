import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorSobolev
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.ChainProduct

noncomputable section
open TopologicalSpace MeasureTheory P102.U4
open scoped ENNReal
namespace JointAnalysis.AN11.Expected

def ChainGraph {d k l : ℕ} {Ω : Opens (Space d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : VectorSobolevValue k Ω 1 p) (F : Space k → Space l)
    (w : VectorSobolevValue l Ω 1 p) : Prop :=
  vectorUnderlyingValue w =ᵐ[volume.restrict (Ω : Set (Space d))] F ∘ vectorUnderlyingValue u ∧
  ∀ j : Fin d, vectorDerivativeValue w (firstSobolevIndex j) =ᵐ[volume.restrict (Ω : Set (Space d))]
    fun x => fderiv ℝ F (vectorUnderlyingValue u x)
      (vectorDerivativeValue u (firstSobolevIndex j) x)

def localChain : Prop :=
  ∀ {d k l : ℕ} (Ω : Opens (Space d)) (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
  ∀ (f : Space d → Space k) (F : Space k → Space l),
    MemVectorSobolevLocValue Ω 1 p f → ContDiff ℝ 1 F →
    (derivativeSupValue F ≠ ⊤ ∨
      ∀ V : Opens (Space d), IsCompact (closure (V : Set (Space d))) →
        closure (V : Set (Space d)) ⊆ (Ω : Set (Space d)) → vectorEssSupValue V f ≠ ⊤) →
    MemVectorSobolevLocValue Ω 1 p (F ∘ f) ∧
    ∀ V : Opens (Space d), IsCompact (closure (V : Set (Space d))) →
      closure (V : Set (Space d)) ⊆ (Ω : Set (Space d)) → ∀ u : VectorSobolevValue k V 1 p,
      f =ᵐ[volume.restrict (V : Set (Space d))] vectorUnderlyingValue u →
      ∃ w, ChainGraph u F w

def globalChain : Prop :=
  ∀ {d k l : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
  ∀ (u : VectorSobolevValue k (⊤ : Opens (Space d)) 1 p) (F : Space k → Space l),
    ContDiff ℝ 1 F → F 0 = 0 → derivativeSupValue F ≠ ⊤ →
    ∃ w, ChainGraph u F w ∧
      vectorSobolevNormValue w ≤ (derivativeSupValue F).toReal * vectorSobolevNormValue u

def boundedProduct : Prop :=
  ∀ {d : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)) (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
  ∀ (u v : Sobolev 𝕜 Ω 1 p),
    MemLp (sobolevUnderlying u) ∞ (volume.restrict (Ω : Set (Space d))) →
    MemLp (sobolevUnderlying v) ∞ (volume.restrict (Ω : Set (Space d))) →
    ∃ w : Sobolev 𝕜 Ω 1 p,
      sobolevUnderlying w =ᵐ[volume.restrict (Ω : Set (Space d))]
        (fun x => sobolevUnderlying u x * sobolevUnderlying v x) ∧
      (∀ j, firstWeakDerivative w j =ᵐ[volume.restrict (Ω : Set (Space d))]
        fun x => sobolevUnderlying v x * firstWeakDerivative u j x +
          sobolevUnderlying u x * firstWeakDerivative v j x) ∧
      ‖w‖ ≤ (eLpNorm (sobolevUnderlying u) ∞ (volume.restrict (Ω : Set (Space d)))).toReal * ‖v‖ +
        (eLpNorm (sobolevUnderlying v) ∞ (volume.restrict (Ω : Set (Space d)))).toReal * ‖u‖

end JointAnalysis.AN11.Expected

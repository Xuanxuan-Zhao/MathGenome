import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SmoothJets
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ZeroExtension
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatJetKernel
import MathGenome.Internal.FourierSobolev.Specs.P102.Trace.OrdinaryTraceMap

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4 P102.Trace
open scoped ENNReal ContDiff Topology
namespace JointAnalysis.AN11
namespace IntervalJets

def domain (a b : ℝ) : Opens (Space 1) :=
  ⟨{x | x 0 ∈ Ioo a b}, isOpen_Ioo.preimage (by fun_prop : Continuous (fun x : Space 1 => x 0))⟩

def endpt (a b : ℝ) (i : Fin 2) := if i = 0 then a else b

abbrev Values (m : ℕ) (𝕜 : Type) := Fin 2 → Fin m → 𝕜

def taylor {m : ℕ} {𝕜 : Type} [RCLike 𝕜] (c : ℝ) (g : Fin m → 𝕜) (t : ℝ) :=
  ∑ j, (((j.val.factorial : ℝ)⁻¹ * (t-c)^j.val) • g j)

end IntervalJets
namespace Expected
open IntervalJets SmoothJets

def intervalJets : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {a b : ℝ}, a < b → ∀ m : ℕ, 1 ≤ m →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
    ∃ J : Sobolev 𝕜 (domain a b) m p →L[𝕜] Values m 𝕜,
      (∀ u (j : Fin m), ∃ f : ℝ → 𝕜, AbsolutelyContinuousOnInterval f a b ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          sobolevDerivative u (normalIndexValue 0 j) (Ordinary.linePoint t) = f t) ∧
        ∀ i, J u i j = f (endpt a b i)) ∧
    ∃ (L : Values m 𝕜 →L[𝕜] Sobolev 𝕜 (domain a b) m p) (χ : Fin 2 → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
        χ i =ᶠ[𝓝 (endpt a b i)] fun _ => 1) ∧
      Disjoint (tsupport (χ 0)) (tsupport (χ 1)) ∧
      ∀ g, J (L g) = g ∧ ∀ᵐ t ∂volume.restrict (Ioo a b),
        sobolevUnderlying (L g) (Ordinary.linePoint t) =
          ∑ i, χ i t • taylor (endpt a b i) (g i) t

def halfJetCriterion : Prop :=
  ∀ {n m : ℕ} {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 ≤ m →
    ∀ (hp : p ≠ ⊤) (T : HalfSobolev n 𝕜 p →L[𝕜] BoundaryLp n 𝕜 p)
      (hT : IsFlatTrace T) (u : Sobolev 𝕜 (halfSpace n) m p),
      ((∀ j : Fin m, flatJetValue hp T hT j u = 0) ↔
        u ∈ sobolevZeroSubmodule 𝕜 (halfSpace n) m p) ∧
      (u ∈ sobolevZeroSubmodule 𝕜 (halfSpace n) m p ↔
        ∃ w : Sobolev (d := n+1) 𝕜 ⊤ m p,
          sobolevUnderlying w = lpZeroExtension (halfSpace n) p (sobolevUnderlying u))

def smoothJetCriterion : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ∀ Ω : Opens (Space (n+1)),
    IsBoundedSmoothOpen (n := n) Ω → ∀ ν r, Collar.IsCollar Ω ν r →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : Sobolev ℂ Ω m p)
      (g : Data Ω m p), Realizes ν r hp u g →
    (g = 0 ↔ u ∈ sobolevZeroSubmodule ℂ Ω m p) ∧
    (u ∈ sobolevZeroSubmodule ℂ Ω m p ↔ ∃ w : Sobolev (d := n+1) ℂ ⊤ m p,
      sobolevUnderlying w = lpZeroExtension Ω p (sobolevUnderlying u))

def smoothRange : Prop := smoothAtlasExists ∧ smoothJets
def lipschitzCriterion : Prop := ZeroExtensionCriterion

end Expected
end JointAnalysis.AN11

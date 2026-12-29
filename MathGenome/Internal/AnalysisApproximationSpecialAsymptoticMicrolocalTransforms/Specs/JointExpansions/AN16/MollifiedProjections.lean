import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ProjectionFamily
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ConvexSeparation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_02

noncomputable section
open JointExpansions.AN19 MeasureTheory TopologicalSpace Set Filter Metric
open JointAnalysis.AN11 (compactExtension regularize complexKernel RealKernel)
open P102.U4.Mollification (scaledKernel)
open scoped Pointwise Topology
namespace JointExpansions.AN16.MollifiedProjections
open ProjectionFamily

abbrev Test (n : ℕ) := TestSpace (n := n) ⊤

def Represents {n : ℕ} (f : E n → ℂ) (S : Dist n) (h : IsCompact (relativeSupport S)) :=
  ∀ ψ : Smooth n, compactExtension S h ψ = ∫ x, f x * ψ.val x

/-- Convolution on the offset line, written in dual form. -/
def Commutes (D Q B : Dist 1) : Prop :=
  ∀ φ : Test 1, ∃ g : Smooth 1,
    (∀ s : E 1, ∃ τ : Test 1, (∀ t, τ t = φ (s + t)) ∧ g.val s = Q τ) ∧
    ∀ h : IsCompact (relativeSupport D), B φ = compactExtension D h g

def Expected.mollify : Prop :=
  ∀ {n : ℕ} (T : Dist n) (h : IsCompact (relativeSupport T)),
  ∃ ρ : RealKernel n, (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 ∧
    tsupport ρ ⊆ closedBall 0 1 ∧
    (∀ φ : Test n, Tendsto (fun ε => ∫ x, regularize T ρ ε x * φ x)
      (𝓝[>] 0) (𝓝 (T φ))) ∧
    ∀ ε : ℝ, 0 < ε →
      let r := scaledKernel (complexKernel ρ) ε
      let f := regularize T ρ ε
      (∫ x, r x) = 1 ∧ tsupport r ⊆ closedBall 0 ε ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ tsupport f ⊆ relativeSupport T + closedBall 0 ε ∧
      HasCompactSupport f ∧
      ∃ (S F : Dist n) (a : IsCompact (relativeSupport S)) (b : IsCompact (relativeSupport F)),
        Represents r S a ∧ Represents f F b ∧
        ∀ D Q B, Data T h D → Data S a Q → Data F b B → ∀ ω,
          relativeSupport (Q ω) ⊆ line '' Icc (-ε) ε ∧
          Commutes (D ω) (Q ω) (B ω) ∧
          ∀ K : Set (E n), IsSupportSet K →
            relativeSupport (D ω) ⊆ line '' supportInterval K ω.val →
            relativeSupport (B ω) ⊆ line '' supportInterval (K + closedBall 0 ε) ω.val

end JointExpansions.AN16.MollifiedProjections

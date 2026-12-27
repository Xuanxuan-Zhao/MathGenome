import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ExteriorEstimate

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4
open ExpandedFA.Distributions (Domain)
open scoped ContDiff NNReal
namespace JointAnalysis.AN11.Exterior

variable {n j : ℕ} {𝕜 : Type} [RCLike 𝕜]

def ambientJet (j : ℕ) (f : Space (n+1) → 𝕜) : Jet (n+1) j 𝕜 :=
  fun α => multiPartial f α.val

def outsideSet (W : Cover n) := coords (n+1) ⁻¹' (W.U : Set _)

def graphSet (a : Domain n → ℝ) : Set (Space (n+1)) :=
  {x | x (Fin.last n) = a (fun i => x i.castSucc)}

def fitsGraph (W : Cover n) (a : Domain n → ℝ) : Prop :=
  (W.G : Set (Space (n+1))) = {x | a (fun i => x i.castSucc) < x (Fin.last n)} ∧
  (W.U : Set (Domain (n+1))) = {x | x (Fin.last n) < a (fun i => x i.castSucc)}

open Classical in
def joined (W : Cover n) (v : Jet (n+1) j 𝕜) : Jet (n+1) j 𝕜 :=
  fun α x => if x ∈ outsideSet W then multiPartial (extension W v) α.val x else v α x

namespace Expected

def GraphGluing : Prop :=
  ∀ {n j : ℕ} {𝕜 : Type} [RCLike 𝕜] (W : Cover n)
    {L : ℝ≥0} {a : Domain n → ℝ}, LipschitzWith L a → fitsGraph W a →
    ∀ f : Space (n+1) → 𝕜, ContDiff ℝ ∞ f → HasCompactSupport f →
    let v := ambientJet j f
    let g := joined W v
    (∃ C : ℝ, 0 < C ∧ ∀ α : SobolevIndex (n+1) (j+1), ∀ x ∈ outsideSet W,
      ‖multiPartial (extension W v) α.val x - v α x‖ ≤
        C * Metric.infDist x (graphSet a) ^ (j+1-α.val.card)) ∧
    (∀ α, LocallyIntegrable (g α) volume) ∧
    (∀ α : SobolevIndex (n+1) (j+1), α.val.card < j+1 → LocallyLipschitz (g α)) ∧
    ∀ (α : SobolevIndex (n+1) (j+1)) (φ : TestSpace 𝕜 (⊤ : Opens (Space (n+1)))),
      (∫ x, g α x * φ x) = (-1 : 𝕜) ^ α.val.card *
        ∫ x, g (zeroSobolevIndex _ _) x * multiPartial φ α.val x

end Expected
end JointAnalysis.AN11.Exterior

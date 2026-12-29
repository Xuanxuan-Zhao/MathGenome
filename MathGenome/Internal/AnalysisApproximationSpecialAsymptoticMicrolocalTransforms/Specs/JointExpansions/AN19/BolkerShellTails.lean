import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerShellLimit

noncomputable section
open scoped ContDiff
open Topology Filter MeasureTheory
namespace JointExpansions.AN19.Bolker.DiagonalPsi
open Mixed
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

def Expected.shell_tails : Prop :=
  ∀ {n N l : ℕ} {m : ℝ} {S : Set ((E n × E n) × E N)}
    {φ : (E n × E n) × E N → ℝ} {a : (E n × E n) × E N → ℂ}
    {Γ : Set (Cot (E (n+n)))} {D : E (n+n) ≃L[ℝ] (E n × E n)},
    n ≤ l → MeasurePreserving D → Γ ⊆ diagonal D →
    Composition.NormalForm (liftBase D ⁻¹' S) (φ ∘ liftBase D) Γ (l-n)
      (a ∘ liftBase D) (m+m) →
    (∀ᶠ t in 𝓝 (0 : E N), ∀ z, a (z,t) = 0) →
    ∀ τ, FrequencyCutoff τ →
      ∀ χ : E N → ℂ, FrequencyCutoff χ → (∀ q, (a ∘ liftBase D) q * χ q.2 = 0) →
      let b := shellSymbol D (φ ∘ liftBase D) (a ∘ liftBase D) χ τ
      ContDiff ℝ ∞ b ∧
      ∃ ψ : E N → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ ∧
        ∀ (X : Set (E n)), IsCompact X → ∀ (t : ℝ) (ds : List (E n × E n)),
          let K := X ×ˢ {η : E n | 1/2 ≤ ‖η‖ ∧ ‖η‖ ≤ 2}
          let F := fun (R : ℝ) (p : E n × E n) => b (p.1, R • p.2) -
            comparableIntegral D (φ ∘ liftBase D) (a ∘ liftBase D) ψ R p
          (∀ R : ℝ, 1 ≤ R → ∀ p ∈ K, ContDiffAt ℝ ∞ (partials ds (F R)) p) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ p ∈ K, ‖partials ds (F R) p‖ ≤ C * R ^ t

end JointExpansions.AN19.Bolker.DiagonalPsi

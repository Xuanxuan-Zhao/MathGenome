import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.RellichLebesgue

open MeasureTheory TopologicalSpace P102.U4 Filter Set
open P102.Fractional (IsBoundedLipschitzOpen)
open scoped NNReal ENNReal Topology
namespace JointAnalysis.AN11.Expected

variable {d m k : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- Classical partials on the open set, extending with Hölder bounds to its closure.
Values outside the closure are immaterial. -/
def ClosureJet (Ω : Opens (Space d)) (β : ℝ)
    (f : SobolevIndex d k → Space d → 𝕜) : Prop :=
  (∀ a, ContinuousOn (f a) (closure (Ω : Set _)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closure (Ω : Set _), ∀ y ∈ closure (Ω : Set _),
      ‖f a x - f a y‖ ≤ B * ‖x-y‖ ^ β) ∧
  ∀ (a b : SobolevIndex d k) (i : Fin d), b.val = {i} + a.val →
    ∀ (z : ACL.Transverse i) (t : ℝ), ACL.line i z t ∈ Ω →
      HasDerivAt (fun s => f a (ACL.line i z s)) (f b (ACL.line i z t)) t

def HolderConverges (S : Set (Space d)) (β : ℝ)
    (f : ℕ → Space d → 𝕜) (g : Space d → 𝕜) : Prop :=
  TendstoUniformlyOn f g atTop S ∧
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y ∈ S,
    ‖(f n x - g x) - (f n y - g y)‖ ≤ ε * ‖x-y‖ ^ β

/-- Sequential compactness of the inclusion in the full Hölder norm.
The continuous representatives of each weak derivative are unique on the closure. -/
def HolderCompact (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    (hk : k < m) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] (β : ℝ) : Prop :=
  ∀ u : ℕ → Sobolev 𝕜 Ω m p, Bornology.IsBounded (range u) →
    ∃ (f : ℕ → SobolevIndex d k → Space d → 𝕜) (σ : ℕ → ℕ)
      (g : SobolevIndex d k → Space d → 𝕜),
      (∀ j, ClosureJet Ω β (f j) ∧ ∀ a : SobolevIndex d k,
        (sobolevDerivative (u j) ⟨a.val,a.property.trans hk.le⟩ : Space d → 𝕜)
          =ᵐ[volume.restrict Ω] f j a) ∧
      StrictMono σ ∧ ClosureJet Ω β g ∧
      ∀ a, HolderConverges (closure (Ω : Set _)) β (fun j => f (σ j) a) (g a)

def RellichDerivatives : Prop :=
  RellichLebesgue ∧
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (Ω : Opens (Space (n+1))),
    IsBoundedLipschitzOpen (n := n) Ω →
  ∀ (m k : ℕ) (hk : k < m) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))],
    (∀ β : ℝ, 0 < β → β < min 1 (m - (↑(n+1 : ℕ) : ℝ) / p - k) →
      HolderCompact 𝕜 Ω hk p β) ∧
    ((Ω : Set (Space (n+1))).Nonempty →
      (∀ (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))],
        1 / (q : ℝ) = 1 / (p : ℝ) - ((m : ℝ) - k) / ↑(n+1 : ℕ) →
        ¬ ∃ J : Sobolev 𝕜 Ω m p →L[𝕜] Sobolev 𝕜 Ω k q,
          (∀ u, (sobolevUnderlying (J u) : Space (n+1) → 𝕜) =ᵐ[volume.restrict Ω]
            sobolevUnderlying u) ∧
          ∀ A, Bornology.IsBounded A → IsCompact (closure (J '' A))) ∧
      (∀ β : ℝ, β = m - (↑(n+1 : ℕ) : ℝ) / p - k → 0 < β → β < 1 →
        ¬ HolderCompact 𝕜 Ω hk p β))

end JointAnalysis.AN11.Expected

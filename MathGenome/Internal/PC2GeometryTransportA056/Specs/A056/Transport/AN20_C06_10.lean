import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTBLDistance
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFokkerPlanck
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTACData

open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace A056.OT.JKO.Spec

/-- AN20-C06-10. The last clause applies to every convergent subsequence. -/
def jko_limit : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {m : Law n} {τ : ℕ → ℝ},
    (∀ x, 0 ≤ V x) → ContDiff ℝ 1 V →
    freeEnergy V m.law ≠ ⊥ → freeEnergy V m.law ≠ ⊤ →
    (∀ j, 0 < τ j) → Tendsto τ atTop (𝓝 0) →
    (∃ μ : ℕ → ℕ → Law n, ∀ j, IsSequence V (τ j) m (μ j)) ∧
    ∀ μ : ℕ → ℕ → Law n, (∀ j, IsSequence V (τ j) m (μ j)) →
      let converges := fun (φ : ℕ → ℕ) (g : ℝ → Law n) =>
        ∀ T ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T,
          blDist (curve (τ (φ j)) (μ (φ j)) t).law (g t).law < ε
      (∃ φ g, StrictMono φ ∧ converges φ g ∧ ContinuousOn (fun t => (g t).law) (Ici 0)) ∧
      ∀ φ g, StrictMono φ → converges φ g →
        IsFokkerPlanckSolution V m.law (fun t => (g t).law) ∧
        (∀ t : ℝ, 0 ≤ t → ⊥ < entropy (g t).law ∧ entropy (g t).law < ⊤) ∧
        (∀ T : ℝ, 0 ≤ T → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ t ∈ Icc 0 T,
          secondMoment (g t).law ≤ M) ∧
        ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∃ v : ℝ → ℝ,
          MemLp v 2 (volume.restrict (Ioo a b)) ∧
          (∀ᵐ r ∂volume.restrict (Ioo a b), 0 ≤ v r) ∧
          ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
            Wp (g s) (g t) ≤ ∫ r in s..t, v r

end A056.OT.JKO.Spec

import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiniteAverages
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace FourVolumes.AN05.Expected

def regularization : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {u : Cn n → EReal}, IsPlurisubharmonicOn D u →
    (∀ x ∈ D, ∃ a ∈ connectedComponentIn D x, u a ≠ ⊥) →
    (LocallyIntegrableOn (fun z => (u z).toReal) D (lebesgueVolume n) ∧
      ∀ᵐ z ∂(lebesgueVolume n).restrict D, u z ≠ ⊥ ∧ u z ≠ ⊤) ∧
    ∀ {ρ : Cn n → ℝ}, IsRadialMollifier ρ →
    let f := fun ε z => ∫ y, rescaledMollifier ρ ε (z - y) * (u y).toReal ∂lebesgueVolume n
    (∀ ε : ℝ, 0 < ε →
      ContDiffOn ℝ ∞ (f ε) (smoothingRegion D ε) ∧
      IsPlurisubharmonicOn (smoothingRegion D ε) (fun z => ↑(f ε z))) ∧
    (∀ z ∈ D, MonotoneOn (fun ε => f ε z) {ε | 0 < ε ∧ z ∈ smoothingRegion D ε} ∧
      Tendsto (fun ε => (f ε z : EReal)) (𝓝[>] 0) (𝓝 (u z))) ∧
    ∀ K : Set (Cn n), IsCompact K → K ⊆ D →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), K ⊆ smoothingRegion D ε) ∧
      (ContinuousOn u K →
        (∀ V : Set (EReal × EReal), IsOpen V → diagonal EReal ⊆ V →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K, (u z, (f ε z : EReal)) ∈ V) ∧
        ((∀ z ∈ K, u z ≠ ⊥) →
          TendstoUniformlyOn f (fun z => (u z).toReal) (𝓝[>] 0) K))
end FourVolumes.AN05.Expected

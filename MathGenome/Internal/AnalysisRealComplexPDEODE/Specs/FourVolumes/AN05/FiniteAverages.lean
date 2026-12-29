import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RadialMeans
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set
namespace FourVolumes.AN05.Expected

def finiteCenterBall : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {u : Cn n → EReal}, IsPlurisubharmonicOn D u →
    ∀ {a : Cn n} {r : ℝ}, 0 < r → euclideanClosedBall a r ⊆ D → u a ≠ ⊥ →
    IntegrableOn (fun z => (u z).toReal) (euclideanBall a r) (lebesgueVolume n) ∧
    ∀ᵐ z ∂(lebesgueVolume n).restrict (euclideanBall a r), u z ≠ ⊥ ∧ u z ≠ ⊤

def locallyIntegrablePSH : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {u : Cn n → EReal}, IsPlurisubharmonicOn D u →
    (∀ x ∈ D, ∃ a ∈ connectedComponentIn D x, u a ≠ ⊥) →
    LocallyIntegrableOn (fun z => (u z).toReal) D (lebesgueVolume n) ∧
    ∀ᵐ z ∂(lebesgueVolume n).restrict D, u z ≠ ⊥ ∧ u z ≠ ⊤

end FourVolumes.AN05.Expected

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Banach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

namespace Specs.IndexGeometry.AN10.C01
open Filter
open scoped Topology
universe u

/-- AN-10 1.2. Index both root expressions by all positive integers. -/
def spectrumRadius : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A], Banach.IsUnitalBanach A →
    ∀ a : A,
      (Banach.spectrum A a).Nonempty ∧ IsCompact (Banach.spectrum A a) ∧
      (∃ z ∈ Banach.spectrum A a, ‖z‖ = Banach.radius A a) ∧
      (∀ z ∈ Banach.spectrum A a, ‖z‖ ≤ Banach.radius A a) ∧
      Tendsto (fun n : ℕ => ‖a ^ (n + 1)‖ ^ (1 / ((n + 1 : ℕ) : ℝ))) atTop
        (𝓝 (Banach.radius A a)) ∧
      sInf (Set.range (fun n : ℕ => ‖a ^ (n + 1)‖ ^ (1 / ((n + 1 : ℕ) : ℝ)))) =
        Banach.radius A a

def polynomialMapping : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A], Banach.IsUnitalBanach A →
    ∀ (a : A) (p : Polynomial ℂ),
      Banach.spectrum A (Polynomial.aeval a p) =
        (fun z => Polynomial.eval z p) '' Banach.spectrum A a

def divisionIsometry : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A], Banach.IsUnitalBanach A →
    (∀ a : A, a ≠ 0 → IsUnit a) →
    ∃ e : ℂ ≃ₐ[ℂ] A, (∀ z : ℂ, e z = z • (1 : A)) ∧ Isometry e

end Specs.IndexGeometry.AN10.C01

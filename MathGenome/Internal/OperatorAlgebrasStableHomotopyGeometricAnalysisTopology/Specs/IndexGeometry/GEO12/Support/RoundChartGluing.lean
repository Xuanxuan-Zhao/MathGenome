import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Conformal

noncomputable section
open MeasureTheory
namespace IndexGeometry.GEO12.Conformal.RoundChartGluing

variable {n : ℕ}

def S (n : ℕ) : Set (E n) := {x | x ⬝ᵥ x ≤ 1}

def ChangeData (n : ℕ) : Prop :=
  ∀ f : E n → ℝ,
    (Integrable f volume ↔
      Integrable (fun x => (x ⬝ᵥ x)⁻¹ ^ n * f ((x ⬝ᵥ x)⁻¹ • x)) volume) ∧
    (∫ x, f x) = ∫ x, (x ⬝ᵥ x)⁻¹ ^ n * f ((x ⬝ᵥ x)⁻¹ • x)

def Pair (F F' : E n → ℝ) : Prop :=
  (∀ x, 0 ≤ F x) ∧ (∀ x, 0 ≤ F' x) ∧
  IntegrableOn F (S n) volume ∧ IntegrableOn F' (S n) volume ∧
  ∀ x ≠ 0, (x ⬝ᵥ x)⁻¹ ^ n * F ((x ⬝ᵥ x)⁻¹ • x) = F' x

end IndexGeometry.GEO12.Conformal.RoundChartGluing

namespace Specs.IndexGeometry.GEO12.RoundChartGluing
open _root_.IndexGeometry.GEO12.Conformal
open _root_.IndexGeometry.GEO12.Conformal.RoundChartGluing

def glue : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ChangeData n → ∀ {F F' : E n → ℝ}, Pair F F' →
    Integrable F volume ∧ Integrable F' volume ∧
    (∫ x, F x) = (∫ x, F' x) ∧
    (∫ x, F x) ≤ (∫ x in S n, F x) + ∫ x in S n, F' x

def estimate : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ChangeData n → ∀ {F F' H H' : E n → ℝ},
    Pair F F' → Pair H H' → ∀ {r C : ℝ}, 0 < r → 0 ≤ C →
    (∫ x in S n, F x) ^ r ≤ C * (∫ x, H x) →
    (∫ x in S n, F' x) ^ r ≤ C * (∫ x, H' x) →
    (∫ x, F x) ^ r ≤ (2 : ℝ) ^ r * C * ∫ x, H x

end Specs.IndexGeometry.GEO12.RoundChartGluing

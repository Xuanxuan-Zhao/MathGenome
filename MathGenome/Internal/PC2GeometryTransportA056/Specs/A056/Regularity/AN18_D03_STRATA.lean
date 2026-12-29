import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_TANGENT_CONE

open MeasureTheory Set
open scoped ENNReal
namespace A056.Varifold.StrataSpec

/-- The exponent ∞ includes locally bounded mean curvature. Planar tangents
include all positive integer multiplicities. -/
def statement : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m → V.IsIntegral →
  ∀ H : U → E N, V.HasGeneralizedMeanCurvature H →
  ∀ p : ℝ≥0∞, (m : ℝ≥0∞) < p →
  (∀ K : Set U, IsCompact K → MemLp H p (V.weight.restrict K)) →
  (∀ k : ℕ, k ≤ m → dimH (V.stratum k) ≤ (k : ℝ≥0∞)) ∧
  dimH {a | a ∈ Subtype.val '' V.M ∧
    ¬ ∃ C, V.IsTangentCone a C ∧ ∃ (P : G N m) (q : ℕ), 0 < q ∧
      C.val = (q : ℝ≥0∞) • unitPlaneVarifold univ 0 P} ≤ ((m - 1 : ℕ) : ℝ≥0∞)

end A056.Varifold.StrataSpec

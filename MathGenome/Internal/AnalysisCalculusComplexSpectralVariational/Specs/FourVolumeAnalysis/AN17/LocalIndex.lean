import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DegreeData
import Mathlib.LinearAlgebra.Determinant

namespace Specs.FourVolumeAnalysis.AN17.Brouwer
open _root_.D04 Set Function Topology

def localRules {n : ℕ} (D : (E n → E n) → Set (E n) → E n → ℤ) : Prop :=
  (∀ U y, IsOpen U → Bornology.IsBounded U → y ∈ U → D id U y = 1) ∧
  (∀ (U : Set (E n)), IsOpen U → Bornology.IsBounded U →
    ∀ (H : unitInterval → E n → E n) (y : unitInterval → E n),
    ContinuousOn (Function.uncurry H) (univ ×ˢ closure U) → Continuous y →
    (∀ t x, x ∈ frontier U → H t x ≠ y t) → D (H 0) U (y 0) = D (H 1) U (y 1)) ∧
  (∀ F U y, admissibleValue F U y → ∀ (k : ℕ) (V : Fin k → Set (E n)),
    (∀ i, IsOpen (V i)) → (∀ i, V i ⊆ U) → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ closure U, F x = y → ∃ i, x ∈ V i) → D F U y = ∑ i, D F (V i) y) ∧
  (∀ F y, D F ∅ y = 0)

def localIndexType : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (D : (E n → E n) → Set (E n) → E n → ℤ), localRules D →
  ∀ (F : E n → E n) (a y : E n) (A : E n →L[ℝ] E n),
    F a = y →
    (∃ U ∈ 𝓝 a, ContinuousOn F U) → HasFDerivAt F A a → A.toLinearMap.det ≠ 0 →
    ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ →
      admissibleValue F (Metric.ball a r) y ∧
      D F (Metric.ball a r) y = if 0 < A.toLinearMap.det then 1 else -1

end Specs.FourVolumeAnalysis.AN17.Brouwer

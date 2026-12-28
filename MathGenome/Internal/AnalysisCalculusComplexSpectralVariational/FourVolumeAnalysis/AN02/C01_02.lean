import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C01_01
import MathGenome.Internal.MultivariableAnalysis.D04.C02.DerivativeBridge

open Filter Topology

namespace FourVolumeAnalysis.AN02

theorem frechet_unique {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {x : E} {A : E →L[ℝ] F}
    (_hU : IsOpen U) (_hx : x ∈ U) (hA : HasFDerivAt f A x)
    {B : E →L[ℝ] F} (hB : HasFDerivAt f B x) :
    A = B := by
  exact hA.unique hB

theorem frechet_continuousAt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {x : E} {A : E →L[ℝ] F}
    (_hU : IsOpen U) (_hx : x ∈ U) (hA : HasFDerivAt f A x) :
    ContinuousAt f x := by
  exact hA.continuousAt

theorem frechet_increment_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {x : E} {A : E →L[ℝ] F}
    (_hU : IsOpen U) (_hx : x ∈ U) (hA : HasFDerivAt f A x) :
    ∀ᶠ h in 𝓝 (0 : E), ‖f (x + h) - f x‖ ≤ (‖A‖ + 1) * ‖h‖ := by
  filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.mp hA).bound zero_lt_one] with h hh
  calc
    _ = ‖f (x + h) - f x - A h + A h‖ := by rw [sub_add_cancel]
    _ ≤ ‖f (x + h) - f x - A h‖ + ‖A h‖ := norm_add_le _ _
    _ ≤ 1 * ‖h‖ + ‖A‖ * ‖h‖ := add_le_add hh (norm_apply_le A h)
    _ = _ := by rw [add_mul, add_comm (1 * ‖h‖)]

theorem frechet_directional {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {x : E} {A : E →L[ℝ] F}
    (hU : IsOpen U) (hx : x ∈ U) (hA : HasFDerivAt f A x) (v : E) :
    D04.HasDirectionalDerivative f x v (A v) := by
  exact D04.totalDerivative_hasDirectionalDerivative U f x v A
    ((D04.hasTotalDerivative_iff_hasFDerivAt U f A x hU hx).mpr hA)

theorem frechet_coordinate {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (D04.E n)} {f : D04.E n → F} {x : D04.E n} {A : D04.E n →L[ℝ] F}
    (hU : IsOpen U) (hx : x ∈ U) (hA : HasFDerivAt f A x) (j : Fin n) :
    D04.HasDirectionalDerivative f x (D04.standardBasis n j) (A (D04.standardBasis n j)) := by
  exact frechet_directional hU hx hA (D04.standardBasis n j)

end FourVolumeAnalysis.AN02

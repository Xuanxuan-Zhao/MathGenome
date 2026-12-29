import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FirstVariationData
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace A056.VariationDerivativeSpec

def expansion : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (X : VariationTest U) (K : Set (E N)),
    IsCompact K → ∀ (F : ℝ → C1Diffeomorphism U U),
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x ∈ K,
      ‖t⁻¹ • (fderiv ℝ (F t).val.1 x - 1) - fderiv ℝ X.val x‖ < ε) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x ∈ K, ∀ S : G N m,
      |(planeJacobian (fderiv ℝ (F t).val.1 x) S - 1) / t - tangentialDiv S X.val x| < ε

def mass_derivative : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (X : VariationTest U)
    (K : Set (E N)), IsCompact K → K ⊆ U → tsupport X.val ⊆ K →
    ∀ (W : Set U), MeasurableSet W → IsCompact (closure W) → Subtype.val ⁻¹' K ⊆ W →
    ∀ (F : ℝ → C1Diffeomorphism U U), Set.EqOn (F 0).val.1 id U →
    (∀ᶠ t in 𝓝 (0 : ℝ), Set.EqOn (F t).val.1 id (U \ K)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x ∈ K,
      ‖t⁻¹ • (fderiv ℝ (F t).val.1 x - 1) - fderiv ℝ X.val x‖ < ε) →
    HasDerivAt (fun t => ((V.push (F t)).map Prod.fst).real W) (V.firstVariation X) 0

def perturbation : Prop :=
  ∀ {N : ℕ} {U : Set (E N)}, IsOpen U → ∀ X : VariationTest U,
    ContDiff ℝ ∞ X.val →
    ∃ F : ℝ → C1Diffeomorphism U U, ∀ᶠ t in 𝓝 (0 : ℝ),
      (F t).val.1 = (fun x => x + t • X.val x) ∧
      ContDiff ℝ ∞ (F t).val.1 ∧ ContDiff ℝ ∞ (F t).val.2 ∧
      (∀ x, fderiv ℝ (F t).val.1 x = 1 + t • fderiv ℝ X.val x) ∧
      Set.EqOn (F t).val.1 id (tsupport X.val)ᶜ

end A056.VariationDerivativeSpec

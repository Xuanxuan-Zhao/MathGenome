import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiablePush
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.CompactFieldFlow
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.VariationDerivative
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmoothMeanCurvature

open MeasureTheory Filter Topology Set
namespace A056.VariationSpec

def pushforward : Prop :=
  GrassmannPushSpec.push_comp ∧ RectifiablePushSpec.push

def flow_mass : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (X : VariationTest U)
    (F : ℝ → C1Diffeomorphism U U), EqOn (F 0).val.1 id U →
    (∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ U,
      HasDerivAt (fun s => (F s).val.1 x) (X.val ((F t).val.1 x)) t) →
    ∀ W : Set U, IsCompact (closure W) → Subtype.val ⁻¹' tsupport X.val ⊆ W →
      HasDerivAt (fun t => ((V.push (F t)).map Prod.fst).real W) (V.firstVariation X) 0

def stationary : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m),
    V.Stationary ↔ ∀ X : VariationTest U,
      (∫ z, tangentialDiv z.2 X.val z.1.val ∂V.val) = 0

def curvature : Prop :=
  ∀ {N m : ℕ} {U M : Set (E N)} {T : E N → G N m} {c : ℝ}
    {V : Varifold U m} {h : U → E N},
    1 ≤ m → 0 < c → V.Represents M (fun _ => c) T →
    V.HasGeneralizedMeanCurvature h →
    (∀ x ∈ M, ∃ W F p, x ∈ W ∧ SmoothSurface.Patch M W T F p) →
    ∀ᵐ y ∂V.weight, y.val ∈ M ∧ ∀ W F p, y.val ∈ W → SmoothSurface.Patch M W T F p →
      h y = SmoothSurface.laplace F (p y.val)

end A056.VariationSpec

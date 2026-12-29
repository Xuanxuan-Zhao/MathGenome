import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_FLAT_PROPERTIES
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.NormalPush

noncomputable section
open Filter
open scoped Topology NNReal ContDiff
namespace A056.Flat.Spec
attribute [local instance] group uniform topology compatible

def pushEvaluation : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
  ∀ {N : ℕ} {m : ℤ} {K : Set (E N)} {f : E N → E N} {L : ℝ≥0}
    {P F}, IsChainBox K → LipschitzWith L f → PolyhedralPush.PiecewiseAffine f →
    ExtendsPush f L P F →
    ∀ T : Chain N m →+ AmbientCurrent N m,
    (∀ D : PolyhedralChain N m, T (embed D) = D.val) →
    (∀ α : AmbientTest N m, Continuous (fun A => T A α)) →
    ∀ A ∈ inSet K m,
      (∀ χ : E N → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        (∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) →
        ∀ α : AmbientTest N m,
        Tendsto (fun t => T A (cutoffPullback
          (Smoothing.smooth (Smoothing.byFunction Set.univ f) t) χ α))
          (𝓝[>] 0) (𝓝 (T (F m A) α))) ∧
      (IsNormalCurrent (T A) → IsPushLimit (T A) f (T (F m A))) ∧
      (T A = 0 → T (F m A) = 0)

end A056.Flat.Spec

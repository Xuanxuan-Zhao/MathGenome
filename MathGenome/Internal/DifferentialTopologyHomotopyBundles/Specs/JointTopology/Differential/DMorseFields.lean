import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSmoothBundle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCriticalTracks

namespace JointTopology.MorseFields
open SmoothManifolds ModelData MorseData MorseOpen Filter Topology Set
open scoped ContDiff
universe u

/-- The field is given as a finite sum of chart vectors V i in the original
frames, multiplied by smooth weights w i and extended by zero off their
supports. Each summand has compact support inside its chart. -/
def fieldsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M), IsBoundaryless S →
    ∀ f : Functions S, IsMorse S f.val →
    InjOn f.val {x | IsCritical S f.val x} →
    letI := cTwo S
    ∀ᶠ g in 𝓝 f,
      ∃ A : ℝ × ℝ → ℝ, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      ∃ (k : ℕ) (c : Fin k → ModelChart n a M)
        (w : Fin k → ℝ × M → ℝ) (V : Fin k → ℝ × Euclidean n → Euclidean n),
        (∀ i, c i ∈ S.smoothStructure.val ∧ HasCompactSupport (w i) ∧
          (∀ z : ℝ × M, ∀ d ∈ S.smoothStructure.val, z.2 ∈ d.source →
            ∃ W : ℝ × Euclidean n → ℝ, ContDiffAt ℝ ∞ W (z.1,(d z.2).val) ∧
              (fun y : ℝ × M => W (y.1,(d y.2).val)) =ᶠ[𝓝 z] w i) ∧
          ∀ z ∈ tsupport (w i), z.2 ∈ (c i).source ∧
            ContDiffAt ℝ ∞ (V i) (z.1,(c i z.2).val)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : M,
          let h := fun y => f.val y + s * (g.val y - f.val y)
          ∀ F : Fin k → Euclidean n → ℝ,
          (∀ i, w i (s,x) ≠ 0 → IsChartExtension S h x (c i) (F i)) →
          (∑ i, w i (s,x) * fderiv ℝ (F i) (c i x).val (V i (s,(c i x).val))) =
            g.val x - f.val x - A (s,h x)

open TangentData TangentBundleData BundleOperationsData

/-- The intrinsic field acts on the smooth germ of the interpolated function.
Its coefficients admit joint extensions for every tangent realization. -/
def realizationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M), IsBoundaryless S →
    ∀ f : Functions S, IsMorse S f.val →
    InjOn f.val {x | IsCritical S f.val x} →
    letI := cTwo S
    ∀ᶠ g in 𝓝 f,
      ∃ A : ℝ × ℝ → ℝ, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      ∃ X : ℝ → ∀ x, TangentSpace S x,
        (∀ {B : TangentBundleStructure S} (R : TangentRealization B),
          BundleDefs.IsTimeField R id X) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : M,
          let h := fun y => f.val y + s * (g.val y - f.val y)
          ∃ H : SmoothGerm S x, H.val = Germ.ofFun h ∧
            (X s x).val H = g.val x - f.val x - A (s,h x)

end JointTopology.MorseFields

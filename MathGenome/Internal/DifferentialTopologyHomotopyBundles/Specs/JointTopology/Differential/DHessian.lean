import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Morse

namespace JointTopology.HessianContracts
open SmoothManifolds ModelData FiniteRegularityData MorseData Filter Topology
universe u

def chartExists : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M), IsCritical S f p →
    ∀ c ∈ S.smoothStructure.val, p ∈ c.source → ∃ g, IsCriticalChart S f p c g

def change : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M) (c d : ModelChart n a M)
    (g h : Euclidean n → ℝ), IsCriticalChart S f p d h → IsChartExtension S f p c g →
    IsCriticalChart S f p c g ∧
    (∀ v w, chartHessian g (c p).val v w =
      chartHessian h (d p).val (chartDerivative c d id p v) (chartDerivative c d id p w)) ∧
    negativeIndex (chartHessian g (c p).val) = negativeIndex (chartHessian h (d p).val) ∧
    (IsNonsingular (chartHessian g (c p).val) ↔ IsNonsingular (chartHessian h (d p).val))

def symmetric : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M) c g H, HasHessianIn S f p c g H →
    ∀ v w, H v w = H w v

def intrinsic : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M), IsCritical S f p →
    ∃ F : FiberModel S.smoothStructure.val p,
      letI := F.group
      letI := F.module
      ∃ B : Tangent S p →ₗ[ℝ] Tangent S p →ₗ[ℝ] ℝ,
        (∀ v w, B v w = B w v) ∧
        ∀ c g H (h : HasHessianIn S f p c g H) v w,
          B v w = H (F.coordinates c h.1.1.1 h.1.1.2.1 v)
            (F.coordinates c h.1.1.1 h.1.1.2.1 w)

def isolated : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (p : M), IsNondegenerateCritical S f p →
    ∀ᶠ q in 𝓝 p, IsCritical S f q → q = p

end JointTopology.HessianContracts

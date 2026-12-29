import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmoothLinkData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData
import Mathlib.LinearAlgebra.Trace

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace A056.SmoothLink
variable {m : ℕ} {S : Set (E (m+1))} {T : E (m+1) → Submodule ℝ (E (m+1))}

structure LinkChart (S : Set (E (m+1))) (T : E (m+1) → Submodule ℝ (E (m+1))) where
  D : Set (E (m-1))
  O : Set (E (m+1))
  p : E (m-1) → E (m+1)
  domain : IsOpen D
  target : IsOpen O
  image : p '' D = S ∩ O
  embedding : Topology.IsEmbedding (D.domRestrict p)
  smooth : ContDiffOn ℝ ∞ p D
  tangent : ∀ a ∈ D, Function.Injective (fderiv ℝ p a) ∧ (fderiv ℝ p a).range = T (p a)

namespace IntegrationSpec

def partition : Prop :=
  ∀ {m : ℕ} {S : Set (E (m+1))} {T}, IsLink S T → IsCompact S →
  ∃ (s : Finset S) (c : S → LinkChart S T) (w : S → E (m+1) → ℝ),
    (∀ i ∈ s, ContDiff ℝ ∞ (w i) ∧ (∀ x, 0 ≤ w i x) ∧ tsupport (w i) ⊆ (c i).O) ∧
    ∀ x ∈ S, (∀ᶠ y in 𝓝 x, ∑ i ∈ s, w i y = 1) ∧
      ∑ i ∈ s, fderiv ℝ (w i) x = 0

def density : Prop :=
  ∀ {m : ℕ} {S : Set (E (m+1))} {T}, IsLink S T → ∀ (c : LinkChart S T)
    (U : Set (E (m-1))), IsOpen U → U ⊆ c.D →
    H ((m-1 : ℕ) : ℝ) (c.p '' U) =
      ∫⁻ a in U, columnJacobianAtENNReal c.p a ∂euclideanVolume (m-1)

def divergence : Prop :=
  ∀ {m : ℕ} {S : Set (E (m+1))} {T}, IsLink S T → IsCompact S →
    ∀ {u : E (m+1) → ℝ}, Smooth S u → ∀ c : LinkChart S T,
    ∃ v : E (m-1) → E (m-1), ContDiffOn ℝ ∞ v c.D ∧ ∀ a ∈ c.D,
      fderiv ℝ c.p a (v a) = gradient S T u (c.p a) ∧
      columnJacobianAt c.p a * scalarLaplacian S T u (c.p a) =
        LinearMap.trace ℝ _ (fderiv ℝ (fun b => columnJacobianAt c.p b • v b) a).toLinearMap

def parts : Prop :=
  ∀ {d : ℕ} {f g : E d → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f →
    ContDiff ℝ 1 g → ∀ v : E d,
      (∫ x, f x * fderiv ℝ g x v ∂euclideanVolume d) =
        -(∫ x, fderiv ℝ f x v * g x ∂euclideanVolume d)

def positive : Prop :=
  ∀ {m : ℕ} {S : Set (E (m+1))} {T}, IsLink S T →
    ∀ {O}, IsOpen O → (S ∩ O).Nonempty → 0 < linkArea S O

def integral : Prop :=
  ∀ {m : ℕ} {S : Set (E (m+1))} {T}, IsLink S T → IsCompact S →
    ∀ {u : E (m+1) → ℝ}, Smooth S u →
    Integrable (scalarLaplacian S T u) (linkArea S) ∧ linkIntegral S (scalarLaplacian S T u) = 0

end IntegrationSpec
end A056.SmoothLink

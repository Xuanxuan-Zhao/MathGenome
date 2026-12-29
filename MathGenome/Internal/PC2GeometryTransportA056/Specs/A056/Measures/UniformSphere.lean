import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RotationData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

open MeasureTheory Metric
open scoped InnerProductSpace
namespace A056.UniformSphereSpec

def uniformSphere : Prop :=
  ∀ (m : ℕ) (x : UnitSphere (m+1)),
    let σ : Measure (UnitSphere (m+1)) := H m
    sphereLaw x = (σ Set.univ)⁻¹ • σ

def uniformComplementSphere : Prop :=
  ∀ {n m : ℕ} (W : Submodule ℝ (E n)), Module.finrank ℝ ↥Wᗮ = m + 1 →
    let S := sphere (0 : ↥Wᗮ) 1
    let σ : Measure S := H m
    ∀ x : S, (orthogonalHaar ↥Wᗮ).map
      (fun g => (⟨g x.val, by simp [S]⟩ : S)) = (σ Set.univ)⁻¹ • σ

end A056.UniformSphereSpec

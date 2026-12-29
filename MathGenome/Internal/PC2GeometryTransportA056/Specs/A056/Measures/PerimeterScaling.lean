import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DensityData

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace A056.PerimeterScalingSpec

def volumeScaling : Prop :=
  ∀ {n : ℕ} (x : E n) {r : ℝ}, 0 < r → ∀ s : Set (E n),
    euclideanVolume n (η x r '' s) = (ENNReal.ofReal r ^ n)⁻¹ * euclideanVolume n s

def expanding : Prop :=
  ∀ {n : ℕ} {Ω : Set (E n)}, IsOpen Ω → ∀ {x}, x ∈ Ω →
    ∀ K : Set (E n), IsCompact K → ∀ᶠ r in 𝓝[>] (0 : ℝ), K ⊆ η x r '' Ω

def scaling : Prop :=
  ∀ {n : ℕ} [NeZero n] {Ω s : Set (E n)}, IsOpen Ω →
    HasLocallyFinitePerimeter Ω s → ∀ {μ : Measure Ω} {ν : Ω → E n},
    IsOutwardPolar s μ ν → ∀ {x}, x ∈ Ω → ∀ {r : ℝ}, 0 < r →
    let F : Ω → ↥(η x r '' Ω) := fun y => ⟨η x r y, Set.mem_image_of_mem _ y.property⟩
    let m := (ENNReal.ofReal r ^ (n - 1))⁻¹ • μ.map F
    IsOpen (η x r '' Ω) ∧ HasLocallyFinitePerimeter (η x r '' Ω) (η x r '' s) ∧
    IsPerimeterMeasure (η x r '' s) m ∧
    ∃ v, IsOutwardPolar (η x r '' s) m v ∧ ∀ y, v (F y) = ν y

def halfSpace : Prop :=
  ∀ {n : ℕ} (e : E n), ‖e‖ = 1 →
    let s := {z : E n | ⟪z, e⟫ < 0}
    let m := (H ((n - 1 : ℕ) : ℝ)).restrict {z : E n | ⟪z, e⟫ = 0}
    HasLocallyFinitePerimeter Set.univ s ∧
    ∃ μ : Measure (↥(Set.univ : Set (E n))), μ.map Subtype.val = m ∧
      IsPerimeterMeasure s μ ∧ IsOutwardPolar s μ (fun _ => e)

end A056.PerimeterScalingSpec

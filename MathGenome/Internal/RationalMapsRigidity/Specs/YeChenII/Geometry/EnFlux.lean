import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Potential
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.MeasureLaplacian

open Set
open scoped ENNReal NNReal

namespace YeChenII.EnFluxSpec

open DiskSpec GreenSpec
open GermSpec (Holomorphic degree)
open ChangeSpec (fiberMultiplicity)

/-- A single bound for the Green sum with common pole, where the multiplicity
counts all inverse images in the parameter disks. -/
def commonPoleGreenSum_type : Prop :=
  ∀ {ι : Type} [Fintype ι] (V : ι → Set S) (c : S) (y : ι → S)
    (φ : ι → ℂ → S) (M : ℝ≥0) (ρ r : ℝ),
    0 < ρ → ρ < 1 → 0 < r → r < 1 →
    (∀ i, IsOpen (V i) ∧ IsConnected (V i)) →
    (∀ i, c ∈ V i) →
    (∀ i, y i ∈ V i) →
    (∀ i, Holomorphic (M := .plane) (N := .sphere) unitDisk (φ i)) →
    (∀ i, MapsTo (φ i) unitDisk ({c}ᶜ)) →
    (∀ i, ∀ z ∈ unitDisk, degree (M := .plane) (N := .sphere) (φ i) z = 1) →
    (∀ p : S, ∑ i, fiberMultiplicity unitDisk (φ i) p ≤ (M : ℝ≥0∞)) →
    (∀ i, y i ∈ φ i '' disk 0 r) →
    (∀ i, Disjoint (φ i '' disk 0 ρ) (⋃ j, V j)) →
    (∀ i, HasSphereGreen (V i) c) ∧
      let t := (1 + r) / 2
      ∑ i, sphereGreen (V i) c (y i) ≤
        ((t + r) / (t - r) * Real.log (1 / ρ)) * (M : ℝ)

end YeChenII.EnFluxSpec

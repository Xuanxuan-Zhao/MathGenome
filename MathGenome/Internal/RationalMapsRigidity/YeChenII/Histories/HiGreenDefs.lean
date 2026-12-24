import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiGreenDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyDefs
import Mathlib.Topology.Perfect

open Filter
open scoped Topology

noncomputable section

namespace YeChenII

abbrev greenRegularPart : HiGreenSpec.greenRegularPart_type := HiGreenSpec.greenRegularPart

abbrev greenDifference : HiGreenSpec.greenDifference_type := HiGreenSpec.greenDifference

abbrev truncatedGreen : HiGreenSpec.truncatedGreen_type := HiGreenSpec.truncatedGreen

abbrev dirichletEnergy : HiGreenSpec.dirichletEnergy_type := HiGreenSpec.dirichletEnergy

theorem greenRegularPart_eq_of_tendsto {X : Set S} {z : S} {b : ℝ}
    (hG : HasSphereGreen X z)
    (hb : Tendsto (fun y => sphereGreen X z y + Real.log (sphericalDist z y))
      (𝓝[≠] z) (𝓝 b)) :
    greenRegularPart X z = b := by
  classical
  have h : HasSphereGreen X z ∧
      ∃ a : ℝ, Tendsto (fun y => sphereGreen X z y + Real.log (sphericalDist z y))
        (𝓝[≠] z) (𝓝 a) := ⟨hG, b, hb⟩
  rw [greenRegularPart, HiGreenSpec.greenRegularPart, dite_eq_left h]
  exact tendsto_nhds_unique (Classical.choose_spec h.2) hb

@[simp]
theorem greenDifference_pole (X Y : Set S) (z : S) :
    greenDifference X Y z z = greenRegularPart X z - greenRegularPart Y z := by
  simp [greenDifference, HiGreenSpec.greenDifference]

theorem greenDifference_of_ne (X Y : Set S) {z y : S} (hy : y ≠ z) :
    greenDifference X Y z y = sphereGreen X z y - sphereGreen Y z y := by
  simp [greenDifference, HiGreenSpec.greenDifference, hy]

@[simp]
theorem truncatedGreen_pole (X : Set S) (z : S) (M : ℝ) :
    truncatedGreen X z M z = M := by
  simp [truncatedGreen, HiGreenSpec.truncatedGreen]

theorem truncatedGreen_of_ne (X : Set S) {z y : S} (M : ℝ) (hy : y ≠ z) :
    truncatedGreen X z M y = min M (sphereGreen X z y) := by
  simp [truncatedGreen, HiGreenSpec.truncatedGreen, hy]

end YeChenII

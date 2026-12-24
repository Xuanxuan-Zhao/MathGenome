import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnergyDefs

open Filter
open scoped Topology

noncomputable section

namespace YeChenII.HiGreenSpec

open DiskSpec (S sphericalDist)
open GreenSpec (HasSphereGreen sphereGreen)

abbrev greenRegularPart_type := Set S → S → ℝ

/-- The spherical regular part of the Green function at its pole.
The total definition uses zero when the kernel or the finite limit is absent. -/
def greenRegularPart : greenRegularPart_type := fun X z => by
  classical
  exact if h : HasSphereGreen X z ∧
      ∃ b : ℝ, Tendsto (fun y => sphereGreen X z y + Real.log (sphericalDist z y))
        (𝓝[≠] z) (𝓝 b)
    then Classical.choose h.2
    else 0

abbrev greenDifference_type := Set S → Set S → S → S → ℝ

/-- For nested domains with a common pole, subtract their zero-extended
kernels and fill the pole with the difference of the regular parts. -/
def greenDifference : greenDifference_type := fun X Y z y => by
  classical
  exact if y = z then greenRegularPart X z - greenRegularPart Y z
    else sphereGreen X z y - sphereGreen Y z y

abbrev truncatedGreen_type := Set S → S → ℝ → S → ℝ

/-- Truncation at height M, using M at the pole. -/
def truncatedGreen : truncatedGreen_type := fun X z M y => by
  classical
  exact if y = z then M else min M (sphereGreen X z y)

abbrev dirichletEnergy_type := (S → ℝ) → ℝ

/-- The squared Dirichlet seminorm from the shared normalized pairing. -/
def dirichletEnergy : dirichletEnergy_type := fun u => EnergySpec.dirichletPairing u u

end YeChenII.HiGreenSpec

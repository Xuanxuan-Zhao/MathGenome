import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Greenpart
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Charge
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Potential

open Set MeasureTheory

noncomputable section

namespace YeChenII.RbPairSpec

open DiskSpec (S)
open CoverdefsSpec (IsUniformlyThick)
open GreenSpec (SphereHarmonicOn)
open HiGreenSpec (truncatedGreen greenDifference greenRegularPart dirichletEnergy)
open EnergySpec (greenSuperlevel harmonicMeasure greenHarmonicMeasure IsGreenHarmonicMeasure
  HasSphereCharge HasFiniteDirichletEnergy dirichletPairing)

/-- Harmonic measure viewed as a signed measure. The total convention for
harmonic measure gives the zero measure when a boundary charge is absent. -/
def signedHarmonicMeasure (X : Set S) (z : S) : SignedMeasure S := by
  letI : IsFiniteMeasure (harmonicMeasure X z) := by
    change IsFiniteMeasure (greenHarmonicMeasure X z 0)
    unfold greenHarmonicMeasure
    split
    · rename_i h
      let : IsProbabilityMeasure _ := (Classical.choose_spec h :
        IsGreenHarmonicMeasure X z 0 (Classical.choose h)).1
      infer_instance
    · infer_instance
  exact (harmonicMeasure X z).toSignedMeasure

/-- Charge, self-energy, and testing for a Green function truncated at any
positive height, using harmonic measure of the open superlevel at that height. -/
def truncatedGreen_pair_type : Prop :=
  ∀ {𝒳 : Set (Set S)}, IsUniformlyThick 𝒳 →
    ∀ {X : Set S}, X ∈ 𝒳 → ∀ {z : S}, z ∈ X → ∀ {M : ℝ}, 0 < M →
      let g := truncatedGreen X z M
      let D := greenSuperlevel X z M
      Continuous g ∧ HasFiniteDirichletEnergy g ∧
        HasSphereCharge g (signedHarmonicMeasure D z - signedHarmonicMeasure X z) ∧
        dirichletEnergy g = M ∧
        ∀ v : S → ℝ, HasFiniteDirichletEnergy v →
          dirichletPairing g v =
            (∫ y, v y ∂harmonicMeasure D z) - ∫ y, v y ∂harmonicMeasure X z

/-- The pole-filled difference on nested domains and its charge, self-energy,
and testing identity. Harmonicity is on the component of the common pole. -/
def greenDifference_pair_type : Prop :=
  ∀ {𝒳 : Set (Set S)}, IsUniformlyThick 𝒳 →
    ∀ {X Y : Set S}, X ∈ 𝒳 → Y ∈ 𝒳 → Y ⊆ X → ∀ {z : S}, z ∈ Y →
      let u := greenDifference X Y z
      Continuous u ∧ (∀ y, 0 ≤ u y) ∧ SphereHarmonicOn (connectedComponentIn Y z) u ∧
        HasFiniteDirichletEnergy u ∧
        HasSphereCharge u (signedHarmonicMeasure Y z - signedHarmonicMeasure X z) ∧
        dirichletEnergy u = u z ∧ u z = greenRegularPart X z - greenRegularPart Y z ∧
        ∀ v : S → ℝ, HasFiniteDirichletEnergy v →
          dirichletPairing u v =
            (∫ y, v y ∂harmonicMeasure Y z) - ∫ y, v y ∂harmonicMeasure X z

end YeChenII.RbPairSpec

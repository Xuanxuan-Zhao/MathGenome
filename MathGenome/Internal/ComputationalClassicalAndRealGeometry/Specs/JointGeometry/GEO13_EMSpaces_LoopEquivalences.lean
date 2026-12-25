import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

/-! Structure maps of the representing stages for reduced mod-two cohomology. -/

noncomputable section

open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs

universe u

namespace JointGeometry.EMSpaces.Specs.Expected

/-- The structure maps have based homotopy equivalences as their actual loop
adjoints and classify the cone-normalized suspensions of the universal classes. -/
def stageStructureMaps : Prop :=
  ∃ σ : ∀ n : ℕ,
    BasedMap (suspension (stageModel.{u} n).toBasedSpace) (stageModel (n + 1)).toBasedSpace,
    ∀ n : ℕ, HasBasedInverse (loopAdjoint (σ n)) ∧
      pullback F₂ (n + 1 : ℤ) (σ n) (stageClass (n + 1)) =
        (cohomologySuspension (stageModel n) n).hom (stageClass n)

end JointGeometry.EMSpaces.Specs.Expected

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMSpaces

/-! Representing stages of reduced singular mod-two cohomology. -/

noncomputable section

open CategoryTheory
open JointGeometry.Spectra.Specs
open JointGeometry.Homology.Specs
open JointGeometry.SpaceCofibers.Specs

universe u

namespace JointGeometry.EMSpaces.Specs.Expected

/-- A common representing family with its discrete stage and positive connectedness,
together with the cone-normalized natural suspension comparison and the
adjunction on based homotopy classes. -/
def existsRepresentingStages : Prop :=
  (∃ (K : ℕ → BasedCW.{u}) (ι : ∀ n : ℕ, reducedHC F₂ (K n).space n),
    (∀ n, Represents n (K n) (ι n)) ∧
    (∀ n, 0 < n → PathConnectedSpace (K n).toBasedSpace) ∧
    HasHomotopyGroups 0 (K 0)) ∧
  (∃ s : ∀ (X : BasedCW.{u}) (k : ℤ),
      reducedHC F₂ X.space k ≅ reducedHC F₂ (suspension X.toBasedSpace).space (k + 1),
    (∀ X k, IsSuspensionComparison X k (s X k)) ∧
    (∀ {X Y : BasedCW.{u}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (k : ℤ),
      pullback F₂ k f ≫ (s X k).hom = (s Y k).hom ≫ pullback F₂ (k + 1) (suspMap f))) ∧
  (∀ X Y : BasedSpace.{u},
    ∃ e : basedHomotopyClasses (suspension X) Y ≃ basedHomotopyClasses X (loops Y),
      ∀ f : BasedMap (suspension X) Y, e (Quotient.mk _ f) = Quotient.mk _ (loopAdjoint f))

end JointGeometry.EMSpaces.Specs.Expected

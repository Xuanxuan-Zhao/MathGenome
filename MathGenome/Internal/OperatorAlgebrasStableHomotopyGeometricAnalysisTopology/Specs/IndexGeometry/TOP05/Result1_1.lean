import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SpaceBridge

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.SuspLoop
open Spaces SpaceBridge

/-- The evaluation formula fixes the natural bijection in both variables.
The second bijection is its descent on based homotopy classes. -/
def adjunction : Prop :=
  ∀ X Y : BasedSpace.{u}, IsCGWH X → IsCGWH Y →
    IsCGWH (smash circle X) ∧ IsCGWH (mappingSpace circle Y) ∧
    ∃ e : Maps (smash circle X) Y ≃ Maps X (mappingSpace circle Y),
      (∀ f x t, (show BasedMap circle Y from e f x) t = f (smashPoint circle X t x)) ∧
      ∃ E : Classes (smash circle X) Y ≃ Classes X (mappingSpace circle Y),
        ∀ f, E (Quotient.mk _ f) = Quotient.mk _ (e f)

/-- Use the interval model of suspension identified with the smash
by SpaceBridge.suspensionComparison. -/
def suspensionHom : Prop :=
  ∀ (X : BasedSpace.{u}) (n : ℕ),
    ∃ s : pi (n+1) X →* pi (n+2) (suspension X),
      ∀ a : CubicalLoop (n+1) X, s (rawClass a) = rawClass (suspendLoop a)

abbrev double (X : BasedSpace.{u}) := suspension (suspension X)

def pinchGroup : Prop :=
  ∀ X Y : BasedSpace.{u}, IsCGWH X → IsCGWH Y →
    ∃ G : CommGroup (Classes (double X) Y),
      letI := G
      ∀ f g : Maps (double X) Y, ∃ h : Maps (double X) Y,
        G.mul (Quotient.mk _ f) (Quotient.mk _ g) = Quotient.mk _ h ∧
        ∀ (t : I) (z : suspension X), h (suspMk _ t z) =
          if (t : ℝ) ≤ 1 / 2 then
            f (suspMk _ (Set.projIcc 0 1 zero_le_one (2 * t)) z)
          else g (suspMk _ (Set.projIcc 0 1 zero_le_one (2 * t - 1)) z)

end IndexGeometry.TOP05.SuspLoop

import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.CoherentBarRightTranslation
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.CoherentBarModuleTelescope
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.PontryaginHomologyProducts

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u

namespace KTheoryFoundations.BarTranslationHomologySpec

open ReducedBarSpec
open PontryaginHomologySpec (H Hmap pointClass monoidSpace IsSourcePontryagin)
open CoherentBarModuleTelescopeSpec (zeroSpace zeroMap firstFiber fiberVertex)
open CoherentBarRightTranslationSpec (simplicialTranslation simplicialInput simplicialOutput)
open TopologyModelSpec (integralHomology)

/-- The zero-row outgoing leg of the right translation span acts on homology
by right multiplication after the incoming leg. -/
def rightTranslation : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}), IsSegal X →
    ∀ (r : DirectSum.GRing (H (monoidSpace X))), IsSourcePontryagin X r →
      letI := r
      ∀ (m : monoidSpace X) (n : ℕ)
        (a : H (zeroSpace (simplicialTranslation X m)) n),
        DirectSum.of (H (monoidSpace X)) n
            (Hmap (zeroMap (simplicialOutput X m)) n a) =
          DirectSum.of (H (monoidSpace X)) n
              (Hmap (zeroMap (simplicialInput X m)) n a) *
            DirectSum.of (H (monoidSpace X)) 0 (pointClass (monoidSpace X) m)

/-- The input vertex of the regular action span over a point induces an
isomorphism in every integral homology degree. -/
def regularInputIso : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}), IsSegal X →
    ∀ (m : monoidSpace X) (k : ℤ),
      IsIso ((integralHomology k).map (fiberVertex (regularCoherentLeftModule X) m 1))

/-- The output vertex of the regular action span acts on homology by left
multiplication after the input vertex. The product has degree `0 + n`,
and this equation compares it with the output class in degree `n`. -/
def regularOutput : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}), IsSegal X →
    ∀ (r : DirectSum.GRing (H (monoidSpace X))), IsSourcePontryagin X r →
      letI := r
      ∀ (m : monoidSpace X) (n : ℕ)
        (a : H (firstFiber (regularCoherentLeftModule X) m) n),
        DirectSum.of (H (monoidSpace X)) n
            (Hmap (fiberVertex (regularCoherentLeftModule X) m 0) n a) =
          DirectSum.of (H (monoidSpace X)) 0 (pointClass (monoidSpace X) m) *
            DirectSum.of (H (monoidSpace X)) n
              (Hmap (fiberVertex (regularCoherentLeftModule X) m 1) n a)

end KTheoryFoundations.BarTranslationHomologySpec

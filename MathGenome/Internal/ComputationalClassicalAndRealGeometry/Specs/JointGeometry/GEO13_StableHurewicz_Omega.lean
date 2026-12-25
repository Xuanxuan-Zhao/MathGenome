import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum_Suspension

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs
open JointGeometry.CWReplacement.Specs (HasCWStructure IsOmegaSpectrum)
open JointGeometry.StableChains.Specs (integralHomology)
open JointGeometry.Homology.Specs (reducedH reducedChains)

universe u

namespace JointGeometry.StableHurewicz.Omega.Specs

open JointGeometry.CellularSpectrum.Suspension.Specs
  (Realizes homologyMapOf prism basedArrow chain)

/-- Integral specialization of the frozen CW suspension comparison. -/
def integralCwSuspensionIso : Prop :=
  ∀ (X : BasedCW.{u}) (d : ℤ),
    ∃ s : reducedH ℤ X.space d ≅ reducedH ℤ (suspension X.toBasedSpace).space (d + 1),
      Realizes ℤ s.hom

/-- Integral specialization of the frozen suspension naturality. -/
def integralSuspensionNaturality : Prop :=
  ∀ {X Y : BasedSpace.{u}} (f : BasedMap X Y) (d : ℤ)
    (s : reducedH ℤ X.space d ⟶ reducedH ℤ (suspension X).space (d + 1))
    (t : reducedH ℤ Y.space d ⟶ reducedH ℤ (suspension Y).space (d + 1)),
    Realizes ℤ s → Realizes ℤ t →
    homologyMapOf ℤ f d ≫ t = s ≫ homologyMapOf ℤ (suspMap f) (d + 1)

/-- Integral specialization of the frozen prism postcomposition. -/
def integralPrismPostcomposition : Prop :=
  ∀ {X Y Z : BasedSpace.{u}} (f : BasedMap (suspension X) Y) (g : BasedMap Y Z) (d : ℤ),
    prism ℤ (g.comp f) d =
      prism ℤ f d ≫ ((reducedChains ℤ).map (basedArrow g)).f (d + 1)

/-- Integral specialization of the frozen cycle-level stage comparison. -/
def integralStageComparison : Prop :=
  ∀ (E : Spectrum.{u}) (n : ℕ) (k : ℤ)
    (s : reducedH ℤ (E.stage n).space (k + n) ⟶
      reducedH ℤ (suspension (E.stage n)).space ((k + n) + 1)),
    Realizes ℤ s →
    prism ℤ (BasedMap.id (suspension (E.stage n))) (k + n) ≫
        ((reducedChains ℤ).map (basedArrow (E.structureMap n))).f ((k + n) + 1) =
      (JointGeometry.StableChains.Specs.stageTransition ℤ E n).f k ≫
        eqToHom (congrArg (chain ℤ (E.stage (n + 1))).X
          (show k + ((n + 1 : ℕ) : ℤ) = (k + n) + 1 by omega))

/-- First-degree integral Hurewicz comparison for a CW Ω-spectrum,
conditional on the frozen suspension comparisons at integral coefficients. -/
def omegaHurewicz : Prop :=
  integralCwSuspensionIso.{u} →
  integralSuspensionNaturality.{u} →
  integralPrismPostcomposition.{u} →
  integralStageComparison.{u} →
  ∀ (C : Spectrum.{u}), HasCWStructure C → IsOmegaSpectrum C →
    ∀ k : ℤ, (∀ j : ℤ, j < k → Subsingleton (stablePi C j)) →
      (∀ j : ℤ, j < k → IsZero (integralHomology C j)) ∧
      Nonempty (stablePi C k ≃+ integralHomology C k)

end JointGeometry.StableHurewicz.Omega.Specs

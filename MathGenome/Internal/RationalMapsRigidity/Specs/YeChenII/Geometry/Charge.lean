import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.ChargeLimit
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnergyTest

noncomputable section

open Set MeasureTheory
open YeChenII.DiskSpec (S)
open YeChenII.EnergySpec

namespace YeChenII.ChargeSpec

abbrev greenCutoffCharge_type := Set S → S → ℝ → SignedMeasure S

/-- The pole mass minus the boundary probability of the Green superlevel. -/
def greenCutoffCharge : greenCutoffCharge_type := fun U x M => by
  letI : IsFiniteMeasure (greenHarmonicMeasure U x M) := by
    unfold greenHarmonicMeasure
    split
    · rename_i h
      let := (Classical.choose_spec h).1
      infer_instance
    · infer_instance
  exact (Measure.dirac x).toSignedMeasure -
    (greenHarmonicMeasure U x M).toSignedMeasure

/-- The weak charge of a finite linear combination of Green cutoffs, with
arbitrary values at the poles replaced by the continuous extension. -/
def greenCutoffSum_charge_type : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : ι → Set S) (x : ι → S) (M a : ι → ℝ)
    (u : S → ℝ),
    (∀ i, HasBoundaryVanishingGreen (U i) (x i)) →
    (∀ i, 0 ≤ M i) →
    Continuous u →
    EqOn u (fun p => ∑ i, a i * greenAboveHeight (U i) (x i) (M i) p) (range x)ᶜ →
    HasSphereCharge u
      (∑ i, a i • greenCutoffCharge (U i) (x i) (M i))

/-- The continuous extension has finite energy and can be tested against every
continuous finite-energy function by integrating against the combined charge. -/
def greenCutoffSum_energy_type : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : ι → Set S) (x : ι → S) (M a : ι → ℝ)
    (u : S → ℝ),
    (∀ i, HasBoundaryVanishingGreen (U i) (x i)) →
    (∀ i, 0 ≤ M i) →
    Continuous u →
    EqOn u (fun p => ∑ i, a i * greenAboveHeight (U i) (x i) (M i) p) (range x)ᶜ →
    HasFiniteDirichletEnergy u ∧
      ∀ v : S → ℝ, HasFiniteDirichletEnergy v →
        dirichletPairing u v =
          ∫ᵛ p, v p ∂<•(∑ i, a i • greenCutoffCharge (U i) (x i) (M i))

end YeChenII.ChargeSpec

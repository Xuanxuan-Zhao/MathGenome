import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs

open Set Filter
open scoped Topology
open MeasureTheory
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.IndAccessSpec

open DiskSpec (S A UnitPhase disk sphericalDist)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet)
open DegreeDefsSpec (criticalSet)
open CoefficientSpec (SphereCoefficient SphereCoefficientRegular SphereRegularPatch)
open FieldsSpec (NormalizedJuliaField)

/-- Each shrinking scale sequence admits a subsequence with regular patches
inside every disk centered at zero. Chart coordinates and phase are
fixed along the sequence. -/
def HasPatchesAtEveryScale (μ : SphereCoefficient univ) (z : S) : Prop :=
  ∀ (c : SphereCoordinate) (u : UnitPhase), z ∈ (sphereCoordinate c).source →
    ∀ t : ℕ → ℝ, (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ r > 0, ∃ P : Set ℂ, P ⊆ disk 0 r ∧
      SphereRegularPatch atTop (fun _ => univ) (fun n => A c u z (t (k n))) μ P

/-- Lemma 16.1. The distance from the forward orbit to the critical set
has infimum zero, expressed by arbitrarily close orbit and critical points. -/
def inductionAccess_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (hd : 2 ≤ d) (μ : SphereCoefficient univ),
    NormalizedJuliaField hd f μ → μ ≠ 0 →
    (¬ ∃ (U : Set S) (ν : SphereCoefficient U),
      U.Nonempty ∧ SphereCoefficientRegular ν ∧
        (μ : S → ℂ) =ᵐ[DiskSpec.sphericalArea.restrict U] (ν : S → ℂ)) →
    ∀ z ∈ juliaSet f, HasPatchesAtEveryScale μ z →
      ∀ ε > 0, ∃ (j : ℕ) (c : S), c ∈ criticalSet univ f.val ∧
        sphericalDist (ratIterate f j z) c < ε

end YeChenII.IndAccessSpec

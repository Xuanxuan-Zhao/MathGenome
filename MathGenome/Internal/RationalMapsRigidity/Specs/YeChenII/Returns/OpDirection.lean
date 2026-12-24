import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.OpDirectionSpec

open DiskSpec (S disk PlaneSphereUnivalentOn)
open CoefficientSpec (SphereCoefficient CoefficientTendstoLocallyL1 planeSphereBeltramiPull)
open FieldsSpec (NormalizedJuliaField)
open LimitSpec (FreeUltrafilter freeFilter ScaleIsBigO)
open RatdefsSpec (Rat ratIterate)

/-- Lemma 11.3, in the free-ultrafilter convention. The chart disk is taken
with a fixed margin around the disk on which the displacement is tested. -/
def oppositeStepDirection_type : Prop :=
  ∀ {deg : ℕ} {hd : 2 ≤ deg} {f : Rat deg} {μ : SphereCoefficient univ}
    (F : FreeUltrafilter) (r : ℝ) (P : ℕ → ℂ → S) (center : ℕ → ℂ)
    (p q : ℕ → ℕ) (U V : ℕ → ℂ → ℂ) (d : ℕ → ℂ) (t e : ℕ → ℝ) (ν : ℂ),
    let l := freeFilter F
    let L := fun n => max ‖d n‖ |t n|
    let Y := fun n z => P n (center n + (L n : ℂ) * z)
    NormalizedJuliaField hd f μ → 0 < r →
    (∀ n, PlaneSphereUnivalentOn (disk (center n) r) (P n) ∧
      0 < p n ∧ 0 < q n ∧ d n ≠ 0 ∧ t n ≠ 0 ∧ 0 < e n ∧ t n * (d n).re ≤ 0) →
    Tendsto e l (𝓝 0) → Tendsto L l (𝓝 0) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in l, ∀ z ∈ disk (center n) (r / 2),
      U n z ∈ disk (center n) r ∧ V n z ∈ disk (center n) r ∧
      ratIterate f (p n) (P n z) = P n (U n z) ∧
      ratIterate f (q n) (P n z) = P n (V n z) ∧
      ‖U n z - (z + d n)‖ ≤ C * e n * ‖d n‖ ∧
      ‖V n z - (z + (t n : ℂ))‖ ≤ C * e n * |t n|) →
    ν ≠ 0 →
    CoefficientTendstoLocallyL1 l (fun n => disk 0 (r / L n))
      (fun n => planeSphereBeltramiPull (Y n) μ) univ (fun _ => ν) →
    ScaleIsBigO l (fun n => |(d n).im| / ‖d n‖) e

end YeChenII.OpDirectionSpec

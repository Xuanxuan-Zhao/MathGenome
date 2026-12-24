import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ratdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs
import Mathlib.Logic.Equiv.Option

/-! Proper times and the separation hypotheses in §10. -/

open Filter
open scoped Topology

noncomputable section

namespace YeChenII.LagSpec

open DiskSpec (S sphereFinite sphereInfty)
open RatdefsSpec (Rat ratIterate)

abbrev affineLagChart_type := (y s : ℂ) → s ≠ 0 → S ≃ S

/-- The extension of (z ↦ y + s z) fixing infinity. -/
def affineLagChart : affineLagChart_type := fun y s hs =>
  ((Equiv.mulLeft₀ s hs).trans (Equiv.addLeft y)).optionCongr

abbrev affineLagIterate_type := {d : ℕ} → Rat d → (S ≃ S) → ℕ → S → S

/-- The conjugate of the (i)-th iterate by an affine chart. -/
def affineLagIterate : affineLagIterate_type := fun f A i w =>
  A.symm (ratIterate f i (A w))

abbrev affineLagReturn_type := {d : ℕ} → Rat d → (S ≃ S) → ℕ → S → S

/-- The designated return (M = M_p). -/
def affineLagReturn : affineLagReturn_type := fun f A p => affineLagIterate f A p

abbrev AffineLagHypotheses_type := {ι : Type*} → {d : ℕ} →
  Rat d → (ι → ℂ) → (ι → ℕ) → Prop

/-- The standing data for the affine convention, with one fixed map. -/
def AffineLagHypotheses : AffineLagHypotheses_type := fun {_} {d} f s p =>
  2 ≤ d ∧ sphereInfty ∈ DegreeDefsSpec.criticalSet Set.univ f.val ∧
    (∀ n, s n ≠ 0) ∧ (∀ n, 1 ≤ p n)

abbrev IsProperTime_type := ℕ → ℕ → Prop

/-- A time (i) is proper relative to the designated return time (p). -/
def IsProperTime : IsProperTime_type := fun p i => 0 < i ∧ i < p

abbrev ProperTimeJoins_type := {d : ℕ} → Rat d → Set ℂ → (ℂ → S) → ℕ → ℕ → ℂ → ℂ → Prop

/-- Both points are in the actual source domain of the chart. -/
def ProperTimeJoins : ProperTimeJoins_type := fun f U Y p i u v =>
  IsProperTime p i ∧ u ∈ U ∧ v ∈ U ∧ ratIterate f i (Y u) = Y v

abbrev NoProperJoinsOnDisks_type := {ι : Type*} → {d : ℕ} →
  Filter ι → Rat d → (ι → Set ℂ) → (ι → ℂ → S) → (ι → ℕ) → Prop

/-- The hypothesis of Lemma 10.1. Each fixed closed disk eventually has no proper join. -/
def NoProperJoinsOnDisks : NoProperJoinsOnDisks_type := fun l f U Y p =>
  ∀ R : ℝ, ∀ᶠ n in l, ∀ i u v,
    u ∈ Metric.closedBall (0 : ℂ) R → v ∈ Metric.closedBall (0 : ℂ) R →
      ¬ ProperTimeJoins f (U n) (Y n) (p n) i u v

abbrev NearDiagonalSeparation_type := {ι : Type*} → {d : ℕ} →
  Filter ι → Rat d → (ι → Set ℂ) → (ι → ℂ → S) → (ι → ℕ) → Prop

/-- Condition (gen:separation), using the actual domain of each chart.
The source point is tested on a fixed compact set. The target can be any point
of the chart domain. -/
def NearDiagonalSeparation : NearDiagonalSeparation_type := fun l f U Y p =>
  ∀ K : Set ℂ, IsCompact K → ∃ δ > (0 : ℝ), ∀ᶠ n in l,
    ∀ i u v, u ∈ K → ProperTimeJoins f (U n) (Y n) (p n) i u v → δ ≤ ‖v - u‖

def affineLagChart_finite_type : Prop :=
  ∀ (y s : ℂ) (hs : s ≠ 0) (u : ℂ),
    affineLagChart y s hs (sphereFinite u) = sphereFinite (y + s * u)

def affineLagChart_infty_type : Prop :=
  ∀ (y s : ℂ) (hs : s ≠ 0), affineLagChart y s hs sphereInfty = sphereInfty

def properTimeJoins_affine_iff_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (y s : ℂ) (hs : s ≠ 0) (p i : ℕ) (u v : ℂ),
    ProperTimeJoins f Set.univ (fun z => sphereFinite (y + s * z)) p i u v ↔
      IsProperTime p i ∧
        affineLagIterate f (affineLagChart y s hs) i (sphereFinite u) = sphereFinite v

/-- In affine coordinates the separation inequality is automatic at infinity and
is required for the finite image of every source point and proper time. -/
def nearDiagonalSeparation_affine_iff_type : Prop :=
  ∀ {ι : Type*} {d : ℕ} (l : Filter ι) (f : Rat d)
    (y s : ι → ℂ) (hs : ∀ n, s n ≠ 0) (p : ι → ℕ),
    NearDiagonalSeparation l f (fun _ => Set.univ) (fun n z => sphereFinite (y n + s n * z)) p ↔
      ∀ K : Set ℂ, IsCompact K → ∃ δ > (0 : ℝ), ∀ᶠ n in l,
        ∀ i u, u ∈ K → IsProperTime (p n) i →
          (affineLagIterate f (affineLagChart (y n) (s n) (hs n)) i (sphereFinite u)).elim
            True (fun v => δ ≤ ‖v - u‖)

end YeChenII.LagSpec

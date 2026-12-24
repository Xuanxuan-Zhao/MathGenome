import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiActiveDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTwoDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrDefWitness
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Angular

open Filter
open scoped ENNReal

noncomputable section

namespace YeChenII.HiTestsSpec

open D12Complex (SphereCoordinate sphereCoordinate)
open DiskSpec (S UnitPhase A)
open RatdefsSpec (Rat ratIterate)
open LimitSpec (FreeUltrafilter freeFilter)
open HiActiveDefsSpec (activeCriticalSet)
open HiTwoDefsSpec (IsTwoLevelSystem IsTwoLevelSeparation IsLevelSeparated
  twoLevelDomain twoLevelRadius maxLevelRadius criticalCoordinateDistance)
open TrDefWitnessSpec (WeakWitness)
open CoefficientSpec (SphereCoefficient planeSphereBeltramiPull)
open AngularSpec (NormalizedRegularLimit AngularSingularity)
open DegreeDefsSpec (criticalSet)

/-- The two systems, the diverging base level, the safe disk radius from
Section 16.2 and a fixed upper bound used for the inactive units. -/
def IsFirstEntrySetup {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (b : ℕ → ℕ) (σ aStar R : ℝ) : Prop :=
  IsTwoLevelSystem f xStar H ∧ Tendsto b atTop atTop ∧
  IsTwoLevelSeparation f H σ ∧ 0 < aStar ∧ 0 < R ∧
  (∀ i j z, twoLevelRadius f H i j z ≤ R) ∧
  ∃ C ≥ (1 : ℝ), ∀ k u z, z ∈ (sphereCoordinate k).source → ∀ i j,
    IsLevelSeparated f H (2 * σ) i j z →
      ∀ w ∈ A k u z (maxLevelRadius f H j z) '' Metric.closedBall 0 (4 * aStar),
        w ∈ twoLevelDomain f H i j ∧
          maxLevelRadius f H j z / C ≤ twoLevelRadius f H i j w ∧
          twoLevelRadius f H i j w ≤ C * maxLevelRadius f H j z ∧
          IsLevelSeparated f H σ i j w

/-- Active points with an inverse witness at the ordinary scale with one
constant on a set in the common ultrafilter. -/
def firstEntryGood {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) : Set S :=
  {c ∈ activeCriticalSet f xStar | ∃ B : ℝ,
    ∀ᶠ n in freeFilter u, ∃ (L : ℕ) (I : S → S),
      WeakWitness f xStar c (maxLevelRadius f H (b n) c) B L I}

/-- The other active points. -/
def firstEntryBad {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) : Set S :=
  activeCriticalSet f xStar \ firstEntryGood f xStar H u b

/-- The factors used to set test radii. The chart coordinate and phase at each
active point are fixed across indices and tests. At good points the regular
limit is defined on a disk containing the closed disk of radius `aStar * t c`. -/
def IsFirstEntryTestSizes {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (μ : SphereCoefficient Set.univ)
    (k : S → SphereCoordinate) (phase : S → UnitPhase) (aStar : ℝ) (t : S → ℝ) : Prop :=
  (∀ c ∈ activeCriticalSet f xStar, c ∈ (sphereCoordinate (k c)).source) ∧
  (∀ c ∈ firstEntryGood f xStar H u b, 0 < t c ∧ t c ≤ 1 ∧
    ∃ θ > aStar * t c, NormalizedRegularLimit (freeFilter u) (k c) (phase c) c
      (fun n => maxLevelRadius f H (b n) c) μ θ) ∧
  (∀ c ∈ firstEntryBad f xStar H u b, t c = 1)

/-- Retention is tested in the original charts of scale `r_b(c)` for all active
points, on the circles of radii `λ * t c`. -/
def IsRetainedFirstEntryTest {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (μ : SphereCoefficient Set.univ)
    (k : S → SphereCoordinate) (phase : S → UnitPhase) (aStar : ℝ) (t : S → ℝ)
    (lam : ℝ) : Prop :=
  aStar / 2 < lam ∧ lam < 3 * aStar / 4 ∧
  ∀ c ∈ activeCriticalSet f xStar, ∀ Z : ℂ, ‖Z‖ = lam * t c →
    ¬ AngularSingularity (freeFilter u) (fun _ => Set.univ)
      (fun n => planeSphereBeltramiPull
        (A (k c) (phase c) c (maxLevelRadius f H (b n) c)) μ) Z

/-- The least natural time satisfying a visit predicate, with infinity
when the predicate never holds. -/
def firstVisitTime (visit : ℕ → Prop) : WithTop ℕ := by
  classical
  exact if h : ∃ j, visit j then (Nat.find h : WithTop ℕ) else ⊤

/-- The first bad visit by the marked orbit, including time zero.
The application uses a nonempty bad set and `0 < a < aStar / 4`. -/
def badFirstVisit {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (a : ℝ) (n : ℕ) : WithTop ℕ :=
  firstVisitTime fun j =>
    ∃ q ∈ firstEntryBad f xStar H u b,
      criticalCoordinateDistance q (ratIterate f j xStar) ≤
        ENNReal.ofReal (a * maxLevelRadius f H (b n) q)

/-- The common depth (D) is chosen before testing `λ`. The pointwise strict
inequalities are the cut inequality against the minimum over `0 ≤ j ≤ Q`. -/
def IsFirstEntryDepth {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (a : ℝ) (n D : ℕ) : Prop :=
  1 ≤ D ∧ badFirstVisit f xStar H u b a n ≠ ⊤ ∧
  ∀ p ∈ firstEntryGood f xStar H u b, ∀ j : ℕ,
    (j : WithTop ℕ) ≤ badFirstVisit f xStar H u b a n →
      ENNReal.ofReal (maxLevelRadius f H (b n + D) p) <
        criticalCoordinateDistance p (ratIterate f j xStar)

/-- Entry by a positive iterate into at least one of the active test disks. -/
def hitsFirstEntryTest {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (base : ℕ) (lam : ℝ) (t : S → ℝ) (p : S) (j : ℕ) : Prop :=
  1 ≤ j ∧ ∃ c ∈ activeCriticalSet f xStar,
    criticalCoordinateDistance c (ratIterate f j p) ≤
      ENNReal.ofReal (lam * t c * maxLevelRadius f H base c)

/-- The time `J_p` of the first positive visit, allowing an infinite value. -/
def firstEntryHit {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (base : ℕ) (lam : ℝ) (t : S → ℝ) (p : S) : WithTop ℕ :=
  firstVisitTime (hitsFirstEntryTest f xStar H base lam t p)

/-- The cutoff is the smaller of `J_p` and `D` at a good label, and zero
at every other critical label. -/
def firstEntryCutoff {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (n D : ℕ) (lam : ℝ) (t : S → ℝ) (p : S) : ℕ := by
  classical
  exact if p ∈ firstEntryGood f xStar H u b then
    min ((firstEntryHit f xStar H (b n) lam t p).untopD D) D else 0

/-- Units are the radii at the cutoff level on active points and the common
fixed upper bound on inactive points. A bad point has cutoff zero. -/
def firstEntryUnit {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (n D : ℕ) (lam : ℝ) (t : S → ℝ)
    (R : ℝ) (p : S) : ℝ := by
  classical
  exact if p ∈ activeCriticalSet f xStar then
    maxLevelRadius f H (b n + firstEntryCutoff f xStar H u b n D lam t p) p else R

/-- The initial bad-visit radius parameter and the later first-visit slack.
The per-label inequalities express the bound using the minimum over the
finite active set. -/
def IsFirstEntrySlack {d : ℕ} (f : Rat d) (xStar : S)
    (aStar a δ : ℝ) (t : S → ℝ) : Prop :=
  0 < a ∧ a < aStar / 4 ∧ 0 < δ ∧ δ < 1 ∧ δ < a ∧
  ∀ c ∈ activeCriticalSet f xStar, δ < aStar * t c / 8

def firstVisitTime_eq_coe_type : Prop :=
  ∀ (visit : ℕ → Prop) (j : ℕ),
    firstVisitTime visit = (j : WithTop ℕ) ↔ visit j ∧ ∀ k < j, ¬ visit k

def firstVisitTime_eq_top_type : Prop :=
  ∀ (visit : ℕ → Prop), firstVisitTime visit = ⊤ ↔ ∀ j, ¬ visit j

/-- Strict exclusion before the cutoff, including when the first-hit time
is infinite. The conclusion is the extended-coordinate form of (ind:avoid). -/
def firstEntry_avoidance_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (n D : ℕ) (lam : ℝ) (t : S → ℝ),
    ∀ z ∈ criticalSet Set.univ f.val, ∀ j : ℕ,
      1 ≤ j → j < firstEntryCutoff f xStar H u b n D lam t z →
      ∀ c ∈ activeCriticalSet f xStar,
        ENNReal.ofReal (lam * t c * maxLevelRadius f H (b n) c) <
          criticalCoordinateDistance c (ratIterate f j z)

abbrev IsFirstEntrySetup_type := type_of% @IsFirstEntrySetup

abbrev firstEntryGood_type := type_of% @firstEntryGood

abbrev firstEntryBad_type := type_of% @firstEntryBad

abbrev IsFirstEntryTestSizes_type := type_of% @IsFirstEntryTestSizes

abbrev IsRetainedFirstEntryTest_type := type_of% @IsRetainedFirstEntryTest

abbrev firstVisitTime_type := type_of% @firstVisitTime

abbrev badFirstVisit_type := type_of% @badFirstVisit

abbrev IsFirstEntryDepth_type := type_of% @IsFirstEntryDepth

abbrev hitsFirstEntryTest_type := type_of% @hitsFirstEntryTest

abbrev firstEntryHit_type := type_of% @firstEntryHit

abbrev firstEntryCutoff_type := type_of% @firstEntryCutoff

abbrev firstEntryUnit_type := type_of% @firstEntryUnit

abbrev IsFirstEntrySlack_type := type_of% @IsFirstEntrySlack

end YeChenII.HiTestsSpec

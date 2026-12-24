import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTests
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrWitness
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiOrbitAvoid

open Filter Set
open scoped ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.HiTestChoicesSpec

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec LimitSpec
open MarkSpec AngularSpec HiActiveDefsSpec HiTwoDefsSpec HiTestsSpec

/-- Weak witnesses at the ordinary scales give a fixed test size for each good
label in its original chart. The larger open disk contains the closed test disk. -/
def firstEntryTestSizes_type : Prop :=
  ∀ {d : ℕ} {hd : 2 ≤ d} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (μ : SphereCoefficient univ)
    (k : S → SphereCoordinate) (phase : S → UnitPhase) (σ aStar R : ℝ)
    (kStar : SphereCoordinate) (vStar : ℂ),
    IsFirstEntrySetup f xStar H b σ aStar R →
    NormalizedJuliaField hd f μ → xStar ∈ juliaSet f →
    (∀ n, ratIterate f n xStar ∉ criticalSet univ f.val) →
    coefficientLebesgueValue kStar μ xStar vStar → ‖vStar‖ = 1 →
    (∀ c ∈ activeCriticalSet f xStar, c ∈ (sphereCoordinate (k c)).source) →
    ∃ t : S → ℝ, IsFirstEntryTestSizes f xStar H u b μ k phase aStar t

/-- The singular circles exclude at most countably many radius parameters.
Both the field sequence and the test size at each label are fixed. -/
def firstEntryRetainedTests_type : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (μ : SphereCoefficient univ)
    (k : S → SphereCoordinate) (phase : S → UnitPhase) (aStar : ℝ) (t : S → ℝ),
    0 < aStar → IsFirstEntryTestSizes f xStar H u b μ k phase aStar t →
    ({lam ∈ Ioo (aStar / 2) (3 * aStar / 4) |
      ¬ IsRetainedFirstEntryTest f xStar H u b μ k phase aStar t lam} : Set ℝ).Countable ∧
    ∃ lam, IsRetainedFirstEntryTest f xStar H u b μ k phase aStar t lam

/-- The first bad visit is finite at every index and tends to infinity even
along the ordinary sequence. The common depth is chosen before any test radius. -/
def firstEntryVisitDepths_type : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (σ aStar R a : ℝ),
    IsFirstEntrySetup f xStar H b σ aStar R →
    xStar ∈ juliaSet f →
    (∀ j, ratIterate f j xStar ∉ criticalSet univ f.val) →
    (firstEntryBad f xStar H u b).Nonempty → 0 < a → a < aStar / 4 →
    (∀ n, badFirstVisit f xStar H u b a n ≠ ⊤) ∧
    (∀ j : ℕ, ∀ᶠ n in atTop, (j : WithTop ℕ) < badFirstVisit f xStar H u b a n) ∧
    ∃ D : ℕ → ℕ, ∀ n, IsFirstEntryDepth f xStar H u b a n (D n)

/-- These positive, uniformly bounded units pass the late test in either
level system. The strict early exclusion applies to every active target. -/
def firstEntryUnitTests_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (σ aStar R : ℝ)
    (n D : ℕ) (lam : ℝ) (t : S → ℝ),
    IsFirstEntrySetup f xStar H b σ aStar R →
    ∀ z ∈ criticalSet univ f.val,
      let m := firstEntryCutoff f xStar H u b n D lam t z
      let s := firstEntryUnit f xStar H u b n D lam t R z
      (0 < s ∧ s ≤ R ∧ ∀ i, twoLevelRadius f H i (b n + m) z ≤ s) ∧
      (∀ j : ℕ, 1 ≤ j → j < m → ∀ c ∈ activeCriticalSet f xStar,
        ENNReal.ofReal (lam * t c * maxLevelRadius f H (b n) c) <
          criticalCoordinateDistance c (ratIterate f j z))

/-- One positive slack works at all active labels and at every index. -/
def firstEntrySlack_type : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (μ : SphereCoefficient univ)
    (k : S → SphereCoordinate) (phase : S → UnitPhase) (aStar a : ℝ) (t : S → ℝ),
    0 < aStar → IsFirstEntryTestSizes f xStar H u b μ k phase aStar t →
    0 < a → a < aStar / 4 →
    ∃ δ, IsFirstEntrySlack f xStar aStar a δ t

end YeChenII.HiTestChoicesSpec

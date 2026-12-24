import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.GoodCenters
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRectangleDef

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace YeChenII.RtOppDataSpec

open DiskSpec (S UnitPhase disk UnivalentOn PlaneSphereUnivalentOn)
open RatdefsSpec (Rat ratIterate)
open CoefficientSpec (SphereCoefficient planeSphereBeltramiPull CoefficientTendstoLocallyL1)
open FieldsSpec (NormalizedJuliaField)
open GoodCentersSpec (IsGoodCenter HasSmallExceptionalDensity)
open LimitSpec (chartInverse compDomain)

/-- The domain on which the iterate starts and ends in the same chart. -/
def chartReturnDomain {d : ℕ} (f : Rat d) (j : ℕ) (U : Set ℂ) (P : ℂ → S) :
    Set ℂ :=
  compDomain U (ratIterate f j ∘ P) (P '' U)

/-- The displacement of an iterate in its chart, defined on the actual return domain. -/
def chartReturnDisplacement {d : ℕ} (f : Rat d) (j : ℕ) (U : Set ℂ) (P : ℂ → S)
    (z : chartReturnDomain f j U P) : ℂ :=
  chartInverse U P (ratIterate f j (P z)) - z

/-- An iterate has coordinate expression `M` on `V` in the chart `P : U → S`. -/
def ChartPowerOn {d : ℕ} (f : Rat d) (j : ℕ) (U : Set ℂ) (P : ℂ → S)
    (V : Set ℂ) (M : ℂ → ℂ) : Prop :=
  V ⊆ U ∧ Set.MapsTo M V U ∧ ∀ z ∈ V, ratIterate f j (P z) = P (M z)

/-- An iterate acts on `V` in chart `P` by translation by `v` up to absolute error `e`. -/
def ChartPowerNearTranslation {d : ℕ} (f : Rat d) (j : ℕ) (U : Set ℂ) (P : ℂ → S)
    (V : Set ℂ) (v : ℂ) (e : ℝ) : Prop :=
  V ⊆ U ∧ ∀ z ∈ V, ∃ w ∈ U, ratIterate f j (P z) = P w ∧ ‖w - z - v‖ ≤ e

/-- The hypothesis of Proposition 11.1. The two errors are locally uniform relative
to their own step sizes. -/
def OppositePair {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (μ : SphereCoefficient Set.univ) (l : Filter ℕ) (D : Set ℂ) (P : ℕ → ℂ → S)
    (ν : UnitPhase) (jMinus jPlus : ℕ → ℕ) (a b : ℕ → ℝ) : Prop :=
  l.NeBot ∧ NormalizedJuliaField hd f μ ∧
  (∃ c : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ D = disk c ρ) ∧
  (∀ᶠ n in l, PlaneSphereUnivalentOn D (P n) ∧ 0 < jMinus n ∧ 0 < jPlus n ∧ 0 < a n ∧ 0 < b n) ∧
  CoefficientTendstoLocallyL1 l (fun _ => D)
    (fun n => planeSphereBeltramiPull (P n) μ) D (fun _ => (ν : ℂ)) ∧
  Tendsto a l (𝓝 0) ∧ Tendsto b l (𝓝 0) ∧
  ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in l,
      ChartPowerNearTranslation f (jMinus n) D (P n) K (-(a n : ℂ)) (ε * a n) ∧
      ChartPowerNearTranslation f (jPlus n) D (P n) K (b n : ℂ) (ε * b n)

/-- The closed coordinate square with sides parallel to the axes. -/
def closedCoordinateSquare (X : ℝ) : Set ℂ :=
  {z | |z.re| ≤ X ∧ |z.im| ≤ X}

/-- The initial chart, step lengths, times and marks at one index of §11. -/
structure OppositeInitialData where
  domain : Set ℂ
  chart : ℂ → S
  a₀ : ℝ
  b₀ : ℝ
  η : ℝ
  sign : ℝ
  exactTime : ℕ
  oppositeTime : ℕ
  cStar : ℂ
  cMinus : ℂ
  cPlus : ℂ
  goodError : ℝ
  exceptional : Set ℂ

/-- Initial straightening, the opposite step on the closed square of half-side four,
and control of the three marks on the open square of half-side five. -/
def IsOppositeInitialData {d : ℕ} (f : Rat d) (μ : SphereCoefficient Set.univ)
    (ν : UnitPhase) (I : OppositeInitialData) : Prop :=
  PlaneSphereUnivalentOn I.domain I.chart ∧
  0 < I.a₀ ∧ 8 * I.a₀ ≤ I.b₀ ∧ I.a₀ ≤ I.η ∧
  (I.sign = 1 ∨ I.sign = -1) ∧ 0 < I.exactTime ∧ 0 < I.oppositeTime ∧
  (∃ δ : ℝ, 0 < δ ∧
    ChartPowerOn f I.exactTime I.domain I.chart (RtRectangleDefSpec.trimmedRectangle 5 5 (-δ))
      (fun z => z + (I.sign * I.a₀ : ℝ))) ∧
  ChartPowerNearTranslation f I.oppositeTime I.domain I.chart (closedCoordinateSquare 4)
    (-(I.sign * I.b₀ : ℝ) : ℂ) (I.η * I.b₀) ∧
  let Q := RtRectangleDefSpec.trimmedRectangle 5 5 0
  0 ≤ I.goodError ∧ MeasurableSet I.exceptional ∧ I.exceptional ⊆ Q ∧
  (∀ z ∈ Q \ I.exceptional,
    IsGoodCenter f μ Q I.chart (fun _ => (ν : ℂ)) I.goodError z) ∧
  I.cStar ∈ disk 0 (1 / 100) ∩ (Q \ I.exceptional) ∧
  I.cMinus ∈ disk (-Complex.I) (1 / 100) ∩ (Q \ I.exceptional) ∧
  I.cPlus ∈ disk Complex.I (1 / 100) ∩ (Q \ I.exceptional) ∧
  HasSmallExceptionalDensity I.exceptional (1 / 10^6) I.cMinus ∧
  HasSmallExceptionalDensity I.exceptional (1 / 10^6) I.cPlus

/-- The initial data as the index varies, with the straightened chart field tending
to the same unit constant in L¹ on the square of half-side five. -/
def OppositeInitialSequence {d : ℕ} (hd : 2 ≤ d) (f : Rat d)
    (μ : SphereCoefficient Set.univ) (l : Filter ℕ) (ν : UnitPhase)
    (data : ℕ → OppositeInitialData) : Prop :=
  l.NeBot ∧ NormalizedJuliaField hd f μ ∧
  (∀ᶠ n in l, IsOppositeInitialData f μ ν (data n)) ∧
  Tendsto (fun n => (data n).b₀) l (𝓝 0) ∧
  Tendsto (fun n => (data n).η) l (𝓝 0) ∧
  Tendsto (fun n => (data n).goodError) l (𝓝 0) ∧
  Tendsto (fun n => DiskSpec.planeArea.real (data n).exceptional) l (𝓝 0) ∧
  CoefficientTendstoLocallyL1 l (fun n => (data n).domain)
    (fun n => planeSphereBeltramiPull (data n).chart μ) (closedCoordinateSquare 5)
    (fun _ => (ν : ℂ))

/-- The parameters of a candidate choice in the least-displacement argument. -/
structure OppositeChoice where
  a : ℝ
  b : ℝ
  sign : ℝ
  changeDomain : Set ℂ
  change : ℂ → ℂ
  zMinus : ℂ
  zPlus : ℂ
  exactTime : ℕ
  oppositeTime : ℕ

/-- The rectangle of the choice, trimmed by `s` on all four edges.
A negative trim enlarges the rectangle. -/
def oppositeRectangle (A : OppositeChoice) (s : ℝ) : Set ℂ :=
  let r := Real.sqrt A.a
  {z | |z.re| < 3 / 2 + 24 * r - s ∧
    A.zMinus.im - 20 * r + s < z.im ∧ z.im < A.zPlus.im + 20 * r - s}

/-- The domain of the changed physical chart. -/
def oppositeChartDomain (I : OppositeInitialData) (A : OppositeChoice) : Set ℂ :=
  compDomain A.changeDomain A.change I.domain

/-- The changed physical chart on `oppositeChartDomain I A`. -/
def oppositeChart (I : OppositeInitialData) (A : OppositeChoice) : ℂ → S :=
  I.chart ∘ A.change

/-- Admissible choices for the minimization in §11, with the chart budget checked
on the larger rectangle and both powers acting on the specified smaller enlargement. -/
def IsOppositeChoice {d : ℕ} (f : Rat d) (I : OppositeInitialData)
    (A : OppositeChoice) : Prop :=
  let r := Real.sqrt A.a
  let U := oppositeRectangle A (-(8 * A.b + 5 * r))
  let V := oppositeRectangle A (-(6 * A.b + 4 * r))
  0 < A.a ∧ A.a ≤ I.a₀ ∧ 8 * A.a ≤ A.b ∧ A.b ≤ I.b₀ ∧
  (A.sign = 1 ∨ A.sign = -1) ∧ 0 < A.exactTime ∧ 0 < A.oppositeTime ∧
  UnivalentOn A.changeDomain A.change ∧ U ⊆ A.changeDomain ∧
  A.zMinus ∈ oppositeRectangle A 0 ∧ A.zPlus ∈ oppositeRectangle A 0 ∧
  A.change A.zMinus = I.cMinus ∧ A.change A.zPlus = I.cPlus ∧
  (∀ z ∈ U, max ‖A.change z - z‖ ‖deriv A.change z - 1‖ ≤ I.a₀ - A.a) ∧
  ChartPowerOn f A.exactTime (oppositeChartDomain I A) (oppositeChart I A) V
    (fun z => z + (A.sign * A.a : ℝ)) ∧
  ChartPowerNearTranslation f A.oppositeTime (oppositeChartDomain I A) (oppositeChart I A) V
    (-(A.sign * A.b : ℝ) : ℂ) (I.η * A.b)

/-- The norm of the marked displacement at exact time `j`, measured in `P⁰`. -/
def markedDisplacement {d : ℕ} (f : Rat d) (I : OppositeInitialData) (j : ℕ)
    (h : I.cStar ∈ chartReturnDomain f j I.domain I.chart) : ℝ :=
  ‖chartReturnDisplacement f j I.domain I.chart ⟨I.cStar, h⟩‖

/-- A minimizing choice for the displacement of the mark in the initial chart. -/
def IsMarkedDisplacementMinimum {d : ℕ} (f : Rat d) (I : OppositeInitialData)
    (A : OppositeChoice) : Prop :=
  IsOppositeChoice f I A ∧
  ∃ h : I.cStar ∈ chartReturnDomain f A.exactTime I.domain I.chart,
    ∀ B : OppositeChoice, IsOppositeChoice f I B →
      ∃ hB : I.cStar ∈ chartReturnDomain f B.exactTime I.domain I.chart,
        markedDisplacement f I A.exactTime h ≤ markedDisplacement f I B.exactTime hB

/-- The fixed relative threshold in the earliest small return. -/
def oppositeReturnGamma : ℝ := 1 / 10^8

/-- The times tested in the earliest-return criterion in §11. -/
def smallReturnTimes {d : ℕ} (f : Rat d) (U : Set ℂ) (P : ℂ → S)
    (a : ℝ) (q : ℕ) : Set ℕ :=
  {l | 0 < l ∧ l ≤ q ∧ 0 ∈ U ∧
    ratIterate f l (P 0) ∈ P '' (Metric.closedBall 0 (oppositeReturnGamma * a) ∩ U)}

/-- The least of all positive times through `q` passing the marked test. -/
def IsEarliestSmallReturn {d : ℕ} (f : Rat d) (U : Set ℂ) (P : ℂ → S)
    (a : ℝ) (q p : ℕ) : Prop :=
  IsLeast (smallReturnTimes f U P a q) p

abbrev chartReturnDomain_type := {d : ℕ} → Rat d → ℕ → Set ℂ → (ℂ → S) → Set ℂ

abbrev chartReturnDisplacement_type :=
  ∀ {d : ℕ} (f : Rat d) (j : ℕ) (U : Set ℂ) (P : ℂ → S),
    chartReturnDomain f j U P → ℂ

abbrev ChartPowerOn_type :=
  {d : ℕ} → Rat d → ℕ → Set ℂ → (ℂ → S) → Set ℂ → (ℂ → ℂ) → Prop

abbrev ChartPowerNearTranslation_type :=
  {d : ℕ} → Rat d → ℕ → Set ℂ → (ℂ → S) → Set ℂ → ℂ → ℝ → Prop

abbrev OppositePair_type :=
  ∀ {d : ℕ}, 2 ≤ d → Rat d → SphereCoefficient Set.univ → Filter ℕ → Set ℂ →
    (ℕ → ℂ → S) → UnitPhase → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℝ) → (ℕ → ℝ) → Prop

abbrev closedCoordinateSquare_type := ℝ → Set ℂ

abbrev OppositeInitialData_type := Type

abbrev OppositeInitialData_value : OppositeInitialData_type := OppositeInitialData

abbrev IsOppositeInitialData_type :=
  {d : ℕ} → Rat d → SphereCoefficient Set.univ → UnitPhase → OppositeInitialData → Prop

abbrev OppositeInitialSequence_type :=
  ∀ {d : ℕ}, 2 ≤ d → Rat d → SphereCoefficient Set.univ → Filter ℕ → UnitPhase →
    (ℕ → OppositeInitialData) → Prop

abbrev OppositeChoice_type := Type

abbrev OppositeChoice_value : OppositeChoice_type := OppositeChoice

abbrev oppositeRectangle_type := OppositeChoice → ℝ → Set ℂ

abbrev oppositeChartDomain_type := OppositeInitialData → OppositeChoice → Set ℂ

abbrev oppositeChart_type := OppositeInitialData → OppositeChoice → ℂ → S

abbrev IsOppositeChoice_type := {d : ℕ} → Rat d → OppositeInitialData → OppositeChoice → Prop

abbrev markedDisplacement_type :=
  ∀ {d : ℕ} (f : Rat d) (I : OppositeInitialData) (j : ℕ),
    I.cStar ∈ chartReturnDomain f j I.domain I.chart → ℝ

abbrev IsMarkedDisplacementMinimum_type :=
  {d : ℕ} → Rat d → OppositeInitialData → OppositeChoice → Prop

abbrev oppositeReturnGamma_type := ℝ

abbrev smallReturnTimes_type :=
  {d : ℕ} → Rat d → Set ℂ → (ℂ → S) → ℝ → ℕ → Set ℕ

abbrev IsEarliestSmallReturn_type :=
  {d : ℕ} → Rat d → Set ℂ → (ℂ → S) → ℝ → ℕ → ℕ → Prop

end YeChenII.RtOppDataSpec

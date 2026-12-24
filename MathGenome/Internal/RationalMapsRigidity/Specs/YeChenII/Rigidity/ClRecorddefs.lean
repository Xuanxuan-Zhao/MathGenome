import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClBall
import Mathlib.Topology.OpenPartialHomeomorph.Basic

noncomputable section

open Set Filter Topology

namespace YeChenII.ClRecorddefsSpec

open DiskSpec (S)
open ClParamdefsSpec (ParameterSpace)
open ClBallSpec (ParameterBall)
open RatdefsSpec (ratIterate)
open CyclesSpec (returnMultiplier)
open DegreeDefsSpec (criticalSet)
open ClHyperSpec (Generic)

/-- The labels of all phases of all marked attracting cycles. -/
abbrev BasinPhase {d : ℕ} (B : ParameterBall d) :=
  (j : Fin B.cycleCount) × Fin (B.period j)

/-- A family of univalent sphere-to-plane coordinates, viewed as one open chart on
the product that leaves the parameter fixed. -/
structure BasinPhaseChart {n : ℕ} (U : Set (ParameterSpace n)) where
  chart : OpenPartialHomeomorph (ParameterSpace n × S) (ParameterSpace n × ℂ)
  source_over : ∀ q ∈ chart.source, q.1 ∈ U
  parameter_fixed : ∀ q ∈ chart.source, (chart q).1 = q.1
  holomorphic : ∀ q ∈ chart.source,
    ∃ (c : D12Complex.SphereCoordinate) (V : Set (ParameterSpace n × ℂ)),
      q.2 ∈ (D12Complex.sphereCoordinate c).source ∧
      IsOpen V ∧ (q.1, D12Complex.sphereCoordinate c q.2) ∈ V ∧
      (∀ v ∈ V, v.2 ∈ (D12Complex.sphereCoordinate c).target ∧
        (v.1, (D12Complex.sphereCoordinate c).symm v.2) ∈ chart.source) ∧
      DifferentiableOn ℂ
        (fun v => (chart (v.1, (D12Complex.sphereCoordinate c).symm v.2)).2) V

namespace BasinPhaseChart

variable {n : ℕ} {U : Set (ParameterSpace n)}

/-- The open phase disk in the fiber over the specified parameter. -/
def disk (L : BasinPhaseChart U) (b : ParameterSpace n) (r : ℝ) : Set S :=
  (fun u => (L.chart.symm (b, u)).2) '' Metric.ball 0 r

/-- The closed coordinate disk in the same fiber. -/
def closedDisk (L : BasinPhaseChart U) (b : ParameterSpace n) (r : ℝ) : Set S :=
  (fun u => (L.chart.symm (b, u)).2) '' Metric.closedBall 0 r

end BasinPhaseChart

/-- The numbered phases advance cyclically, with the last one returning to zero. -/
def nextBasinPhase {d : ℕ} (B : ParameterBall d) (j : BasinPhase B) : BasinPhase B :=
  ⟨j.1, ⟨(j.2.val + 1) % B.period j.1, Nat.mod_lt _ (B.period_pos j.1)⟩⟩

/-- The multiplier is the derivative of the first return at phase zero. -/
def basinMultiplier {d : ℕ} (B : ParameterBall d) (b : B.ball)
    (j : Fin B.cycleCount) : ℂ :=
  returnMultiplier (B.rat b) (B.cyclePoint j ⟨0, B.period_pos j⟩ b.val) (B.period j)

/-- The phase charts and disks on a subball of the marked parameter ball. -/
structure BasinCoordinates {d : ℕ} (B : ParameterBall d) where
  center : ParameterSpace (2 * d + 1)
  radius : ℝ
  radius_pos : 0 < radius
  subset_ball : Metric.ball center radius ⊆ B.ball
  phaseChart : BasinPhase B → BasinPhaseChart (Metric.ball center radius)
  phaseRadius : Fin B.cycleCount → ℝ
  phaseRadius_pos : ∀ j, 0 < phaseRadius j
  contains_closedBall : ∀ (b : Metric.ball center radius) j,
    ∀ u ∈ Metric.closedBall 0 (phaseRadius j.1), (b.val, u) ∈ (phaseChart j).chart.target
  centered : ∀ (b : Metric.ball center radius) j,
    (b.val, B.cyclePoint j.1 j.2 b.val) ∈ (phaseChart j).chart.source ∧
      ((phaseChart j).chart (b.val, B.cyclePoint j.1 j.2 b.val)).2 = 0
  multiplier_bounds : ∀ (b : Metric.ball center radius) j,
    0 < ‖basinMultiplier B ⟨b.val, subset_ball b.property⟩ j‖ ∧
      ‖basinMultiplier B ⟨b.val, subset_ball b.property⟩ j‖ < 1
  transition : ∀ (b : Metric.ball center radius) j (x : S),
    x ∈ (phaseChart j).closedDisk b.val (phaseRadius j.1) →
    ∀ᶠ z in 𝓝 x,
      let f := (B.rat ⟨b.val, subset_ball b.property⟩).val
      let k := nextBasinPhase B j
      (b.val, z) ∈ (phaseChart j).chart.source ∧
        (b.val, f z) ∈ (phaseChart k).chart.source ∧
          ((phaseChart k).chart (b.val, f z)).2 =
            (if j.2.val + 1 = B.period j.1
              then basinMultiplier B ⟨b.val, subset_ball b.property⟩ j.1 else 1) *
                ((phaseChart j).chart (b.val, z)).2
  closedDisk_disjoint : ∀ b : Metric.ball center radius, Pairwise (fun j k =>
    Disjoint ((phaseChart j).closedDisk b.val (phaseRadius j.1))
      ((phaseChart k).closedDisk b.val (phaseRadius k.1)))
  closedDisk_criticalFree : ∀ (b : Metric.ball center radius) j,
    Disjoint ((phaseChart j).closedDisk b.val (phaseRadius j.1))
      (criticalSet Set.univ (B.rat ⟨b.val, subset_ball b.property⟩).val)

namespace BasinCoordinates

variable {d : ℕ} {B : ParameterBall d}

/-- The parameter domain of the phase charts. -/
def domain (C : BasinCoordinates B) : Set (ParameterSpace (2 * d + 1)) :=
  Metric.ball C.center C.radius

/-- Restrict the original family to the parameter domain of the phase charts. -/
def rat (C : BasinCoordinates B) (b : C.domain) : RatdefsSpec.Rat d :=
  B.rat ⟨b.val, C.subset_ball b.property⟩

/-- The union of the open phase disks, empty when there are no attracting cycles. -/
def trappingSet (C : BasinCoordinates B) (b : C.domain) : Set S :=
  ⋃ j : BasinPhase B, (C.phaseChart j).disk b.val (C.phaseRadius j.1)

/-- The orbit of the marked critical point, with time zero included. -/
def criticalOrbit (C : BasinCoordinates B) (b : C.domain)
    (i : Fin (2 * d - 2)) (m : ℕ) : S :=
  ratIterate (C.rat b) m (B.criticalPoint i b.val)

end BasinCoordinates

/-- First-entry records on the phase-chart ball, with one record fixed per cycle. -/
structure BasinRecords {d : ℕ} (B : ParameterBall d) extends BasinCoordinates B where
  normalizationBase : toBasinCoordinates.domain
  normalization_generic : Generic (toBasinCoordinates.rat normalizationBase)
  normalizationLabel : Fin B.cycleCount → ↥B.attracted
  normalizationLabel_cycle : ∀ j, B.assignedCycle (normalizationLabel j) = j
  entryTime : ↥B.attracted → ℕ
  entryTime_pos : ∀ i, 1 ≤ entryTime i
  entryPhase : (i : ↥B.attracted) → Fin (B.period (B.assignedCycle i))
  entry_mem : ∀ (b : toBasinCoordinates.domain) i,
    toBasinCoordinates.criticalOrbit b i.val (entryTime i) ∈
      (phaseChart ⟨B.assignedCycle i, entryPhase i⟩).disk b.val (phaseRadius (B.assignedCycle i))
  before_entry : ∀ (b : toBasinCoordinates.domain) i m, m < entryTime i →
    toBasinCoordinates.criticalOrbit b i.val m ∉ toBasinCoordinates.trappingSet b
  unattracted_no_entry : ∀ (b : toBasinCoordinates.domain) i, i ∉ B.attracted →
    ∀ m, toBasinCoordinates.criticalOrbit b i m ∉ toBasinCoordinates.trappingSet b
  record_nonzero : ∀ (b : toBasinCoordinates.domain) i,
    ((phaseChart ⟨B.assignedCycle i, entryPhase i⟩).chart
      (b.val, toBasinCoordinates.criticalOrbit b i.val (entryTime i))).2 ≠ 0
  record_normalized : ∀ (b : toBasinCoordinates.domain) j,
    let i := normalizationLabel j
    let L := (phaseChart ⟨B.assignedCycle i, entryPhase i⟩).chart
    (L (b.val, toBasinCoordinates.criticalOrbit b i.val (entryTime i))).2 =
      (L (normalizationBase.val,
        toBasinCoordinates.criticalOrbit normalizationBase i.val (entryTime i))).2

namespace BasinRecords

variable {d : ℕ} {B : ParameterBall d}

/-- The value of the phase coordinate at the first entry of a marked orbit. -/
def record (R : BasinRecords B) (b : R.toBasinCoordinates.domain) (i : ↥B.attracted) : ℂ :=
  ((R.phaseChart ⟨B.assignedCycle i, R.entryPhase i⟩).chart
    (b.val, R.toBasinCoordinates.criticalOrbit b i.val (R.entryTime i))).2

/-- The components of the basin data are the unfixed records and the multipliers. -/
abbrev DataIndex (R : BasinRecords B) :=
  {i : ↥B.attracted // i ≠ R.normalizationLabel (B.assignedCycle i)} ⊕ Fin B.cycleCount

/-- The list of basin data at an admissible parameter. -/
def dataAt (R : BasinRecords B) (b : R.toBasinCoordinates.domain) : R.DataIndex → ℂ
  | .inl i => R.record b i.val
  | .inr j => basinMultiplier B ⟨b.val, R.subset_ball b.property⟩ j

/-- The basin-data map on the parameter ball, extended by zero for use with
differentiation on the open domain. -/
def data (R : BasinRecords B) (b : ParameterSpace (2 * d + 1)) : R.DataIndex → ℂ := by
  classical
  exact
    if hb : b ∈ R.toBasinCoordinates.domain then R.dataAt ⟨b, hb⟩ else 0

end BasinRecords

/-- A holomorphic parameter disk through a generic base, with constant basin data. -/
structure ConstantBasinDataDisk {d : ℕ} {B : ParameterBall d} (R : BasinRecords B)
    (base : R.toBasinCoordinates.domain) where
  radius : ℝ
  radius_pos : 0 < radius
  parameter : ℂ → ParameterSpace (2 * d + 1)
  mapsTo : Set.MapsTo parameter (Metric.ball 0 radius) R.toBasinCoordinates.domain
  holomorphic : DifferentiableOn ℂ parameter (Metric.ball 0 radius)
  at_zero : parameter 0 = base.val
  generic_base : Generic (R.toBasinCoordinates.rat base)
  constant_data : ∀ t ∈ Metric.ball 0 radius, R.data (parameter t) = R.dataAt base


abbrev BasinPhase_type := {d : ℕ} → ParameterBall d → Type
abbrev BasinPhaseChart_type := {n : ℕ} → Set (ParameterSpace n) → Type
abbrev BasinPhaseChart.disk_type :=
  {n : ℕ} → {U : Set (ParameterSpace n)} → BasinPhaseChart U → ParameterSpace n → ℝ → Set S
abbrev BasinPhaseChart.closedDisk_type := @BasinPhaseChart.disk_type
abbrev nextBasinPhase_type := ∀ {d : ℕ} (B : ParameterBall d), BasinPhase B → BasinPhase B
abbrev basinMultiplier_type :=
  ∀ {d : ℕ} (B : ParameterBall d), B.ball → Fin B.cycleCount → ℂ
abbrev BasinCoordinates_type := {d : ℕ} → ParameterBall d → Type
abbrev BasinCoordinates.domain_type :=
  {d : ℕ} → {B : ParameterBall d} → BasinCoordinates B → Set (ParameterSpace (2 * d + 1))
abbrev BasinCoordinates.rat_type :=
  ∀ {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B), C.domain → RatdefsSpec.Rat d
abbrev BasinCoordinates.trappingSet_type :=
  ∀ {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B), C.domain → Set S
abbrev BasinCoordinates.criticalOrbit_type :=
  ∀ {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B), C.domain → Fin (2 * d - 2) → ℕ → S
abbrev BasinRecords_type := {d : ℕ} → ParameterBall d → Type
abbrev BasinRecords.record_type :=
  ∀ {d : ℕ} {B : ParameterBall d} (R : BasinRecords B),
    R.toBasinCoordinates.domain → ↥B.attracted → ℂ
abbrev BasinRecords.DataIndex_type := {d : ℕ} → {B : ParameterBall d} → BasinRecords B → Type
abbrev BasinRecords.dataAt_type :=
  ∀ {d : ℕ} {B : ParameterBall d} (R : BasinRecords B),
    R.toBasinCoordinates.domain → R.DataIndex → ℂ
abbrev BasinRecords.data_type :=
  ∀ {d : ℕ} {B : ParameterBall d} (R : BasinRecords B), ParameterSpace (2 * d + 1) → R.DataIndex → ℂ
abbrev ConstantBasinDataDisk_type :=
  ∀ {d : ℕ} {B : ParameterBall d} (R : BasinRecords B), R.toBasinCoordinates.domain → Type

abbrev basinPhaseChart : BasinPhaseChart_type := @BasinPhaseChart
abbrev basinCoordinates : BasinCoordinates_type := @BasinCoordinates
abbrev basinRecords : BasinRecords_type := @BasinRecords
abbrev constantBasinDataDisk : ConstantBasinDataDisk_type := @ConstantBasinDataDisk

end YeChenII.ClRecorddefsSpec

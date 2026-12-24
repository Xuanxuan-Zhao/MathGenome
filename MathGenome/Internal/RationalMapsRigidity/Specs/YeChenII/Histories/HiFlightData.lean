import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTargetDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrDefWitness
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields
import Mathlib.MeasureTheory.Integral.Average

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace YeChenII.HiFlightDataSpec

open D12Complex (SphereCoordinate sphereCoordinate)
open DiskSpec (S UnitPhase A disk planeArea sphericalDist sphereSphericalDeriv)
open CoefficientSpec (SphereCoefficient sphereCoefficientIn planeSphereBeltramiPull
  CoefficientTendstoLocallyL1)
open CoverdefsSpec (coveringRadius)
open DegreeDefsSpec (criticalSet)
open DynSpec (juliaSet)
open FieldsSpec (NormalizedJuliaField)
open HiLevelSequenceSpec (LevelHistorySequence HasTransferCutoffs)
open HiTargetDefsSpec (HasTransferTarget HasEarlyCriticalDiskExclusion)
open HistorySpec (HistoryCriticalPoint HistoryCutoffs HistoryUnits)
open LimitSpec (FreeUltrafilter freeFilter ScaleIsBigO)
open RatdefsSpec (Rat ratIterate)
open TrDefWitnessSpec (StrongWitness)

abbrev FlightUnitLebesguePoint_type := SphereCoefficient Set.univ → S → Prop

/-- A unit Lebesgue value in a local conformal coordinate, expressed by
averages of the absolute error. The value is attached to the a.e. class. -/
def FlightUnitLebesguePoint : FlightUnitLebesguePoint_type := fun μ xStar =>
  ∃ (c : SphereCoordinate) (ω : UnitPhase),
    xStar ∈ (sphereCoordinate c).source ∧
      let z := sphereCoordinate c xStar
      let b := sphereCoefficientIn c μ
      (∃ a : ℝ, 0 < a ∧ IntegrableOn b (disk z a) planeArea) ∧
        Tendsto (fun a : ℝ => ⨍ w in disk z a, ‖b w - (ω : ℂ)‖ ∂planeArea)
          (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 0)

abbrev flightUnitsOnSphere_type := {d : ℕ} → {f : Rat d} → HistoryUnits f → S → ℝ

/-- Supply the units indexed by critical labels to the strong witness
predicate, which uses a function on the sphere. -/
def flightUnitsOnSphere : flightUnitsOnSphere_type := fun {_ f} units z => by
  classical
  exact if h : z ∈ criticalSet Set.univ f.val then (units ⟨z, h⟩).val else 0

abbrev FlightWitnessPrefix_type := Type

/-- The prependable part of the orbit in case (ii), with one constant for the family. -/
structure FlightWitnessPrefix where
  bound : ℝ
  time : ℕ → ℕ
  inverse : ℕ → S → S

abbrev FlightWitnessPrefix_value : FlightWitnessPrefix_type := FlightWitnessPrefix

abbrev CriticalFlightSegment_type := {d : ℕ} → Rat d → FreeUltrafilter → Type

/-- The positive-length segment from the fixed critical point to the target
in Proposition 15.2. The histories carry the level systems and lengths. -/
structure CriticalFlightSegment {d : ℕ} (f : Rat d) (u : FreeUltrafilter) where
  levels : LevelHistorySequence f u
  p : HistoryCriticalPoint f
  q : HistoryCriticalPoint f
  p_julia : p.val ∈ juliaSet f
  q_julia : q.val ∈ juliaSet f
  critical_source : ∀ᶠ n in freeFilter u, (levels.history n).source = p.val

abbrev CriticalFlightSegment_value : CriticalFlightSegment_type := @CriticalFlightSegment

namespace CriticalFlightSegment

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (a : CriticalFlightSegment f u)

/-- The levels of the system at the given data index. -/
def level (n i : ℕ) : Set S := (a.levels.history n).level i

/-- The length M of the critical segment. -/
def length (n : ℕ) : ℕ := (a.levels.history n).length

/-- The critical value v. -/
def criticalValue : S := f.val a.p.val

/-- The landing y of the critical segment. -/
def landing (n : ℕ) : S := ratIterate f (a.length n) a.p.val

/-- The radius s at p. -/
def sourceRadius (n : ℕ) : ℝ := coveringRadius (a.level n (a.length n)) a.p.val

/-- The radius t at v, including the case M = 1. -/
def suffixRadius (n : ℕ) : ℝ :=
  coveringRadius (a.level n (a.length n - 1)) a.criticalValue

/-- The width w of the suffix starting at the critical value. -/
def suffixWidth (n : ℕ) : ℝ :=
  a.suffixRadius n * sphereSphericalDeriv (ratIterate f (a.length n - 1)) a.criticalValue

end CriticalFlightSegment

abbrev CriticalFlightData_type := {d : ℕ} → Rat d → FreeUltrafilter → Type

/-- The input data of Proposition 15.2. The witness, when used, is imposed
in the given physical units independently of the choice of levels. -/
structure CriticalFlightData {d : ℕ} (f : Rat d) (u : FreeUltrafilter)
    extends CriticalFlightSegment f u where
  degree_ge_two : 2 ≤ d
  μ : SphereCoefficient Set.univ
  normalized : NormalizedJuliaField degree_ge_two f μ
  xStar : S
  xStar_lebesgue : FlightUnitLebesguePoint μ xStar
  pCoord : SphereCoordinate
  pPhase : UnitPhase
  p_in_chart : p.val ∈ (sphereCoordinate pCoord).source
  qCoord : SphereCoordinate
  qPhase : UnitPhase
  r : ℕ → ℝ
  α₀ : ℝ
  cutoffs : ℕ → HistoryCutoffs f
  units : ℕ → HistoryUnits f
  target : HasTransferTarget levels qCoord qPhase q.val r α₀
  late : HasTransferCutoffs levels cutoffs units
  early : HasEarlyCriticalDiskExclusion u cutoffs (fun n => A qCoord qPhase q.val (r n)) α₀
  landingCoords : ℕ → ℂ
  varpi : ℂ
  varpi_mem : varpi ∈ disk 0 α₀
  landing_eq : ∀ᶠ n in freeFilter u,
    A qCoord qPhase q.val (r n) (landingCoords n) = toCriticalFlightSegment.landing n
  landing_tendsto : Tendsto landingCoords (freeFilter u) (𝓝 varpi)
  intermediate_clearance : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in freeFilter u,
    ∀ (i : ℕ), 1 ≤ i → i < toCriticalFlightSegment.length n → ∀ c : HistoryCriticalPoint f,
      γ * (units n c).val ≤ sphericalDist (ratIterate f i p.val) c.val
  witnessPrefix : Option FlightWitnessPrefix
  source_case :
    match witnessPrefix with
    | none =>
        ∃ ω : UnitPhase, CoefficientTendstoLocallyL1 (freeFilter u) (fun _ => Set.univ)
          (fun n => planeSphereBeltramiPull
            (A pCoord pPhase p.val (toCriticalFlightSegment.sourceRadius n)) μ)
          Set.univ (fun _ => (ω : ℂ))
    | some a =>
        8 ≤ a.bound ∧
        (∀ᶠ n in freeFilter u, StrongWitness f xStar p.val
          (toCriticalFlightSegment.sourceRadius n) (flightUnitsOnSphere (units n))
          a.bound (a.time n) (a.inverse n)) ∧
        ScaleIsBigO (freeFilter u) (fun n => (units n p).val)
          toCriticalFlightSegment.sourceRadius

abbrev CriticalFlightData_value : CriticalFlightData_type := @CriticalFlightData

namespace CriticalFlightData

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (a : CriticalFlightData f u)

/-- L is zero in case (i) and the witness time in case (ii). -/
def prefixLength (n : ℕ) : ℕ :=
  match a.witnessPrefix with
  | none => 0
  | some b => b.time n

/-- The source x of the full segment. -/
def source (n : ℕ) : S :=
  match a.witnessPrefix with
  | none => a.p.val
  | some b => b.inverse n a.p.val

/-- The first time h₀ tested for clearance in the rescaled history. -/
def firstClearanceTime : ℕ :=
  match a.witnessPrefix with
  | none => 1
  | some _ => 0

/-- The full time N = L + M. -/
def totalLength (n : ℕ) : ℕ := a.prefixLength n + a.toCriticalFlightSegment.length n

end CriticalFlightData

abbrev CriticalFlightSegment_level_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  CriticalFlightSegment f u → ℕ → ℕ → Set S

abbrev CriticalFlightSegment_length_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  CriticalFlightSegment f u → ℕ → ℕ

abbrev CriticalFlightSegment_criticalValue_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  CriticalFlightSegment f u → S

abbrev CriticalFlightSegment_landing_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  CriticalFlightSegment f u → ℕ → S

abbrev CriticalFlightSegment_sourceRadius_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  CriticalFlightSegment f u → ℕ → ℝ

abbrev CriticalFlightSegment_suffixRadius_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  CriticalFlightSegment f u → ℕ → ℝ

abbrev CriticalFlightSegment_suffixWidth_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  CriticalFlightSegment f u → ℕ → ℝ

abbrev CriticalFlightData_prefixLength_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  CriticalFlightData f u → ℕ → ℕ

abbrev CriticalFlightData_source_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  CriticalFlightData f u → ℕ → S

abbrev CriticalFlightData_firstClearanceTime_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  CriticalFlightData f u → ℕ

abbrev CriticalFlightData_totalLength_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  CriticalFlightData f u → ℕ → ℕ

end YeChenII.HiFlightDataSpec

import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FormData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonData

noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace A056

private abbrev normInstance (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance

local instance {N : ℕ} {m : ℤ} : ContinuousENorm (ExteriorVector N m) :=
  normInstance (ExteriorVector N m)

abbrev Current {N : ℕ} (U : Opens (E N)) (m : ℤ) := TestForm U m →L[ℝ] ℝ

variable {N : ℕ} {U : Opens (E N)} {m : ℤ}

def boundaryD (U : Opens (E N)) (m : ℤ) : TestForm U (m-1) →L[ℝ] TestForm U m :=
  Eq.mp (congrArg (fun k => TestForm U (m-1) →L[ℝ] TestForm U k)
    (sub_add_cancel m 1)) (formD U (m-1))

def currentBoundary (T : Current U m) : Current U (m-1) :=
  T.comp (boundaryD U m)

/-- Ambient test forms already vanish off U. Intersecting a testing open
with U therefore gives the same support condition. -/
def currentVanishesOn (T : Current U m) (V : Opens (E N)) : Prop :=
  ∀ α : TestForm U m, tsupport α ⊆ (V : Set (E N)) → T α = 0

def currentSupport (T : Current U m) : Set (E N) :=
  {x | x ∈ U ∧ ∀ V : Opens (E N), x ∈ V → ¬ currentVanishesOn T V}

def currentWeaklyConverges {ι : Type*} (F : Filter ι) (S : ι → Current U m)
    (T : Current U m) : Prop :=
  ∀ α : TestForm U m, Tendsto (fun i => S i α) F (𝓝 (T α))

/-- Tests on V ≤ U are precisely the tests on U with compact support
inside V. The zero test makes truncation below zero harmless. -/
def currentMassOn (T : Current U m) (V : Opens (E N)) : ℝ≥0∞ :=
  ⨆ α : TestForm U m, ⨆ (_ : tsupport α ⊆ (V : Set (E N))),
    ⨆ (_ : ∀ x, comass (α x) ≤ 1), ENNReal.ofReal (T α)

def currentMass (T : Current U m) : ℝ≥0∞ := currentMassOn T U

def HasLocallyFiniteMass (T : Current U m) : Prop :=
  ∀ V : Opens (E N), IsCompact (closure (V : Set (E N))) →
    closure (V : Set (E N)) ⊆ U → currentMassOn T V < ∞

def IsLocallyNormal (T : Current U m) : Prop :=
  HasLocallyFiniteMass T ∧ HasLocallyFiniteMass (currentBoundary T)

def IsNormalCurrent (T : Current U m) : Prop :=
  currentMass T < ∞ ∧ currentMass (currentBoundary T) < ∞

/-- A vector measure in density form τ dμ. Local integrability is on
U only, so infinite variation near the boundary is permitted. -/
def densityCurrent (U : Opens (E N)) (μ : Measure (E N)) (τ : E N → ExteriorVector N m)
    (_h : LocallyIntegrableOn τ U μ) : Current U m :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.apply ℝ ℝ) μ τ

def RepresentsCurrent (T : Current U m) (μ : Measure (E N)) (τ : E N → ExteriorVector N m) :
    Prop :=
  LocallyIntegrableOn τ U μ ∧ ∀ α : TestForm U m, T α = ∫ x, τ x (α x) ∂μ

/-- Restrict a supplied representation. Intrinsic restriction uses the
representation theorem and is defined downstream. -/
def restrictRepresented (T : Current U m) (μ : Measure (E N)) (τ : E N → ExteriorVector N m)
    (h : RepresentsCurrent T μ τ) (A : Set (E N)) (_hA : MeasurableSet A) : Current U m :=
  densityCurrent U (μ.restrict A) τ (h.1.mono_measure Measure.restrict_le_self)

namespace CurrentDataSpec
universe u

def CurrentType := {N : ℕ} → Opens (E N) → ℤ → Type
def CurrentValue : CurrentType := @A056.Current

def boundaryDType := {N : ℕ} → (U : Opens (E N)) → (m : ℤ) → (TestForm U (m-1) →L[ℝ] TestForm U m)
def boundaryDValue : boundaryDType := @A056.boundaryD

def currentBoundaryType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Current U (m-1)
def currentBoundaryValue : currentBoundaryType := @A056.currentBoundary

def currentVanishesOnType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Opens (E N) → Prop
def currentVanishesOnValue : currentVanishesOnType := @A056.currentVanishesOn

def currentSupportType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Set (E N)
def currentSupportValue : currentSupportType := @A056.currentSupport

def currentWeaklyConvergesType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → {ι : Type u} → Filter ι → (ι → Current U m) → Current U m → Prop
def currentWeaklyConvergesValue : currentWeaklyConvergesType := @A056.currentWeaklyConverges

def currentMassOnType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Opens (E N) → ℝ≥0∞
def currentMassOnValue : currentMassOnType := @A056.currentMassOn

def currentMassType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → ℝ≥0∞
def currentMassValue : currentMassType := @A056.currentMass

def HasLocallyFiniteMassType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Prop
def HasLocallyFiniteMassValue : HasLocallyFiniteMassType := @A056.HasLocallyFiniteMass

def IsLocallyNormalType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Prop
def IsLocallyNormalValue : IsLocallyNormalType := @A056.IsLocallyNormal

def IsNormalCurrentType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Prop
def IsNormalCurrentValue : IsNormalCurrentType := @A056.IsNormalCurrent

def densityCurrentType := {N : ℕ} → {m : ℤ} → (U : Opens (E N)) → (μ : Measure (E N)) → (τ : E N → ExteriorVector N m) → LocallyIntegrableOn τ U μ → Current U m
def densityCurrentValue : densityCurrentType := @A056.densityCurrent

def RepresentsCurrentType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → Current U m → Measure (E N) → (E N → ExteriorVector N m) → Prop
def RepresentsCurrentValue : RepresentsCurrentType := @A056.RepresentsCurrent

def restrictRepresentedType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} → (T : Current U m) → (μ : Measure (E N)) → (τ : E N → ExteriorVector N m) → RepresentsCurrent T μ τ → (A : Set (E N)) → MeasurableSet A → Current U m
def restrictRepresentedValue : restrictRepresentedType := @A056.restrictRepresented


def current_outside : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ}, m < 0 ∨ (N : ℤ) < m → Subsingleton (Current U m)

def currentBoundary_degreeZero : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} (T : Current U 0), currentBoundary T = 0

def currentBoundary_square : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (T : Current U m),
    currentBoundary (currentBoundary T) = 0

def densityCurrent_apply : Prop :=
  ∀ {N : ℕ} {m : ℤ} (U : Opens (E N)) (μ : Measure (E N)) (τ : E N → ExteriorVector N m)
    (h : LocallyIntegrableOn τ U μ) (α : TestForm U m),
    densityCurrent U μ τ h α = ∫ x, τ x (α x) ∂μ

def restrictRepresented_apply : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (T : Current U m) (μ : Measure (E N))
    (τ : E N → ExteriorVector N m) (h : RepresentsCurrent T μ τ)
    (A : Set (E N)) (hA : MeasurableSet A) (α : TestForm U m),
    restrictRepresented T μ τ h A hA α = ∫ x in A, τ x (α x) ∂μ

end CurrentDataSpec
end A056

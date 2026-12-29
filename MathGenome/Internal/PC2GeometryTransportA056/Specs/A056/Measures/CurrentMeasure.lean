import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonRepresentation
import Mathlib.MeasureTheory.Measure.Support

noncomputable section
open TopologicalSpace MeasureTheory
open scoped ENNReal
namespace A056
variable {N : ℕ} {U : Opens (E N)} {m : ℤ}

abbrev CurrentVectorMeasure {N : ℕ} (U : Opens (E N)) (m : ℤ) :=
  LocalVectorMeasure ↥U (ExteriorVector N m)

def CurrentRepresentation (T : Current U m) (ν : CurrentVectorMeasure U m) : Prop :=
  IsRadon ν.variation ∧ ∃ τ : U → ExteriorVector N m, @Measurable _ _ _ (borel _) τ ∧
    (∀ᵐ x ∂ν.variation, massNorm (τ x) = 1) ∧
    (∀ W, ν.val W = (ν.variation.restrict W.val).withDensityᵥ τ) ∧
    ∀ α : TestForm U m, T α = ∫ x : U, τ x (α x) ∂ν.variation

open Classical in
def currentMeasure (T : Current U m) (_h : HasLocallyFiniteMass T) : Measure ↥U :=
  if h : ∃ ν, CurrentRepresentation T ν then h.choose.variation else 0

def IsCurrentRestriction (T S : Current U m) (A : Set (E N)) : Prop :=
  ∃ ν ρ : CurrentVectorMeasure U m, CurrentRepresentation T ν ∧ CurrentRepresentation S ρ ∧
    ∀ W, ρ.val W = (ν.val W).restrict (Subtype.val ⁻¹' A)

open Classical in
def restrictCurrent (T : Current U m) (_h : HasLocallyFiniteMass T)
    (A : Set (E N)) (_ha : MeasurableSet A) : Current U m :=
  if h : ∃ S, IsCurrentRestriction T S A then h.choose else 0

namespace CurrentMeasureSpec

def currentMeasureType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} →
  (T : Current U m) → HasLocallyFiniteMass T → Measure ↥U
def currentMeasureValue : currentMeasureType := @A056.currentMeasure
def restrictCurrentType := {N : ℕ} → {U : Opens (E N)} → {m : ℤ} →
  (T : Current U m) → HasLocallyFiniteMass T → (A : Set (E N)) → MeasurableSet A → Current U m
def restrictCurrentValue : restrictCurrentType := @A056.restrictCurrent

def representation : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (T : Current U m) (h : HasLocallyFiniteMass T),
    (∃! ν, CurrentRepresentation T ν) ∧
    (∀ ν, CurrentRepresentation T ν → currentMeasure T h = ν.variation) ∧
    ∀ V : Opens (E N), currentMassOn T V = currentMeasure T h (Subtype.val ⁻¹' (V : Set (E N)))

def converse : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (ν : CurrentVectorMeasure U m),
    (∃! T, CurrentRepresentation T ν) ∧
    ∀ T, CurrentRepresentation T ν → HasLocallyFiniteMass T

def restriction : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (T : Current U m) (h : HasLocallyFiniteMass T)
    (A : Set (E N)) (ha : MeasurableSet A),
    IsCurrentRestriction T (restrictCurrent T h A ha) A ∧
    ∃ hs : HasLocallyFiniteMass (restrictCurrent T h A ha),
      currentMeasure (restrictCurrent T h A ha) hs =
        (currentMeasure T h).restrict (Subtype.val ⁻¹' A)

def locality : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (T : Current U m) (h : HasLocallyFiniteMass T)
    (A B : Set (E N)) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (α : TestForm U m), A ∩ tsupport α = B ∩ tsupport α →
    restrictCurrent T h A ha α = restrictCurrent T h B hb α

def support : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (T : Current U m) (h : HasLocallyFiniteMass T),
    currentSupport T = Subtype.val '' (currentMeasure T h).support

def boundarySupport : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (T : Current U m),
    currentSupport (currentBoundary T) ⊆ currentSupport T

end CurrentMeasureSpec
end A056

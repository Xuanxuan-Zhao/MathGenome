import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C06.JordanRegions

/-! AN02-C04-01. The D04 models use Euclidean coordinates and strict interval
partitions. The underlying operations are dimension-polymorphic. Chapter 4
applies them in positive dimension. -/
noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.Integration

abbrev BoxType := Specs.D04.C06.DarbouxIntegral.BoxType
def BoxValue : BoxType := @Specs.D04.C06.DarbouxIntegral.Model.Box
abbrev carrierType := Specs.D04.C06.DarbouxIntegral.carrierType
def carrierValue : carrierType := @Specs.D04.C06.DarbouxIntegral.Model.carrier
abbrev contentType := Specs.D04.C06.DarbouxIntegral.contentType
def contentValue : contentType := @Specs.D04.C06.DarbouxIntegral.Model.content
abbrev DegenerateType := Specs.D04.C06.DarbouxIntegral.DegenerateType
def DegenerateValue : DegenerateType := @Specs.D04.C06.DarbouxIntegral.Model.Degenerate
abbrev NondegenerateType := Specs.D04.C06.DarbouxIntegral.NondegenerateType
def NondegenerateValue : NondegenerateType := @Specs.D04.C06.DarbouxIntegral.Model.Nondegenerate
abbrev GridType := Specs.D04.C06.DarbouxIntegral.GridType
def GridValue : GridType := @Specs.D04.C06.DarbouxIntegral.Model.Grid
abbrev CellIndexType := Specs.D04.C06.DarbouxIntegral.CellIndexType
def CellIndexValue : CellIndexType := @Specs.D04.C06.DarbouxIntegral.Model.CellIndex
abbrev cellBoxType := Specs.D04.C06.DarbouxIntegral.cellBoxType
def cellBoxValue : cellBoxType := @Specs.D04.C06.DarbouxIntegral.Model.cellBox
abbrev cellType := Specs.D04.C06.DarbouxIntegral.cellType
def cellValue : cellType := @Specs.D04.C06.DarbouxIntegral.Model.cell
abbrev cellContentType := Specs.D04.C06.DarbouxIntegral.cellContentType
def cellContentValue : cellContentType := @Specs.D04.C06.DarbouxIntegral.Model.cellContent
abbrev meshType := Specs.D04.C06.DarbouxIntegral.meshType
def meshValue : meshType := @Specs.D04.C06.DarbouxIntegral.Model.mesh
abbrev TaggingType := Specs.D04.C06.DarbouxIntegral.TaggingType
def TaggingValue : TaggingType := @Specs.D04.C06.DarbouxIntegral.Model.Tagging
abbrev taggedSumType := Specs.D04.C06.DarbouxIntegral.taggedSumType
def taggedSumValue : taggedSumType := @Specs.D04.C06.DarbouxIntegral.Model.taggedSum
abbrev BoundedType := Specs.D04.C06.DarbouxIntegral.BoundedType
def BoundedValue : BoundedType := @Specs.D04.C06.DarbouxIntegral.Model.Bounded
abbrev cellInfimumType := Specs.D04.C06.DarbouxIntegral.cellInfimumType
def cellInfimumValue : cellInfimumType := @Specs.D04.C06.DarbouxIntegral.Model.cellInfimum
abbrev cellSupremumType := Specs.D04.C06.DarbouxIntegral.cellSupremumType
def cellSupremumValue : cellSupremumType := @Specs.D04.C06.DarbouxIntegral.Model.cellSupremum
abbrev lowerSumType := Specs.D04.C06.DarbouxIntegral.lowerSumType
def lowerSumValue : lowerSumType := @Specs.D04.C06.DarbouxIntegral.Model.lowerSum
abbrev upperSumType := Specs.D04.C06.DarbouxIntegral.upperSumType
def upperSumValue : upperSumType := @Specs.D04.C06.DarbouxIntegral.Model.upperSum
abbrev lowerIntegralType := Specs.D04.C06.DarbouxIntegral.lowerIntegralType
def lowerIntegralValue : lowerIntegralType := @Specs.D04.C06.DarbouxIntegral.Model.lowerIntegral
abbrev upperIntegralType := Specs.D04.C06.DarbouxIntegral.upperIntegralType
def upperIntegralValue : upperIntegralType := @Specs.D04.C06.DarbouxIntegral.Model.upperIntegral
abbrev IntegrableType := Specs.D04.C06.DarbouxIntegral.IntegrableType
def IntegrableValue : IntegrableType := @Specs.D04.C06.DarbouxIntegral.Model.Integrable
abbrev integralType := Specs.D04.C06.DarbouxIntegral.integralType
def integralValue : integralType := @Specs.D04.C06.DarbouxIntegral.Model.integral

abbrev NullType := Specs.D04.C06.NullCovers.NullType
def NullValue : NullType := @Specs.D04.C06.NullCovers.Model.Null
abbrev ContentZeroType := Specs.D04.C06.NullCovers.ContentZeroType
def ContentZeroValue : ContentZeroType := @Specs.D04.C06.NullCovers.Model.ContentZero

abbrev EnclosesType := Specs.D04.C06.JordanRegions.EnclosesType
def EnclosesValue : EnclosesType := @Specs.D04.C06.JordanRegions.Model.Encloses
abbrev enclosingBoxType := Specs.D04.C06.JordanRegions.enclosingBoxType
def enclosingBoxValue : enclosingBoxType := @Specs.D04.C06.JordanRegions.Model.enclosingBox
abbrev zeroExtensionType := Specs.D04.C06.JordanRegions.zeroExtensionType
def zeroExtensionValue : zeroExtensionType := @Specs.D04.C06.JordanRegions.Model.zeroExtension
abbrev RegionBoundedType := Specs.D04.C06.JordanRegions.RegionBoundedType
def RegionBoundedValue : RegionBoundedType := @Specs.D04.C06.JordanRegions.Model.RegionBounded
abbrev indicatorType := Specs.D04.C06.JordanRegions.indicatorType
def indicatorValue : indicatorType := @Specs.D04.C06.JordanRegions.Model.indicator
abbrev JordanType := Specs.D04.C06.JordanRegions.JordanType
def JordanValue : JordanType := @Specs.D04.C06.JordanRegions.Model.Jordan
abbrev volumeType := Specs.D04.C06.JordanRegions.volumeType
def volumeValue : volumeType := @Specs.D04.C06.JordanRegions.Model.volume
abbrev RegionIntegrableType := Specs.D04.C06.JordanRegions.RegionIntegrableType
def RegionIntegrableValue : RegionIntegrableType := @Specs.D04.C06.JordanRegions.Model.RegionIntegrable
abbrev regionIntegralType := Specs.D04.C06.JordanRegions.regionIntegralType
def regionIntegralValue : regionIntegralType := @Specs.D04.C06.JordanRegions.Model.regionIntegral
abbrev openIntegralType := Specs.D04.C06.JordanRegions.openIntegralType
def openIntegralValue : openIntegralType := @Specs.D04.C06.JordanRegions.Model.openIntegral

open Specs.D04.C06.DarbouxIntegral.Model Specs.D04.C06.JordanRegions.Model

/-- Compact support is relative to the open domain. The test box may
meet the support on its boundary. -/
abbrev OpenDataType := {n : ℕ} → {U : Set (E n)} → (U → ℝ) → Prop
def OpenDataValue : OpenDataType := fun {_} {U} f =>
  IsOpen U ∧ HasCompactSupport f ∧
    ∃ Q : Box _, Function.support (zeroExtension f) ⊆ carrier Q ∧
      Integrable (zeroExtension f) Q

def degenerateIntegralType : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (f : E n → ℝ) (Q : Box n), Bounded f Q → Degenerate Q →
    ∃ h : Integrable f Q, integral f Q h = 0

def openIntegralOnBoxType : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {U : Set (E n)} (f : U → ℝ), IsOpen U →
    ∀ Q : Box n, Function.support (zeroExtension f) ⊆ carrier Q →
    ∀ h : Integrable (zeroExtension f) Q,
      OpenIntegrable f ∧ openIntegral f = integral (zeroExtension f) Q h

def openDataIntegralType : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {U : Set (E n)} (f : U → ℝ), OpenDataValue f →
    ∀ Q : Box n, Encloses (Function.support (zeroExtension f)) Q →
    ∃ h : Integrable (zeroExtension f) Q, openIntegral f = integral (zeroExtension f) Q h

end Specs.FourVolumeAnalysis.AN02.Integration

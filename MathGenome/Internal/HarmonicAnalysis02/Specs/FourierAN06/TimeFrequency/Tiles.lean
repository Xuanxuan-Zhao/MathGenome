import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Dyadic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The common dyadic and packet data for §8.4, including (8.3) and (8.6). -/

open MeasureTheory Set
open scoped ENNReal FourierTransform

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

noncomputable section

/-- The scale exponent and the integer specifying the lower endpoint at that scale. -/
abbrev DyadicInterval := ℤ × ℤ

namespace DyadicInterval

def length (I : DyadicInterval) : ℝ := (2 : ℝ) ^ I.1

def lower (I : DyadicInterval) : ℝ := (I.2 : ℝ) * I.length

def upper (I : DyadicInterval) : ℝ := ((I.2 : ℝ) + 1) * I.length

def carrier (I : DyadicInterval) : Set ℝ := Ico I.lower I.upper

def center (I : DyadicInterval) : ℝ := ((I.2 : ℝ) + 1 / 2) * I.length

def left (I : DyadicInterval) : DyadicInterval := (I.1 - 1, 2 * I.2)

def right (I : DyadicInterval) : DyadicInterval := (I.1 - 1, 2 * I.2 + 1)

end DyadicInterval

def dyadicIndexEquiv : DyadicInterval ≃ Specs.AN06.Geometry.DyadicIndexValue 1 :=
  Equiv.prodCongr (Equiv.refl ℤ) (Equiv.funUnique (Fin 1) ℤ).symm

def lineCoord : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

/-- A tile has just one free scale. Its frequency exponent is the negative of its time exponent. -/
structure Tile where
  time : DyadicInterval
  frequencyIndex : ℤ
  deriving DecidableEq

def Tile.frequency (P : Tile) : DyadicInterval := (-P.time.1, P.frequencyIndex)

def Tile.length (P : Tile) : ℝ := P.time.length

def Tile.below (P Q : Tile) : Prop :=
  P.time.carrier ⊆ Q.time.carrier ∧ Q.frequency.carrier ⊆ P.frequency.carrier

instance : LE Tile := ⟨Tile.below⟩

def IsTree (T : Finset Tile) (Q : Tile) : Prop :=
  ∀ P ∈ T, P ≤ Q

def IsUpperTree (T : Finset Tile) (Q : Tile) : Prop :=
  IsTree T Q ∧ ∀ P ∈ T, Q.frequency.center ∈ P.frequency.right.carrier

def AdmissibleProfile (φ : SchwartzMap ℝ ℂ) : Prop :=
  φ ≠ 0 ∧ tsupport (𝓕 (φ : ℝ → ℂ)) ⊆ Ioo (-(1 / 8 : ℝ)) (1 / 8)

def packet (φ : SchwartzMap ℝ ℂ) (P : Tile) (y : ℝ) : ℂ :=
  ((P.length ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp ((↑(2 * Real.pi * P.frequency.left.center * y) : ℂ) * Complex.I) *
    φ ((y - P.time.center) / P.length)

def coefficient (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) (P : Tile) : ℂ :=
  ∫ y, f y * (starRingEnd ℂ) (packet φ P y)

def chi (I : DyadicInterval) (x : ℝ) : ℝ :=
  I.length⁻¹ * (1 + |x - I.center| / I.length) ^ (-10 : ℤ)

def densityIntegral (F : Set ℝ) (N : ℝ → ℝ) (Q : Tile) : ℝ :=
  ∫ x in F ∩ N ⁻¹' Q.frequency.carrier, chi Q.time x

def density (P : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ) : ℝ :=
  sSup (insert 0 {v | ∃ R ∈ P, ∃ Q : Tile, R ≤ Q ∧ v = densityIntegral F N Q})

def treeSize (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) (U : Finset Tile) (Q : Tile) : ℝ :=
  Real.sqrt ((∑ R ∈ U, ‖coefficient φ f R‖ ^ 2) / Q.length)

def size (P : Finset Tile) (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ) : ℝ :=
  sSup (insert 0 {v | ∃ U ⊆ P, ∃ Q : Tile, IsUpperTree U Q ∧ v = treeSize φ f U Q})

def packetOutput (P : Finset Tile) (N : ℝ → ℝ) (φ : SchwartzMap ℝ ℂ) (f : ℝ → ℂ)
    (x : ℝ) : ℂ :=
  ∑ R ∈ P, R.frequency.right.carrier.indicator (fun _ => coefficient φ f R * packet φ R x) (N x)

/-- The open-interval representative of the uncentered maximal function. -/
def intervalMaximal {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (x : ℝ) : ℝ≥0∞ :=
  ⨆ a : ℝ, ⨆ b : ℝ, ⨆ (_ : x ∈ Ioo a b),
    (∫⁻ y in Ioo a b, ‖f y‖ₑ) / ENNReal.ofReal (b - a)

def UniformProfileEstimate
    (estimate : SchwartzMap ℝ ℂ → ℝ → Finset Tile → (ℝ → ℂ) → Set ℝ → (ℝ → ℝ) → Prop) :
    Prop :=
  ∀ φ, AdmissibleProfile φ → ∃ C : ℝ, 0 < C ∧
    ∀ P f F N, MeasurableSet F → volume F < ∞ → Measurable N → estimate φ C P f F N

def DyadicIntervalType := Type
def LengthType := type_of% DyadicInterval.length
def LowerType := type_of% DyadicInterval.lower
def UpperType := type_of% DyadicInterval.upper
def CarrierType := type_of% DyadicInterval.carrier
def CenterType := type_of% DyadicInterval.center
def LeftType := type_of% DyadicInterval.left
def RightType := type_of% DyadicInterval.right
def DyadicIndexEquivType := type_of% dyadicIndexEquiv
def LineCoordType := type_of% lineCoord
def TileType := Type
abbrev TileValue : TileType := Tile
def FrequencyType := type_of% Tile.frequency
def TileLengthType := type_of% Tile.length
def BelowType := type_of% Tile.below
def IsTreeType := type_of% IsTree
def IsUpperTreeType := type_of% IsUpperTree
def AdmissibleProfileType := type_of% AdmissibleProfile
def PacketType := type_of% packet
def CoefficientType := type_of% coefficient
def ChiType := type_of% chi
def DensityIntegralType := type_of% densityIntegral
def DensityType := type_of% density
def TreeSizeType := type_of% treeSize
def SizeType := type_of% size
def PacketOutputType := type_of% packetOutput
def IntervalMaximalType := type_of% (@intervalMaximal)
def UniformProfileEstimateType := type_of% UniformProfileEstimate

def LineCoordMeasurePreserving : Prop := MeasurePreserving lineCoord

def CarrierPreimage : Prop :=
  ∀ I : DyadicInterval, lineCoord ⁻¹' I.carrier =
    Specs.AN06.Geometry.dyadicBoxValue
      ((Specs.AN06.Geometry.standardDyadicGridValue 1).cube (dyadicIndexEquiv I))

def CarrierVolume : Prop :=
  ∀ I : DyadicInterval, volume I.carrier = ENNReal.ofReal I.length

def LeftCarrier : Prop :=
  ∀ I : DyadicInterval, I.left.carrier = Ico I.lower I.center

def RightCarrier : Prop :=
  ∀ I : DyadicInterval, I.right.carrier = Ico I.center I.upper

def TileLengthProduct : Prop := ∀ P : Tile, P.time.length * P.frequency.length = 1

def SingletonUpperTree : Prop := ∀ P : Tile, IsUpperTree {P} P

def ChiIntegrable : Prop := ∀ I : DyadicInterval, Integrable (chi I) volume

def ChiIntegral : Prop := ∀ I : DyadicInterval, (∫ x, chi I x) = 2 / 9

def DensityLe : Prop :=
  ∀ (P : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ) {d : ℝ}, 0 ≤ d →
    (∀ R ∈ P, ∀ Q : Tile, R ≤ Q → densityIntegral F N Q ≤ d) → density P F N ≤ d

def LeDensity : Prop :=
  ∀ (P : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ) {R Q : Tile}, R ∈ P → R ≤ Q →
    densityIntegral F N Q ≤ density P F N

def SizeLe : Prop :=
  ∀ (P : Finset Tile) φ f {s : ℝ}, 0 ≤ s →
    (∀ U ⊆ P, ∀ Q : Tile, IsUpperTree U Q → treeSize φ f U Q ≤ s) → size P φ f ≤ s

def LeSize : Prop :=
  ∀ (P : Finset Tile) φ f {U : Finset Tile} {Q : Tile},
    U ⊆ P → IsUpperTree U Q → treeSize φ f U Q ≤ size P φ f

def DensityNonneg : Prop := ∀ P F N, 0 ≤ density P F N

def DensityEmpty : Prop := ∀ F N, density ∅ F N = 0

def SizeNonneg : Prop := ∀ P φ f, 0 ≤ size P φ f

def SizeEmpty : Prop := ∀ φ f, size ∅ φ f = 0

def CoefficientLeSize : Prop :=
  ∀ (P : Finset Tile) φ f {R : Tile}, R ∈ P →
    ‖coefficient φ f R‖ ≤ size P φ f * Real.sqrt R.length

def IntervalMaximalClosed : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (x : ℝ),
    intervalMaximal f x =
      ⨆ a : ℝ, ⨆ b : ℝ, ⨆ (_ : a < b), ⨆ (_ : x ∈ Icc a b),
        (∫⁻ y in Icc a b, ‖f y‖ₑ) / ENNReal.ofReal (b - a)

def IsOpenIntervalMaximalSuperlevel : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (t : ℝ≥0∞), IsOpen {x | t < intervalMaximal f x}

end

end Specs.FourierAN06.TimeFrequency

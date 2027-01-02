import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory LineDeriv
namespace IndexGeometry.GEO12.Vertical

/-- Orthonormal monomials e^{i₁} ∧ … ∧ e^{iₖ}, in strictly increasing order.
The empty subset indexes the scalar summand, also when r = 0. -/
abbrev Fiber (r : ℕ) := EuclideanSpace ℂ (Finset (Fin r))
abbrev Op (r : ℕ) := Fiber r →L[ℂ] Fiber r

variable {r : ℕ}

/-- Sign from commuting the leftmost factor past all smaller indices. -/
def sign (j : Fin r) (s : Finset (Fin r)) : ℂ :=
  (-1 : ℂ) ^ (s.filter (· < j)).card

def epsilon (j : Fin r) : Op r :=
  ∑ s : Finset (Fin r), if j ∈ s then 0 else
    (EuclideanSpace.proj s).smulRight (EuclideanSpace.single (insert j s) (sign j s))

def iota (j : Fin r) : Op r :=
  ∑ s : Finset (Fin r), if j ∈ s then
    (EuclideanSpace.proj s).smulRight (EuclideanSpace.single (s.erase j) (sign j s))
    else 0

def grading (r : ℕ) : Op r :=
  ∑ s : Finset (Fin r),
    (EuclideanSpace.proj s).smulRight (EuclideanSpace.single s ((-1 : ℂ) ^ s.card))

def c (j : Fin r) : Op r := epsilon j - iota j
def cHat (j : Fin r) : Op r := epsilon j + iota j

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def metricDual (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : V ≃ₗᵢ⋆[ℝ] StrongDual ℝ V :=
  letI := FiniteDimensional.complete ℝ V
  InnerProductSpace.toDual ℝ V

variable (e : OrthonormalBasis (Fin r) ℝ V)

/-- η denotes the vector corresponding to the cotangent input by metricDual. -/
def bott (v η : V) : Op r :=
  Complex.I • (∑ j, (e.repr η j : ℂ) • c j) + ∑ j, (e.repr v j : ℂ) • cHat j

def z (v η : V) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 fun j => (e.repr v j : ℂ) - Complex.I * (e.repr η j : ℂ)

def coordinate (j : Fin r) : V →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp e.repr.toContinuousLinearEquiv.toContinuousLinearMap

def position (j : Fin r) (f : SchwartzMap V (Fiber r)) : SchwartzMap V (Fiber r) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ).flip
    (g := ⇑(coordinate e j)) (by fun_prop) f

def oscillator (f : SchwartzMap V (Fiber r)) : SchwartzMap V (Fiber r) :=
  ∑ j, (SchwartzMap.postcompCLM (c j) (∂_{e j} f) +
    SchwartzMap.postcompCLM (cHat j) (position e j f))

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

abbrev Hilbert (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (r : ℕ) :=
  Lp (Fiber r) 2 (volume : Measure V)

def coreGraph : Set (Hilbert V r × Hilbert V r) :=
  Set.range fun f : SchwartzMap V (Fiber r) => (f.toLp 2 volume, (oscillator e f).toLp 2 volume)

def Bosc : Set (Hilbert V r × Hilbert V r) := closure (coreGraph e)

end IndexGeometry.GEO12.Vertical

namespace Specs.IndexGeometry.GEO12.Vertical
open _root_.IndexGeometry.GEO12.Vertical

def FiberType := ℕ → Type
def FiberValue : FiberType := @Fiber

def metricDualType := (V : Type) → [NormedAddCommGroup V] → [InnerProductSpace ℝ V] →
  [FiniteDimensional ℝ V] → V ≃ₗᵢ⋆[ℝ] StrongDual ℝ V
def metricDualValue : metricDualType := @metricDual

def epsilonType := {r : ℕ} → Fin r → Op r
def epsilonValue : epsilonType := @epsilon

def iotaType := {r : ℕ} → Fin r → Op r
def iotaValue : iotaType := @iota

def gradingType := (r : ℕ) → Op r
def gradingValue : gradingType := @grading

def cType := {r : ℕ} → Fin r → Op r
def cValue : cType := @c

def cHatType := {r : ℕ} → Fin r → Op r
def cHatValue : cHatType := @cHat

def bottType := {r : ℕ} → {V : Type} → [NormedAddCommGroup V] → [InnerProductSpace ℝ V] →
  OrthonormalBasis (Fin r) ℝ V → V → V → Op r
def bottValue : bottType := @bott

def zType := {r : ℕ} → {V : Type} → [NormedAddCommGroup V] → [InnerProductSpace ℝ V] →
  OrthonormalBasis (Fin r) ℝ V → V → V → EuclideanSpace ℂ (Fin r)
def zValue : zType := @z

def oscillatorType := {r : ℕ} → {V : Type} → [NormedAddCommGroup V] → [InnerProductSpace ℝ V] →
  OrthonormalBasis (Fin r) ℝ V → SchwartzMap V (Fiber r) → SchwartzMap V (Fiber r)
def oscillatorValue : oscillatorType := @oscillator

def coreGraphType := {r : ℕ} → {V : Type} → [NormedAddCommGroup V] → [InnerProductSpace ℝ V] →
  OrthonormalBasis (Fin r) ℝ V →
  [FiniteDimensional ℝ V] → [MeasurableSpace V] → [BorelSpace V] → Set (Hilbert V r × Hilbert V r)
def coreGraphValue : coreGraphType := @coreGraph

def BoscType := {r : ℕ} → {V : Type} → [NormedAddCommGroup V] → [InnerProductSpace ℝ V] →
  OrthonormalBasis (Fin r) ℝ V →
  [FiniteDimensional ℝ V] → [MeasurableSpace V] → [BorelSpace V] → Set (Hilbert V r × Hilbert V r)
def BoscValue : BoscType := @Bosc

end Specs.IndexGeometry.GEO12.Vertical

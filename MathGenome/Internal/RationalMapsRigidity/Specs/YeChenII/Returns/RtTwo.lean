import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ratdefs

noncomputable section

open Filter Set
open scoped Topology

namespace YeChenII.RtTwoSpec

open DiskSpec (S finiteChart sphereFinite sphereInfty)
open DegreeDefsSpec (criticalSet)
open LimitSpec (FreeUltrafilter freeFilter ordinaryFilter jointFilter
  TendstoLocallyUniformlyOn)
open RatdefsSpec (Rat)

/-- The rational map expressed in the chosen affine coordinate. In a successive
limit this entire datum is indexed only by the outer index. -/
structure AffineReturnMap where
  degree : ℕ
  degree_ge_two : 2 ≤ degree
  map : Rat degree
  finiteCriticalPoint : ℂ
  infinity_critical : sphereInfty ∈ criticalSet univ map.val
  finite_critical : sphereFinite finiteCriticalPoint ∈ criticalSet univ map.val

abbrev AffineReturnMap_type := Type

abbrev AffineReturnMap_value : AffineReturnMap_type := AffineReturnMap

abbrev fixedReturnFilter_type := Option FreeUltrafilter → Filter ℕ

/-- The one-index limit, used both for inner and joint assertions in the fixed-map
case. The ordinary limit is selected by `none`. -/
def fixedReturnFilter : fixedReturnFilter_type
  | none => ordinaryFilter
  | some u => freeFilter u

abbrev FixedReturnSetup_type := AffineReturnMap → Option FreeUltrafilter → (ℕ → ℕ) → Prop

/-- A single map in its chosen coordinate, with the long return time diverging. -/
def FixedReturnSetup : FixedReturnSetup_type := fun _ u h =>
  Tendsto h (fixedReturnFilter u) atTop

abbrev successiveReturnFilter_type := FreeUltrafilter → FreeUltrafilter → Filter (ℕ × ℕ)

/-- The indices are ordered as (outer, inner). -/
def successiveReturnFilter : successiveReturnFilter_type := fun outer inner =>
  jointFilter (freeFilter outer) (freeFilter inner)

abbrev SuccessiveReturnSetup_type :=
  (ℕ → AffineReturnMap) → FreeUltrafilter → FreeUltrafilter → (ℕ → ℕ → ℕ) → Prop

/-- Uniform degree and finite-critical-point bounds, with divergence of the long
return time in the inner limit for outer-eventually many indices. -/
def SuccessiveReturnSetup : SuccessiveReturnSetup_type := fun f outer inner h =>
  (∃ D : ℕ, ∃ C : ℝ, ∀ l, (f l).degree ≤ D ∧ ‖(f l).finiteCriticalPoint‖ ≤ C) ∧
    ∀ᶠ l in freeFilter outer, Tendsto (h l) (freeFilter inner) atTop

abbrev ReturnTimes_type := ℕ → ℕ → Prop

/-- The long and short times, respectively. -/
def ReturnTimes : ReturnTimes_type := fun h k => 0 < k ∧ k < h

abbrev returnGCD_type := ℕ → ℕ → ℕ

def returnGCD : returnGCD_type := Nat.gcd

abbrev returnDenominator_type := ℕ → ℕ → ℕ

def returnDenominator : returnDenominator_type := fun h k => h / returnGCD h k

abbrev returnNumerator_type := ℕ → ℕ → ℕ

def returnNumerator : returnNumerator_type := fun h k => k / returnGCD h k

abbrev returnStep_type := (S → S) → ℕ → ℂ → ℂ

/-- The finite-coordinate displacement `f^k(p) - p`. The total
representative has value zero when the image is infinity. -/
def returnStep : returnStep_type := fun f k p =>
  OnePoint.elim ((f^[k]) (sphereFinite p)) 0 (fun z => z - p)

abbrev returnChart_type := ℂ → ℂ → ℂ → S

/-- The affine similarity with center `p` and scale `s`, as a chart into the sphere. -/
def returnChart : returnChart_type := fun p s u => sphereFinite (p + s * u)

abbrev normalizedReturnDomain_type := (S → S) → ℕ → ℂ → ℂ → Set ℂ

/-- The domain of the affine conjugate consists of inputs whose iterate lands
in the finite chart, with a nonzero chart scale. -/
def normalizedReturnDomain : normalizedReturnDomain_type := fun f a p s =>
  {u | s ≠ 0 ∧ (f^[a]) (returnChart p s u) ∈ finiteChart.source}

abbrev normalizedReturn_type := (S → S) → ℕ → ℂ → ℂ → ℂ → ℂ

/-- The representative of `A⁻¹ ∘ f^a ∘ A` on `normalizedReturnDomain`. -/
def normalizedReturn : normalizedReturn_type := fun f a p s u =>
  (finiteChart ((f^[a]) (returnChart p s u)) - p) / s

abbrev TwoReturnConvergence_type := ∀ {ι : Type*}, Filter ι →
  (ι → S → S) → (ι → ℕ) → (ι → ℕ) → (ι → ℂ) → Prop

/-- In the exact displacement chart, the long iterate tends to the identity
and the short iterate tends to unit translation on plane compacta. -/
def TwoReturnConvergence : TwoReturnConvergence_type := fun l f h k p =>
  let d i := returnStep (f i) (k i) (p i)
  TendstoLocallyUniformlyOn l dist
    (fun i => normalizedReturnDomain (f i) (h i) (p i) (d i))
    (fun i => normalizedReturn (f i) (h i) (p i) (d i)) univ id ∧
  TendstoLocallyUniformlyOn l dist
    (fun i => normalizedReturnDomain (f i) (k i) (p i) (d i))
    (fun i => normalizedReturn (f i) (k i) (p i) (d i)) univ (fun u => u + 1)

abbrev EarlierReturnDisplacement_type := (S → S) → ℕ → ℕ → ℂ → Prop

/-- The Euclidean lower bound at the center for every proper positive time.
The finite image in the affine coordinate witnesses the displacement. -/
def EarlierReturnDisplacement : EarlierReturnDisplacement_type := fun f h k p =>
  ∀ a : ℕ, 0 < a → a < h → ∃ z : ℂ, (f^[a]) (sphereFinite p) = sphereFinite z ∧
    ‖z - p‖ ≥ ‖returnStep f k p‖ / 2

abbrev carryQuotient_type := ℕ → ℕ → ℤ → ℤ

/-- The floor quotient for every integer `j`, using Euclidean division by
the positive long time. -/
def carryQuotient : carryQuotient_type := fun h k j => j * (k : ℤ) / (h : ℤ)

abbrev carryRemainder_type := ℕ → ℕ → ℤ → ℤ

def carryRemainder : carryRemainder_type := fun h k j =>
  j * (k : ℤ) - carryQuotient h k j * (h : ℤ)

abbrev carryIncrement_type := ℕ → ℕ → ℤ → ℤ

def carryIncrement : carryIncrement_type := fun h k j =>
  carryQuotient h k (j + 1) - carryQuotient h k j

end YeChenII.RtTwoSpec

import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Semicontinuity.Defs

noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff
namespace FourVolumes.AN05

/-- Only values on the indicated set matter. -/
def IsUpperSemicontinuousPotential {X : Type} [TopologicalSpace X]
    (D : Set X) (u : X → EReal) : Prop :=
  UpperSemicontinuousOn u D ∧ ∀ z ∈ D, u z ≠ ⊤

/-- For an upper semicontinuous potential on the circle, the supremum
is finite or bottom. In the latter case its real projection is 0,
still an upper bound, and the integral of the deficit is infinite. -/
def extendedCircleMean (u : ℂ → EReal) (a : ℂ) (r : ℝ) : EReal :=
  let I := Set.Ico (0 : ℝ) (2 * Real.pi)
  let b := fun t => u (circleMap a r t)
  let M := (sSup (b '' I)).toReal
  (M : EReal) - (( (∫⁻ t in I, ((M : EReal) - b t).toENNReal) /
    ENNReal.ofReal (2 * Real.pi) : ℝ≥0∞) : EReal)

def IsSubharmonicOn (D : Set ℂ) (u : ℂ → EReal) : Prop :=
  IsOpen D ∧ IsUpperSemicontinuousPotential D u ∧
    ∀ a ∈ D, ∀ r : ℝ, 0 < r → Metric.closedBall a r ⊆ D →
      u a ≤ extendedCircleMean u a r

variable {n : ℕ}

/-- Open sets may have several components, as in C04 regularization. -/
def IsPlurisubharmonicOn (D : Set (Cn n)) (u : Cn n → EReal) : Prop :=
  IsOpen D ∧ IsUpperSemicontinuousPotential D u ∧
    ∀ a v : Cn n, v ≠ 0 →
      let L := fun t : ℂ => a + t • v
      ∀ t ∈ L ⁻¹' D, IsSubharmonicOn (connectedComponentIn (L ⁻¹' D) t) (u ∘ L)

def IsStrictlyPlurisubharmonicOn (D : Set (Cn n)) (u : Cn n → EReal) : Prop :=
  IsPlurisubharmonicOn D u ∧ ∀ z ∈ D,
    ∃ U : Set (Cn n), z ∈ U ∧ IsOpen U ∧ U ⊆ D ∧ ∃ η : ℝ, 0 < η ∧
      IsPlurisubharmonicOn U (fun w => u w - ((η * euclideanLength w ^ 2 : ℝ) : EReal))

def IsExhaustionOn (D : Set (Cn n)) (u : Cn n → ℝ) : Prop :=
  ∀ c : ℝ, ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ D ∧ {z ∈ D | u z < c} ⊆ K

def IsContinuousPSHExhaustion (D : Set (Cn n)) (u : Cn n → ℝ) : Prop :=
  ContinuousOn u D ∧ IsPlurisubharmonicOn D (fun z => (u z : EReal)) ∧ IsExhaustionOn D u

def IsPseudoconvex (D : Set (Cn n)) : Prop :=
  ∃ u : Cn n → ℝ, IsContinuousPSHExhaustion D u

def IsRadialMollifier (ρ : Cn n → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ (∀ z, 0 ≤ ρ z) ∧
    (∀ z w, euclideanLength z = euclideanLength w → ρ z = ρ w) ∧
    Function.support ρ ⊆ euclideanBall 0 1 ∧
    (∫ z, ρ z ∂lebesgueVolume n) = 1

def rescaledMollifier (ρ : Cn n → ℝ) (ε : ℝ) (y : Cn n) : ℝ :=
  (ε ^ (2 * n))⁻¹ * ρ (ε⁻¹ • y)

/-- A strict distance margin, also valid when the complement is empty. -/
def smoothingRegion (D : Set (Cn n)) (ε : ℝ) : Set (Cn n) :=
  {z | ∃ r : ℝ, ε < r ∧ euclideanBall z r ⊆ D}

namespace Expected
def IsUpperSemicontinuousPotentialType :=
  {X : Type} → [TopologicalSpace X] → Set X → (X → EReal) → Prop
def extendedCircleMeanType := (ℂ → EReal) → ℂ → ℝ → EReal
def IsSubharmonicOnType := Set ℂ → (ℂ → EReal) → Prop
def pshType := {n : ℕ} → Set (Cn n) → (Cn n → EReal) → Prop
def exhaustionType := {n : ℕ} → Set (Cn n) → (Cn n → ℝ) → Prop
def IsPseudoconvexType := {n : ℕ} → Set (Cn n) → Prop
def IsRadialMollifierType := {n : ℕ} → (Cn n → ℝ) → Prop
def rescaledMollifierType := {n : ℕ} → (Cn n → ℝ) → ℝ → Cn n → ℝ
def smoothingRegionType := {n : ℕ} → Set (Cn n) → ℝ → Set (Cn n)
end Expected
end FourVolumes.AN05

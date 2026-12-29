import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Coordinates
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section
namespace FourVolumes.AN05

abbrev Polyradius (n : ℕ) := {r : Fin n → ℝ // ∀ j, 0 < r j}
abbrev MultiIndex (n : ℕ) := Fin n → ℕ

variable {n m : ℕ}

def polydisc (a : Cn n) (r : Polyradius n) : Set (Cn n) :=
  {z | ∀ j, ‖z j - a j‖ < r.val j}

def closedPolydisc (a : Cn n) (r : Polyradius n) : Set (Cn n) :=
  {z | ∀ j, ‖z j - a j‖ ≤ r.val j}

def distinguishedBoundary (a : Cn n) (r : Polyradius n) : Set (Cn n) :=
  {z | ∀ j, ‖z j - a j‖ = r.val j}

def multiPow (z : Cn n) (α : MultiIndex n) : ℂ := ∏ j, z j ^ α j

def radiusPow (r : Polyradius n) (α : MultiIndex n) : ℝ := ∏ j, r.val j ^ α j

def multiFactorial (α : MultiIndex n) : ℕ := ∏ j, (α j).factorial

/-- The radial majorant is the sum of the termwise sup norms on the smaller
closed polydisc, since every monomial attains its bound on the product of circles. -/
def NormallyConvergent (c : MultiIndex n → ℂ) (r : Polyradius n) : Prop :=
  ∀ s : Polyradius n, (∀ j, s.val j < r.val j) →
    Summable (fun α => ‖c α‖ * radiusPow s α)

def HasPolydiscSeries (f : Cn n → ℂ) (c : MultiIndex n → ℂ)
    (a : Cn n) (r : Polyradius n) : Prop :=
  NormallyConvergent c r ∧ ∀ z ∈ polydisc a r,
    HasSum (fun α => c α * multiPow (z - a) α) (f z)

def HolomorphicOn (f : Cn n → ℂ) (U : Set (Cn n)) : Prop :=
  ∀ a ∈ U, ∃ r : Polyradius n, polydisc a r ⊆ U ∧
    ∃ c : MultiIndex n → ℂ, HasPolydiscSeries f c a r

def HolomorphicMapOn (F : Cn n → Cn m) (U : Set (Cn n)) : Prop :=
  IsOpen U ∧ ∀ j, HolomorphicOn (fun z => F z j) U

def SeparatelyHolomorphicOn (f : Cn n → ℂ) (U : Set (Cn n)) : Prop :=
  IsOpen U ∧ ∀ a ∈ U, ∀ j : Fin n,
    DifferentiableAt ℂ (fun w => f (Function.update a j w)) (a j)

def coordinateDeriv (j : Fin n) (f : Cn n → ℂ) (a : Cn n) : ℂ :=
  deriv (fun w => f (Function.update a j w)) (a j)

/-- Differentiate in increasing coordinate order, repeating each index α j times. -/
def mixedDeriv (α : MultiIndex n) (f : Cn n → ℂ) : Cn n → ℂ :=
  (List.finRange n).foldl (fun g j => (coordinateDeriv j)^[α j] g) f

def TendstoCompactOpenOn {ι : Type} (F : ι → Cn n → ℂ) (f : Cn n → ℂ)
    (p : Filter ι) (U : Set (Cn n)) : Prop :=
  ∀ K : Set U, IsCompact K → TendstoUniformlyOn
    (fun i (x : U) => F i x.val) (fun x : U => f x.val) p K

/-- Equations around every ambient point encode relative closedness in U. -/
def IsAnalyticSubset (U Z : Set (Cn n)) : Prop :=
  IsOpen U ∧ Z ⊆ U ∧ ∀ a ∈ U, ∃ V : Set (Cn n), IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
    ∃ k : ℕ, ∃ g : Fin k → Cn n → ℂ, (∀ i, HolomorphicOn (g i) V) ∧
      ∀ z ∈ V, (z ∈ Z ↔ ∀ i, g i z = 0)

namespace Expected
def PolyradiusType := ℕ → Type
def MultiIndexType := ℕ → Type
def polydiscType := {n : ℕ} → Cn n → Polyradius n → Set (Cn n)
def multiPowType := {n : ℕ} → Cn n → MultiIndex n → ℂ
def radiusPowType := {n : ℕ} → Polyradius n → MultiIndex n → ℝ
def multiFactorialType := {n : ℕ} → MultiIndex n → ℕ
def NormallyConvergentType := {n : ℕ} → (MultiIndex n → ℂ) → Polyradius n → Prop
def HasPolydiscSeriesType := {n : ℕ} → (Cn n → ℂ) → (MultiIndex n → ℂ) →
  Cn n → Polyradius n → Prop
def HolomorphicOnType := {n : ℕ} → (Cn n → ℂ) → Set (Cn n) → Prop
def HolomorphicMapOnType := {n m : ℕ} → (Cn n → Cn m) → Set (Cn n) → Prop
def coordinateDerivType := {n : ℕ} → Fin n → (Cn n → ℂ) → Cn n → ℂ
def mixedDerivType := {n : ℕ} → MultiIndex n → (Cn n → ℂ) → Cn n → ℂ
def TendstoCompactOpenOnType := {n : ℕ} → {ι : Type} → (ι → Cn n → ℂ) →
  (Cn n → ℂ) → Filter ι → Set (Cn n) → Prop
def IsAnalyticSubsetType := {n : ℕ} → Set (Cn n) → Set (Cn n) → Prop
end Expected
end FourVolumes.AN05

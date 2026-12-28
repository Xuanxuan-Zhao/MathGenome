import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory TopologicalSpace Filter VariationalNotes.Sobolev
open scoped Topology
namespace FourVolumeAnalysis.AN17.DefectMeasures.Spec

def CriticalExponentType := ℕ → ℝ
def criticalExponent (d : ℕ) : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 2)

def AdmissibleType := ℕ → ℝ → Prop
def Admissible (d : ℕ) (S : ℝ) : Prop :=
  3 ≤ d ∧ 0 < S ∧
  ∀ v : H1 (⊤ : Opens (Domain d)) 1,
    MemLp (value ⊤ 1 Exponent.two v) (ENNReal.ofReal (criticalExponent d)) volume ∧
    S * (eLpNorm (value ⊤ 1 Exponent.two v)
      (ENNReal.ofReal (criticalExponent d)) volume).toReal ^ 2 ≤
      ‖gradient ⊤ 1 Exponent.two v‖ ^ 2

def DensityType := {d : ℕ} → (Ω : Opens (Domain d)) → H1 Ω 1 → Measure (Domain d)

/-- Integrating over Ω gives the ambient measure with density extended
by zero. For zero trace the gradient field extends by zero as well. -/
def gradientDensity {d : ℕ} (Ω : Opens (Domain d)) (v : H1 Ω 1) : Measure (Domain d) :=
  (domainMeasure Ω).withDensity fun x => ENNReal.ofReal (‖gradient Ω 1 Exponent.two v x‖ ^ 2)

def criticalDensity {d : ℕ} (Ω : Opens (Domain d)) (v : H1 Ω 1) : Measure (Domain d) :=
  (domainMeasure Ω).withDensity fun x =>
    ENNReal.ofReal (‖value Ω 1 Exponent.two v x‖ ^ criticalExponent d)

def WeakStarType := {d : ℕ} → (ℕ → Measure (Domain d)) → Measure (Domain d) → Prop

/-- Test formulation for finite measures. -/
def WeakStar {d : ℕ} (m : ℕ → Measure (Domain d)) (μ : Measure (Domain d)) : Prop :=
  ∀ f : Domain d → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun j => ∫ x, f x ∂m j) atTop (𝓝 (∫ x, f x ∂μ))

def DefectPairType := {d : ℕ} → (Ω : Opens (Domain d)) → (ℕ → H1Zero Ω 1) →
  H1Zero Ω 1 → Measure (Domain d) → Measure (Domain d) → Prop

/-- Applied to the already selected sequence. No boundedness restriction
on Ω is needed to state the limits for compactly supported sequences. -/
def DefectPair {d : ℕ} (Ω : Opens (Domain d)) (u : ℕ → H1Zero Ω 1)
    (v : H1Zero Ω 1) (μ ν : Measure (Domain d)) : Prop :=
  3 ≤ d ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
  μ (closure (Ω : Set (Domain d)))ᶜ = 0 ∧ ν (closure (Ω : Set (Domain d)))ᶜ = 0 ∧
  WeakStar (fun j => gradientDensity Ω (u j).val) (gradientDensity Ω v.val + μ) ∧
  WeakStar (fun j => criticalDensity Ω (u j).val) (criticalDensity Ω v.val + ν)

def ContinuousTests : Prop :=
  ∀ {d : ℕ} {K : Set (Domain d)} {m : ℕ → Measure (Domain d)} {μ : Measure (Domain d)},
    IsCompact K → (∀ j, m j Kᶜ = 0) → μ Kᶜ = 0 →
    (WeakStar m μ ↔ ∀ f : Domain d → ℝ, Continuous f →
      Tendsto (fun j => ∫ x, f x ∂m j) atTop (𝓝 (∫ x, f x ∂μ)))

end FourVolumeAnalysis.AN17.DefectMeasures.Spec

import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelRecovery

open Filter MeasureTheory
open scoped Topology ENNReal
open ShiftLimits.ProcessSpec (marginal)

namespace ArithmeticShiftLaws.ApproxRuleSpec

open ShiftLawSpec
open ExtractSpec (TightLaws)

universe u v

/-- Component zero is the target, and component `j + 1` is approximant `j`.
All components of this law use the same prefix draw. -/
noncomputable abbrev jointLaws {E : Type u} [MeasurableSpace E]
    (N : ℕ → ℕ+) (d : ℕ → E) (rows : ℕ → ℕ → ℕ → E) (k : ℕ) :=
  jointEmpiricalLaw d (rows k) (N k)

def targetPath {E : Type u} (x : Path (ℕ → E)) : Path E := fun h => x h 0

def approximantPath {E : Type u} (x : Path (ℕ → E)) : Path (ℕ → E) :=
  fun h j => x h (j + 1)

/-- Tightness of every component, and the one-site error condition in the
order approximant index after cutoff index. -/
def Approximation {E : Type u} [MetricSpace E] [MeasurableSpace E]
    (N : ℕ → ℕ+) (d : ℕ → E) (rows : ℕ → ℕ → ℕ → E) : Prop :=
  (∀ i, TightLaws (fun k => marginal 0 (ordinaryEmpiricalLaw (d i) (rows k i) (N k)))) ∧
  (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ j in atTop, ∀ᶠ k in atTop,
      (jointLaws N d rows k : Measure (Path (ℕ → E)))
        {x | ε < dist (x 0 (j + 1)) (x 0 0)} ≤ δ)

/-- Along any prescribed weak convergence sequence of the target, there is
a further common extraction and a single Borel recovery map for all sites. -/
def JointRecovery : Prop :=
  ∀ {E : Type u} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E],
    (∃ C : ℝ, ∀ x y : E, dist x y ≤ C) →
    ∀ (N : ℕ → ℕ+) (d : ℕ → E) (rows : ℕ → ℕ → ℕ → E),
    Tendsto (fun k => (N k : ℕ)) atTop atTop → Approximation N d rows →
    ∀ (μ : ProcessLaw E) (φ : ℕ → ℕ), StrictMono φ →
    Tendsto (fun k => ordinaryEmpiricalLaw (d 0) (rows (φ k) 0) (N (φ k))) atTop (𝓝 μ) →
    ∃ (ψ : ℕ → ℕ) (ν : ProcessLaw (ℕ → E)) (b : (ℕ → E) → E),
      StrictMono ψ ∧ Tendsto (jointLaws N d rows ∘ φ ∘ ψ) atTop (𝓝 ν) ∧
      ν.map targetPath = μ ∧ Measurable b ∧
      (∀ᵐ x ∂(ν : Measure (Path (ℕ → E))), ∀ h : ℤ, x h 0 = b (approximantPath x h))

/-- Joint conditional product for all finite prefixes of the approximants
implies conditional product for every target limit. -/
def ConditionalProduct : Prop :=
  ∀ {E : Type u} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E],
    (∃ C : ℝ, ∀ x y : E, dist x y ≤ C) →
    ∀ (N : ℕ → ℕ+) (d : ℕ → E) (rows : ℕ → ℕ → ℕ → E),
    Tendsto (fun k => (N k : ℕ)) atTop atTop → Approximation N d rows →
    (∀ n (νn : ProcessLaw (Fin n → E)),
      IsOrdinaryShiftLimit (fun i : Fin n => d (i.val + 1))
        (fun k m (i : Fin n) => rows k (i.val + 1) m) N νn →
      ConditionalLawSpec.hasConditionalProductValue.{u,v} νn) →
    ∀ μ : ProcessLaw E, IsOrdinaryShiftLimit (d 0) (fun k => rows k 0) N μ →
      ConditionalLawSpec.hasConditionalProductValue.{u,u} μ

end ArithmeticShiftLaws.ApproxRuleSpec

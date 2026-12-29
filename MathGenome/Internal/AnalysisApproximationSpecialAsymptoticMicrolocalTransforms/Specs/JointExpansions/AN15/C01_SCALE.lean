import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field

open Filter
open scoped Topology ENNReal

namespace JointExpansions.AN15.ScaleSpec
noncomputable section
universe u v

def reciprocalFilter : Prop :=
  map (fun x : ℝ => x⁻¹) atTop = 𝓝[>] (0 : ℝ)

/-- Only the germ on the positive side matters, even for positivity. -/
def PositiveComparison (ρ : ℝ → ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < ρ h

def PositiveComparisonType := (ℝ → ℝ) → Prop

/-- The empty supremum is zero and unbounded families have supremum infinity. -/
def uniformNorm {P : Type u} {E : Type v} [NormedAddCommGroup E] (f : P → E) : ℝ≥0∞ :=
  ⨆ p, ENNReal.ofReal ‖f p‖

def uniformNormType :=
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E], (P → E) → ℝ≥0∞

def UniformBigO {P : Type u} {E : Type v} [NormedAddCommGroup E]
    (F : ℝ → P → E) (ρ : ℝ → ℝ) : Prop :=
  PositiveComparison ρ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), uniformNorm (F h) ≤ ENNReal.ofReal (C * ρ h)

def UniformBigOType :=
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E], (ℝ → P → E) → (ℝ → ℝ) → Prop

def UniformLittleO {P : Type u} {E : Type v} [NormedAddCommGroup E]
    (F : ℝ → P → E) (ρ : ℝ → ℝ) : Prop :=
  PositiveComparison ρ ∧
    Tendsto (fun h => uniformNorm (F h) / ENNReal.ofReal (ρ h)) (𝓝[>] (0 : ℝ)) (𝓝 0)

def UniformLittleOType := UniformBigOType.{u,v}

/-- The singleton parameter specialization of little-o. -/
def IsScale (ρ : ℕ → ℝ → ℝ) : Prop :=
  ∀ j : ℕ, UniformLittleO (fun h (_ : Unit) => ρ (j + 1) h) (ρ j)

def IsScaleType := (ℕ → ℝ → ℝ) → Prop

def HasExpansion {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → P → E) (a : ℕ → P → E) (ρ : ℕ → ℝ → ℝ) : Prop :=
  IsScale ρ ∧ (∀ j, uniformNorm (a j) < ⊤) ∧
    ∀ N : ℕ, UniformLittleO
      (fun h p => F h p - ∑ j ∈ Finset.range (N + 1), ρ j h • a j p) (ρ N)

def HasExpansionType :=
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E],
    (ℝ → P → E) → (ℕ → P → E) → (ℕ → ℝ → ℝ) → Prop

def ScalarEquivalent {K : Type u} [NormedField K] (F G : ℝ → K) : Prop :=
  (∀ᶠ h in 𝓝[>] (0 : ℝ), G h ≠ 0) ∧
    Tendsto (fun h => F h / G h) (𝓝[>] (0 : ℝ)) (𝓝 1)

def ScalarEquivalentType :=
  ∀ {K : Type u} [NormedField K], (ℝ → K) → (ℝ → K) → Prop

end
end JointExpansions.AN15.ScaleSpec

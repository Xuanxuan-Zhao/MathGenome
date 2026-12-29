import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.TestApproximation

noncomputable section
open MeasureTheory
open scoped ENNReal ContDiff CompactlySupported
namespace A056.RadonRepresentation

variable {d : ℕ} (Ω : Set (E d)) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  (k : WithTop ℕ∞)

/-- Compact support in the open domain. Regularity is expressed by an ambient
extension, which may always be taken to be the zero extension. -/
def tests : Submodule ℝ C_c(↥Ω, V) where
  carrier := {f | ∃ g : E d → V, ContDiff ℝ k g ∧ ∀ x : Ω, g x = f x}
  zero_mem' := ⟨0, contDiff_const, fun _ => rfl⟩
  add_mem' := by
    intro f h hf hh
    obtain ⟨g,hg,eg⟩ := hf
    obtain ⟨j,hj,ej⟩ := hh
    exact ⟨g+j,hg.add hj,fun x => congrArg₂ (· + ·) (eg x) (ej x)⟩
  smul_mem' := by
    intro a f hf
    obtain ⟨g,hg,eg⟩ := hf
    exact ⟨a • g,hg.const_smul a,fun x => congrArg (a • ·) (eg x)⟩

variable {Ω V k} [FiniteDimensional ℝ V]
abbrev Dual (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

def LocalBound (L : tests Ω V k →ₗ[ℝ] ℝ) : Prop :=
  ∀ U : RCOpen ↥Ω, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : tests Ω V k, tsupport f.val ⊆ U.val →
    ∀ r : ℝ, 0 ≤ r → (∀ x, ‖f.val x‖ ≤ r) → |L f| ≤ C * r

def Represents (L : tests Ω V k →ₗ[ℝ] ℝ) (μ : LocalVectorMeasure ↥Ω (Dual V)) : Prop :=
  IsRadon μ.variation ∧ ∃ σ : Ω → Dual V, @Measurable _ _ _ (borel _) σ ∧
    (∀ᵐ x ∂μ.variation, ‖σ x‖ = 1) ∧
    (∀ U, μ.val U = (μ.variation.restrict U.val).withDensityᵥ σ) ∧
    ∀ f : tests Ω V k, L f = ∫ x, σ x (f.val x) ∂μ.variation

def unitSup (L : tests Ω V k →ₗ[ℝ] ℝ) (s : Set ↥Ω) : ℝ≥0∞ :=
  ⨆ f : tests Ω V k, ⨆ (_ : tsupport f.val ⊆ s),
    ⨆ (_ : ∀ x, ‖f.val x‖ ≤ 1), ENNReal.ofReal (L f)

def Spec : Prop :=
  ∀ {d : ℕ} {Ω : Set (E d)}, IsOpen Ω →
  ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {k : WithTop ℕ∞}, k ≤ (∞ : WithTop ℕ∞) → ∀ L : tests Ω V k →ₗ[ℝ] ℝ,
    (LocalBound L ↔ ∃! μ, Represents L μ) ∧
    ∀ μ, Represents L μ → LocalBound L ∧ ∀ s : Set ↥Ω, IsOpen s → μ.variation s = unitSup L s

end A056.RadonRepresentation

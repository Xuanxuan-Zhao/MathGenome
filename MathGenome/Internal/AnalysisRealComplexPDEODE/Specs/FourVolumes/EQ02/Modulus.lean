import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACCurves
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set Filter MeasureTheory
open scoped Topology

noncomputable section
namespace FourVolumes.EQ02
universe u

/-- D01-02. Only the restriction to the nonnegative axis matters. -/
def OsgoodModulus (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ ω 0 = 0 ∧
  (∀ r : ℝ, 0 < r → 0 < ω r) ∧
  ∀ b : ℝ, 0 < b → Tendsto (fun c => ∫ r in c..b, 1 / ω r) (𝓝[>] 0) atTop

def NonnegLocallyIntegrableOn (I : Set ℝ) (k : ℝ → ℝ) : Prop :=
  LocallyIntegrableOn k I volume ∧ ∀ᵐ t ∂volume.restrict I, 0 ≤ k t

/-- A single exceptional set of times covers the whole product of state sets. -/
def AEStateModulusBound {E : Type u} [NormedAddCommGroup E]
    (I : Set ℝ) (B : Set E) (f : ℝ → E → E) (k ω : ℝ → ℝ) : Prop :=
  AEForAllStates I (B ×ˢ B) fun t p =>
    ‖f t p.1 - f t p.2‖ ≤ k t * ω ‖p.1 - p.2‖

/-- Local field hypothesis for ACSolution. Use univ for unrestricted time.
The coefficient can vary between neighborhoods. -/
def LocalOsgoodBound {E : Type u} [NormedAddCommGroup E]
    (T : Set ℝ) (U : Set (ℝ × E)) (f : ℝ → E → E) (ω : ℝ → ℝ) : Prop :=
  ∀ z ∈ U, z.1 ∈ T ∧
    ∃ A ∈ 𝓝[T] z.1, ∃ B ∈ 𝓝 z.2, A ⊆ T ∧ A ×ˢ B ⊆ U ∧
      ∃ k, NonnegLocallyIntegrableOn A k ∧ AEStateModulusBound A B f k ω

/-- D01-07 allows a region whose state slices depend on time. -/
def PointwiseStateModulusBound {E : Type u} [NormedAddCommGroup E]
    (s T : ℝ) (U : Set (ℝ × E)) (f : ℝ → E → E) (ω : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc s T, ∀ x y, (t, x) ∈ U → (t, y) ∈ U →
    ‖f t x - f t y‖ ≤ ω t ‖x - y‖

/-- The derivative is taken within the interval, without requiring continuity of
the derivative. Keep δ explicit for use as the initial and residual tolerance. -/
def StrictErrorBarrier (s T : ℝ) (ω : ℝ → ℝ → ℝ) (ε δ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  0 < δ ∧ ∀ t ∈ Icc s T, δ < ρ t ∧ ρ t < ε ∧
    ∃ v, HasDerivWithinAt ρ v (Icc s T) t ∧ δ + ω t (ρ t) < v

def HasErrorBarriers (s T : ℝ) (ω : ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ δ ρ, StrictErrorBarrier s T ω ε δ ρ

namespace ModulusTypes

def OsgoodModulus := (ℝ → ℝ) → Prop
def NonnegLocallyIntegrableOn := Set ℝ → (ℝ → ℝ) → Prop
def AEStateModulusBound := ∀ {E : Type u} [NormedAddCommGroup E],
  Set ℝ → Set E → (ℝ → E → E) → (ℝ → ℝ) → (ℝ → ℝ) → Prop
def LocalOsgoodBound := ∀ {E : Type u} [NormedAddCommGroup E],
  Set ℝ → Set (ℝ × E) → (ℝ → E → E) → (ℝ → ℝ) → Prop
def PointwiseStateModulusBound := ∀ {E : Type u} [NormedAddCommGroup E],
  ℝ → ℝ → Set (ℝ × E) → (ℝ → E → E) → (ℝ → ℝ → ℝ) → Prop
def StrictErrorBarrier := ℝ → ℝ → (ℝ → ℝ → ℝ) → ℝ → ℝ → (ℝ → ℝ) → Prop
def HasErrorBarriers := ℝ → ℝ → (ℝ → ℝ → ℝ) → Prop

end ModulusTypes
end FourVolumes.EQ02

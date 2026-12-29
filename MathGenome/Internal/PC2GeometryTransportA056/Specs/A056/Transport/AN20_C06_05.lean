import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTACData
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Deriv.Basic

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace A056.Transport

universe u
variable {Z : Type u} [MetricSpace Z]

def IsEnergy (F : Z → EReal) : Prop :=
  LowerSemicontinuous F ∧ ∀ x, F x ≠ ⊥

/-- For energies excluding negative infinity, the effective domain is {F ≠ ⊤}. -/
noncomputable def descendingSlope (F : Z → EReal) (x : Z) : ℝ≥0∞ := by
  classical
  exact if F x = ⊤ then ∞ else if 𝓝[≠] x = ⊥ then 0 else
    limsup (fun y => if F y = ⊤ then (0 : ℝ≥0∞) else
      ENNReal.ofReal ((F x).toReal - (F y).toReal) / edist x y) (𝓝[≠] x)

/-- Use the L¹ metric speed on the interval of integration. -/
noncomputable def intervalSpeed (f : ℝ → Z) (s t r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (metricSpeed f (Icc s t) r)

def StrongUpperGradient (F : Z → EReal) (g : Z → ℝ≥0∞) : Prop :=
  IsEnergy F ∧ Measurable[borel Z] g ∧
  ∀ (f : ℝ → Z) (s t : ℝ), s < t → AC f s t → (∀ r ∈ Icc s t, F (f r) ≠ ⊤) →
    ENNReal.ofReal |(F (f s)).toReal - (F (f t)).toReal| ≤
      ∫⁻ r in Ioo s t, g (f r) * intervalSpeed f s t r

/-- The factor 1/2 is included in the integrand. -/
noncomputable def dissipation (g : Z → ℝ≥0∞) (f : ℝ → Z) (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioo s t, (intervalSpeed f s t r ^ 2 + g (f r) ^ 2) / 2

/-- On any time interval D. Finite endpoint energies force finite dissipation
in the extended inequality, so record finiteness before taking real parts. -/
def MaximalSlope (F : Z → EReal) (g : Z → ℝ≥0∞) (f : ℝ → Z) (D : Set ℝ) : Prop :=
  StrongUpperGradient F g ∧ LocallyAC f D ∧ (∀ r ∈ D, F (f r) ≠ ⊤) ∧
  ∀ s t : ℝ, s < t → Icc s t ⊆ D →
    dissipation g f s t ≠ ∞ ∧
    (F (f t)).toReal + (dissipation g f s t).toReal ≤ (F (f s)).toReal

def EVI (F : Z → EReal) (k : ℝ) (f : ℝ → Z) : Prop :=
  IsEnergy F ∧ LocallyAC f (Ioi 0) ∧
  (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), F (f t) ≠ ⊤) ∧
  LocallyIntegrableOn (fun t => (F (f t)).toReal) (Ioi 0) volume ∧
  ∀ y, F y ≠ ⊤ → ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    ∃ v : ℝ, HasDerivAt (fun r => dist (f r) y ^ 2) v t ∧
      v / 2 + k / 2 * dist (f t) y ^ 2 ≤ (F y).toReal - (F (f t)).toReal

namespace Expected

def energyType := ∀ {Z : Type u} [MetricSpace Z], (Z → EReal) → Prop
def slopeType := ∀ {Z : Type u} [MetricSpace Z], (Z → EReal) → Z → ℝ≥0∞
def intervalSpeedType := ∀ {Z : Type u} [MetricSpace Z], (ℝ → Z) → ℝ → ℝ → ℝ → ℝ≥0∞
def gradientType := ∀ {Z : Type u} [MetricSpace Z], (Z → EReal) → (Z → ℝ≥0∞) → Prop
def dissipationType := ∀ {Z : Type u} [MetricSpace Z], (Z → ℝ≥0∞) → (ℝ → Z) → ℝ → ℝ → ℝ≥0∞
def maximalSlopeType := ∀ {Z : Type u} [MetricSpace Z],
  (Z → EReal) → (Z → ℝ≥0∞) → (ℝ → Z) → Set ℝ → Prop
def eviType := ∀ {Z : Type u} [MetricSpace Z], (Z → EReal) → ℝ → (ℝ → Z) → Prop

def dissipation_eq : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] {F : Z → EReal} {g : Z → ℝ≥0∞}
    {f : ℝ → Z} {D : Set ℝ}, MaximalSlope F g f D →
    ∀ s t : ℝ, s < t → Icc s t ⊆ D →
      (F (f t)).toReal + (dissipation g f s t).toReal = (F (f s)).toReal

end Expected
end A056.Transport

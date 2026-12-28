import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ZeroEndpoints
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Equicoercive

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval ENNReal
namespace FourVolumeAnalysis.AN17.PeriodicEnergy
open PrimitiveSpace IntervalH1 ZeroEndpoints

def HasVelocity (u : Velocity) (v : X) : Prop := ⇑u =ᵐ[volume] primitive v

def extendEnergy (G : X → ℝ) (u : Velocity) : ℝ≥0∞ := by
  classical
  exact if h : ∃ v, HasVelocity u v then ENNReal.ofReal (G h.choose) else ⊤

def quadratic (a : ℝ → ℝ) (ε : ℝ) (v : X) : ℝ :=
  ∫ x : I, a (x.val / ε) * (v.val x)^2

def reciprocalMean (a : ℝ → ℝ) : ℝ := ∫ x : I, (a x)⁻¹

def assumptions (a : ℝ → ℝ) (α β : ℝ) : Prop :=
  AEMeasurable a volume ∧ Function.Periodic a 1 ∧ 0 < α ∧
    ∀ᵐ x ∂volume, α ≤ a x ∧ a x ≤ β

namespace Spec
def energyType := (ℝ → ℝ) → ℝ → Velocity → ℝ≥0∞
def energy : energyType := fun a ε => extendEnergy (quadratic a ε)
def harmonicType := (ℝ → ℝ) → ℝ
def harmonic : harmonicType := fun a => (reciprocalMean a)⁻¹
def limitType := (ℝ → ℝ) → Velocity → ℝ≥0∞
def limit : limitType := fun a => extendEnergy fun v =>
  harmonic a * ∫ x : I, (v.val x)^2
def clipType := ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ
def clip : clipType := fun α β a x => max α (min β (a x))

def domain : Prop := ∀ u : Velocity, (∃ v, HasVelocity u v) ↔
  ∃ w : Space, w ∈ zeroSpace ∧ ∃ f, Represents w f ∧
    ⇑u =ᵐ[volume] (fun t : I => f t)

def clipping : Prop := ∀ (a : ℝ → ℝ) (α β : ℝ), assumptions a α β →
  let b := clip α β a
  AEMeasurable b volume ∧ Function.Periodic b 1 ∧
  (∀ x, α ≤ b x ∧ b x ≤ β) ∧ b =ᵐ[volume] a ∧
  reciprocalMean b = reciprocalMean a ∧
  ∀ ε : ℝ, 0 < ε → (∀ v, quadratic b ε v = quadratic a ε v) ∧ energy b ε = energy a ε

def coercivity : Prop := ∀ (a : ℝ → ℝ) (α β : ℝ), assumptions a α β →
  ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) →
    _root_.Specs.FourVolumeAnalysis.AN17.Equicoercive (fun j => energy a (ε j))
end Spec
end FourVolumeAnalysis.AN17.PeriodicEnergy

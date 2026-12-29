import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.FejerKernel

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace Specs.JointExpansions.AN13.FejerLp
open Specs.JointExpansions.AN13.Periodic Specs.JointExpansions.AN13.FejerKernel
local notation "𝕋" => Periodic.Circle

def uniformComplex : Prop := ∀ f : C(𝕋, ℂ),
  TendstoUniformly (fun n => mean n f) f atTop

def uniformReal : Prop := ∀ f : C(𝕋, ℝ),
  TendstoUniformly (fun n x => (mean n (fun y => (f y : ℂ)) x).re) f atTop

def realValued : Prop := ∀ f : 𝕋 → ℝ, Integrable f haar →
  ∀ n x, (mean n (fun y => (f y : ℂ)) x).im = 0

def lpComplex : Prop := ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ f : 𝕋 → ℂ, MemLp f p haar →
  Tendsto (fun n => eLpNorm (fun x => mean n f x - f x) p haar) atTop (𝓝 0)

def lpReal : Prop := ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ f : 𝕋 → ℝ, MemLp f p haar →
  Tendsto (fun n => eLpNorm (fun x => (mean n (fun y => (f y : ℂ)) x).re - f x)
    p haar) atTop (𝓝 0)

def classesComplex : Prop := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ F : Lp ℂ p haar,
  ∃ G : ℕ → Lp ℂ p haar, (∀ (f : 𝕋 → ℂ), f =ᵐ[haar] F → ∀ n,
    ⇑(G n) =ᵐ[haar] mean n f) ∧ Tendsto G atTop (𝓝 F)

def classesReal : Prop := ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ F : Lp ℝ p haar,
  ∃ G : ℕ → Lp ℝ p haar, (∀ (f : 𝕋 → ℝ), f =ᵐ[haar] F → ∀ n,
    ⇑(G n) =ᵐ[haar] fun x => (mean n (fun y => (f y : ℂ)) x).re) ∧ Tendsto G atTop (𝓝 F)

end Specs.JointExpansions.AN13.FejerLp

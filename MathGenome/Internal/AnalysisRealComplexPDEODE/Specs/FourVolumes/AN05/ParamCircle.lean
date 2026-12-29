import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import Mathlib.MeasureTheory.Integral.CircleIntegral

noncomputable section
open Complex Real Metric
namespace FourVolumes.AN05.Expected

def paramCircle : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} {W : Set (E × ℂ)} {F : E × ℂ → ℂ} {c : ℂ} {R : ℝ},
    IsOpen U → IsOpen W → 0 < R → U ×ˢ sphere c R ⊆ W → DifferentiableOn ℂ F W →
    DifferentiableOn ℂ (fun x => ∮ z in C(c, R), F (x,z)) U ∧
    ∀ x ∈ U, HasFDerivAt (fun y => ∮ z in C(c, R), F (y,z))
      (∮ z in C(c, R), fderiv ℂ (fun y => F (y,z)) x) x

def laurentHolomorphic : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {W : Set (Cn n × ℂ)} {F : Cn n × ℂ → ℂ} {R : ℝ},
    IsOpen U → IsOpen W → 0 < R → U ×ˢ sphere 0 R ⊆ W → DifferentiableOn ℂ F W →
    ∀ k : ℤ, HolomorphicOn (fun x => (2 * π * I : ℂ)⁻¹ *
      (∮ z in C(0, R), F (x,z) * z ^ (-k-1))) U

def cauchyTransformHolomorphic : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {W : Set (Cn n × ℂ)} {F : Cn n × ℂ → ℂ} {c : ℂ} {R : ℝ},
    IsOpen U → IsOpen W → 0 < R → U ×ˢ sphere c R ⊆ W → DifferentiableOn ℂ F W →
    DifferentiableOn ℂ (fun p : Cn n × ℂ => (2 * π * I : ℂ)⁻¹ *
      (∮ z in C(c, R), F (p.1,z) / (z - p.2))) (U ×ˢ ball c R)

end FourVolumes.AN05.Expected

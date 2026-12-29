import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTClosedEmbedding
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_08
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set A056.OT
noncomputable section
namespace A056.Transport.IntervalSpec

abbrev Laws (a b : ℝ) := Pp (Icc a b) 2 (by norm_num)
variable {a b : ℝ}

def Q (μ : Laws a b) := quantile (intervalLaw μ.law.toMeasure)

def Geodesic (μ ν : Laws a b) (γ : ↥(Icc (0 : ℝ) 1) → Laws a b) : Prop :=
  γ ⟨0, by simp⟩ = μ ∧ γ ⟨1, by simp⟩ = ν ∧
  ∀ s t, Wp (γ s) (γ t) = |s.val - t.val| * Wp μ ν

def intervalGeodesic : Prop :=
  ∀ a b : ℝ, a ≤ b →
    (∀ ρ : ProbabilityMeasure (Icc a b), HasFiniteMoment 2 ρ) ∧
    (∀ (μ : Laws a b) u, u ∈ Ioo (0 : ℝ) 1 →
      Q μ u ∈ Icc a b ∧ Q μ u =
        sInf {x ∈ Icc a b | u ≤ (μ.law : Measure (Icc a b)).real {y | (y : ℝ) ≤ x}}) ∧
    (∃ J : Laws a b → Lp ℝ 2 uniform01, Function.Injective J ∧
      (∀ μ, ⇑(J μ) =ᵐ[uniform01] Q μ) ∧
      ∀ μ ν, dist (J μ) (J ν) = Wp μ ν ∧
        Wp μ ν ^ 2 = ∫ u, |Q μ u - Q ν u| ^ 2 ∂uniform01) ∧
    ∀ μ ν : Laws a b, ∃ γ, Geodesic μ ν γ ∧
      (∀ δ, Geodesic μ ν δ → δ = γ) ∧
      (μ = ν → ∀ t, γ t = μ) ∧
      ∀ t, let f := fun u => (1 - t.val) * Q μ u + t.val * Q ν u
           intervalLaw (γ t).law.toMeasure = uniform01.map f ∧
           ∀ u ∈ Ioo (0 : ℝ) 1, Q (γ t) u = f u

end A056.Transport.IntervalSpec

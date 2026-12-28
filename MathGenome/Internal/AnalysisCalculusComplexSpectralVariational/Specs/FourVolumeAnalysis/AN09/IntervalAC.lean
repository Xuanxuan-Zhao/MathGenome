import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Unbounded.IntervalDerivativeAdjoint

open Set MeasureTheory
open ExpandedFA.Sobolev.OneDimensional ExpandedFA.Unbounded.IntervalDerivative

namespace FourVolumeAnalysis.AN09.IntervalACSpec

def forward : Prop := ∀ u : H1, ∃ f : ℝ → ℂ,
  lineFunction (baseLp u) =ᵐ[volume.restrict (Ioo 0 1)] f ∧
  AbsolutelyContinuousOnInterval f 0 1 ∧
  MemLp (deriv f) 2 (volume.restrict (Ioo 0 1)) ∧
  ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), HasDerivAt f (lineFunction (derivativeLp u) t) t

def converse : Prop := ∀ (v : L2) (f : ℝ → ℂ),
  lineFunction v =ᵐ[volume.restrict (Ioo 0 1)] f →
  AbsolutelyContinuousOnInterval f 0 1 →
  MemLp (deriv f) 2 (volume.restrict (Ioo 0 1)) →
  ∃ u : H1, baseLp u = v ∧
    deriv f =ᵐ[volume.restrict (Ioo 0 1)] lineFunction (derivativeLp u)

def unique : Prop := ∀ (v : L2) (f g : ℝ → ℂ),
  ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
  lineFunction v =ᵐ[volume.restrict (Ioo 0 1)] f →
  lineFunction v =ᵐ[volume.restrict (Ioo 0 1)] g → EqOn f g (Icc 0 1)

def identify : Prop := ∀ (u : H1) (f : ℝ → ℂ),
  ContinuousOn f (Icc 0 1) →
  lineFunction (baseLp u) =ᵐ[volume.restrict (Ioo 0 1)] f →
  PrimitiveRepresentative u f ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), HasDerivAt f (lineFunction (derivativeLp u) t) t) ∧
  (u ∈ zeroBoundary ↔ f 0 = 0 ∧ f 1 = 0)

end FourVolumeAnalysis.AN09.IntervalACSpec

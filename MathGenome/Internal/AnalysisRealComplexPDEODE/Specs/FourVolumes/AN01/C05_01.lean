import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Darboux

namespace Specs.FourVolumes.AN01.C05_01
open _root_.SingleVariableAnalysis.Riemann

def darbouxCriterion : Prop :=
  ∀ (f : ℝ → ℝ) {a b : ℝ} (_hab : a < b) (hf : BoundedOnInterval f a b),
    RealIntegrable f a b ↔ ∀ ε : ℝ, 0 < ε → ∃ P : Partition a b,
      upperSum f P hf - lowerSum f P hf < ε

def taggedCriterion : Prop :=
  ∀ (f : ℝ → ℝ) {a b : ℝ}, a < b → BoundedOnInterval f a b →
    (RealIntegrable f a b ↔ ∃ I : ℝ, FineTaggedLimit f a b I)

def fineTaggedValue : Prop :=
  ∀ (f : ℝ → ℝ) {a b : ℝ}, a < b → BoundedOnInterval f a b →
    ∀ I : ℝ, FineTaggedLimit f a b I → ∃ h : RealIntegrable f a b, I = realIntegral f h

end Specs.FourVolumes.AN01.C05_01

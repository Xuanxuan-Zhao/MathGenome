import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open FourVolumes.AN05 Set
namespace FourVolumes.EQ02.Expected

def holomorphicIntegral : Prop :=
  ∀ {n m : ℕ} {U : Set (Cn n)} {a b : ℝ} {F : ℝ → Cn n → Cn m},
    IsOpen U →
    ContinuousOn (Function.uncurry F) (uIcc a b ×ˢ U) →
    (∀ t ∈ uIcc a b, HolomorphicMapOn (F t) U) →
    HolomorphicMapOn (fun z => ∫ t in a..b, F t z) U

end FourVolumes.EQ02.Expected

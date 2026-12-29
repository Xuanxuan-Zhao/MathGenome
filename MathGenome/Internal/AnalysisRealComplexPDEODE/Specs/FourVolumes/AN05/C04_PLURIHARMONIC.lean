import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSH
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import Mathlib.Analysis.Convex.Star

namespace FourVolumes.AN05.Expected

def pluriharmonic : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {u : Cn n → ℝ}, IsOpen D →
    let both := IsPlurisubharmonicOn D (fun z => (u z : EReal)) ∧
      IsPlurisubharmonicOn D (fun z => ((-u z : ℝ) : EReal))
    (both ↔ ∀ z ∈ D, ∃ U : Set (Cn n), z ∈ U ∧ IsOpen U ∧ U ⊆ D ∧
      ∃ f, HolomorphicOn f U ∧ ∀ w ∈ U, u w = (f w).re) ∧
    (both → ∀ p, StarConvex ℝ p D →
      ∃ f, HolomorphicOn f D ∧ ∀ w ∈ D, u w = (f w).re)

end FourVolumes.AN05.Expected

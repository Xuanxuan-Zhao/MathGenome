import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSHClosure
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSHComposition

open Filter Topology
namespace FourVolumes.AN05.Specs

def pshEnvelope : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {ι : Type} (u : ι → Cn n → EReal),
    IsOpen D → (∀ i, IsPlurisubharmonicOn D (u i)) →
    (∀ z ∈ D, ∃ B : ℝ, ∀ᶠ w in 𝓝[D] z, ∀ i, u i w ≤ (B : EReal)) →
    IsPlurisubharmonicOn D (fun z => limsup (fun w => ⨆ i, u i w) (𝓝[D] z))

def pshOperations : Prop :=
  pshCombination ∧ pshMaximum ∧ Expected.pshConvexComposition ∧
  pshGlue ∧ pshDecreasing ∧ pshEnvelope

end FourVolumes.AN05.Specs

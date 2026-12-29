import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiInverse

noncomputable section
open Filter Topology
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.D02_05.Expected
open SemiLocality SemiInverse WeylOscillation

def productTest : Prop :=
  ∀ {d : ℕ} (u : SemiParam → L2 d), HasPolynomialL2Growth u →
  ∀ z : CompactPhase d, z ∉ semiWavefront u ↔
    ∃ χ ψ, IsProductCutoff χ ψ ∧ (∀ᶠ w in 𝓝 z, separated χ ψ w = 1) ∧
      IsSemiNegligible (fun h => productOp χ ψ h (u h))

def pseudolocal : Prop :=
  ∀ {d : ℕ} (u : SemiParam → L2 d), HasPolynomialL2Growth u →
  ∀ a : Family d, IsSemiSymbol a →
    HasPolynomialL2Growth (fun h => boundedWeyl h (a h) (u h)) ∧
    semiWavefront (fun h => boundedWeyl h (a h) (u h)) ⊆ semiWavefront u

def elliptic : Prop :=
  ∀ {d : ℕ} (u : SemiParam → L2 d), HasPolynomialL2Growth u →
  ∀ a : Family d, IsSemiSymbol a →
  ∀ (z : CompactPhase d) (U : Set (CompactPhase d)), U ∈ 𝓝 z → EllipticOn a U →
    ∀ᶠ w in 𝓝 z, w ∈ semiWavefront (fun h => boundedWeyl h (a h) (u h)) ↔
      w ∈ semiWavefront u

end JointExpansions.AN19.D02_05.Expected

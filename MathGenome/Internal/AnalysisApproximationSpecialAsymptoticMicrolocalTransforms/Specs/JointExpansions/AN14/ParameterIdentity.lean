import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.LocallyFinite

open Set

namespace JointExpansions.AN14

/-- Allowed parameters in a region with affine level sets removed. -/
def parameterRegion {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (L : ι → E →L[ℂ] ℂ) (b : ι → ℂ) : Set E :=
  {x | x ∈ U ∧ ∀ i, L i x ≠ b i}

end JointExpansions.AN14

namespace Specs.JointExpansions.AN14
open _root_.JointExpansions.AN14

def parameterIdentity : Prop :=
  ∀ {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (L : ι → E →L[ℂ] ℂ) (b : ι → ℂ),
    IsOpen U → Convex ℝ U → LocallyFinite (fun i => {x | L i x = b i}) →
    (∀ x ∈ parameterRegion U L b, ∀ y ∈ parameterRegion U L b,
      JoinedIn (parameterRegion U L b) x y) ∧
    ∀ (f g : E → ℂ), DifferentiableOn ℂ f (parameterRegion U L b) →
      DifferentiableOn ℂ g (parameterRegion U L b) →
      ∀ V : Set E, IsOpen V → V.Nonempty → V ⊆ parameterRegion U L b →
        EqOn f g V → EqOn f g (parameterRegion U L b)

end Specs.JointExpansions.AN14

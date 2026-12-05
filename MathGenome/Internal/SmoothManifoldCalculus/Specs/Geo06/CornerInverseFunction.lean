import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerDepth

/-! The relative inverse function theorem of GEO-06 D01.03. -/
namespace Specs.Geo06.CornerInverseFunction

open Set Filter
open scoped Topology
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.CornerData
open Specs.Geo06.CornerManifolds (orthantDerivative)

/-- The total representative (f) is used only on (U), where its values lie in (V).
The inverse is defined on a relatively open target neighborhood contained in (V). -/
def relative_inverseType : Prop :=
  ∀ {n : ℕ} {k l : Fin (n + 1)} (s : ℕ∞), 1 ≤ s →
    ∀ {U : Set (Orthant n k)} {V : Set (Orthant n l)}, IsOpen U → IsOpen V →
    ∀ (f : Orthant n k → Orthant n l), MapsTo f U V → OrthantMapContDiffOn s U (fun z => f z.val) →
    ∀ x ∈ U,
      (∀ᶠ z in 𝓝[U] x, 0 < modelDepth z → 0 < modelDepth (f z)) →
      Function.Bijective (orthantDerivative U (fun z => (f z).val) x) →
      ∃ e : OpenPartialHomeomorph (Orthant n k) (Orthant n l),
        x ∈ e.source ∧ f x ∈ e.target ∧ e.source ⊆ U ∧ e.target ⊆ V ∧
        EqOn e f e.source ∧
        OrthantMapContDiffOn s e.source (fun z => e z.val) ∧
        OrthantMapContDiffOn s e.target (fun z => e.symm z.val) ∧
        ∀ z ∈ e.source, modelDepth (e z) = modelDepth z

end Specs.Geo06.CornerInverseFunction

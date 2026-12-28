import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BNumeration
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrames

namespace JointTopology.Bundles.MetricSpec

def existence : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type*} [TopologicalSpace X] (V : VBundle 𝕜 X),
    NumerableBy (fun U => ∃ e : Frames.Chart V, e.IsLinear 𝕜 ∧ e.baseSet = U) →
    Nonempty V.Metric

def rescaling : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type*} [TopologicalSpace X]
    (V W : VBundle 𝕜 X), V.rank = 1 →
    ∀ (m : V.Metric) (n : W.Metric) (f : V.Iso W),
    ∃ (r : C(X, ℝ)) (g : V.Iso W), (∀ x, 0 < r x) ∧
      (∀ x v, g.equiv x v = (r x : 𝕜) • f.equiv x v) ∧
      ∀ x v w, n.inner x (g.equiv x v) (g.equiv x w) = m.inner x v w

/-- Restrict each trivializing open to the ranks it meets. The global
pairing is continuous on the disjoint union of the fiber squares. -/
def existenceOnPieces : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type*} [TopologicalSpace X] (D : Frames.RankPieces 𝕜 X),
    NumerableBy (fun U => ∀ n : ℕ,
      let S := (Subtype.val : {x // D.rank x = n} → X) ⁻¹' U
      S.Nonempty → ∃ e : Frames.Chart (D.piece n), e.IsLinear 𝕜 ∧ e.baseSet = S) →
    ∃ m : ∀ n, (D.piece n).Metric,
      Continuous (fun p : Frames.onPieces D (fun _ V => (V.sum V).Total) =>
        (m p.1).inner p.2.1 p.2.2.1 p.2.2.2)

end JointTopology.Bundles.MetricSpec

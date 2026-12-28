import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjection

noncomputable section
namespace JointTopology.Bundles.Ambient
open Frames
universe u
variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

/-- A split inclusion into the trivial bundle. The direct sum map is
(v,w) ↦ i v + w with inverse z ↦ (r z, z - i (r z)). -/
def Complement (V : VBundle 𝕜 X) (m : Option V.Metric) (N : ℕ) : Prop :=
  ∃ (i : ∀ x, V.E x →ₗ[𝕜] Std 𝕜 N) (r : ∀ x, Std 𝕜 N →ₗ[𝕜] V.E x),
    Continuous (fun p : V.Total => i p.1 p.2) ∧
    Continuous (fun p : X × Std 𝕜 N => (⟨p.1, r p.1 p.2⟩ : V.Total)) ∧
    (∀ x v, r x (i x v) = v) ∧
    Projection.Subbundle (VBundle.trivial 𝕜 X N) (fun x => LinearMap.ker (r x)) ∧
    (∀ x z, r x z = 0 ↔ ∀ v, pairing (i x v) z = 0) ∧
    ∀ g, m = some g → ∀ x v w, pairing (i x v) (i x w) = g.inner x v w

def fixedStatement : Prop :=
  ∀ {K : Type} [RCLike K] {B : Type u} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    (V : VBundle K B) (m : Option V.Metric), ∃ N, Complement V m N

/-- A variable rank bundle is given by its restrictions to the disjoint
open and closed rank strata. This also allows arbitrary clopen refinements. -/
def varyingStatement : Prop :=
  ∀ {K : Type} [RCLike K] {B : Type u} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    (d : B → ℕ), Continuous d →
    ∀ (V : ∀ n : Set.range d, VBundle K {x // d x = n.val})
      (m : ∀ n, Option (V n).Metric), ∃ N, ∀ n, Complement (V n) (m n) N

end JointTopology.Bundles.Ambient

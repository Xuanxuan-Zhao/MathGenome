import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.PolygonHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SubgroupCoverConstruction

open Set Filter Topology P202Specs.Topology
namespace JointExpansions.AN14

def PolygonContinuation (D : Set ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ c p, PlanePath D a c p → PolygonOn 0 1 p → ∃ F, StartsChain a f p F

/-- Local meromorphic representatives in the projection coordinate, compatible
as punctured germs. The function takes the value none at poles. -/
def MeromorphicContinuation {E : Type} [TopologicalSpace E] (z : E → ℂ)
    (a : E) (f : ℂ → ℂ) (u : E → Option ℂ) : Prop :=
  ∃ F : E → ℂ → ℂ, F a =ᶠ[𝓝[≠] (z a)] f ∧
    ∀ x, MeromorphicAt (F x) (z x) ∧ u x = sphericalValue (F x) (z x) ∧
      ∀ᶠ y in 𝓝 x, F x =ᶠ[𝓝[≠] (z y)] F y

namespace Expected

def planeUniversalCover : Prop :=
  ∀ {D : Set ℂ}, IsOpen D → IsConnected D → ∀ a : D,
    (IsCoveringMap (SubgroupCover.endpoint (b := a) ⊥) ∧
     Function.Surjective (SubgroupCover.endpoint (b := a) ⊥)) ∧
    SimplyConnectedSpace (SubgroupCover a ⊥)

def meromorphicMonodromy : Prop :=
  ∀ {D : Set ℂ}, IsOpen D → ∀ {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    (p : E → D), IsCoveringMap p → ∀ (a : E) (f : ℂ → ℂ), MeromorphicAt f (p a) →
    PolygonContinuation D (p a) f →
    ∃! u, MeromorphicContinuation (fun x => (p x : ℂ)) a f u

def meromorphicDescent : Prop :=
  ∀ {D : Set ℂ} [SimplyConnectedSpace D], IsOpen D → ∀ (a : D) (f : ℂ → ℂ),
    MeromorphicAt f a → PolygonContinuation D a f →
    ∃! u, MeromorphicContinuation Subtype.val a f u

end Expected
end JointExpansions.AN14

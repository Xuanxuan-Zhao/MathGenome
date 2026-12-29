import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding

open Filter Topology

namespace Specs.FourVolumes.AN01

def scalarExtensionToClosure : Prop :=
  ∀ {X K : Type*} [MetricSpace X] [RCLike K] (E : Set X) (f : E → K),
    UniformContinuous f →
    ∃ F : closure E → K, Continuous F ∧ UniformContinuous F ∧
      (∀ y : E, F (Set.inclusion subset_closure y) = f y) ∧
      (∀ x : closure E, ∀ u : ℕ → E,
        Tendsto (fun n => (u n : X)) atTop (𝓝 (x : X)) →
        Tendsto (fun n => f (u n)) atTop (𝓝 (F x))) ∧
      ∀ G : closure E → K, Continuous G →
        (∀ y : E, G (Set.inclusion subset_closure y) = f y) → G = F

end Specs.FourVolumes.AN01

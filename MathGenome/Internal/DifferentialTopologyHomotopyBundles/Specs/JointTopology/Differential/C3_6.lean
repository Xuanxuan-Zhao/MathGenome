import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Morse

namespace JointTopology.Contracts
open SmoothManifolds ModelData HandleData MorseData Set
universe u

def relativeMorseType : Prop :=
  ∀ {n : ℕ} {A B : Closed.{u} n} (C : Cobordism A B) (P : Collared C),
    Disjoint (range P.left.j) (range P.right.j) →
    ∃ (f : C.W.X → ℝ) (r : ℝ), 0 < r ∧ r < P.left.width ∧ r < P.right.width ∧
      (∀ p : A.X × Ico (0 : ℝ) P.left.width, p.2.val < r → f (P.left.j p) = p.2.val) ∧
      (∀ p : B.X × Ico (0 : ℝ) P.right.width, p.2.val < r → f (P.right.j p) = 1 - p.2.val) ∧
      MapsTo f univ (Icc 0 1) ∧ MapsTo f (boundary C.W.smooth)ᶜ (Ioo 0 1) ∧
      level f 0 = range C.incoming.map ∧ level f 1 = range C.outgoing.map ∧
      IsMorse C.W.smooth f ∧ {x | IsCritical C.W.smooth f x}.Finite ∧
      InjOn f {x | IsCritical C.W.smooth f x}

def closedZeroMorseType : Prop :=
  ∀ (W : Body.{u} 0), CompactSpace W.X → boundary W.smooth = ∅ →
    ∃ f : W.X → ℝ, MapsTo f univ (Ioo 0 1) ∧ level f 0 = ∅ ∧ level f 1 = ∅ ∧
      IsMorse W.smooth f ∧ {x | IsCritical W.smooth f x}.Finite ∧
      InjOn f {x | IsCritical W.smooth f x}
end JointTopology.Contracts

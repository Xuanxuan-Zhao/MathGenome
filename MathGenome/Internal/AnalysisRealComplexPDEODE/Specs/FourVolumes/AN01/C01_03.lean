import Mathlib.Topology.Instances.Real.Lemmas

open Filter Set
open scoped Topology

namespace Specs.FourVolumes.AN01

def nestedIntervalPrinciple : Prop :=
  ∀ a b : ℕ → ℝ, (∀ n, (Icc (a n) (b n)).Nonempty) →
    (∀ n, Icc (a (n + 1)) (b (n + 1)) ⊆ Icc (a n) (b n)) →
    (⋂ n, Icc (a n) (b n)).Nonempty ∧
      (Tendsto (fun n => b n - a n) atTop (𝓝 0) →
        ∃ x : ℝ, (⋂ n, Icc (a n) (b n)) = {x})

end Specs.FourVolumes.AN01

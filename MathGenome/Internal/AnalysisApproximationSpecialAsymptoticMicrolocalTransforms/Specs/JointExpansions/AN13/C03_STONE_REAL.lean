import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-- AN-13, Theorem 3.2. A real subalgebra contains all scalar constants.
On a compact domain the continuous map topology is uniform convergence. -/
def Specs.JointExpansions.AN13.realStoneWeierstrass : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (A : Subalgebra ℝ C(K, ℝ)), A.SeparatesPoints → A.topologicalClosure = ⊤

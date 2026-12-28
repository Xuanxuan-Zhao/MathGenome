import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Topology.Instances.Real.Lemmas

open Filter Topology

/-- AN17-C02-05. The feasible right derivative is expressed by its difference quotient. -/
def Specs.FourVolumeAnalysis.AN17.stationarityConvex : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {J : E → ℝ} {u : E} {ℓ : E →ₗ[ℝ] ℝ},
    ConvexOn ℝ C J → u ∈ C →
    (∀ v ∈ C, Tendsto (fun t : ℝ => (J (u + t • (v - u)) - J u) / t)
      (𝓝[>] 0) (𝓝 (ℓ (v - u)))) →
    ((∀ v ∈ C, J u ≤ J v) ↔ ∀ v ∈ C, 0 ≤ ℓ (v - u)) ∧
    (∀ A : AffineSubspace ℝ E, C = (A : Set E) →
      ((∀ v ∈ C, 0 ≤ ℓ (v - u)) ↔ ∀ w ∈ A.direction, ℓ w = 0))

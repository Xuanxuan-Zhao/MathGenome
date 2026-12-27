import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Bodies
import Mathlib.LinearAlgebra.Matrix.Symmetric

open scoped RealInnerProductSpace Topology
open Filter
namespace Specs.JointAnalysis.AN08.John

def Bipolar : Prop :=
  ∀ {n : ℕ} [NeZero n] {K : Set (Space n)}, IsSymmetricBody K → K = polar (polar K)

def ContactVariation : Prop :=
  ∀ {n : ℕ} [NeZero n] {K : Set (Space n)}, IsSymmetricBody K → ball n ⊆ K →
    ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm → 0 < H.trace →
      (∀ u ∈ polar K ∩ frontier (ball n), ⟪u, H.toEuclideanLin u⟫ < 0) →
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        (1 + t • H).toEuclideanLin '' ball n ⊆ K ∧ 1 < (1 + t • H).det

end Specs.JointAnalysis.AN08.John

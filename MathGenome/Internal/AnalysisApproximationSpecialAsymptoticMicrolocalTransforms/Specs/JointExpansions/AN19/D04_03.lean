import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_04

open Set JointExpansions.AN16
namespace JointExpansions.AN19.WeightedNormal
open LineAdjoint LocalMapping
variable {n : ℕ}

/-- Visibility expressed using a positive radial coordinate. -/
def VisibleAt (w : Weight n) (z : E n × E n) : Prop :=
  ∃ (v : Direction n) (r : ℝ), 0 < r ∧ z.2 = r • v.val ∧
    ∃ θ : Direction n, dot θ.val v.val = 0 ∧ w.eval z.1 θ ≠ 0

/-- Relative closedness away from the zero section is expressed by adjoining
that section. Only the part over the compact base C needs to be visible. -/
def Reconstruction (w : Weight n)
    (N : DistributionSpace (n := n) ⊤ →L[ℂ] DistributionSpace (n := n) ⊤) : Prop :=
  ∀ (P : Set (E n × E n)) (C : Set (E n)), IsCompact C →
    IsClosed (P ∪ {z | z.2 = 0}) →
    (∀ z ∈ P, ∀ r : ℝ, 0 < r → (z.1,r • z.2) ∈ P) →
    (∀ z ∈ P, z.1 ∈ C → VisibleAt w z) →
    ∃ G, OpenCone univ G ∧ (∀ z ∈ P, z.1 ∈ C → z ∈ G) ∧
      ∃ B : Kernel (n := n) ⊤, IsProperPsi 1 B ∧
        ∃ T, DualAction B T ∧ ∀ f, ∀ z ∈ G, z ∉ smoothWavefrontSet (T (N f) - f)

def Expected.localInversion : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → ∀ w : Weight (k+1),
    ∃ K : Kernel (n := k+1) ⊤, IsProperPsi (-1) K ∧
      (∀ u v, kernelAction K u v = testPairing (normal w u) v) ∧
      ∃ N, DualAction K N ∧
        (∀ z, VisibleAt w z → ∀ s : ℝ, ∀ f,
          sobolevRegularAt s f z ↔ sobolevRegularAt (s+1) (N f) z) ∧
        Reconstruction w N

end JointExpansions.AN19.WeightedNormal

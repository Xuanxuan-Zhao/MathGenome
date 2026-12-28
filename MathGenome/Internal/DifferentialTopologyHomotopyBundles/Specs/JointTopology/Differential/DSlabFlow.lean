import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Flow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Morse

namespace JointTopology.Shell
open SmoothManifolds ModelData AtlasData TangentBundleData VectorFieldData MaximalFlowData
  Set Filter Topology
universe u

/-- The ambient manifold is the open neighborhood carrying the field.
Directional derivatives are tested along its actual integral curves.
Away from the lower face the only local constraint is the upper level. -/
structure Data {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (F : CurveFamily M)
    (K B : Set M) (f : M → ℝ) (b : ℝ) : Prop where
  compact : IsCompact K
  face : IsCompact B
  sub : B ⊆ K
  below : ∀ z ∈ B, f z < b
  upper : ∀ p ∈ K, f p ≤ b
  smooth : MorseData.IsSmoothReal S f
  continuous : Continuous f
  speed : ∀ p t, t ∈ (F.interval p).carrier →
    HasDerivAt (fun s => f (F.curve p s)) 1 t
  away : ∀ p ∈ K, p ∉ B → ∀ᶠ q in 𝓝 p, q ∈ K ↔ f q ≤ b
  inward : ∀ p t, t ∈ (F.interval p).carrier → F.curve p t ∈ B →
    ∃ (r : M → ℝ) (d : ℝ), 0 < d ∧ HasDerivAt (fun s => r (F.curve p s)) d t ∧
      (∀ᶠ q in 𝓝 (F.curve p t), (q ∈ K ↔ 0 ≤ r q) ∧ (q ∈ B ↔ r q = 0)) ∧
      ∃ e g, MorseData.IsChartExtension S r (F.curve p t) e g

def tube {M : Type u} (B : Set M) (f : M → ℝ) (b : ℝ) : Set (ℝ × M) :=
  {w | w.2 ∈ B ∧ 0 ≤ w.1 ∧ w.1 ≤ b - f w.2}

/-- Time first, as in MaximalFlowData. Inverse base point is obtained by
joint smooth flow at the negative of the smoothly extended time. -/
def coordinatesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {T : TangentBundleStructure S}
    (X : SmoothField T) (F : CurveFamily M), IsMaximalFamily X F →
    ∀ (K B : Set M) (f : M → ℝ) (b : ℝ), Data S F K B f b →
    (B = ∅ → K = ∅) ∧
    ∃ E : tube B f b ≃ₜ K,
      (∀ w, w.val ∈ flowDomain F ∧ FlowSmoothAt S F w.val ∧
        (E w).val = flow F w.val ∧ f (E w).val = f w.val.2 + w.val.1) ∧
      ∀ p : K, let h := (E.symm p).val.1
               (-h, p.val) ∈ flowDomain F ∧ FlowSmoothAt S F (-h, p.val) ∧
               (E.symm p).val.2 = F.curve p.val (-h) ∧
               ∀ e ∈ S.smoothStructure.val, p.val ∈ e.source →
                 ∃ (g : Euclidean n → ℝ) (U : Set (Euclidean n)),
                   IsOpen U ∧ (e p.val).val ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
                   ∀ᶠ q in 𝓝 p, g (e q.val).val = (E.symm q).val.1
end JointTopology.Shell

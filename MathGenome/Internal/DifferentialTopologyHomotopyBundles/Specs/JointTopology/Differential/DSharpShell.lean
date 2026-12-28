import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHandleBlock
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.BoundaryTangentFlow

noncomputable section
namespace JointTopology.SharpShell
open SmoothManifolds MorseData HandleBlock Set TangentBundleData VectorFieldData
  BoundaryFlowData
open MaximalFlowData (CurveFamily)
universe u
variable {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M}

def height₂ (L : LocalModel S f p k q) (ε : ℝ) (x : M) :=
  ‖(L.e x).2‖^2 - ε/4

/-- Positive field time increases height. The field may be cut off away from the shell. -/
structure Adapted (L : LocalModel S f p k q) (ε : ℝ) (F : CurveFamily M) : Prop where
  smooth : ∃ (B : TangentBundleStructure S) (X : SmoothField B),
    IsTangentToBoundary X ∧ IsMaximalFamily X F
  complete : ∀ x t, t ∈ (F.interval x).carrier
  speed : ∀ x t, F.curve x t ∈ shell L ε → HasDerivAt (f ∘ F.curve x) 1 t
  transverse : ∀ x t, F.curve x t ∈ free L ε →
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (height₂ L ε ∘ F.curve x) v t

structure Retraction (L : LocalModel S f p k q) (ε : ℝ) (F : CurveFamily M)
    (τ : M → ℝ) : Prop where
  continuous : ContinuousOn τ (sublevel f (f p + ε))
  nonneg : ∀ x ∈ sublevel f (f p + ε), 0 ≤ τ x
  zero : ∀ x ∈ unionSet L ε, τ x = 0
  hit : ∀ x ∈ sublevel f (f p + ε), F.curve x (-τ x) ∈ unionSet L ε
  first : ∀ x ∈ sublevel f (f p + ε), ∀ t ∈ Ico 0 (τ x), F.curve x (-t) ∉ unionSet L ε
  drop : ∀ x ∈ sublevel f (f p + ε), ∀ t ∈ Icc 0 (τ x), f (F.curve x (-t)) = f x - t
  subset : unionSet L ε ⊆ sublevel f (f p + ε)
  homotopy : ∃ H : M × unitInterval → M,
    ContinuousOn H (sublevel f (f p + ε) ×ˢ univ) ∧
    (∀ x ∈ sublevel f (f p + ε), (∀ r : unitInterval,
      H (x,r) = F.curve x (-(r.val * τ x)) ∧ H (x,r) ∈ sublevel f (f p + ε)) ∧
      H (x,0) = x ∧ H (x,1) ∈ unionSet L ε) ∧
    ∀ x ∈ unionSet L ε, ∀ r, H (x,r) = x

def result : Prop :=
  ∀ {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n a M} {f : M → ℝ} {p : M} (L : LocalModel S f p k q) (ε : ℝ),
    IsSmoothReal S f → 0 < ε → Block L ε → ShellData L ε →
    (∃ F, Adapted L ε F) ∧ ∀ F, Adapted L ε F → ∃ τ, Retraction L ε F τ

end JointTopology.SharpShell

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCap
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace JointTopology.AnnulusCylinder
open Cap HandleData GlueData SmoothManifolds ModelData Set Filter Topology
open scoped ContDiff
universe u v

def Annular (N : Body.{u} 2) : Prop :=
  ∃ a : (Sphere 2 × unitInterval) ≃ₜ N.X,
    (∀ p, matchesAt (pair (ambient Subtype.val) (ambient Subtype.val))
      (charts N.smooth) a p) ∧
    ∀ p, a p ∈ boundary N.smooth ↔ p.2 = 0 ∨ p.2 = 1

def Presentation {X : Type v} [TopologicalSpace X] {k : ModelKind}
    (S : Manifold 2 k X) : Prop :=
  ∃ (q : _root_.Circle → ℝ → X) (e : _root_.Circle ≃ _root_.Circle),
    ContDiff ℝ ∞ (fun t : ℝ => (e (_root_.Circle.exp t) : ℂ)) ∧
    ContDiff ℝ ∞ (fun t : ℝ => (e.symm (_root_.Circle.exp t) : ℂ)) ∧
    (∀ y, ∃ a t, t ∈ Ico (0:ℝ) 1 ∧ q a t = y) ∧
    (∀ z : ℝ × ℝ, z.2 ∈ Ico (0:ℝ) 1 →
      ∃ W : Set (ℝ × ℝ), IsOpen W ∧ z ∈ W ∧
        openProduct (ambient Subtype.val) (charts S)
          (fun w : W => q (_root_.Circle.exp w.val.1) w.val.2)) ∧
    (∀ a b t s, t ∈ Ico (0:ℝ) 1 → s ∈ Ico (0:ℝ) 1 →
      (q a t = q b s ↔ t = s ∧ a = b)) ∧
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, q a (t+1) = q (e a) t

def presentType : Prop :=
  ∀ (L : Input.{u} 1) (V : Joined L), Full L → Annular L.M → Annular L.N →
    ∀ {X : Type v} [TopologicalSpace X] {k : ModelKind} (S : Manifold 2 k X)
      (f : V.space.Y → X), IsDiffeomorphism V.smooth S f → Presentation S
end JointTopology.AnnulusCylinder

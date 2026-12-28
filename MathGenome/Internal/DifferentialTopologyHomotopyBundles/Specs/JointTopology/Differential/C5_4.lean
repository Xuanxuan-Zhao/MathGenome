import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DWhitneyChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDoubles
import Mathlib.LinearAlgebra.Determinant

noncomputable section
namespace JointTopology.WhitneyMove
open DWhitneyChart.Model SmoothManifolds SmoothManifolds.ModelData Set
universe u v

/-- Sum of the two parametrizations in product coordinates. The input
permutation groups the two arc parameters first, then the two normal blocks.
It is fixed at both crossings, so any orientation correction is common. -/
def frameSum (m : ℕ) (g : ℝ → ℝ) (z : ProductSpace m) : ProductSpace m :=
  (alpha z.1.1 + beta g z.1.2, z.2)

/-- Ordered sheet determinant in the common product frame, with the same
permutation on the source coordinates at each crossing. -/
def frameDet (m : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ (frameSum m g) ((t,t),0)).toLinearMap

def signsType : Prop :=
  ∀ (m : ℕ) {g : ℝ → ℝ} {a b : ℝ}, IsProfile g a b →
    frameDet m g a ≠ 0 ∧ frameDet m g b ≠ 0 ∧
    Real.sign (frameDet m g a) = -Real.sign (frameDet m g b)

variable {m : ℕ} {j k : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]

def graph (g : ℝ → ℝ) (t : ℝ) (v : NormalBlock m) : ProductSpace m :=
  (beta g t, 0, v)

def moveType : Prop :=
  ∀ {m : ℕ} {j k : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m j M) (T : Manifold (2*m) k N)
    (f : M → N) (L R : Set M) (e : OpenPartialHomeomorph (ProductSpace m) N)
    (U : Set Plane) (g : ℝ → ℝ) (a b : ℝ),
    HasMarkedSheets S T f L R e U g a b →
    NoOtherBranches f L R e (region g a b) →
    ∀ W : Set N, IsOpen W → e '' (region g a b ×ˢ {(0,0)}) ⊆ W →
    ∃ (h : ℝ → ℝ) (ρ : NormalBlock m → ℝ) (F : ℝ → M → N),
      ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ tsupport h ⊆ times ∧
      (∀ t, 0 ≤ h t) ∧ (∀ t ∈ times, 0 < g t + h t) ∧
      ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ Metric.ball 0 1 ∧ (∀ v, ρ v ∈ Icc 0 1) ∧ ρ 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        IsSmoothImmersion S T (F s) ∧
        (∀ x ∉ R, F s x = f x) ∧
        (∀ x ∈ R, ∀ t ∈ times, ∀ v ∈ disk m, f x = e (graph g t v) →
          F s x = e ((t,g t + s*h t*ρ v),0,v)) ∧
        (∀ t ∈ tsupport h, ∀ v ∈ tsupport ρ,
          let z : ProductSpace m := ((t,g t + s*h t*ρ v),0,v)
          z ∈ e.source ∧ e z ∈ W ∧ f ⁻¹' {e z} ⊆ L ∪ R)) ∧
      F 0 = f ∧
      (∀ x y, DoubleData.DoublePair (F 1) x y ↔ DoubleData.DoublePair f x y ∧
        f x ≠ e (alpha a,0,0) ∧ f x ≠ e (alpha b,0,0)) ∧
      ∀ t ∈ ({a,b} : Set ℝ), ∃ x ∈ L, ∃ y ∈ R,
        DoubleData.DoublePair f x y ∧ f x = e (alpha t,0,0)

end JointTopology.WhitneyMove

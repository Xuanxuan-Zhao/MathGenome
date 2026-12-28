import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DRound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Compactness.Compact

noncomputable section
namespace JointTopology.RoundCompare
open scoped ContDiff
open Set
variable {Z : Type*} [TopologicalSpace Z]

/-- Half-difference w and half-sum s. The two old defining functions
are s+w and s-w. The seam parameter is left unchanged. -/
abbrev Scalar (Z : Type*) := Z → ℝ → ℝ → ℝ

def box (r w s : ℝ) := |w| < r ∧ |s| < r

/-- Local product data. Only germs along the seam matter. The derivative
is in the common inward direction. -/
structure Factor (Z : Type*) [TopologicalSpace Z] where
  val : Scalar Z
  pos : ∀ z, 0 < val z 0 0
  cont : ∀ z, ContinuousAt (fun p : Z × ℝ × ℝ => val p.1 p.2.1 p.2.2) (z,0,0)
  dc : ∀ z, ContinuousAt (fun p : Z × ℝ × ℝ => deriv (val p.1 p.2.1) p.2.2) (z,0,0)
  diff : ∀ z, ∀ᶠ p : Z × ℝ × ℝ in nhds (z,0,0), DifferentiableAt ℝ (val p.1 p.2.1) p.2.2

structure Faces (Z : Type*) [TopologicalSpace Z] where
  a : Factor Z
  b : Factor Z

/-- e is a common upper bound on the two widths. -/
structure Profile (e : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  bounds : ∀ x, |x| ≤ f x ∧ f x ≤ |x| + e
  slope : ∀ x, |deriv f x| ≤ 1
  tail : ∀ x, e ≤ |x| → f x = |x|

def mix (t x y : ℝ) := (1-t)*x+t*y

def level (σ : ℝ) (A B : Faces Z) {e : ℝ} (P Q : Profile e)
    (t : ℝ) (z : Z) (w s : ℝ) :=
  let u := (s+w)*mix t (A.a.val z w s) (B.a.val z w s)
  let v := (s-w)*mix t (A.b.val z w s) (B.b.val z w s)
  u+v-σ*mix t (P.f (u-v)) (Q.f (u-v))

/-- Test in arbitrary common seam parametrizations, including local charts.
The time and normal variables may vary with the chart parameters. -/
def SmoothFamily (A B : Faces Z) (r : ℝ) (F : ℝ → Scalar Z) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (z : E → Z) (x : E),
    (∀ C ∈ [A.a,A.b,B.a,B.b], ∀ w s, box r w s →
      ContDiffAt ℝ ∞ (fun p : E × ℝ × ℝ => C.val (z p.1) p.2.1 p.2.2) (x,w,s)) →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ w s, ContDiffAt ℝ ∞
      (fun p : (E × ℝ × ℝ) × ℝ => F p.1.2.1 (z p.1.1) p.1.2.2 p.2) ((x,t,w),s)

/-- A root in the product chart, smooth in every smooth seam parametrization. -/
def BoundaryGraph (A : Faces Z) (r : ℝ) (H : Scalar Z) (g : Z → ℝ → ℝ) : Prop :=
  (∀ z w, |w| < r → |g z w| < r ∧ H z w (g z w) = 0) ∧
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (z : E → Z) (x : E),
    (∀ C ∈ [A.a,A.b], ∀ w s, box r w s →
      ContDiffAt ℝ ∞ (fun p : E × ℝ × ℝ => C.val (z p.1) p.2.1 p.2.2) (x,w,s)) →
    ∀ w, |w| < r → ContDiffAt ℝ ∞ (fun p : E × ℝ => g (z p.1) p.2) (x,w)

/-- A smooth isotopy of the whole normal line, with smooth inverse.
Graph velocities are cut off away from the moving level. -/
def Transport (A B : Faces Z) (r δ : ℝ) (H : ℝ → Scalar Z) : Prop :=
  ∃ (g h : Z → ℝ → ℝ) (F G : ℝ → Scalar Z),
    BoundaryGraph A r (H 0) g ∧ BoundaryGraph B r (H 1) h ∧
    SmoothFamily A B r F ∧ SmoothFamily A B r G ∧
    (∀ z w s, F 0 z w s = s) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ z w,
      StrictMono (F t z w) ∧ Function.LeftInverse (G t z w) (F t z w) ∧
      Function.RightInverse (G t z w) (F t z w) ∧
      (∀ s, ¬ box δ w s → F t z w s = s) ∧
      (∀ s, ¬ box r w s → F t z w s = s) ∧
      (|w| < r → F t z w (g z w) = mix t (g z w) (h z w) ∧
        HasDerivAt (fun τ => F τ z w (g z w)) (h z w - g z w) t ∧
        ∀ s, |s| < r →
          (0 ≤ H 0 z w s ↔ g z w ≤ s) ∧ (0 ≤ H 1 z w s ↔ h z w ≤ s) ∧
          (0 ≤ H 0 z w s ↔ 0 ≤ H 1 z w (F 1 z w s)))

def comparison : Prop :=
  ∀ {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] (A B : Faces Z)
    (δ : ℝ), 0 < δ → ∃ r ε : ℝ, 0 < r ∧ r < δ ∧ 0 < ε ∧
    ∀ e : ℝ, 0 < e → e < ε → ∀ (P Q : Profile e) (σ : ℝ), |σ| = 1 →
      (∀ t ∈ Icc (0:ℝ) 1, ∀ z w s, box r w s →
        0 < deriv (level σ A B P Q t z w) s) ∧
      Transport A B r δ (level σ A B P Q)

end JointTopology.RoundCompare

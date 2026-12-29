import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ClosedDuality

noncomputable section
namespace JointExpansions.AN19.PositiveSquare
open BundleCalculus
variable {n : ℕ} {A : SmoothAtlas n} {B : FrameBundle A 1}

def Positive (m : ℝ) (P : BundleKernel B B) : Prop :=
  ∃ a, Principal m P a ∧ ∀ i x, x ∈ patch A i → ∀ ξ, ξ ≠ 0 →
    (a i (x,ξ) 0 0).im = 0 ∧ 0 < (a i (x,ξ) 0 0).re

def Factor (G : HermitianMetric B) (μ : PositiveDensity A) (m : ℝ)
    (P : BundleKernel B B) : Prop :=
  ∃ Q T M R : BundleKernel B B, IsBundlePsi (m/2) Q ∧ IsAdjoint G G μ Q T ∧
    Product T Q M ∧ IsBundlePsi (m-1) R ∧
    ∀ i j a b, P.val i j a b = M.val i j a b + R.val i j a b

/-- Evaluate the kernel on the partition of unity in both variables.
The output tests incorporate complex conjugation, the metric and the density. -/
def Form (L : FiniteLocalization A) (G : HermitianMetric B) (μ : PositiveDensity A)
    (P : BundleKernel B B) (u : BundleSection B) (z : ℂ) : Prop :=
  ∃ v w : (k : Fin L.count) → Tests A (L.idx k) 1,
    (∀ k x, x ∈ patch A (L.idx k) → ∀ a,
      v k a x = L.cut k x * chartValue u (L.idx k) x a) ∧
    (∀ k, DualTest G μ (L.idx k) (v k) (w k)) ∧
    z = ∑ i, ∑ j, bundleKernelAction P (L.idx i) (L.idx j) (v j) (w i)

def Expected.factorization : Prop :=
  ∀ {n : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] {B : FrameBundle A 1},
    IsScalarBundle B → ∀ (G : HermitianMetric B) (μ : PositiveDensity A)
      (m : ℝ) (P : BundleKernel B B), IsAdjoint G G μ P P →
      IsClassicalBundlePsi m P → Positive m P → Factor G μ m P

def Expected.lowerBound : Prop :=
  ∀ {n : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] {B : FrameBundle A 1},
    IsScalarBundle B → ∀ (G : HermitianMetric B) (μ : PositiveDensity A)
      (m : ℝ) (P : BundleKernel B B), IsAdjoint G G μ P P →
      IsClassicalBundlePsi m P → Positive m P → ∀ L : FiniteLocalization A,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BundleSection B, SmoothSection u →
        ∃ (v : ClosedSobolev B ((m-1)/2)) (z : ℂ), RepresentsSection u v.val ∧
          Form L G μ P u z ∧ z.im = 0 ∧ -C * closedSobolevNorm L v ^ 2 ≤ z.re

end JointExpansions.AN19.PositiveSquare

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ClosedDuality
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
open scoped QuotientGroup
namespace JointExpansions.AN19.Fredholm
open BundleCalculus Regularity ClosedDuality
variable {n q : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base]
  {D R : FrameBundle A q}

def Null (P : BundleKernel D R) (u : DistributionSection D) : Prop :=
  ∃ y, Acts P u y ∧ ∀ i a, y.val i a = 0

def Expected.kernel : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] {D R : FrameBundle A q}
    {m : ℝ} {P : BundleKernel D R}, IsBundlePsi m P → (∀ z, BundleEllipticAt m P z) →
    (∀ u, Null P u → SmoothOn Set.univ u) ∧
    (∀ (t : ℝ) (u : ClosedSobolev D t), Null P u.val → SmoothMember u) ∧
    ∀ (s : ℝ) (L : FiniteLocalization A), ∃ K : Submodule ℂ (Ambient L q),
      FiniteDimensional ℂ K ∧ ∀ x, x ∈ K ↔
        ∃ u : ClosedSobolev D (s+m), Null P u.val ∧ ClosedDuality.coords L u = x

/-- Riesz coordinates for the extension of the Hermitian integral pairing. -/
def Duality (L : FiniteLocalization A) (H : HermitianMetric R) (μ : PositiveDensity A)
    (s : ℝ) (Y : Submodule ℂ (Ambient L q)) (d : ClosedSobolev R (-s) ≃ Y) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ v, ‖d v‖ ≤ C * closedSobolevNorm L v ∧
    closedSobolevNorm L v ≤ C * ‖d v‖) ∧
  (∀ v w z a, ClosedDuality.coords L z = ClosedDuality.coords L v + (a : ℂ) • ClosedDuality.coords L w →
    d z = d v + a • d w) ∧
  ∀ (u : ClosedSobolev R s) v f g, SmoothSection f → SmoothSection g →
    RepresentsSection f u.val → RepresentsSection g v.val →
    inner ℂ (d v).val (ClosedDuality.coords L u) = hermitianPairing L H μ f g

def Expected.realization : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] {D R : FrameBundle A q}
    {m : ℝ} {P : BundleKernel D R}, IsBundlePsi m P → (∀ z, BundleEllipticAt m P z) →
    ∀ (s : ℝ) (L : FiniteLocalization A), ∃ X Y : Submodule ℂ (Ambient L q),
      (X : Set _) = Set.range (ClosedDuality.coords (B := D) (s := s+m) L) ∧
      (Y : Set _) = Set.range (ClosedDuality.coords (B := R) (s := s) L) ∧
      ∃ T : X →L[ℂ] Y,
        (∀ (u : ClosedSobolev D (s+m)) (x : X), x.val = ClosedDuality.coords L u →
          ∃ y : ClosedSobolev R s, Acts P u.val y.val ∧ (T x).val = ClosedDuality.coords L y) ∧
        IsClosed (Set.range T) ∧ FiniteDimensional ℂ T.ker ∧ FiniteDimensional ℂ (Y ⧸ T.range) ∧
        (∀ y : Y, ∃ v : ClosedSobolev R s, SmoothMember v ∧
          ∃ z : Y, z.val = ClosedDuality.coords L v ∧ y - z ∈ T.range) ∧
        ∀ (G : HermitianMetric D) (H : HermitianMetric R) (μ : PositiveDensity A),
          ∃ Q : BundleKernel R D, IsAdjoint G H μ P Q ∧ Proper m Q ∧
          ∃ d : ClosedSobolev R (-s) ≃ Y, Duality L H μ s Y d ∧
            (∀ v, (∀ x, inner ℂ (d v) (T x) = 0) ↔ Null Q v.val) ∧
            (∀ v : ClosedSobolev R (-s), Null Q v.val → SmoothMember v) ∧
            ∀ y : Y, ∃ v : ClosedSobolev R (-s), Null Q v.val ∧
              ∃ w : ClosedSobolev R s, w.val = v.val ∧ ∃ z : Y,
                z.val = ClosedDuality.coords L w ∧ y - z ∈ T.range

def Expected.closedImage : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] {D R : FrameBundle A q}
    {m : ℝ} {P : BundleKernel D R}, IsBundlePsi m P → (∀ z, BundleEllipticAt m P z) →
    ∀ (s : ℝ) (L : FiniteLocalization A),
    IsClosed {z : Ambient L q | ∃ (u : ClosedSobolev D (s+m)) (y : ClosedSobolev R s),
      Acts P u.val y.val ∧ ClosedDuality.coords L y = z}
end JointExpansions.AN19.Fredholm

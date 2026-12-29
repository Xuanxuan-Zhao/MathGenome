import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_02

open scoped ContDiff
namespace JointExpansions.AN19.Parametrix
open BundleCalculus MicrolocalInverse
variable {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q}

/-- Scalar multiplication of a chart test by a smooth function on the base. -/
def Weighted (φ : A.Base → ℂ) (i : A.Index) (u w : Tests A i q) : Prop :=
  ∀ a t, t ∈ patch A i → w a t = φ ((A.chart i).symm t) * u a t

/-- The output cutoff acts on the test density in the bilinear kernel pairing. -/
def LeftLocalized (φ : A.Base → ℂ) (K : BundleKernel D D) : Prop :=
  ∃ S : BundleKernel D D, Smooth S ∧ ∀ i j u v, ∃ w, Weighted (A := A) φ i v w ∧
    bundleKernelAction S i j u v = bundleKernelAction K i j u w

/-- The input cutoff acts on the section test. -/
def RightLocalized (φ : A.Base → ℂ) (K : BundleKernel D D) : Prop :=
  ∃ S : BundleKernel D D, Smooth S ∧ ∀ i j u v, ∃ w, Weighted (A := A) φ j u w ∧
    bundleKernelAction S i j u v = bundleKernelAction K i j w v

def Expected.globalInverse : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q} {m : ℝ}
    {P : BundleKernel D R}, Proper m P → (∀ z, BundleEllipticAt m P z) →
    ∃ B : BundleKernel R D, Proper (-m) B ∧
      ∃ E F, Error B P E ∧ Smooth E ∧ Error P B F ∧ Smooth F

def Expected.localized : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q} {m : ℝ}
    {P : BundleKernel D R}, Proper m P → ∀ V : Set A.Base, IsOpen V →
    (∀ z : PuncturedCotangent A, z.val.1 ∈ V → BundleEllipticAt m P z) →
    ∀ φ : A.Base → ℂ, HasCompactSupport φ → tsupport φ ⊆ V →
    (∀ i, ContDiffOn ℝ ∞ (fun t => φ ((A.chart i).symm t)) (patch A i : Set _)) →
    (∃ B : BundleKernel R D, Proper (-m) B ∧ ∃ E, Error B P E ∧ LeftLocalized φ E) ∧
    (∃ C : BundleKernel R D, Proper (-m) C ∧ ∃ F, Error P C F ∧ RightLocalized φ F)

end JointExpansions.AN19.Parametrix

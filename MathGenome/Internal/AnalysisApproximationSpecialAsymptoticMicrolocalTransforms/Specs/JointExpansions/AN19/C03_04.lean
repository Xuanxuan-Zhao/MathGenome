import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C03_03

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Regularity
open BundleCalculus
variable {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q}

/-- A finite chart expansion of the transpose applied to a test density. -/
def Transpose (P : BundleKernel D R) (i : A.Index) (v : Tests A i q)
    (N : ℕ) (j : Fin N → A.Index) (w : ∀ k, Tests A (j k) q) : Prop :=
  ∀ l f, bundleKernelAction P i l f v =
    ∑ k, ∑ a, testPairing (fun x => components D (j k) l f x a) (w k a)

/-- Distributional action by duality, independent of the expansion. -/
def Acts (P : BundleKernel D R) (u : DistributionSection D) (y : DistributionSection R) : Prop :=
  ∀ i v, (∃ N j w, Transpose P i v N j w) ∧
    ∀ N j w, Transpose P i v N j w →
      ∑ a, y.val i a (v a) = ∑ k, ∑ a, u.val (j k) a (w k a)

def Inside (V : Set A.Base) (i : A.Index) (f : TestSpace (patch A i)) : Prop :=
  tsupport f ⊆ (A.chart i).symm ⁻¹' V

def Local (V : Set A.Base) (s : ℝ) (u : DistributionSection D) : Prop :=
  ∀ i a f, Inside (A := A) V i f →
    MemLp (sobolevWeight s (localizedFourier (u.val i a) f)) 2 (euclideanVolume n)

/-- Every chart localization inside V has smooth zero extension. -/
def SmoothOn (V : Set A.Base) (u : DistributionSection D) : Prop :=
  ∀ i a f, Inside (A := A) V i f → ∃ g : E n → ℂ, ContDiff ℝ ∞ g ∧
    ∀ φ : P102.U4.WholeTests n ℂ, Integrable (fun x => g x * φ x) ∧
      JointAnalysis.AN11.localize (u.val i a) f φ = testPairing g φ

def BaseSmooth (A : SmoothAtlas n) (f : A.Base → ℂ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun t => f ((A.chart i).symm t)) (patch A i : Set _)

def Cut (A : SmoothAtlas n) (V : Set A.Base) (f : A.Base → ℂ) : Prop :=
  HasCompactSupport f ∧ tsupport f ⊆ V ∧ BaseSmooth A f

/-- Chart pieces of a cutoff, given by multiplication by smooth weights. -/
structure Pieces (A : SmoothAtlas n) (φ : A.Base → ℂ) where
  count : ℕ
  idx : Fin count → A.Index
  cut : ∀ k, TestSpace (patch A (idx k))
  factor : ∀ k, ∃ b, BaseSmooth A b ∧ liftCut A (idx k) (cut k) = b * φ
  total : ∀ x, ∑ k, liftCut A (idx k) (cut k) x = φ x

variable {φ : A.Base → ℂ}
def FiniteNorm (L : Pieces A φ) (s : ℝ) (u : DistributionSection D) : Prop :=
  ∀ k a, MemLp (sobolevWeight s (localizedFourier (u.val (L.idx k) a) (L.cut k)))
    2 (euclideanVolume n)

def cutNorm (L : Pieces A φ) (s : ℝ) (u : DistributionSection D) : ℝ :=
  Real.sqrt (∑ k, ∑ a, localSobolevSeminorm s (L.cut k) (u.val (L.idx k) a) ^ 2)

def Estimate (V : Set A.Base) (m : ℝ) (P : BundleKernel D R) : Prop :=
  ∀ φ, Cut A V φ → Nonempty (Pieces A φ) ∧
    ∀ L : Pieces A φ, ∃ ψ χ, Cut A V ψ ∧ Cut A Set.univ χ ∧
      ∃ J : Pieces A ψ, ∃ K : Pieces A χ, ∀ N s : ℝ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ u y, Acts P u y → FiniteNorm J s y → FiniteNorm K (-N) u →
          FiniteNorm L (s+m) u ∧
          cutNorm L (s+m) u ≤ C * (cutNorm J s y + cutNorm K (-N) u)

namespace Expected
def action : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q} {m : ℝ}
    {P : BundleKernel D R}, Proper m P → ∀ u, ∃! y, Acts P u y

def regularity : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q} {m : ℝ}
    {P : BundleKernel D R}, Proper m P → ∀ V : Set A.Base, IsOpen V →
    (∀ z : PuncturedCotangent A, z.val.1 ∈ V → BundleEllipticAt m P z) →
    Estimate V m P ∧ ∀ u y, Acts P u y →
      (∀ s, Local V s y → Local V (s+m) u) ∧ (SmoothOn V y ↔ SmoothOn V u)

def closedEstimate : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] {D R : FrameBundle A q}
    {m : ℝ} {P : BundleKernel D R}, Proper m P → (∀ z, BundleEllipticAt m P z) →
    Nonempty (FiniteLocalization A) ∧ ∀ L : FiniteLocalization A, ∀ N s : ℝ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u y, Acts P u y →
        ∀ (hy : memManifoldLocalSobolev s y) (hu : memManifoldLocalSobolev (-N) u),
        ∃ h : memManifoldLocalSobolev (s+m) u,
          closedSobolevNorm L ⟨u,h⟩ ≤
            C * (closedSobolevNorm L ⟨y,hy⟩ + closedSobolevNorm L ⟨u,hu⟩)
end Expected
end JointExpansions.AN19.Regularity

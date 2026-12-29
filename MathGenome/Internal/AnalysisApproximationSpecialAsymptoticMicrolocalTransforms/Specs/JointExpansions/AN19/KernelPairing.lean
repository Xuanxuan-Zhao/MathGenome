import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ManifoldData
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests

noncomputable section
open TopologicalSpace JointAnalysis.AN07
namespace JointExpansions.AN19.KernelPairing

abbrev Form {n m : ℕ} (U : Opens (E n)) (V : Opens (E m)) :=
  TestSpace U →ₗ[ℂ] TestSpace V →ₗ[ℂ] ℂ

def Separate {n m : ℕ} {U : Opens (E n)} {V : Opens (E m)} (B : Form U V) :=
  (∀ u, Continuous fun v => B v u) ∧ (∀ v, Continuous (B v))

def EuclideanSpec : Prop :=
  ∀ (n m : ℕ) (U : Opens (E n)) (V : Opens (E m)) (B : Form U V),
    Separate B ↔ ∃! K : DistributionSpace (productOpen U V),
      ∀ (v : TestSpace U) (u : TestSpace V) (φ : TestSpace (productOpen U V)),
        (∀ x y, φ (concat x y) = v x * u y) → B v u = K φ

def RectangleSpec : Prop :=
  ∀ (n m : ℕ) (U : Opens (E n)) (V : Opens (E m)) (B : Form U V),
    Separate B ↔ ∃! K : RectangleTest U V →L[ℂ] ℂ,
      ∀ v u, B v u = K (productTest v u)

variable {n m p q : ℕ} {X : SmoothAtlas n} {Y : SmoothAtlas m}
  (D : FrameBundle Y q) (R : FrameBundle X p)

abbrev LocalForms := (i : X.Index) → (j : Y.Index) → Fin p → Fin q →
  Form (patch X i) (patch Y j)

def outWeight (i k : X.Index) (a c : Fin p) (x : E n) : ℂ :=
  R.S i k x a c * (absJacobian (transition X i k) x : ℂ)

def inWeight (j l : Y.Index) (b d : Fin q) (y : E m) : ℂ :=
  D.S l j (transition Y j l y) d b

/-- Compatibility on elementary tests alone, in each pair of frames. -/
def Compatible (B : LocalForms (X := X) (Y := Y) (p := p) (q := q)) : Prop :=
  ∀ i j k l a b (v : TestSpace (patch X i)) (u : TestSpace (patch Y j)),
    tsupport v ⊆ overlap X k i → tsupport u ⊆ overlap Y l j →
    ∀ (w : Fin p → TestSpace (patch X k)) (t : Fin q → TestSpace (patch Y l)),
    (∀ c, ⇑(w c) = (overlap X i k).indicator (fun x =>
      outWeight R i k a c x * v (transition X i k x))) →
    (∀ d, ⇑(t d) = (overlap Y j l).indicator (fun y =>
      inWeight D j l b d y * u (transition Y j l y))) →
    B i j a b v u = ∑ c, ∑ d, B k l c d (w c) (t d)

def PatchedSpec : Prop :=
  ∀ {n m p q : ℕ} {X : SmoothAtlas n} {Y : SmoothAtlas m}
    (D : FrameBundle Y q) (R : FrameBundle X p)
    (B : LocalForms (X := X) (Y := Y) (p := p) (q := q)),
    ((∀ i j a b, Separate (B i j a b)) ∧ Compatible D R B) ↔
    ∃! K : BundleKernel D R, ∀ i j a b v u,
      B i j a b v u = K.val i j a b (productTest v u)

def HalfSpec : Prop :=
  ∀ {n m p q : ℕ} {X : SmoothAtlas n} {Y : SmoothAtlas m}
    (D H : FrameBundle Y q) (R G : FrameBundle X p),
    IsHalfDensityTwist D H → IsHalfDensityTwist R G →
    ∀ i j k l a b c d x y, x ∈ overlap X i k → y ∈ overlap Y j l →
      outWeight G i k a c x * inWeight H j l b d y =
      (Real.sqrt (absJacobian (transition X i k) x *
        absJacobian (transition Y j l) y) : ℂ) *
      R.S i k x a c * inWeight D j l b d y

end JointExpansions.AN19.KernelPairing

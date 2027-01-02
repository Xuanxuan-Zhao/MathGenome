import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GraphPeak

noncomputable section
open Metric Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.SheetFrames
open Geometry GraphPeak
abbrev G := Space ≃L[ℝ] Space
variable {N : Manifold} {h : RiemannianMetric N}

def Centered (h : RiemannianMetric N) (x : N) (e : OpenPartialHomeomorph Space N)
    (R : ℝ) : Prop :=
  0 < R ∧ e 0 = x ∧ ball 0 R ⊆ e.source ∧
  ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e (ball 0 R) ∧
  ContMDiffOn N.model 𝓘(ℝ, Space) ∞ e.symm (e '' ball 0 R) ∧
  ∀ v : Space, scaledMetric h 1 e v v 0 = @inner ℝ Plane _ v.1 v.1 + v.2*v.2

def affine (e : OpenPartialHomeomorph Space N) (y : Space) (A : G) :=
  (A.toHomeomorph.trans (Homeomorph.addLeft y)).toOpenPartialHomeomorph.trans e

def D (t : Sheet h) (e : OpenPartialHomeomorph Space N) (p : t.S)
    (v : Tangent t.S p) : Space :=
  mfderiv t.S.model 𝓘(ℝ, Space) (e.symm ∘ t.f) p v

def Adapted (e : OpenPartialHomeomorph Space N) (y : Space) (t : Sheet h)
    (p : t.S) (A : G) : Prop :=
  e y = t.f p ∧
  (∀ v : Space, scaledMetric h 1 e (A v) (A v) y =
    @inner ℝ Plane _ v.1 v.1 + v.2*v.2) ∧
  ∀ v, (D t (affine e y A) p v).2 = 0

def FrameLimit (a : ℕ → G) (A : G) : Prop :=
  Tendsto (fun n => (a n).toContinuousLinearMap) atTop (𝓝 A.toContinuousLinearMap) ∧
  Tendsto (fun n => (a n).symm.toContinuousLinearMap) atTop (𝓝 A.symm.toContinuousLinearMap)

def Ortho (A : G) : Prop :=
  ∀ v : Space, @inner ℝ Plane _ (A v).1 (A v).1 + (A v).2*(A v).2 =
    @inner ℝ Plane _ v.1 v.1 + v.2*v.2

def centeredExists : Prop :=
  ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ (h : RiemannianMetric N) (x : N),
    ∃ e R, Centered h x e R

def framesExist : Prop :=
  ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ (h : RiemannianMetric N) (x : N)
    (e : OpenPartialHomeomorph Space N) (R : ℝ), Centered h x e R →
    ∀ (t : ℕ → Sheet h) (y : ℕ → Space) (p : ∀ n, (t n).S),
    Tendsto y atTop (𝓝 0) → (∀ n, e (y n) = (t n).f (p n)) →
    (∀ n, y n ∈ ball 0 R) →
    ∃ (σ : ℕ → ℕ) (a : ℕ → G) (A : G), StrictMono σ ∧
      (∀ n, Adapted e (y (σ n)) (t (σ n)) (p (σ n)) (a n)) ∧ FrameLimit a A ∧ Ortho A

def changeD : Prop :=
  ∀ (N : Manifold) (h : RiemannianMetric N) (x : N) (e : OpenPartialHomeomorph Space N)
    (R : ℝ), Centered h x e R → ∀ (y : Space), y ∈ ball 0 R →
    ∀ (t : Sheet h) (p : t.S), e y = t.f p → ∀ (A : G) v,
      D t (affine e y A) p v = A.symm (D t e p v)

def rotate : Prop :=
  ∀ (N : Manifold) (h : RiemannianMetric N) (x : N) (e : OpenPartialHomeomorph Space N)
    (R : ℝ), Centered h x e R → ∀ A : G, Ortho A →
      ∃ r, Centered h x (affine e 0 A) r
end IndexGeometry.GEO12.SheetFrames

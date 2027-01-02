import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_01

noncomputable section
namespace IndexGeometry.GEO12.Heat.C03_02
open Geometry Sobolev MeasureTheory Set
local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M

variable {M : Manifold} {E : SmoothBundle M ℂ} {g : RiemannianMetric M}
abbrev ScalarKernel (M : Manifold) := ℝ → M → M → ℝ

def evolve (μ : Volume g) (K : ScalarKernel M) (f : M → ℝ) (t : ℝ) (x : M) :=
  if t = 0 then f x else ∫ y, K t x y * f y ∂μ.ν.μ

def Fundamental (μ : Volume g) (K : ScalarKernel M) : Prop :=
  (∀ t, 0 < t → Continuous (Function.uncurry (K t))) ∧
  ∀ f : M → ℝ, Continuous f →
    ContinuousOn (Function.uncurry (evolve μ K f)) (Ici 0 ×ˢ univ) ∧
    ScalarSolves g (evolve μ K f) ∧
    ∀ t, 0 < t → ScalarActs g μ K t f (evolve μ K f t)

def Conservation (μ : Volume g) (K : ScalarKernel M) : Prop :=
  (∀ t, 0 < t → ∀ x, (∀ y, 0 ≤ K t x y) ∧
    (∫ y, K t x y ∂μ.ν.μ) = 1 ∧ (∫ y, K t y x ∂μ.ν.μ) = 1) ∧
  (∀ t, 0 ≤ t → ∀ a : ℝ, evolve μ K (fun _ => a) t = fun _ => a) ∧
  ∀ (f : M → ℝ), Integrable f μ.ν.μ → ∀ t, 0 ≤ t →
    (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ evolve μ K f t x)

def IntegralPreserved (μ : Volume g) (K : ScalarKernel M) : Prop :=
  ∀ f : M → ℝ, Integrable f μ.ν.μ → ∀ t, 0 ≤ t →
    Integrable (evolve μ K f t) μ.ν.μ ∧
    (∫ x, evolve μ K f t x ∂μ.ν.μ) = ∫ x, f x ∂μ.ν.μ

def scalar : Prop :=
  ∀ {M : Manifold}, Closed M → 1 ≤ M.dim → ∀ (g : RiemannianMetric M) (μ : Volume g),
    (∃ K, Fundamental μ K) ∧
    ∀ K, Fundamental μ K → Conservation μ K ∧ IntegralPreserved μ K

def Lower (A : Data E) (c : ℝ) : Prop :=
  ∀ x v, -c * (A.h.h x v v).re ≤ (A.h.h x (A.V x v) v).re

def ContinuousField (f : Field E) : Prop :=
  ∀ a i, ContinuousOn (fun x => E.coord a x (f x) i) (E.patch a)

def Classical (A : Data E) (u : ℝ → Field E) : Prop :=
  Solves A u ∧ ∀ a i, ContinuousOn
    (fun z : ℝ × M => E.coord a z.2 (u z.1 z.2) i) (Ici 0 ×ˢ E.patch a)

def domination : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g)
    (K : ScalarKernel M), Fundamental μ K → ∀ c : ℝ, 0 ≤ c → Lower A c →
    (∀ u, Classical A u → ∀ t, 0 ≤ t → ∀ x,
      Sobolev.length A.h (u t) x ≤ Real.exp (c*t) *
        evolve μ K (Sobolev.length A.h (u 0)) t x) ∧
    (∀ f : Field E, ContinuousField f → ∃ u, Classical A u ∧ u 0 = f) ∧
    ∀ u, Classical A u → ∀ R : ℝ, (∀ x, Sobolev.length A.h (u 0) x ≤ R) →
      ∀ t, 0 ≤ t → ∀ x, Sobolev.length A.h (u t) x ≤ Real.exp (c*t) * R

end IndexGeometry.GEO12.Heat.C03_02

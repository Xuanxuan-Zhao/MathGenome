import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Hypersurfaces
import Mathlib.Data.EReal.Basic

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENat Manifold
namespace IndexGeometry.GEO12.Morse
open Dirichlet Hypersurface
local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

def q (J : H →L[ℝ] L) (c : ℝ) (x y : H) :=
  inner ℝ x y - c * inner ℝ (J x) (J y)

def Modes {I : Type} (J : H →L[ℝ] L) (c : ℝ) (u : I → H) (ev : I → ℝ) : Prop :=
  Orthonormal ℝ (J ∘ u) ∧
  (Submodule.span ℝ (range (J ∘ u))).topologicalClosure = ⊤ ∧
  (Submodule.span ℝ (range u)).topologicalClosure = ⊤ ∧
  (∀ i j, i ≠ j → inner ℝ (u i) (u j) = 0) ∧
  (∀ i, -c < ev i ∧ ∀ v, q J c (u i) v = ev i * inner ℝ (J (u i)) (J v)) ∧
  ∀ R, {i | ev i ≤ R}.Finite

variable {S N : Manifold} [CompactSpace S] {g : RiemannianMetric N}
  (A : Hypersurface S N g) (P : Geometry.ChartPartition S)

def Identifies (J : H →L[ℝ] L) (c : ℝ) : Prop :=
  ∃ e : A.FormDomain P ≃ H, ∀ x y, A.formQ P x y = q J c (e x) (e y)

def SmoothFrame (n : ℕ) : Prop :=
  ∃ u : Fin n → Test S, ∀ a : Fin n → ℝ, a ≠ 0 →
    (∑ i, ∑ j, a i * a j * A.smoothQ P (u i) (u j)) < 0

def resultType : Prop :=
  ∀ (S N : Manifold) [CompactSpace S] (g : RiemannianMetric N)
    (A : Hypersurface S N g), A.minimal → ∀ P : Geometry.ChartPartition S,
    ∃ (d : PositiveDensity S) (_ : d.value = Geometry.volumeDensity A.induced)
      (ν : Sobolev.DensityMeasure d) (c : ℝ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (J : H →L[ℝ] Lp ℝ 2 ν.μ),
      Realization A.induced ν.μ (fun x => -A.potential x) c J ∧ Identifies A P J c ∧
      ∃ (I : Type) (_ : Countable I) (u : I → H) (ev : I → ℝ),
        Modes J c u ev ∧
        (A.stable P ↔ 0 ≤ ⨅ i, (ev i : EReal)) ∧
        (A.stable P ↔ ∀ f, 0 ≤ A.smoothQ P f f) ∧
        {i | ev i < 0}.Finite ∧
        let n := Nat.card {i // ev i < 0}
        A.morseIndex P = (n : ℕ∞) ∧
        (∃ v : Fin n → A.FormDomain P, A.negativeFrame P v) ∧
        SmoothFrame A P n ∧ ∀ m, SmoothFrame A P m → m ≤ n

/-- Coordinate area and the measure in the weak Dirichlet construction. -/
def VolumeInput : Prop :=
  ∀ (S N : Manifold) [CompactSpace S] (g : RiemannianMetric N)
    (A : Hypersurface S N g) (P : Geometry.ChartPartition S),
    ∃ (d : PositiveDensity S) (_ : d.value = Geometry.volumeDensity A.induced)
      (ν : Sobolev.DensityMeasure d),
      ∀ F : S → ℝ, Continuous F → A.integrate P F = ∫ x, F x ∂ν.μ

def PotentialInput : Prop :=
  ∀ (S N : Manifold) [CompactSpace S] (g : RiemannianMetric N)
    (A : Hypersurface S N g), A.minimal → ScalarOn S univ (fun x => -A.potential x)

/-- Extend the core lift to smooth functions with zero boundary values. -/
def LiftInput : Prop :=
  ∀ (S N : Manifold) [CompactSpace S] (g : RiemannianMetric N)
    (A : Hypersurface S N g) (P : Geometry.ChartPartition S)
    (d : PositiveDensity S), d.value = Geometry.volumeDensity A.induced →
    ∀ (ν : Sobolev.DensityMeasure d),
    (∀ F : S → ℝ, Continuous F → A.integrate P F = ∫ x, F x ∂ν.μ) →
    ScalarOn S univ (fun x => -A.potential x) →
    ∀ B : ℝ, 0 ≤ B → (∀ x, |-A.potential x| ≤ B) → ∀ c : ℝ, B + 1 < c →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (J : H →L[ℝ] Lp ℝ 2 ν.μ), Realization A.induced ν.μ (fun x => -A.potential x) c J →
    ∃ f : Test S → H, DenseRange f ∧
      (∀ v w, A.smoothQ P v w = q J c (f v) (f w)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ v w, A.h1DistSq P v w ≤ dist (f v) (f w) ^ 2 ∧
        dist (f v) (f w) ^ 2 ≤ C * A.h1DistSq P v w

end IndexGeometry.GEO12.Morse

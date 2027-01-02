import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Yamabe
open Geometry

def a (n : ℕ) : ℝ := 4 * ((n : ℝ) - 1) / ((n : ℝ) - 2)
def p (n : ℕ) : ℝ := ((n : ℝ) + 2) / ((n : ℝ) - 2)
def q (n : ℕ) : ℝ := p n + 1
def c (n : ℕ) : ℝ := ((n : ℝ) - 2) / 4

variable {M : Manifold}

def L₀ (g₀ : RiemannianMetric M) (u : M → ℝ) (x : M) : ℝ :=
  -a M.dim * laplacian g₀ u x + scalar g₀ x * u x

/-- Riemannian density in the chart centred at b, with no orientation sign. -/
def coordinateDensity (g : RiemannianMetric M) (b x : M) : ℝ :=
  let G : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
    Matrix.of fun i j => g.g x (chartFrame b x i) (chartFrame b x j)
  Real.sqrt G.det

def integral (P : ChartPartition M) (g : RiemannianMetric M) (f : M → ℝ) : ℝ :=
  ∑' i : P.indices,
    let b := P.center i
    let e := extChartAt M.model b
    ∫ z in e '' P.piece i, f (e.symm z) * coordinateDensity g b (e.symm z)

/-- At g₀ this is the initial volume V. -/
def volume (P : ChartPartition M) (g : RiemannianMetric M) : ℝ :=
  integral P g (fun _ => 1)

def r (P : ChartPartition M) (g : RiemannianMetric M) : ℝ :=
  integral P g (scalar g) / volume P g

def smoothMetrics (I : Set ℝ) (g : ℝ → RiemannianMetric M) : Prop :=
  ∀ U : Set M, IsOpen U → ∀ X Y, VectorFieldOn M U X → VectorFieldOn M U Y →
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => (g z.1).g z.2 (X z.2) (Y z.2)) (I ×ˢ U)

/-- Metric initial value problem on the specified time interval.
Conformality and constancy of volume are consequences. -/
def flow (P : ChartPartition M) (I : Set ℝ) (g₀ : RiemannianMetric M)
    (g : ℝ → RiemannianMetric M) : Prop :=
  Closed M ∧ 3 ≤ M.dim ∧ 0 ∈ I ∧ I.OrdConnected ∧ I ⊆ Set.Ici 0 ∧
  (∃ t ∈ I, 0 < t) ∧ smoothMetrics I g ∧ g 0 = g₀ ∧
  ∀ t ∈ I, ∀ (x : M) (v w : Tangent M x),
    HasDerivWithinAt (fun s => (g s).g x v w)
      (-(scalar (g t) x - r P (g t)) * (g t).g x v w) I t

def conformal (g₀ g : RiemannianMetric M) (u : M → ℝ) : Prop :=
  ∀ x : M, 0 < u x ∧ ∀ v w : Tangent M x,
    g.g x v w = (u x) ^ (4 / ((M.dim : ℝ) - 2) : ℝ) * g₀.g x v w

def factor (I : Set ℝ) (g₀ : RiemannianMetric M) (g : ℝ → RiemannianMetric M)
    (u : ℝ → M → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
    (fun z : ℝ × M => u z.1 z.2) (I ×ˢ Set.univ) ∧
  (∀ x, u 0 x = 1) ∧ ∀ t ∈ I, conformal g₀ (g t) (u t)

end IndexGeometry.GEO12.Yamabe

namespace Specs.IndexGeometry.GEO12.Yamabe
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Yamabe

def coefficientType := ℕ → ℝ
def operatorType := {M : Manifold} → RiemannianMetric M → (M → ℝ) → M → ℝ
def integralType := {M : Manifold} → ChartPartition M → RiemannianMetric M → (M → ℝ) → ℝ
def functionalType := {M : Manifold} → ChartPartition M → RiemannianMetric M → ℝ
def flowType := {M : Manifold} → ChartPartition M → Set ℝ → RiemannianMetric M →
  (ℝ → RiemannianMetric M) → Prop
def conformalType := {M : Manifold} → RiemannianMetric M → RiemannianMetric M → (M → ℝ) → Prop
def factorType := {M : Manifold} → Set ℝ → RiemannianMetric M → (ℝ → RiemannianMetric M) →
  (ℝ → M → ℝ) → Prop
def aValue : coefficientType := @a
def pValue : coefficientType := @p
def qValue : coefficientType := @q
def cValue : coefficientType := @c
def L₀Value : operatorType := @L₀
def integralValue : integralType := @integral
def volumeValue : functionalType := @volume
def rValue : functionalType := @r
def flowValue : flowType := @flow
def conformalValue : conformalType := @conformal
def factorValue : factorType := @factor
end Specs.IndexGeometry.GEO12.Yamabe

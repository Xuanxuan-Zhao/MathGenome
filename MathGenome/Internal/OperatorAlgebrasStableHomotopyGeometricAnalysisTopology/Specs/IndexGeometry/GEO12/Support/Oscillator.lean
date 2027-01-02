import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.VerticalSymbol
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
open MeasureTheory LineDeriv
open scoped InnerProductSpace
namespace IndexGeometry.GEO12.Vertical
variable {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (e : OrthonormalBasis (Fin r) ℝ V)

def numberOp (r : ℕ) : Op r := ∑ i, (epsilon i).comp (iota i)

def hamiltonian (f : SchwartzMap V (Fiber r)) : SchwartzMap V (Fiber r) :=
  (∑ i, (position e i (position e i f) - ∂_{e i} (∂_{e i} f))) +
  2 • SchwartzMap.postcompCLM (numberOp r) f - r • f

def ground (r : ℕ) (x : V) : Fiber r :=
  EuclideanSpace.single ∅ (Real.exp (-(‖x‖^2)/2) : ℂ)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def squareGraph : Set (Hilbert V r × Hilbert V r) :=
  {p | ∃ y, (p.1,y) ∈ Bosc e ∧ (y,p.2) ∈ Bosc e}

def level (n : ℕ) : Set (Hilbert V r) :=
  {x | (x, (2*n : ℕ) • x) ∈ squareGraph e}

def Blocks : Prop :=
  Dense (↑(Submodule.span ℂ (⋃ n, level e n)) : Set (Hilbert V r)) ∧
  ∀ n, FiniteDimensional ℂ (Submodule.span ℂ (level e n)) ∧
    ∀ x ∈ level e n, ∃ f : SchwartzMap V (Fiber r),
      f.toLp 2 volume = x ∧ (oscillator e f).toLp 2 volume ∈ level e n

def SelfAdjointGraph : Prop :=
  Dense (Prod.fst '' Bosc e) ∧
  ∀ x y : Hilbert V r, (x,y) ∈ Bosc e ↔
    ∀ u v : Hilbert V r, (u,v) ∈ Bosc e → ⟪v,x⟫_ℂ = ⟪u,y⟫_ℂ

def SquareClosure : Prop :=
  squareGraph e = closure (Set.range fun f : SchwartzMap V (Fiber r) =>
    (f.toLp 2 volume, (hamiltonian e f).toLp 2 volume))

def Gap : Prop :=
  ∀ (x : Hilbert V r) (a : ℂ), x ≠ 0 → a ≠ 0 → (x,a • x) ∈ squareGraph e →
    ∃ n : ℕ, 0 < n ∧ a = 2 * n

def GaussianKernel : Prop :=
  (∀ x : V, grading r (ground r x) = ground r x) ∧
  (∀ (g : V ≃ₗᵢ[ℝ] V) (x : V), ground r (g x) = ground r x) ∧
  ∃ w : Hilbert V r, w ≠ 0 ∧ (⇑w =ᵐ[volume] ground r) ∧
    ∀ x : Hilbert V r, (x,0) ∈ Bosc e ↔ ∃ z : ℂ, x = z • w

end IndexGeometry.GEO12.Vertical
namespace Specs.IndexGeometry.GEO12.Vertical
open _root_.IndexGeometry.GEO12.Vertical

def square : Prop :=
  ∀ {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin r) ℝ V) (f : SchwartzMap V (Fiber r)),
    oscillator e (oscillator e f) = hamiltonian e f

def spectral : Prop :=
  ∀ {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin r) ℝ V) [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V], Blocks e ∧ SelfAdjointGraph e ∧ SquareClosure e ∧ Gap e ∧ GaussianKernel e

def rankZero : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin 0) ℝ V) [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V], (∀ x : V, x = 0) ∧ (∀ x : Fiber 0, grading 0 x = x) ∧
      Bosc e = {p | p.2 = 0} ∧ Module.finrank ℂ (Hilbert V 0) = 1
end Specs.IndexGeometry.GEO12.Vertical

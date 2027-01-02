import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Isothermal
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed

noncomputable section
open scoped Manifold ContDiff Topology Matrix.Norms.Operator
open Complex Filter
namespace IndexGeometry.GEO12.Hopf
open Geometry MapEnergy Isothermal
variable {M N : Manifold}

abbrev Chart (M : Manifold) := OpenPartialHomeomorph M Plane
def xy (z : ℂ) : Plane := ![z.re, z.im]
def complexCoord (p : Plane) : ℂ := ⟨p 0, p 1⟩
def axis (e : Chart M) (i : Fin 2) (x : M) : Tangent M x :=
  (mfderiv M.model 𝓘(ℝ, Plane) e x).inverse (Pi.single i 1)
def partialU (u : M → N) (e : Chart M) (i : Fin 2) (x : M) :=
  differential u x (axis e i x)
def coefficient (h : RiemannianMetric N) (u : M → N) (e : Chart M) (x : M) : ℂ :=
  let X := partialU u e 0 x
  let Y := partialU u e 1 x
  let B := h.g (u x)
  ⟨(B X X - B Y Y) / 4, -(B X Y) / 2⟩
def uz (u : M → N) (e : Chart M) (a : N) (x : M) (i : Fin N.dim) : ℂ :=
  ⟨components a (u x) (partialU u e 0 x) i / 2,
   -(components a (u x) (partialU u e 1 x) i) / 2⟩

def framed (u : M → N) (e : Chart M) (x : M) : Prop :=
  ∃ (s : Set ℂ) (G : ℂ → Matrix (Fin N.dim) (Fin N.dim) ℂ) (v : ℂ → Fin N.dim → ℂ),
    IsOpen s ∧ complexCoord (e x) ∈ s ∧ ContDiffOn ℝ ∞ G s ∧ DifferentiableOn ℂ v s ∧
    ∀ z ∈ s, xy z ∈ e.target ∧ u (e.symm (xy z)) ∈ (extChartAt N.model (u x)).source ∧
      IsUnit (G z) ∧ uz u e (u x) (e.symm (xy z)) = (G z).mulVec (v z)

def regularMinimal (h : RiemannianMetric N) (u : M → N) (x : M) : Prop :=
  Function.Injective (differential u x) ∧ meanCurvatureVector h u x = 0

def result : Prop :=
  ∀ {M N : Manifold} (n : M.dim = 2), (∀ x : M, x ∈ M.model.interior M) →
  ∀ (o : Orientation M) (g : RiemannianMetric M) (h : RiemannianMetric N) (u : M → N),
    let C := fun e : Chart M => ∃ p, Coordinates M n g (some o) p e
    (harmonic g h u →
      (∀ e, C e → DifferentiableOn ℂ (fun z => coefficient h u e (e.symm (xy z)))
        (xy ⁻¹' e.target)) ∧
      (∀ e f, C e → C f → ∀ x ∈ e.source ∩ f.source,
        let t := fun z => complexCoord (f (e.symm (xy z)))
        DifferentiableAt ℂ t (complexCoord (e x)) ∧
        coefficient h u e x = coefficient h u f x * deriv t (complexCoord (e x)) ^ 2) ∧
      ((∀ e, C e → ∀ x ∈ e.source, coefficient h u e x = 0) ↔ weaklyConformal g h u) ∧
      (∀ e, C e → ∀ x ∈ e.source, framed u e x) ∧
      (weaklyConformal g h u → ∀ x : M, (∃ y ∈ connectedComponent x, u y ≠ u x) →
        (differential u x ≠ 0 → regularMinimal h u x) ∧
        ∀ᶠ y in 𝓝[≠] x, regularMinimal h u y)) ∧
    (weaklyConformal g h u → minimalImmersion h u → harmonic g h u)
end IndexGeometry.GEO12.Hopf

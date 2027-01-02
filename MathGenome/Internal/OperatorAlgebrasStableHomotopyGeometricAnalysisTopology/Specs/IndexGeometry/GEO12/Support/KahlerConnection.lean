import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Exterior
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
open scoped Manifold ContDiff Matrix
namespace IndexGeometry.GEO12.Kahler
open Geometry Forms
variable {M : Manifold} {A : ComplexAtlas M} {E : SmoothBundle M ℂ} {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def differential (H : M → Mat n) (x : M) (v : Tangent M x) : Mat n :=
  Matrix.of fun i j => mfderiv M.model 𝓘(ℝ, ℂ) (fun y => H y i j) x v

def form (A : ComplexAtlas M) (H : M → Mat n) (x : M) (v : Tangent M x) : Mat n :=
  (H x)⁻¹ * ((2 : ℂ)⁻¹ • (differential H x v -
    Complex.I • differential H x (complexStructure A x v)))

/-- Metric equation and vanishing (0,1) component on real tangent vectors. -/
def ChernAt (A : ComplexAtlas M) (H : M → Mat n) (x : M)
    (B : Tangent M x → Mat n) : Prop :=
  ∀ v, differential H x v = (B v)ᴴ * H x + H x * B v ∧
    B (complexStructure A x v) = Complex.I • B v

def induced (A : ComplexAtlas M) (H : M → Mat n) (x : M)
    (B : Tangent M x → Mat n) : Prop :=
  ChernAt A (fun y => ((H y)⁻¹)ᵀ) x (fun v => -(B v)ᵀ) ∧
  ChernAt A (fun y => Matrix.of fun (_ _ : Fin 1) => (H y).det) x
    (fun v => Matrix.of fun (_ _ : Fin 1) => (B v).trace)

def gramH (F : HolomorphicBundle A E) (h : E.Metric) (a x : M) : Mat E.rank :=
  Matrix.of fun i j => h.h x ((F.coord a x).symm (Pi.single j 1))
    ((F.coord a x).symm (Pi.single i 1))

def Represents (F : HolomorphicBundle A E) (D : E.Connection)
    (B : M → ∀ x : M, Tangent M x → Mat E.rank) : Prop :=
  ∀ a U, IsOpen U → ∀ s, E.SectionOn U s → ∀ x ∈ U ∩ F.patch a, ∀ v i,
    F.coord a x (covD D s x v) i =
      @id ℂ (mfderiv M.model 𝓘(ℝ, ℂ) (fun y => F.coord a y (s y) i) x v) +
      ((B a x v).mulVec (F.coord a x (s x))) i

/-- The cyclic exterior derivative formula on local vector fields. -/
def IsKahler (A : ComplexAtlas M) (g : RiemannianMetric M) : Prop :=
  (∀ x u v, g.g x (complexStructure A x u) (complexStructure A x v) = g.g x u v) ∧
  let omegaForm := fun (X Y : TangentField M) (x : M) => g.g x (complexStructure A x (X x)) (Y x)
  ∀ U, IsOpen U → ∀ X Y Z : TangentField M, VectorFieldOn M U X →
    VectorFieldOn M U Y → VectorFieldOn M U Z → ∀ x ∈ U,
    d (omegaForm Y Z) x (X x) + d (omegaForm Z X) x (Y x) + d (omegaForm X Y) x (Z x) =
    omegaForm (bracket X Y) Z x + omegaForm (bracket Y Z) X x + omegaForm (bracket Z X) Y x

def axis (A : ComplexAtlas M) (a : M) (i : Fin A.n) : TangentField M :=
  fun x => chartVector A a x (Pi.single i 1)

/-- Identify a real tangent vector with its (1,0) projection. -/
def tangentGram (A : ComplexAtlas M) (g : RiemannianMetric M) (a x : M) : Mat A.n :=
  Matrix.of fun i j =>
    let u := axis A a j x
    let w := axis A a i x
    ((g.g x u w : ℂ) - Complex.I * g.g x (complexStructure A x u) w) / 2

def restriction (A : ComplexAtlas M) (g : RiemannianMetric M) (a x : M)
    (v : Tangent M x) : Mat A.n :=
  Matrix.of fun i j => @id (Space A.n)
    (mfderiv M.model 𝓘(ℝ, Space A.n) (A.chart a) x (leviCivita g (axis A a j) x v)) i

end IndexGeometry.GEO12.Kahler

namespace Specs.IndexGeometry.GEO12.Kahler
open _root_.IndexGeometry.GEO12 Geometry Forms _root_.IndexGeometry.GEO12.Kahler

def metricExists : Prop := ∀ {M : Manifold} (E : SmoothBundle M ℂ), Nonempty E.Metric

def chern : Prop := ∀ {M : Manifold} {A : ComplexAtlas M} {E : SmoothBundle M ℂ}
    (F : HolomorphicBundle A E) (h : E.Metric),
    (∃ D : E.Connection, Integration.Compatible D h ∧
      Represents F D (fun a => form A (gramH F h a))) ∧
    ∀ a x, x ∈ F.patch a →
      let H := gramH F h a
      (∀ B, ChernAt A H x B ↔ B = form A H x) ∧ induced A H x (form A H x)

def parallel : Prop := ∀ {M : Manifold} (A : ComplexAtlas M) (g : RiemannianMetric M),
  IsKahler A g →
  (∀ U, IsOpen U → ∀ Y : TangentField M, VectorFieldOn M U Y → ∀ x ∈ U, ∀ v,
    leviCivita g (fun y => complexStructure A y (Y y)) x v =
      complexStructure A x (leviCivita g Y x v)) ∧
  ∀ a x, x ∈ (A.chart a).source →
    let H := tangentGram A g a
    let B := restriction A g a x
    B = form A H x ∧ ChernAt A H x B ∧ induced A H x B
end Specs.IndexGeometry.GEO12.Kahler

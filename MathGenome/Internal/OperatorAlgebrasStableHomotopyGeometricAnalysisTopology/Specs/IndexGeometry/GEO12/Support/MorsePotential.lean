import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC04_03

namespace Specs.IndexGeometry.GEO12.Morse
def potentialInputType : Prop := _root_.IndexGeometry.GEO12.Morse.PotentialInput
end Specs.IndexGeometry.GEO12.Morse

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Morse
open Geometry Bundle Filter
variable {M N : Manifold}

abbrev Form (x : M) := Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ

abbrev FourForm (y : N) :=
  Tangent N y →ₗ[ℝ] Tangent N y →ₗ[ℝ] Form y

/-- The first two slots are the two repeated normal arguments.
The last pair is traced in the ambient metric. -/
def CurvatureComponents (G : RiemannianMetric N) : Prop :=
  ∃ T : ∀ y : N, FourForm y,
    (∀ y u v w z, rm G y u v w z = T y v w u z) ∧
    ∀ (p : N) (b : ∀ y : N, Frame N y), FrameOn N (Sobolev.chart p).source b →
      ∀ i j k l, ScalarOn N (Sobolev.chart p).source (fun y =>
      T y (b y i) (b y j)
        (b y k) (b y l))

def freeze (p y : N) (w : Tangent N y) : TangentField N := fun z =>
  (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model p) z).inverse (components p y w)

def symbol (G : RiemannianMetric N) (p y : N) (k : Fin N.dim)
    (v w : Tangent N y) : ℝ :=
  components p y (leviCivita G (freeze p y w) y v) k

def ConnectionComponents (G : RiemannianMetric N) : Prop :=
  ∀ p : N, ∃ Γ : Fin N.dim → ∀ y : N, Form y,
    (∀ y ∈ (Sobolev.chart p).source, ∀ k v w, symbol G p y k v w = Γ k y v w) ∧
    ∀ (b : ∀ y : N, Frame N y), FrameOn N (Sobolev.chart p).source b →
      ∀ k i j, ScalarOn N (Sobolev.chart p).source (fun y =>
      Γ k y (b y i) (b y j))

def transition (p q y : N) : Model N →L[ℝ] Model N :=
  (trivializationAt (Model N) (TangentSpace N.model) p).coordChangeL ℝ
    (trivializationAt (Model N) (TangentSpace N.model) q) y

def FrozenChange (G : RiemannianMetric N) : Prop :=
  ∀ p y, y ∈ (Sobolev.chart p).source → ∀ v w : Tangent N y,
    components y y (leviCivita G (freeze p y w) y v) =
      (mvfderiv N.model (transition p y) y v (components p y w) +
       components y y (leviCivita G (Geometry.extend y w) y v) : Model N)

/-- Local properties of the Koszul operator used in both ambient calculations. -/
structure LeviCalculus (G : RiemannianMetric N) : Prop where
  smooth : ∀ U : Set N, IsOpen U → ∀ X Y : TangentField N,
    VectorFieldOn N U X → VectorFieldOn N U Y → VectorFieldOn N U (nabla G X Y)
  linear : ∀ U : Set N, IsOpen U → ∀ Y : TangentField N,
    VectorFieldOn N U Y → ∀ y ∈ U, ∃ L : Tangent N y →ₗ[ℝ] Tangent N y,
      ∀ v, leviCivita G Y y v = L v
  add : ∀ U : Set N, IsOpen U → ∀ Y Z : TangentField N,
    VectorFieldOn N U Y → VectorFieldOn N U Z → ∀ y ∈ U, ∀ v,
      leviCivita G (Y + Z) y v = leviCivita G Y y v + leviCivita G Z y v
  leibniz : ∀ U : Set N, IsOpen U → ∀ (f : N → ℝ) (Y : TangentField N),
    ScalarOn N U f → VectorFieldOn N U Y → ∀ y ∈ U, ∀ v,
      leviCivita G (f • Y) y v = f y • leviCivita G Y y v + d f y v • Y y
  local_eq : ∀ y : N, ∀ Y Z : TangentField N, (∀ᶠ z in nhds y, Y z = Z z) →
    ∀ v, leviCivita G Y y v = leviCivita G Z y v

end IndexGeometry.GEO12.Morse

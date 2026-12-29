import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff

namespace A056.SmoothLink

/- All fields use ambient representatives. Only values on the surface and
arguments tangent there are geometric. The tangent plane field T is fixed
by the ranges of chart differentials. Compactness, nonemptiness and a
choice of orientation are separate hypotheses when needed. -/

/-- Open parameter domains give embedded patches without boundary. -/
def Embedded : ∀ {n : ℕ}, ℕ → Set (E n) → (E n → Submodule ℝ (E n)) → Prop :=
  fun {n} d S T => ∀ x ∈ S, ∃ (D : Set (E d)) (O : Set (E n)) (p : E d → E n),
    IsOpen D ∧ IsOpen O ∧ x ∈ O ∧ p '' D = S ∩ O ∧
    Topology.IsEmbedding (D.domRestrict p) ∧ ContDiffOn ℝ ∞ p D ∧
    ∀ a ∈ D, Function.Injective (fderiv ℝ p a) ∧ (fderiv ℝ p a).range = T (p a)

def IsLink : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → Prop :=
  fun {m} S T => 1 ≤ m ∧ S ⊆ Metric.sphere 0 1 ∧ Embedded (m-1) S T

/-- Smoothness by local ambient extension. -/
def Smooth : ∀ {n : ℕ}, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], Set (E n) → (E n → F) → Prop :=
  fun {_} {_} [_] [_] S f => ∀ x ∈ S, ∃ g, ContDiffAt ℝ ∞ g x ∧
    Filter.EventuallyEq (nhdsWithin x S) f g

def TangentField : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → Prop :=
  fun S T Y => Smooth S Y ∧ ∀ x ∈ S, Y x ∈ T x

def UnitNormal : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → Prop :=
  fun S T ν => Smooth S ν ∧ ∀ x ∈ S, ‖ν x‖ = 1 ∧ ν x ∈ (T x)ᗮ

def LinkNormal : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → (E (m+1) → E (m+1)) → Prop :=
  fun S T ν => UnitNormal S T ν ∧ ∀ x ∈ S, ⟪ν x, x⟫_ℝ = 0

def project : ∀ {n : ℕ}, (E n → Submodule ℝ (E n)) → E n → E n →L[ℝ] E n :=
  fun T x => (T x).starProjection

def metric : ∀ {n : ℕ}, (E n → Submodule ℝ (E n)) → E n → E n → E n → ℝ :=
  fun T x v w => ⟪project T x v, project T x w⟫_ℝ

/-- Only the restriction of the within derivative to tangent directions is used. -/
def shape : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → E n → E n → E n :=
  fun S T ν x v => -(fderivWithin ℝ ν S x (project T x v))

/-- For tangent v and a smooth tangent field Y, h(v,Y). -/
def normalComponent : ∀ {n : ℕ}, Set (E n) → (E n → E n) → (E n → E n) → E n → E n → ℝ :=
  fun S ν Y x v => ⟪fderivWithin ℝ Y S x v, ν x⟫_ℝ

/-- Use the tangent extension obtained by projecting the constant second argument. -/
def secondForm : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → E n → (Fin 2 → E n) → ℝ :=
  fun S T ν x a =>
    normalComponent S ν (fun y => project T y (a 1)) x (project T x (a 0))

def connection : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → (E n → E n) → E n → E n :=
  fun S T X Y x => project T x (fderivWithin ℝ Y S x (X x))

def bracket : ∀ {n : ℕ}, Set (E n) → (E n → E n) → (E n → E n) → E n → E n :=
  fun S X Y x => fderivWithin ℝ Y S x (X x) - fderivWithin ℝ X S x (Y x)

def curvature : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → (E n → E n) → (E n → E n) → E n → E n :=
  fun S T X Y Z x =>
    connection S T X (connection S T Y Z) x -
    connection S T Y (connection S T X Z) x -
    connection S T (bracket S X Y) Z x

/-- Pointwise orthonormal basis, used only for contractions. -/
def frame : ∀ {n : ℕ}, ∀ (T : E n → Submodule ℝ (E n)) (x : E n), Fin (Module.finrank ℝ (T x)) → E n :=
  fun T x i => (stdOrthonormalBasis ℝ (T x) i : T x)

def gradient : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → ℝ) → E n → E n :=
  fun S T f x => ∑ i, fderivWithin ℝ f S x (frame T x i) • frame T x i

/-- Covariant tensors are tested on tangent tuples. -/
def IsTensor : ∀ {n k : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → Prop :=
  fun {_ k} S T h => ∀ x ∈ S,
    ∃ b : MultilinearMap ℝ (fun _ : Fin k => T x) ℝ,
      ∀ a : Fin k → T x, h x (fun i => a i) = b a

/-- Derivative index first. Apply the tensor Leibniz rule to projected constant fields. -/
def covariant : ∀ {n k : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → E n → (Fin (k+1) → E n) → ℝ :=
  fun {n k} S T h x a =>
    let Y : Fin k → E n → E n := fun i y => project T y (a i.succ)
    let X := fun y => project T y (a 0)
    let b := fun i => Y i x
    fderivWithin ℝ (fun y => h y (fun i => Y i y)) S x (X x) -
      ∑ i, h x (Function.update b i (connection S T X (Y i) x))

def laplacian : ∀ {n k : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → E n → (Fin k → E n) → ℝ :=
  fun S T h x a => ∑ i, covariant S T (covariant S T h) x
    (Fin.cons (frame T x i) (Fin.cons (frame T x i) a))

def scalarLaplacian : ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → ℝ) → E n → ℝ :=
  fun S T f x => laplacian (k := 0) S T (fun y _ => f y) x Fin.elim0

def tensorNorm : ∀ {n k : ℕ}, (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → E n → ℝ :=
  fun {_ k} T h x => Real.sqrt
    (∑ a : Fin k → Fin (Module.finrank ℝ (T x)), (h x (fun i => frame T x (a i))) ^ 2)

def linkArea : ∀ {m : ℕ}, Set (E (m+1)) → Measure (E (m+1)) :=
  fun {m} S => (H ((m-1 : ℕ) : ℝ)).restrict S

def regularCone : ∀ {m : ℕ}, Set (E (m+1)) → Set (E (m+1)) :=
  fun S => {y | ∃ r : ℝ, 0 < r ∧ ∃ x ∈ S, y = r • x}

/-- T denotes the cone tangent field, separate from the tangent field on S. -/
def IsRegularCone : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → Prop :=
  fun {m} S T => Embedded m (regularCone S) T

def coneMetric : ∀ {m : ℕ}, (E (m+1) → Submodule ℝ (E (m+1))) → E (m+1) → E (m+1) → E (m+1) → ℝ :=
  fun T => metric T

/-- Use a smooth unit normal on the punctured cone. -/
def coneShape : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → (E (m+1) → E (m+1)) → E (m+1) → E (m+1) → E (m+1) :=
  fun S T ν => shape (regularCone S) T ν

def coneArea : ∀ {m : ℕ}, Set (E (m+1)) → Measure (E (m+1)) :=
  fun {m} S => (H (m : ℝ)).restrict (regularCone S)

def linkIntegral : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → ℝ) → ℝ :=
  fun S f => ∫ x, f x ∂linkArea S

def coneIntegral : ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → ℝ) → ℝ :=
  fun S f => ∫ x, f x ∂coneArea S

end A056.SmoothLink

namespace A056.SmoothLinkSpec

def EmbeddedType := ∀ {n : ℕ}, ℕ → Set (E n) → (E n → Submodule ℝ (E n)) → Prop
def IsLinkType := ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → Prop
def SmoothType := ∀ {n : ℕ}, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], Set (E n) → (E n → F) → Prop
def TangentFieldType := ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → Prop
def UnitNormalType := ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → Prop
def LinkNormalType := ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → (E (m+1) → E (m+1)) → Prop
def projectType := ∀ {n : ℕ}, (E n → Submodule ℝ (E n)) → E n → E n →L[ℝ] E n
def metricType := ∀ {n : ℕ}, (E n → Submodule ℝ (E n)) → E n → E n → E n → ℝ
def shapeType := ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → E n → E n → E n
def normalComponentType := ∀ {n : ℕ}, Set (E n) → (E n → E n) → (E n → E n) → E n → E n → ℝ
def secondFormType := ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → E n → (Fin 2 → E n) → ℝ
def connectionType := ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → (E n → E n) → E n → E n
def bracketType := ∀ {n : ℕ}, Set (E n) → (E n → E n) → (E n → E n) → E n → E n
def curvatureType := ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → E n) → (E n → E n) → (E n → E n) → E n → E n
def frameType := ∀ {n : ℕ}, ∀ (T : E n → Submodule ℝ (E n)) (x : E n), Fin (Module.finrank ℝ (T x)) → E n
def gradientType := ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → ℝ) → E n → E n
def IsTensorType := ∀ {n k : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → Prop
def covariantType := ∀ {n k : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → E n → (Fin (k+1) → E n) → ℝ
def laplacianType := ∀ {n k : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → E n → (Fin k → E n) → ℝ
def scalarLaplacianType := ∀ {n : ℕ}, Set (E n) → (E n → Submodule ℝ (E n)) → (E n → ℝ) → E n → ℝ
def tensorNormType := ∀ {n k : ℕ}, (E n → Submodule ℝ (E n)) → (E n → (Fin k → E n) → ℝ) → E n → ℝ
def linkAreaType := ∀ {m : ℕ}, Set (E (m+1)) → Measure (E (m+1))
def regularConeType := ∀ {m : ℕ}, Set (E (m+1)) → Set (E (m+1))
def IsRegularConeType := ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → Prop
def coneMetricType := ∀ {m : ℕ}, (E (m+1) → Submodule ℝ (E (m+1))) → E (m+1) → E (m+1) → E (m+1) → ℝ
def coneShapeType := ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → Submodule ℝ (E (m+1))) → (E (m+1) → E (m+1)) → E (m+1) → E (m+1) → E (m+1)
def coneAreaType := ∀ {m : ℕ}, Set (E (m+1)) → Measure (E (m+1))
def linkIntegralType := ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → ℝ) → ℝ
def coneIntegralType := ∀ {m : ℕ}, Set (E (m+1)) → (E (m+1) → ℝ) → ℝ

end A056.SmoothLinkSpec

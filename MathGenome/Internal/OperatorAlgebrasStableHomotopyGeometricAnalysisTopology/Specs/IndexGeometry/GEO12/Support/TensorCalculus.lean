import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ImmersionTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.AtlasComparison
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section
open scoped Manifold ContDiff Topology
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry
namespace Specs.IndexGeometry.GEO12.TensorCalculus

def metricDual : Prop := ∀ (M : Manifold) (g : RiemannianMetric M) (x : M)
    (f : Cotangent M x) (v : Tangent M x), g.g x v (sharp g x f) = f v

def compatible : Prop := ∀ (M : Manifold) (g : RiemannianMetric M) (U : Set M), IsOpen U →
  ∀ X Y Z : TangentField M, VectorFieldOn M U X → VectorFieldOn M U Y → VectorFieldOn M U Z →
  ∀ x ∈ U, d (fun y => g.g y (Y y) (Z y)) x (X x) =
    g.g x (nabla g X Y x) (Z x) + g.g x (Y x) (nabla g X Z x)

def torsionFree : Prop := ∀ (M : Manifold) (g : RiemannianMetric M) (U : Set M), IsOpen U →
  ∀ X Y : TangentField M, VectorFieldOn M U X → VectorFieldOn M U Y →
  ∀ x ∈ U, nabla g X Y x - nabla g Y X x = bracket X Y x

def firstSkew : Prop := ∀ (M : Manifold) (g : RiemannianMetric M) (x : M)
    (u v w z : Tangent M x), rm g x u v w z = -rm g x v u w z

def coordinate_symmetry : Prop := ∀ {M : Manifold} (g : RiemannianMetric M) (x : M)
    (u v : Tangent M x),
    leviCivita g (extend x v) x u = leviCivita g (extend x u) x v

def compatible_coord : Prop := ∀ {M : Manifold} (g : RiemannianMetric M) (x : M)
    (v : Tangent M x) (i j : Fin M.dim),
    d (fun y => g.g y (coordField x i y) (coordField x j y)) x v =
      g.g x (leviCivita g (coordField x i) x v) (basis x j) +
      g.g x (basis x i) (leviCivita g (coordField x j) x v)

def christoffel : Prop := ∀ {M : Manifold} (g : RiemannianMetric M) (x : M)
    (u v : Tangent M x) (i : Fin M.dim),
    g.g x (basis x i) (leviCivita g (extend x v) x u) =
      (d (fun y => g.g y (extend x v y) (coordField x i y)) x u +
       d (fun y => g.g y (coordField x i y) (extend x u y)) x v -
       d (fun y => g.g y (extend x u y) (extend x v y)) x (basis x i)) / 2

def bundle_swap : Prop := ∀ {M : Manifold} (x : M) {K : Type} [RCLike K] {E : SmoothBundle M K}
    (D : E.Connection) (X Y : TangentField M) (s : Sec E),
    bundleCurvature D X Y s x = -bundleCurvature D Y X s x

def curvatureIdentities : Prop := ∀ (M : Manifold) (g : RiemannianMetric M)
    (x : M) (u v w z : Tangent M x),
    rm g x u v w z = -rm g x u v z w ∧
    rm g x u v w z = rm g x w z u v ∧
    rm g x u v w z + rm g x v w u z + rm g x w u v z = 0 ∧
    ricci g x u v = ricci g x v u

def connectionSmooth : Prop := ∀ (M : Manifold) (g : RiemannianMetric M)
    (U : Set M), IsOpen U → ∀ X Y : TangentField M, VectorFieldOn M U X →
    VectorFieldOn M U Y → VectorFieldOn M U (nabla g X Y)

end Specs.IndexGeometry.GEO12.TensorCalculus

namespace IndexGeometry.GEO12.TensorCalculus

def curvatureDerivative {M : Manifold} (g : RiemannianMetric M)
    (X Y Z W : TangentField M) (x : M) : Tangent M x :=
  nabla g X (curvature g Y Z W) x - curvature g Y Z (nabla g X W) x -
    curvature g (nabla g X Y) Z W x - curvature g Y (nabla g X Z) W x

end IndexGeometry.GEO12.TensorCalculus

namespace Specs.IndexGeometry.GEO12.TensorCalculus
open _root_.IndexGeometry.GEO12.TensorCalculus

def secondBianchi : Prop := ∀ (M : Manifold) (g : RiemannianMetric M)
    (U : Set M), IsOpen U → ∀ X Y Z W : TangentField M,
    VectorFieldOn M U X → VectorFieldOn M U Y → VectorFieldOn M U Z →
    VectorFieldOn M U W → ∀ x ∈ U,
    curvatureDerivative g X Y Z W x + curvatureDerivative g Y Z X W x +
      curvatureDerivative g Z X Y W x = 0

end Specs.IndexGeometry.GEO12.TensorCalculus

namespace IndexGeometry.GEO12.TensorCalculus
/-- Evaluation of a covector derivative on test fields. The same operation
applies again to this evaluation to take a second derivative. -/
def dualD {M : Manifold} (g : RiemannianMetric M) (X : TangentField M)
    (A : TangentField M → M → ℝ) (Z : TangentField M) (x : M) :=
  d (A Z) x (X x) - A (nabla g X Z) x

abbrev ricciDerivative {M : Manifold} := @Transport.DRic M
end IndexGeometry.GEO12.TensorCalculus

namespace Specs.IndexGeometry.GEO12.TensorCalculus
open _root_.IndexGeometry.GEO12.TensorCalculus

def dualCommutator : Prop := ∀ (M : Manifold) (g : RiemannianMetric M)
    (U : Set M), IsOpen U → ∀ (X Y Z : TangentField M) (α : ∀ y, Cotangent M y),
    VectorFieldOn M U X → VectorFieldOn M U Y → VectorFieldOn M U Z →
    CovectorFieldOn M U α → ∀ x ∈ U,
    let A := fun (V : TangentField M) y => α y (V y)
    dualD g X (dualD g Y A) Z x - dualD g Y (dualD g X A) Z x -
      dualD g (bracket X Y) A Z x = -α x (curvature g X Y Z x)

def contractedBianchi : Prop := ∀ (M : Manifold) (g : RiemannianMetric M)
    (x : M) (z : Tangent M x),
    traceMetric g x (fun u v => ricciDerivative g x u v z) =
      (1 / 2 : ℝ) * d (scalar g) x z

end Specs.IndexGeometry.GEO12.TensorCalculus

namespace IndexGeometry.GEO12.TensorCalculus
variable {M : Manifold} {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type}

/-- Differentiate a scalar evaluation and correct for each argument. -/
def slotD (D : ∀ i, TangentField M → S i → S i) (X : TangentField M)
    (A : (∀ i, S i) → M → ℝ) (V : ∀ i, S i) (x : M) :=
  d (A V) x (X x) - ∑ i, A (Function.update V i (D i X (V i))) x

abbrev CovTensor (M : Manifold) (ι : Type) :=
  ∀ x : M, MultilinearMap ℝ (fun _ : ι => Tangent M x) ℝ

def tensorEval (T : CovTensor M ι) (V : ι → TangentField M) (x : M) :=
  T x (fun i => V i x)

def tensorOn (U : Set M) (T : CovTensor M ι) :=
  ∀ B : Set M, IsOpen B → B ⊆ U → ∀ V : ι → TangentField M,
    (∀ i, VectorFieldOn M B (V i)) → ScalarOn M B (tensorEval T V)
end IndexGeometry.GEO12.TensorCalculus

namespace Specs.IndexGeometry.GEO12.TensorCalculus
open _root_.IndexGeometry.GEO12.TensorCalculus

def covariantCommutator : Prop := ∀ (M : Manifold) (g : RiemannianMetric M)
    (ι : Type) [Fintype ι] [DecidableEq ι] (U : Set M), IsOpen U →
    ∀ (X Y : TangentField M) (T : CovTensor M ι) (V : ι → TangentField M),
    VectorFieldOn M U X → VectorFieldOn M U Y → tensorOn U T →
    (∀ i, VectorFieldOn M U (V i)) → ∀ x ∈ U,
    let D := fun _ : ι => nabla g
    let A := tensorEval T
    slotD D X (slotD D Y A) V x - slotD D Y (slotD D X A) V x -
      slotD D (bracket X Y) A V x =
      -∑ i, T x (Function.update (fun j => V j x) i (curvature g X Y (V i) x))

end Specs.IndexGeometry.GEO12.TensorCalculus

namespace IndexGeometry.GEO12.TensorCalculus
variable {M : Manifold}

abbrev OneForm (M : Manifold) := ∀ x : M, Cotangent M x
def raised (g : RiemannianMetric M) (α : OneForm M) : TangentField M :=
  fun x => sharp g x (α x)
def covectorD (g : RiemannianMetric M) (X : TangentField M) (α : OneForm M) :
    OneForm M := fun x => g.g x (nabla g X (raised g α) x)

def coframe (a : M) (i : Fin M.dim) : OneForm M := fun y =>
  (LinearMap.proj i : Model M →ₗ[ℝ] ℝ).comp
    (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model a) y).toLinearMap

section AlongMap
variable {N : Manifold} (f : M → N)
abbrev Along := Transport.Along f

abbrev pull := Transport.pulled f

abbrev push := Transport.pushed f

def patch (a : N) := f ⁻¹' (extChartAt N.model a).source
def coeff (S : Along f) (a : N) (i : Fin N.dim) (y : M) := coframe a i (f y) (S y)

def AlongOn (U : Set M) (S : Along f) :=
  ∀ a i, ScalarOn M (U ∩ patch f a) (coeff f S a i)

def alongD (h : RiemannianMetric N) (X : TangentField M) (S : Along f) : Along f := fun y =>
  ∑ i, (d (coeff f S (f y) i) y (X y) -
    covectorD h (extend (f y) (push f X y)) (coframe (f y) i) (f y) (S y)) • basis (f y) i

def alongCurvature (h : RiemannianMetric N) (X Y : TangentField M) (S : Along f) : Along f :=
  alongD f h X (alongD f h Y S) - alongD f h Y (alongD f h X S) - alongD f h (bracket X Y) S

variable {f} (h : RiemannianMetric N)
def alongPair (S T : Along f) (y : M) := h.g (f y) (S y) (T y)

abbrev AlongDual (f : M → N) := ∀ x, Cotangent N (f x)
def raiseAlong (α : AlongDual f) : Along f := fun x => sharp h (f x) (α x)
def lowerAlong (S : Along f) : AlongDual f := fun x => h.g (f x) (S x)
def dualAlongD (f : M → N) (X : TangentField M) (α : AlongDual f) : AlongDual f :=
  lowerAlong h (alongD f h X (raiseAlong h α))

variable (g : RiemannianMetric M)
def Isometric (f : M → N) : Prop :=
  Immersion M N f ∧ ∀ x u v, h.g (f x) (mfderiv M.model N.model f x u)
    (mfderiv M.model N.model f x v) = g.g x u v

def normal (f : M → N) (x : M) (v : Tangent N (f x)) :=
  ∀ u : Tangent M x, h.g (f x) v (mfderiv M.model N.model f x u) = 0

def secondForm (f : M → N) (X Y : TangentField M) : Along f :=
  alongD f h X (push f Y) - push f (nabla g X Y)

def tangentPart (f : M → N) (x : M) (v : Tangent N (f x)) : Tangent M x :=
  Transport.tanPart g h f x v

def normalPart (f : M → N) (x : M) (v : Tangent N (f x)) : Tangent N (f x) :=
  Transport.norPart g h f x v

def shape (f : M → N) (S : Along f) (X : TangentField M) : TangentField M :=
  fun y => -tangentPart h g f y (alongD f h X S y)
def normalD (f : M → N) (X : TangentField M) (S : Along f) : Along f :=
  fun y => normalPart h g f y (alongD f h X S y)

def secondDerivative (f : M → N) (X Y Z : TangentField M) : Along f :=
  normalD h g f X (secondForm h g f Y Z) -
    secondForm h g f (nabla g X Y) Z - secondForm h g f Y (nabla g X Z)

def ambientR (f : M → N) (X Y Z : TangentField M) (x : M) :=
  Transport.RAt h (f x) (push f X x) (push f Y x) (push f Z x)

end AlongMap

/-- Real multilinear evaluations with independent source, target and bundle slots.
Complex fibers are regarded as real vector spaces. -/
inductive Slot (M : Manifold)
  | tangent
  | cotangent
  | bundle (E : SmoothBundle M ℝ) (D : E.Connection)
  | complex (E : SmoothBundle M ℂ) (D : E.Connection)
  | along (N : Manifold) (h : RiemannianMetric N) (f : M → N) (hf : Smooth M N f)
  | alongDual (N : Manifold) (h : RiemannianMetric N) (f : M → N) (hf : Smooth M N f)

namespace Slot
def fiber (s : Slot M) (x : M) : Type := match s with
  | .tangent => Tangent M x
  | .cotangent => Cotangent M x
  | .bundle E _ => E.fiber x
  | .complex E _ => RestrictScalars ℝ ℂ (E.fiber x)
  | .along N _ f _ => Tangent N (f x)
  | .alongDual N _ f _ => Cotangent N (f x)

instance group (s : Slot M) (x : M) : AddCommGroup (s.fiber x) := by
  cases s <;> simp only [fiber] <;> infer_instance
instance moduleReal (s : Slot M) (x : M) : Module ℝ (s.fiber x) := by
  cases s with
  | tangent => exact inferInstanceAs (Module ℝ (Tangent M x))
  | cotangent => exact inferInstanceAs (Module ℝ (Cotangent M x))
  | bundle E _ => exact E.module x
  | complex E _ => exact inferInstanceAs (Module ℝ (RestrictScalars ℝ ℂ (E.fiber x)))
  | along N _ f _ => exact inferInstanceAs (Module ℝ (Tangent N (f x)))
  | alongDual N _ f _ => exact inferInstanceAs (Module ℝ (Cotangent N (f x)))

abbrev Field (s : Slot M) := ∀ x : M, s.fiber x

def regular (U : Set M) : (s : Slot M) → s.Field → Prop
  | .tangent => VectorFieldOn M U
  | .cotangent => CovectorFieldOn M U
  | .bundle E _ => E.SectionOn U
  | .complex E _ => E.SectionOn U
  | .along _ _ f _ => AlongOn f U
  | .alongDual _ h f _ => fun α => AlongOn f U (raiseAlong h α)

def derivative (g : RiemannianMetric M) :
    (s : Slot M) → TangentField M → s.Field → s.Field
  | .tangent => nabla g
  | .cotangent => covectorD g
  | .bundle _ D => bundleNabla D
  | .complex _ D => bundleNabla D
  | .along _ h f _ => alongD f h
  | .alongDual _ h f _ => dualAlongD h f

def comm (g : RiemannianMetric M) (s : Slot M) (X Y : TangentField M)
    (V : s.Field) (x : M) : s.fiber x :=
  derivative g s X (derivative g s Y V) x - derivative g s Y (derivative g s X V) x -
    derivative g s (bracket X Y) V x

variable {ι : Type} (s : ι → Slot M)
abbrev Tensor := ∀ x : M, MultilinearMap ℝ (fun i => (s i).fiber x) ℝ
def evaluate (T : Tensor s) (V : ∀ i, (s i).Field) (x : M) := T x (fun i => V i x)
def smoothOn (U : Set M) (T : Tensor s) :=
  ∀ B : Set M, IsOpen B → B ⊆ U → ∀ V : ∀ i, (s i).Field,
    (∀ i, regular B (s i) (V i)) → ScalarOn M B (evaluate s T V)
end Slot
end IndexGeometry.GEO12.TensorCalculus

namespace Specs.IndexGeometry.GEO12.TensorCalculus
open _root_.IndexGeometry.GEO12.TensorCalculus

def mixedCommutator : Prop := ∀ (M : Manifold) (g : RiemannianMetric M)
    (ι : Type) [Fintype ι] [DecidableEq ι] (s : ι → Slot M) (U : Set M), IsOpen U →
    ∀ (X Y : TangentField M) (T : Slot.Tensor s) (V : ∀ i, (s i).Field),
    VectorFieldOn M U X → VectorFieldOn M U Y → Slot.smoothOn s U T →
    (∀ i, Slot.regular U (s i) (V i)) → ∀ x ∈ U,
    let D := fun i => Slot.derivative g (s i)
    let A := Slot.evaluate s T
    slotD D X (slotD D Y A) V x - slotD D Y (slotD D X A) V x -
      slotD D (bracket X Y) A V x =
      -∑ i, T x (Function.update (fun j => V j x) i (Slot.comm g (s i) X Y (V i) x))

def cotangentSign : Prop := ∀ (M : Manifold) (g : RiemannianMetric M)
    (U : Set M), IsOpen U → ∀ (X Y Z : TangentField M) (α : OneForm M),
    VectorFieldOn M U X → VectorFieldOn M U Y → VectorFieldOn M U Z →
    CovectorFieldOn M U α → ∀ x ∈ U,
    (show Cotangent M x from Slot.comm g .cotangent X Y α x) (Z x) =
      -α x (curvature g X Y Z x)
end Specs.IndexGeometry.GEO12.TensorCalculus

namespace Specs.IndexGeometry.GEO12.TensorCalculus

def representsCurvature : Prop := ∀ (M : Manifold) (g : RiemannianMetric M)
    (U : Set M), IsOpen U → ∀ X Y Z : TangentField M,
    VectorFieldOn M U X → VectorFieldOn M U Y → VectorFieldOn M U Z →
    ∀ x ∈ U, ∀ w : Tangent M x, g.g x (curvature g X Y Z x) w =
      rm g x (X x) (Y x) (Z x) w

end Specs.IndexGeometry.GEO12.TensorCalculus

namespace Specs.IndexGeometry.GEO12.TensorCalculus
open _root_.IndexGeometry.GEO12.TensorCalculus
open _root_.IndexGeometry.GEO12.Transport (RAt)

def pullbackConnection : Prop := ∀ (M N : Manifold) (f : M → N) (h : RiemannianMetric N),
  Smooth M N f →
  (∀ (V : Set N), IsOpen V → ∀ Z : TangentField N, VectorFieldOn N V Z →
    ∀ (X : TangentField M) (x : M), f x ∈ V →
      alongD f h X (pull f Z) x = leviCivita h Z (f x) (push f X x)) ∧
  (∀ (U : Set M), IsOpen U → ∀ X : TangentField M, VectorFieldOn M U X →
    AlongOn f U (push f X) ∧ ∀ S : Along f, AlongOn f U S →
      AlongOn f U (alongD f h X S) ∧
      (∀ T : Along f, AlongOn f U T → ∀ x ∈ U,
        d (alongPair h S T) x (X x) =
          alongPair h (alongD f h X S) T x + alongPair h S (alongD f h X T) x) ∧
      (∀ a : M → ℝ, ScalarOn M U a → ∀ x ∈ U,
        alongD f h X (a • S) x = d a x (X x) • S x + a x • alongD f h X S x))

def pullbackTorsion : Prop := ∀ (M N : Manifold) (f : M → N) (h : RiemannianMetric N),
  Smooth M N f → ∀ (U : Set M), IsOpen U → ∀ X Y : TangentField M,
    VectorFieldOn M U X → VectorFieldOn M U Y → ∀ x ∈ U,
    alongD f h X (push f Y) x - alongD f h Y (push f X) x = push f (bracket X Y) x

def pullbackCurvature : Prop := ∀ (M N : Manifold) (f : M → N) (h : RiemannianMetric N),
  Smooth M N f → ∀ (U : Set M), IsOpen U → ∀ (X Y : TangentField M) (S : Along f),
    VectorFieldOn M U X → VectorFieldOn M U Y → AlongOn f U S → ∀ x ∈ U,
    alongCurvature f h X Y S x = RAt h (f x) (push f X x) (push f Y x) (S x)

def pullbackDuality : Prop := ∀ (M N : Manifold) (f : M → N) (h : RiemannianMetric N),
  Smooth M N f → ∀ (U : Set M), IsOpen U → ∀ (X Y : TangentField M) (α : AlongDual f),
    VectorFieldOn M U X → VectorFieldOn M U Y → AlongOn f U (raiseAlong h α) → ∀ x ∈ U,
    (∀ S : Along f, AlongOn f U S →
      dualAlongD h f X α x (S x) = d (fun y => α y (S y)) x (X x) - α x (alongD f h X S x)) ∧
    (∀ w : Tangent N (f x),
      (dualAlongD h f X (dualAlongD h f Y α) x - dualAlongD h f Y (dualAlongD h f X α) x -
        dualAlongD h f (bracket X Y) α x) w =
        -α x (RAt h (f x) (push f X x) (push f Y x) w))

def induced : Prop := ∀ (M N : Manifold) (f : M → N) (h : RiemannianMetric N),
  Immersion M N f → ∃ g : RiemannianMetric M, Isometric h g f

def gaussWeingarten : Prop := ∀ (M N : Manifold) (f : M → N)
    (h : RiemannianMetric N) (g : RiemannianMetric M), Isometric h g f →
  ∀ (U : Set M), IsOpen U → ∀ X Y : TangentField M,
    VectorFieldOn M U X → VectorFieldOn M U Y →
    AlongOn f U (secondForm h g f X Y) ∧
    ∀ x ∈ U, normal h f x (secondForm h g f X Y x) ∧
      secondForm h g f X Y x = secondForm h g f Y X x ∧
      alongD f h X (push f Y) x = push f (nabla g X Y) x + secondForm h g f X Y x ∧
      ∀ S : Along f, AlongOn f U S → (∀ y ∈ U, normal h f y (S y)) →
      AlongOn f U (normalD h g f X S) ∧ normal h f x (normalD h g f X S x) ∧
      alongD f h X S x = -push f (shape h g f S X) x + normalD h g f X S x ∧
      g.g x (shape h g f S X x) (Y x) = alongPair h S (secondForm h g f X Y) x ∧
      alongPair h (alongD f h X S) (push f Y) x = -alongPair h S (secondForm h g f X Y) x

def gaussCodazzi : Prop := ∀ (M N : Manifold) (f : M → N)
    (h : RiemannianMetric N) (g : RiemannianMetric M), Isometric h g f →
  ∀ (U : Set M), IsOpen U → ∀ X Y Z : TangentField M,
    VectorFieldOn M U X → VectorFieldOn M U Y → VectorFieldOn M U Z → ∀ x ∈ U,
    normalPart h g f x (ambientR h f X Y Z x) =
      secondDerivative h g f X Y Z x - secondDerivative h g f Y X Z x ∧
    ∀ W : TangentField M, VectorFieldOn M U W →
    rm h (f x) (push f X x) (push f Y x) (push f Z x) (push f W x) =
      rm g x (X x) (Y x) (Z x) (W x) +
        alongPair h (secondForm h g f X Z) (secondForm h g f Y W) x -
        alongPair h (secondForm h g f Y Z) (secondForm h g f X W) x

end Specs.IndexGeometry.GEO12.TensorCalculus

namespace IndexGeometry.GEO12.TensorCalculus.Slot
variable {M : Manifold} {ι : Type} (s : ι → Slot M) (r : Slot M)
abbrev ValuedTensor := ∀ x : M, MultilinearMap ℝ (fun i => (s i).fiber x) (r.fiber x)
def value (T : ValuedTensor s r) (V : ∀ i, (s i).Field) : r.Field := fun x => T x (fun i => V i x)
def valuedOn (U : Set M) (T : ValuedTensor s r) :=
  ∀ B : Set M, IsOpen B → B ⊆ U → ∀ V : ∀ i, (s i).Field,
    (∀ i, regular B (s i) (V i)) → regular B r (value s r T V)

/-- Covariant derivative on the value and a correction for each input. -/
def tensorD [Fintype ι] [DecidableEq ι] (g : RiemannianMetric M) (X : TangentField M)
    (A : (∀ i, (s i).Field) → r.Field) (V : ∀ i, (s i).Field) : r.Field :=
  derivative g r X (A V) - ∑ i, A (Function.update V i (derivative g (s i) X (V i)))

end IndexGeometry.GEO12.TensorCalculus.Slot

namespace Specs.IndexGeometry.GEO12.TensorCalculus
open _root_.IndexGeometry.GEO12.TensorCalculus

def valuedCommutator : Prop := ∀ (M : Manifold) (g : RiemannianMetric M)
    (ι : Type) [Fintype ι] [DecidableEq ι] (s : ι → Slot M) (r : Slot M) (U : Set M), IsOpen U →
    ∀ (X Y : TangentField M) (T : Slot.ValuedTensor s r) (V : ∀ i, (s i).Field),
    VectorFieldOn M U X → VectorFieldOn M U Y → Slot.valuedOn s r U T →
    (∀ i, Slot.regular U (s i) (V i)) → ∀ x ∈ U,
    let D := Slot.tensorD s r g
    let A := Slot.value s r T
    D X (D Y A) V x - D Y (D X A) V x - D (bracket X Y) A V x =
      Slot.comm g r X Y (A V) x -
        ∑ i, T x (Function.update (fun j => V j x) i (Slot.comm g (s i) X Y (V i) x))

end Specs.IndexGeometry.GEO12.TensorCalculus

section Comparison
open P202.ConnectionData P202.LeviCivitaData P202.PullbackData
open SmoothManifolds.MapData SmoothManifolds.BundleMetricData
open P202.GaussWeingartenData (AdaptedSplitting)
open P202.MetricData (SmoothImmersion IsMetricPreserving)
open P202.CurvatureData (CurvatureTensor RepresentsCurvature)
open P202.CurvatureEquationsData (covariantB)
open IndexGeometry.GEO12.Atlas
open IndexGeometry.GEO12.Transport (PB PC PS Matches derivativeAlong localAlong
  alongBack nativeField Comparisons)
set_option maxHeartbeats 1800000

namespace IndexGeometry.GEO12.TensorCalculus

def ImmersionAgreement {M N : Manifold} {f : M → N}
    (g : RiemannianMetric M) (h : RiemannianMetric N)
    {i : SmoothImmersion M.presentation N.presentation f} {P : PB f}
    {hp : letI := P.space.topology; SmoothFiberMetric P.space.bundle}
    {W : AdaptedSplitting i P hp} {m : P202.MetricData.RiemannianMetric M.presentation}
    {C : Connection (tangentBundle M.presentation)} {D : PC P}
    (G : P202.CurvatureEquationsData.Geometry i P hp W m C D) : Prop := by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  let A := fun s => alongBack (P := P) (G.normalLift s)
  exact (∀ X Y, secondForm h g f (nativeField X) (nativeField Y) = A (G.second X Y)) ∧
    (∀ X s, shape h g f (A s) (nativeField X) = nativeField (G.shape s X) ∧
      normalD h g f (nativeField X) (A s) = A (G.CN.cov X s)) ∧
    (∀ X Y Z, secondDerivative h g f (nativeField X) (nativeField Y) (nativeField Z) =
      A (covariantB G X Y Z))
end IndexGeometry.GEO12.TensorCalculus

namespace Specs.IndexGeometry.GEO12.TensorCalculus
open _root_.IndexGeometry.GEO12.TensorCalculus
open _root_.IndexGeometry.GEO12.Transport (index)

def coordinateTransport : Prop :=
  Transport.smooth_iff ∧ Transport.derivative_eq ∧ Transport.bracket_eq ∧
  Transport.frame_eq ∧ Transport.nabla_eq ∧ Transport.symbols ∧
  ∀ (M : Manifold) (g : RiemannianMetric M),
  ∃ (m : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
    Matches g m ∧ IsLeviCivita m C ∧ (∃! T : CurvatureTensor M.presentation, RepresentsCurvature C T) ∧
    ∀ (a : M) (p : (tangentBundle M.presentation).baseSet (index a)) (k i j : Fin M.dim),
      P202.LeviCivitaData.christoffel C (index a) p k i j =
        components a p.val (leviCivita g (coordField a j) p.val (coordField a i p.val)) k

def curvatureTransport : Prop :=
  CurvatureTransport.representative ∧ CurvatureTransport.curvature_eq ∧
  CurvatureTransport.RAt_eq ∧ CurvatureTransport.rm_eq ∧ CurvatureTransport.coordinate_curvature ∧
  CurvatureTransport.symmetries ∧ CurvatureTransport.second_bianchi ∧
  CurvatureTransport.ricci_eq ∧ CurvatureTransport.scalar_eq ∧ CurvatureTransport.contractions ∧
  CurvatureTransport.contracted_bianchi ∧ CurvatureTransport.dual_action ∧ CurvatureTransport.mixed_action

def pullbackTransport : Prop :=
  ImmersionTransport.canonical ∧ ImmersionTransport.expansion ∧ ImmersionTransport.leibniz ∧
  ImmersionTransport.action ∧ ∀ {M N : Manifold} {f : M → N}
  (H : IsSmoothMap M.presentation N.presentation f) (P : PB f)
  (h : RiemannianMetric N) (m : P202.MetricData.RiemannianMetric N.presentation)
  (K : Connection (tangentBundle N.presentation)) (D : PC P),
  Matches h m → IsLeviCivita m K → IsPullback (tangentBundle N.presentation) K f H P D →
  ∀ (U : Set M), IsOpen U → ∀ S : Along f,
  (AlongOn f U S ↔ ∀ x ∈ U, localAlong P S x) ∧
  (AlongOn f U S → ∀ x ∈ U, ∀ X, derivativeAlong D X S x = alongD f h X S x)

def immersionTransport : Prop := ∀ {M N : Manifold} {f : M → N}
  (g : RiemannianMetric M) (h : RiemannianMetric N), Isometric h g f →
  ∃ i : SmoothImmersion M.presentation N.presentation f,
  (∀ x v, i.differential x (tangentEquiv M x v) = tangentEquiv N (f x) (mfderiv M.model N.model f x v)) ∧
  ∃ m n C K, Matches g m ∧ Matches h n ∧ IsLeviCivita m C ∧ IsLeviCivita n K ∧
  IsMetricPreserving m n f i.differential ∧
  let P := bundle (tangentBundle N.presentation) M.presentation f i.smooth
  letI := P.space.topology
  ∃ (hp : SmoothFiberMetric P.space.bundle) (D : PC P) (W : AdaptedSplitting i P hp)
    (G : P202.CurvatureEquationsData.Geometry i P hp W m C D),
    (∀ x, hp.form x = n.form (f x)) ∧ IsPullback (tangentBundle N.presentation) K f i.smooth P D ∧
    Comparisons g h G ∧ ImmersionAgreement g h G

end Specs.IndexGeometry.GEO12.TensorCalculus
end Comparison

namespace Specs.IndexGeometry.GEO12.TensorCalculus
open _root_.IndexGeometry.GEO12.TensorCalculus
/-- On a general smooth map, the same difference defining the second form
is the covariant derivative of the differential. See C04.05. -/
def differentialCommutator : Prop := ∀ (M N : Manifold) (f : M → N)
    (h : RiemannianMetric N) (g : RiemannianMetric M), Smooth M N f →
  ∀ (U : Set M), IsOpen U → ∀ X Y Z : TangentField M, VectorFieldOn M U X →
    VectorFieldOn M U Y → VectorFieldOn M U Z → ∀ x ∈ U,
    let B := secondForm h g f
    B X Y x = B Y X x ∧
    (alongD f h X (B Y Z) x - B (nabla g X Y) Z x - B Y (nabla g X Z) x) -
    (alongD f h Y (B X Z) x - B (nabla g Y X) Z x - B X (nabla g Y Z) x) =
      ambientR h f X Y Z x - push f (curvature g X Y Z) x
end Specs.IndexGeometry.GEO12.TensorCalculus

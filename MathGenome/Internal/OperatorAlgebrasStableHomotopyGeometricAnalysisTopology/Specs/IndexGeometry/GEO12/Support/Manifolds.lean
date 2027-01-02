import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Atlases
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open scoped TensorProduct Manifold ContDiff InnerProductSpace
open SmoothManifolds.ModelData SmoothManifolds
namespace IndexGeometry.GEO12

structure Manifold where
  dim : ℕ
  kind : ModelKind
  carrier : Type
  [top : TopologicalSpace carrier]
  presentation : SmoothManifolds.SmoothManifold dim kind carrier
  model : ModelWithCorners ℝ (ModelData.Euclidean dim) (ModelData.ModelSpace dim kind)
  inclusion : ∀ x, model x = x.val
  [charts : ChartedSpace (ModelData.ModelSpace dim kind) carrier]
  compatible : atlas (ModelData.ModelSpace dim kind) carrier ⊆ presentation.smoothStructure.val
  [regular : IsManifold model ∞ carrier]

attribute [instance] Manifold.top Manifold.charts Manifold.regular
instance : CoeSort Manifold Type := ⟨Manifold.carrier⟩
instance (M : Manifold) : T2Space M := M.presentation.topologicalManifold.hausdorff
instance (M : Manifold) : SecondCountableTopology M :=
  M.presentation.topologicalManifold.secondCountable

variable (M N : Manifold)
def Closed : Prop := CompactSpace M ∧ M.model.boundary M = ∅
def Smooth (f : M → N) := ContMDiff M.model N.model ∞ f
def Immersion (f : M → N) := Smooth M N f ∧
  ∀ x, Function.Injective (mfderiv M.model N.model f x)
def Embedding (f : M → N) := Immersion M N f ∧ Topology.IsEmbedding f

abbrev Tangent (x : M) := TangentSpace M.model x
abbrev Cotangent (x : M) := Module.Dual ℝ (Tangent M x)

def VectorFieldOn (U : Set M) (X : ∀ x, Tangent M x) : Prop :=
  ContMDiffOn M.model (M.model.prod 𝓘(ℝ, ModelData.Euclidean M.dim)) ∞
    (fun x => (⟨x, X x⟩ : TangentBundle M.model M)) U

/-- Scalar smoothness always uses real differentiability. -/
def ScalarOn {K : Type} [RCLike K] (U : Set M) (f : M → K) :=
  ContMDiffOn M.model 𝓘(ℝ, K) ∞ f U

def CovectorFieldOn (U : Set M) (eta : ∀ x, Cotangent M x) :=
  ∀ V : Set M, IsOpen V → V ⊆ U → ∀ X, VectorFieldOn M V X →
    ScalarOn M V (fun x => eta x (X x))

abbrev Frame (x : M) := Module.Basis (Fin M.dim) ℝ (Tangent M x)
def FrameOn (U : Set M) (b : ∀ x, Frame M x) :=
  ∀ i, VectorFieldOn M U (fun x => b x i)

structure PositiveDensity where
  value : ∀ x, Frame M x → ℝ
  positive : ∀ x b, 0 < value x b
  change : ∀ x b c, value x c = |(b.toMatrix c).det| * value x b
  smooth : ∀ U, IsOpen U → ∀ b, FrameOn M U b → ScalarOn M U (fun x => value x (b x))

/-- Locally constant choice of positive frames, including a sign in dimension zero. -/
structure Orientation where
  sign : ∀ x, Frame M x → ℝ
  unit : ∀ x b, |sign x b| = 1
  change : ∀ x b c, sign x c = (if 0 < (b.toMatrix c).det then 1 else -1) * sign x b
  continuous : ∀ U, IsOpen U → ∀ b, FrameOn M U b → ContinuousOn (fun x => sign x (b x)) U

structure RiemannianMetric where
  g : ∀ x, Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ
  symm : ∀ x v w, g x v w = g x w v
  positive : ∀ x v, v ≠ 0 → 0 < g x v v
  smooth : ∀ U, IsOpen U → ∀ X Y, VectorFieldOn M U X → VectorFieldOn M U Y →
    ScalarOn M U (fun x => g x (X x) (Y x))

/-- A frame around each point. Values of the coordinate isomorphisms off that
frame's open set are arbitrary and impose no compatibility there. -/
structure SmoothBundle (K : Type) [RCLike K] where
  rank : ℕ
  fiber : M → Type
  [group : ∀ x, AddCommGroup (fiber x)]
  [module : ∀ x, Module K (fiber x)]
  patch : M → Set M
  opened : ∀ a, IsOpen (patch a)
  covers : ∀ a, a ∈ patch a
  coord : ∀ _a x : M, fiber x ≃ₗ[K] (Fin rank → K)
  transition : ∀ a b v i, ScalarOn M (patch a ∩ patch b)
    (fun x => coord a x ((coord b x).symm v) i)

attribute [instance] SmoothBundle.group SmoothBundle.module
namespace SmoothBundle
variable {M N} {K : Type} [RCLike K] (E : SmoothBundle M K)

def SectionOn (U : Set M) (s : ∀ x, E.fiber x) :=
  ∀ a i, ScalarOn M (U ∩ E.patch a) (fun x => E.coord a x (s x) i)

abbrev Section := {s : ∀ x, E.fiber x // E.SectionOn Set.univ s}

def pullback (f : N → M) (hf : Smooth N M f) : SmoothBundle N K where
  rank := E.rank
  fiber x := E.fiber (f x)
  patch a := f ⁻¹' E.patch (f a)
  opened a := (E.opened (f a)).preimage (ContMDiff.continuous hf)
  covers a := E.covers (f a)
  coord a x := E.coord (f a) (f x)
  transition a b v i := ContMDiffOn.comp (E.transition (f a) (f b) v i)
    (ContMDiff.contMDiffOn hf) (fun _ h => h)

abbrev Tensor (d : ℕ) (x : M) := TensorPower K d (E.fiber x)
abbrev Exterior (d : ℕ) (x : M) := ↥(⋀[K]^d (E.fiber x))

/-- Induced frames. Testing by every coordinate functional avoids choosing
a basis or norm on the algebraic tensor power. -/
def TensorSectionOn (d : ℕ) (U : Set M) (s : ∀ x, E.Tensor d x) :=
  ∀ a (l : Module.Dual K (TensorPower K d (Fin E.rank → K))),
    ScalarOn M (U ∩ E.patch a) (fun x =>
      l (PiTensorProduct.congr (fun _ : Fin d => E.coord a x) (s x)))

def ExteriorSectionOn (d : ℕ) (U : Set M) (s : ∀ x, E.Exterior d x) :=
  ∀ a (l : Module.Dual K ↥(⋀[K]^d (Fin E.rank → K))),
    ScalarOn M (U ∩ E.patch a) (fun x =>
      l (exteriorPower.map d (E.coord a x).toLinearMap (s x)))

structure Metric where
  h : ∀ x, E.fiber x → E.fiber x → K
  add : ∀ x u v w, h x (u + v) w = h x u w + h x v w
  linear : ∀ x (a : K) v w, h x (a • v) w = a * h x v w
  hermitian : ∀ x v w, h x w v = star (h x v w)
  positive : ∀ x v, v ≠ 0 → 0 < RCLike.re (h x v v)
  smooth : ∀ U, IsOpen U → ∀ s t, E.SectionOn U s → E.SectionOn U t →
    ScalarOn M U (fun x => h x (s x) (t x))

/-- Locally smooth arguments suffice. Off the smooth locus no value is prescribed.
The output at x is real-linear in the tangent direction, even for complex E. -/
structure Connection where
  D : (∀ x, E.fiber x) → ∀ x, Tangent M x →ₗ[ℝ] (RestrictScalars ℝ K (E.fiber x))
  smooth : ∀ U, IsOpen U → ∀ s X, E.SectionOn U s → VectorFieldOn M U X →
    E.SectionOn U (fun x => D s x (X x))
  locality : ∀ U, IsOpen U → ∀ s t, E.SectionOn U s → E.SectionOn U t →
    (∀ x ∈ U, s x = t x) → ∀ x ∈ U, D s x = D t x
  add : ∀ U, IsOpen U → ∀ s t, E.SectionOn U s → E.SectionOn U t →
    ∀ x ∈ U, D (fun y => s y + t y) x = D s x + D t x
  leibniz : ∀ U, IsOpen U → ∀ (f : M → K) s, ScalarOn M U f → E.SectionOn U s →
    ∀ x ∈ U, ∀ v, D (fun y => f y • s y) x v =
      (@id K (mfderiv M.model 𝓘(ℝ, K) f x v)) • s x + f x • (@id (E.fiber x) (D s x v))
end SmoothBundle

abbrev HermitianMetric (E : SmoothBundle M ℂ) := E.Metric

/-- GEO-12 C01 uses the opposite order from AN-10 and Mathlib. -/
def pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) : ℂ :=
  ⟪y, x⟫_ℂ

end IndexGeometry.GEO12

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12
open scoped ComplexConjugate
universe u v
def manifoldType := Type 1
def manifoldValue := Manifold
def bundleType := Manifold → (K : Type) → [RCLike K] → Type 1
def bundleValue := @SmoothBundle
def closedType := Manifold → Prop
def closedValue := Closed
def mapPropertyType := (M N : Manifold) → (M → N) → Prop
def smoothValue := Smooth
def immersionValue := Immersion
def embeddingValue := Embedding
def pairingType := {H : Type u} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] → H → H → ℂ
def pairingValue := @pairing.{u}

def convention : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H],
    (∀ x y : H, ∀ a : ℂ, pairing (a • x) y = a * pairing x y) ∧
    (∀ x y : H, pairing x y = conj ⟪x, y⟫_ℂ) ∧
    (∀ x : H, pairing x x = (‖x‖ : ℂ) ^ 2) ∧
    (∀ (T : H → H) (x : H), (pairing (T x) x).re = (⟪T x, x⟫_ℂ).re) ∧
    (∀ (S : Submodule ℂ H) (x : H), x ∈ Sᗮ ↔ ∀ y ∈ S, pairing y x = 0)

def adjoint : Prop :=
  ∀ {H : Type u} {G : Type v} [NormedAddCommGroup H] [NormedAddCommGroup G]
    [InnerProductSpace ℂ H] [InnerProductSpace ℂ G] [CompleteSpace H] [CompleteSpace G]
    (A : H →L[ℂ] G) (x : H) (y : G),
    pairing (A x) y = pairing x (ContinuousLinearMap.adjoint A y)

def geometryType := Manifold → Type
def densityValue := PositiveDensity
def orientationValue := Orientation
def metricValue := RiemannianMetric
def fieldType := (M : Manifold) → M → Type
def tangentValue := Tangent
def cotangentValue := Cotangent
def bundleObjectType := {M : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K → Type
def sectionValue := @SmoothBundle.Section
def connectionValue := @SmoothBundle.Connection
def fiberMetricValue := @SmoothBundle.Metric
def pullbackType := {M N : Manifold} → {K : Type} → [RCLike K] → SmoothBundle M K →
  (f : N → M) → Smooth N M f → SmoothBundle N K
def pullbackValue := @SmoothBundle.pullback
def tensorType := {M : Manifold} → {K : Type} → [RCLike K] → (E : SmoothBundle M K) →
  (d : ℕ) → Set M → (∀ x, E.Tensor d x) → Prop
def tensorValue := @SmoothBundle.TensorSectionOn
def exteriorType := {M : Manifold} → {K : Type} → [RCLike K] → (E : SmoothBundle M K) →
  (d : ℕ) → Set M → (∀ x, E.Exterior d x) → Prop
def exteriorValue := @SmoothBundle.ExteriorSectionOn
end Specs.IndexGeometry.GEO12

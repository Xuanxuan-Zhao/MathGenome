import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DetOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.TransverseTest
import Mathlib.Data.ZMod.Basic

/-! Geometric intersection numbers, TOP02 §2, lines 732–789. -/
noncomputable section
namespace JointTopology.CountData
open SmoothManifolds ModelData TangentData TangentBundleData OrientationData
  BoundaryOrientationData DetData
open scoped Classical SmoothManifolds.BoundaryConeData
universe u v
set_option linter.unusedVariables false
set_option linter.checkUnivs false

def normalSignType := ∀ {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s)
    {D : ∀ y : s, TangentSpace R y →ₗ[ℝ] TangentSpace T y.val}
    (o : SmoothOrientation A) (ν : Coorientation R T Subtype.val D) (f : X → Y) (dim : k + r = n)
    (x : ↥(f ⁻¹' s)), ℤ

def positiveNormalMap {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {Z : Type v} [TopologicalSpace Z] (R : Manifold k c Z) (j : Z → Y)
    {D : ∀ y : Z, TangentSpace R y →ₗ[ℝ] TangentSpace T (j y)}
    (o : SmoothOrientation A) (ν : Coorientation R T j D)
    (dim : k + r = n) (x : X) (y : Z)
    (df : TangentSpace A x →ₗ[ℝ] TangentSpace T (j y)) : Prop :=
  ∃ ξ, IsPositive (o.val x) ξ ∧ IsPositive (ν.val y)
    (exteriorPower.map (n-k) ((LinearMap.range (D y)).mkQ.comp df)
      (castExterior (show r = n - k by omega) ξ))

/-- Sign at a transverse hit. Express df in intrinsic tangent coordinates,
project by the inclusion quotient and test the image of a positive generator.
The signed scalar in exterior degree zero is retained. -/
def normalSignValue {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s)
    {D : ∀ y : s, TangentSpace R y →ₗ[ℝ] TangentSpace T y.val}
    (o : SmoothOrientation A) (ν : Coorientation R T Subtype.val D) (f : X → Y) (dim : k + r = n)
    (x : ↥(f ⁻¹' s)) : ℤ :=
  let y : s := ⟨f x.val, x.property⟩
  let positive : Prop :=
    ∃ (K : FiberCoordinates A) (L : FiberCoordinates T)
      (e : ModelChart r a X) (he : e ∈ A.smoothStructure.val)
      (d : ModelChart n b Y) (hd : d ∈ T.smoothStructure.val)
      (hx : x.val ∈ e.source) (hy : f x.val ∈ d.source),
      let df := (L.equiv d hd (f x.val) hy).symm.toLinearMap.comp
        ((FiniteRegularityData.chartDerivative e d f x.val).toLinearMap.comp
          (K.equiv e he x.val hx).toLinearMap)
      positiveNormalMap A T R Subtype.val o ν dim x.val y df
  if positive then 1 else -1

def HasFiniteTransversePreimageType := ∀ {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s) (f : X → Y), Prop

/-- Finite transverse intersection in complementary dimension. -/
def HasFiniteTransversePreimageValue {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s) (f : X → Y) : Prop :=
  k + r = n ∧ IsSmoothEmbedding R T Subtype.val ∧ IsSmooth A T f ∧
    IsTransverse A T R f ∧ (f ⁻¹' s).Finite

def signedCountType := ∀ {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s)
    {D : ∀ y : s, TangentSpace R y →ₗ[ℝ] TangentSpace T y.val}
    (o : SmoothOrientation A) (ν : Coorientation R T Subtype.val D) (f : X → Y)
    (h : HasFiniteTransversePreimageValue A T R f), ℤ

/-- Sum of normal signs over the preimage. -/
def signedCountValue {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s)
    {D : ∀ y : s, TangentSpace R y →ₗ[ℝ] TangentSpace T y.val}
    (o : SmoothOrientation A) (ν : Coorientation R T Subtype.val D) (f : X → Y)
    (h : HasFiniteTransversePreimageValue A T R f) : ℤ :=
  letI := h.2.2.2.2.fintype
  ∑ x : ↥(f ⁻¹' s), normalSignValue A T R o ν f h.1 x

def IsSignedCountOfClassType := ∀ {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s)
    {D : ∀ y : s, TangentSpace R y →ₗ[ℝ] TangentSpace T y.val}
    (o : SmoothOrientation A) (ν : Coorientation R T Subtype.val D) (f : X → Y) (z : ℤ), Prop

/-- A smooth transverse representative in the continuous homotopy class computes z. -/
def IsSignedCountOfClassValue {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s)
    {D : ∀ y : s, TangentSpace R y →ₗ[ℝ] TangentSpace T y.val}
    (o : SmoothOrientation A) (ν : Coorientation R T Subtype.val D) (f : X → Y) (z : ℤ) : Prop :=
  ∃ (g : X → Y) (h : HasFiniteTransversePreimageValue A T R g)
      (H : unitInterval × X → Y), Continuous H ∧
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) ∧
      signedCountValue A T R o ν g h = z

def modTwoCountType := ∀ {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s) (f : X → Y)
    (h : HasFiniteTransversePreimageValue A T R f), ZMod 2

/-- Unweighted cardinality in the field of two elements. -/
def modTwoCountValue {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s) (f : X → Y)
    (h : HasFiniteTransversePreimageValue A T R f) : ZMod 2 :=
  (h.2.2.2.2.toFinset.card : ZMod 2)

def IsModTwoCountOfClassType := ∀ {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s) (f : X → Y) (z : ZMod 2), Prop

/-- A smooth transverse representative in the continuous homotopy class computes z. -/
def IsModTwoCountOfClassValue {r n k : ℕ} {a b c : ModelKind} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s) (f : X → Y) (z : ZMod 2) : Prop :=
  ∃ (g : X → Y) (h : HasFiniteTransversePreimageValue A T R g)
      (H : unitInterval × X → Y), Continuous H ∧
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) ∧
      modTwoCountValue A T R g h = z

end JointTopology.CountData

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamAlgebra
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductOrientations
import Mathlib.Data.Matrix.Basic

/-! Intrinsic exterior calculus used by the Euler form and the diagonal pairing. -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option linter.checkUnivs false
noncomputable section

namespace Specs.Geo0702.Euler.ExteriorCalculus

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.DeRhamData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.OrientationProductData
  _root_.SmoothManifolds.LocalIntegrationData
open _root_.Specs.Geo06.DeRhamComplex (CanonicalCalculus)
open _root_.Specs.Geo06.DeRhamAlgebra (CohomologyAlgebra IsCohomologyAlgebra)
open _root_.Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open scoped BigOperators

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u v w

variable {n m : ℕ} {a b c : ModelKind}
  {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- A realization on the intrinsic cotangent fibers. All forms below are
smooth sections of the associated exterior bundles in this realization. -/
def cotangentValue (S : SmoothManifold n a M) : CotangentBundle S :=
  Classical.choice (Geo06.CotangentBundles.exists_cotangent S)

def formBundleValue (S : SmoothManifold n a M) (k : ℕ) :
    FormBundle (cotangentValue S) k :=
  (Geo06.DifferentialForms.exists_formBundle (cotangentValue S) k).choose

def canonicalCalculusValue (S : SmoothManifold n a M) :
    CanonicalCalculus (cotangentValue S) (formBundleValue S) :=
  Geo06.DeRhamComplex.canonicalCalculus (cotangentValue S) (formBundleValue S)

abbrev smoothFormValue (S : SmoothManifold n a M) (k : ℕ) : Type u :=
  ↥((canonicalCalculusValue S).val.forms k)

variable {S : SmoothManifold n a M} {T : SmoothManifold m b N} {k l : ℕ}

/-- Wedge in the intrinsic exterior powers, with determinant normalization. -/
def wedgeValue (α : smoothFormValue S k) (β : smoothFormValue S l) :
    smoothFormValue S (k + l) :=
  let K := (canonicalCalculusValue S).val
  ⟨fieldWedge α.val β.val, (K.mem_forms _ _).mpr <|
    Geo06.DifferentialForms.wedge_smooth (cotangentValue S) k l
      (formBundleValue S k) (formBundleValue S l) (formBundleValue S (k+l))
      α.val β.val ((K.mem_forms _ _).mp α.property) ((K.mem_forms _ _).mp β.property)⟩

/-- The exterior derivative on the smooth de Rham complex. -/
def exteriorDerivativeValue (S : SmoothManifold n a M) (k : ℕ) :
    smoothFormValue S k →ₗ[ℝ] smoothFormValue S (k + 1) :=
  (canonicalCalculusValue S).val.d k

/-- Pullback by the actual tangent differentials of a smooth map. -/
def pullbackValue (f : M → N) (hf : IsSmoothMap S T f) (k : ℕ) :
    smoothFormValue T k →ₗ[ℝ] smoothFormValue S k :=
  (Geo06.DeRhamComplex.pullback (canonicalCalculusValue S)
    (canonicalCalculusValue T) f hf).forms k

/-- Closed forms modulo exact forms. In negative degrees the group is zero. -/
abbrev deRhamValue (S : SmoothManifold n a M) (k : ℤ) : Type u :=
  ↥(_root_.Specs.Geo06.DeRhamComplex.cohomologyTerm (canonicalCalculusValue S).val k)

def deRhamClassValue (S : SmoothManifold n a M) (k : ℕ) :
    (canonicalCalculusValue S).val.closed k →ₗ[ℝ]
      deRhamValue S (.ofNat k) :=
  (canonicalCalculusValue S).val.classOf k

def deRhamAlgebraValue (S : SmoothManifold n a M) :
    {A : CohomologyAlgebra (canonicalCalculusValue S).val // IsCohomologyAlgebra A} :=
  let h := Geo06.DeRhamAlgebra.algebra_exists (canonicalCalculusValue S).val
  ⟨h.choose, h.choose_spec⟩

def deRhamPullbackValue (f : M → N) (hf : IsSmoothMap S T f) (k : ℤ) :
    deRhamValue T k →ₗ[ℝ] deRhamValue S k :=
  ((Geo06.DeRhamComplex.pullback (canonicalCalculusValue S)
    (canonicalCalculusValue T) f hf).cohomologyZValue k).hom

/-- Integrate a smooth top form using the sign of the manifold orientation
and the closed support of its underlying exterior field. -/
def integrateValue (o : Orientation S) (ω : smoothFormValue S n)
    (hω : IsCompact (sectionSupport ω.val)) : ℝ :=
  let C := cotangentValue S
  let K := (canonicalCalculusValue S).val
  _root_.Specs.Geo06.OrientedIntegration.integralValue o
    ⟨ω.val, (Geo06.OrientedIntegration.continuous_top_form_iff C ω.val).mpr
      (SmoothManifolds.ExteriorDerivativeResults.regular_continuous C n ⊤ ω.val
        (SmoothManifolds.ExteriorDerivativeResults.smooth_regular C n (formBundleValue S n)
          ω.val ⊤ ((K.mem_forms _ _).mp ω.property))), hω⟩

/-- The determinant orientation wedges the first factor before the second. -/
def productOrientationValue {P : SmoothManifold (n + m) c (M × N)}
    (hP : IsOrdinaryProduct S T P) (o : Orientation S) (q : Orientation T) :
    {r : Orientation P // IsProductOrientation o q r} :=
  let h := Geo06.ProductOrientations.ordinary_product_orientation S T P hP o q
  ⟨h.choose, h.choose_spec.1⟩

/-- External wedge on the ordinary product, with the first projection first. -/
def exteriorProductValue {P : SmoothManifold (n + m) c (M × N)}
    (hP : IsOrdinaryProduct S T P) (α : smoothFormValue S k) (β : smoothFormValue T l) :
    smoothFormValue P (k + l) :=
  let p₁ := pullbackValue (S := P) (T := S) Prod.fst hP.1.1 k
  let p₂ := pullbackValue (S := P) (T := T) Prod.snd hP.1.2.1 l
  wedgeValue (S := P) (p₁.toFun α) (p₂.toFun β)

abbrev formMatrixValue (S : SmoothManifold n a M) (k : ℕ) (ι : Type v) (κ : Type w) :=
  Matrix ι κ (smoothFormValue S k)

/-- Matrix multiplication using wedge in place of scalar multiplication. -/
def matrixWedgeValue {ι : Type v} {κ : Type w} {τ : Type*} [Fintype κ]
    (A : formMatrixValue S k ι κ) (B : formMatrixValue S l κ τ) :
    formMatrixValue S (k + l) ι τ :=
  Matrix.of fun i j => ∑ r : κ, wedgeValue (A i r) (B r j)

/-- The homogeneous commutator AB − (−1)^(k*l) BA in wedge degree k+l. -/
def gradedCommutatorValue {ι : Type v} [Fintype ι]
    (A : formMatrixValue S k ι ι) (B : formMatrixValue S l ι ι) :
    formMatrixValue S (k + l) ι ι :=
  matrixWedgeValue A B - (-1 : ℝ) ^ (k * l) •
    (Nat.add_comm l k ▸ matrixWedgeValue B A)

abbrev cotangentType := type_of% @cotangentValue
abbrev formBundleType := type_of% @formBundleValue
abbrev canonicalCalculusType := type_of% @canonicalCalculusValue
abbrev smoothFormType := type_of% @smoothFormValue
abbrev wedgeType := type_of% @wedgeValue
abbrev exteriorDerivativeType := type_of% @exteriorDerivativeValue
abbrev pullbackType := type_of% @pullbackValue
abbrev deRhamType := type_of% @deRhamValue
abbrev deRhamClassType := type_of% @deRhamClassValue
abbrev deRhamAlgebraType := type_of% @deRhamAlgebraValue
abbrev deRhamPullbackType := type_of% @deRhamPullbackValue
abbrev integrateType := type_of% @integrateValue
abbrev productOrientationType := type_of% @productOrientationValue
abbrev exteriorProductType := type_of% @exteriorProductValue
abbrev formMatrixType := type_of% @formMatrixValue
abbrev matrixWedgeType := type_of% @matrixWedgeValue
abbrev gradedCommutatorType := type_of% @gradedCommutatorValue

end Specs.Geo0702.Euler.ExteriorCalculus

import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrdinaryStokes

/-! D04.05 on a smooth product with compact oriented second factor. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.FiberStokesProductCalculus

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BoundaryOrientationData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.OrientationData
open Specs.Geo06.OrientedFiberIntegral Specs.Geo06.VerticalBundle
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.ExteriorDerivative (exteriorDerivativeValue)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.OutwardFirstOrientation (IsSmoothBoundaryIdentification)

universe u

section SignedDegree

variable {n : ℕ} {a : ModelKind} {U : Type u} [TopologicalSpace U]
  {S : SmoothManifold n a U}

def signedZero (S : SmoothManifold n a U) (j : ℤ) : DegreeField S j := by
  by_cases h : 0 ≤ j
  · simpa only [DegreeField, if_pos h] using (0 : Field S j.toNat)
  · simpa only [DegreeField, if_neg h] using (PUnit.unit : PUnit.{u + 1})

def signedAdd {j : ℤ} (f g : DegreeField S j) : DegreeField S j := by
  by_cases h : 0 ≤ j
  · simp only [DegreeField, if_pos h] at f g ⊢
    exact f + g
  · exact signedZero S j

def signedSmul {j : ℤ} (c : ℝ) (f : DegreeField S j) : DegreeField S j := by
  by_cases h : 0 ≤ j
  · simp only [DegreeField, if_pos h] at f ⊢
    exact c • f
  · exact signedZero S j

/-- The actual exterior derivative in nonnegative degree and the zero map
out of each negative degree. -/
def signedDerivative (C : CotangentBundle S) {j : ℤ} (f : DegreeField S j) :
    DegreeField S (j + 1) := by
  by_cases h : 0 ≤ j
  · have h' : 0 ≤ j + 1 := by omega
    have he : j.toNat + 1 = (j + 1).toNat := by omega
    simp only [DegreeField, if_pos h, if_pos h'] at f ⊢
    exact he ▸ exteriorDerivativeValue C j.toNat f
  · exact signedZero S (j + 1)

end SignedDegree

/-- The vertical orientation on a product is transported from the second
factor by the restriction of the actual second projection differential. -/
def IsSecondFactorOrientation
    {n r : ℕ} {a b c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {T : SmoothManifold r b K}
    {P : SmoothManifold (n + r) c (U × K)}
    {hf : IsSmoothMap P S Prod.fst} {hg : IsSmoothMap P T Prod.snd}
    {V : VerticalTangentBundle P S Prod.fst hf}
    (o : Orientation T) (q : VerticalOrientation V) : Prop :=
  ∀ z : U × K, ∃ A : ↥(verticalSpace P S Prod.fst hf z) ≃ₗ[ℝ] TangentSpace T z.2,
    (∀ w, A w = differentialValue P T Prod.snd hg z w.val) ∧
    Module.Ray.map (exteriorEquiv r A)
      (cast (congrArg (fun j => Module.Ray ℝ (⋀[ℝ]^j ↥(verticalSpace P S Prod.fst hf z)))
        (show n + r - n = r by omega)) (q.val z)) = o.val z.2

/-- Inclusion of the boundary of the second factor, with the first factor fixed. -/
abbrev productBoundaryInclusion
    {r : ℕ} {b : ModelKind} {U K : Type u} [TopologicalSpace K]
    (T : SmoothManifold (r + 1) b K) : U × intrinsicBoundary T → U × K :=
  fun z => (z.1, z.2.val)

/-- C¹ regularity needed by the differentiation on the base. This is
the nonnegative-degree instance of the parent smoothness premise, followed
by regularity monotonicity, with output tested in the projection's base
cotangent structure. -/
def ProductPushforwardC1
    {n r : ℕ} {a c : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K]
    {S : SmoothManifold n a U} {P : SmoothManifold (n + r) c (U × K)}
    {hf : IsSmoothMap P S Prod.fst} {V : VerticalTangentBundle P S Prod.fst hf}
    (q : VerticalOrientation V) {k : ℕ} (ω : Field P k) : Prop :=
  ∀ hk : n + r - n ≤ k,
    IsRegularField V.target 1 (k - (n + r - n))
      (fiberIntegralInDegree q
        ((show k = (k - (n + r - n)) + (n + r - n) by omega) ▸ ω))

theorem derivative_degree (k rank : ℕ) :
    (k : ℤ) - (rank : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) - (rank : ℤ) := by omega

theorem product_boundary_degree (n r k : ℕ) :
    (k : ℤ) - ((n + r - n : ℕ) : ℤ) =
      ((k + 1 : ℕ) : ℤ) - ((n + (r + 1) - n : ℕ) : ℤ) := by omega

/-- Stokes for the actual projection of a product, with the outward-first
orientation inside the compact fiber. The signed-degree equation retains
scalar output and includes an empty fiber boundary. -/
def product_stokesType : Prop :=
  ∀ {n r : ℕ} {a b c d : ModelKind} {U K : Type u}
    [TopologicalSpace U] [TopologicalSpace K] [CompactSpace K]
    (S : SmoothManifold n a U) (T : SmoothManifold (r + 1) b K)
    (D : SmoothManifold r .euclidean (intrinsicBoundary T))
    (hD : IsNaturalBoundary T D) (o : Orientation T) (oD : Orientation D),
    IsInducedOrientation o oD →
    ∀ (P : SmoothManifold (n + (r + 1)) c (U × K))
      (Q : SmoothManifold (n + r) d (U × intrinsicBoundary T))
      (hP : IsSmoothProduct S T P) (hQ : IsSmoothProduct S D Q),
    IsSmoothBoundaryIdentification P Q (productBoundaryInclusion T) →
    ∀ (hι : IsSmoothMap Q P (productBoundaryInclusion T)),
      IsFiberSubmersion P S Prod.fst → IsFiberSubmersion Q S Prod.fst →
    ∀ {V : VerticalTangentBundle P S Prod.fst hP.1}
      {VD : VerticalTangentBundle Q S Prod.fst hQ.1}
      (q : VerticalOrientation V) (qD : VerticalOrientation VD),
    IsSecondFactorOrientation (hg := hP.2.1) o q →
    IsSecondFactorOrientation (hg := hQ.2.1) oD qD →
    ∀ {k : ℕ} (ω : Field P k), IsRegularField V.source ⊤ k ω →
      ProductPushforwardC1 q ω →
      fiberIntegral q (exteriorDerivativeValue V.source k ω) =
        signedAdd
          (derivative_degree k _ ▸ signedDerivative V.target (fiberIntegral q ω))
          (signedSmul ((-1 : ℝ) ^ (((k : ℤ) - ((n + (r + 1) - n : ℕ) : ℤ) + 1).toNat))
            (product_boundary_degree n r k ▸
              fiberIntegral qD (smoothPullbackValue Q P (productBoundaryInclusion T) hι ω)))

end Specs.Geo06.FiberStokesProductCalculus

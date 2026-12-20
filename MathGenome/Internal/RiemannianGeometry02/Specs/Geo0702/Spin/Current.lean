import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Dirac

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.Current

open Set Bundle
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.SectionExtension
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open Geo0702.BundleData
open Specs.Geo0702.Spin.Dirac

universe u v w

section
variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E}

/-- The local Clifford connection rule, with covariant derivatives of section germs. -/
def CliffordCompatible (C : Connection (tangentBundle S)) (CS : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)) : Prop :=
  ∀ (U : Set M) (hU : IsOpen U)
    (X : LocalSection (tangentBundle S) U hU) (s : LocalSection B U hU),
    ∃ t : LocalSection B U hU,
      (∀ x : U, t.val x = cl x.val (X.val x) (s.val x)) ∧
      ∀ (x : U) (v : TangentSpace S x.val),
        pointDerivative CS (totalSection t.val) x.val v =
          cl x.val (pointDerivative C (totalSection X.val) x.val v) (s.val x) +
          cl x.val (X.val x) (pointDerivative CS (totalSection s.val) x.val v)

/-- Complex-linear extension of divergence, expressed using the real and imaginary
tangent fields and the ordinary trace on the real tangent fiber. -/
def complexDivergence (C : Connection (tangentBundle S)) {U : Set M} {hU : IsOpen U}
    (R I : LocalSection (tangentBundle S) U hU) (x : U) : ℂ :=
  ⟨LinearMap.trace ℝ (TangentSpace S x.val) (pointDerivative C (totalSection R.val) x.val),
   LinearMap.trace ℝ (TangentSpace S x.val) (pointDerivative C (totalSection I.val) x.val)⟩

end

/-- The current of two smooth spinors. The two real fields represent the complexified
tangent field, and their two metric pairings give its complex bilinear contraction.
The support is the closure in the open domain. The Dirac terms are the upstream local
Dirac expression in any orthonormal basis at the point. -/
def CurrentIdentity : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E}
    (g : RiemannianMetric S) (J : ComplexStructure B) (H : HermitianMetric J)
    (C : Connection (tangentBundle S)) (CS : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x)),
    IsLeviCivita g C → IsHermitianConnection J H CS →
    CliffordCompatible C CS cl →
    (∀ x v s t, H.form x (cl x v s) t = - H.form x s (cl x v t)) →
    ∀ (U : Set M) (hU : IsOpen U) (s t : LocalSection B U hU),
    ∃ R I : LocalSection (tangentBundle S) U hU,
      (∀ (x : U) (v : TangentSpace S x.val),
        (⟨g.form x.val (R.val x) v, g.form x.val (I.val x) v⟩ : ℂ) =
          H.form x.val (cl x.val v (s.val x)) (t.val x)) ∧
      sectionSupport R.val ∪ sectionSupport I.val ⊆
        sectionSupport s.val ∩ sectionSupport t.val ∧
      ∀ (x : U) (b : Module.Basis (Fin n) ℝ (TangentSpace S x.val)),
        IsOrthonormal g b →
        complexDivergence C R I x =
          H.form x.val (frameExpression CS cl (totalSection s.val) x.val b) (t.val x) -
          H.form x.val (s.val x) (frameExpression CS cl (totalSection t.val) x.val b)

end Specs.Geo0702.Spin.Current

import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCurvature

/-! Local development of a flat connection on a boundaryless base. -/

set_option autoImplicit false

namespace Specs.Geo0702.Immersion.FlatFrame

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.SectionExtensionData
  _root_.P202.ConnectionData
open _root_.Geo0702.BundleData
open _root_.Specs.Geo0702.Core.BundleCurvature

universe u v w

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- Curvature vanishes throughout the indicated neighborhood. -/
def FlatOn (C : Connection B) (R : Tensor B) (U : Set M) : Prop :=
  Represents C R ∧ ∀ p ∈ U, R.val p = 0

/-- A smooth local frame through any prescribed basis, with every generator
parallel in every tangent direction. -/
def ParallelFrame : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ q, AddCommGroup (E q)] [∀ q, Module ℝ (E q)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Connection B) (R : Tensor B) (U : Set M) (p : M),
    IsOpen U → p ∈ U → FlatOn C R U →
    ∀ b₀ : Module.Basis (Fin r) ℝ (E p),
      ∃ (V : Set M) (hV : IsOpen V) (hp : p ∈ V), V ⊆ U ∧
        ∃ b : LocalFrame B V hV,
          b.basis ⟨p, hp⟩ = b₀ ∧
          ∀ (q : V) (i : Fin r) (v : TangentSpace S q.val),
            pointDerivative C (SmoothManifolds.SectionExtension.totalSection (b.section_ i))
              q.val v = 0

/-- The coordinate map of the resulting smooth frame is the prescribed
fiber isometry at the base point, preserves the form throughout the open
neighborhood, and turns covariant differentiation into scalar differentiation
of every coordinate of every smooth local section. Both the positive definite
and index-one model pairings are allowed. -/
def MetricTrivialization : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ q, AddCommGroup (E q)] [∀ q, Module ℝ (E q)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Connection B) (R : Tensor B) (U : Set M) (p : M),
    IsOpen U → p ∈ U → FlatOn C R U →
    ∀ (g : (q : M) → LinearMap.BilinForm ℝ (E q)),
      (∀ (i : ι) (j k : Fin r), SmoothOnBase S
        (fun q => g q ((B.trivialization i).symm q (Pi.single j 1))
          ((B.trivialization i).symm q (Pi.single k 1))) (B.baseSet i)) →
      IsMetricCompatible C g →
      ∀ (G : LinearMap.BilinForm ℝ (Euclidean r)) (T₀ : E p ≃ₗ[ℝ] Euclidean r),
        (∀ x y, G (T₀ x) (T₀ y) = g p x y) →
        ∃ (V : Set M) (hV : IsOpen V) (hp : p ∈ V), V ⊆ U ∧
          ∃ b : LocalFrame B V hV,
            (b.basis ⟨p, hp⟩).equivFun = T₀ ∧
            (∀ (q : V) (x y : E q.val),
              G ((b.basis q).equivFun x) ((b.basis q).equivFun y) = g q.val x y) ∧
            ∀ (s : LocalSection B V hV) (q : V) (v : TangentSpace S q.val) (i : Fin r),
              scalarDerivative S (totalize (fun z : V => (b.basis z).equivFun (s.val z) i))
                q.val v =
                (b.basis q).equivFun
                  (pointDerivative C (SmoothManifolds.SectionExtension.totalSection s.val)
                    q.val v) i

end Specs.Geo0702.Immersion.FlatFrame

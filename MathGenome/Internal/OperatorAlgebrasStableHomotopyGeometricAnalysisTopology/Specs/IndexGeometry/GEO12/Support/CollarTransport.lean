import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.Collar
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TubularParametrizations

noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.MapClassData
open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
open Specs.Geo06.TubularParametrizations Set Filter
open scoped Classical

namespace IndexGeometry.GEO12.Support.CollarTransport

def Induces {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} {S : SmoothManifold n a s} {T : SmoothManifold m b Y}
    (D : SmoothCollar S) (r : s → s) (F : Y → Y) (N : NormalBundle S T Subtype.val)
    (P : ∀ x, NormalFiber N x ≃ₗ[ℝ] NormalFiber N (r x)) : Prop :=
  ∀ x : s, let f : Y → Y := if x ∈ D.neighborhood then F else id
           f x.val = (r x).val ∧
           ∃ J : TangentSpace T x.val →ₗ[ℝ] TangentSpace T (r x).val,
             (∀ (v : TangentSpace T x.val) (h : SmoothGerm T (r x).val)
               (k : SmoothGerm T x.val) (g : Y → ℝ),
               Germ.ofFun g = h.val → Germ.ofFun (g ∘ f) = k.val →
               (J v).val h = v.val k) ∧
             ∀ w, normalProjection N (r x) (J w) = P x (normalProjection N x w)

def existsTransportType : Prop :=
  ∀ {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} [CompactSpace s] (S : SmoothManifold n a s) (T : SmoothManifold m b Y)
    (D : SmoothCollar S) (B : SmoothCollar T)
    (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S),
    IsSmoothEmbedding S T Subtype.val →
    (∀ p t, (D.toHomeomorph (p,t)).val.val =
      (B.toHomeomorph (⟨p.val.val, show p.val ∈ Subtype.val ⁻¹' intrinsicBoundary T from
        h.symm ▸ p.property⟩,t)).val) →
    n < m → (intrinsicBoundary S).Nonempty →
    ∀ α : CollarTime → CollarTime, (∀ t, α t ≤ t) → (∀ t, 2/3 ≤ t.val → α t = t) →
    ∀ r : s → s, ManifoldSmooth S.smoothStructure.val S.smoothStructure.val r →
    (∀ x, x ∉ D.neighborhood → r x = x) →
    (∀ p t, r (D.toHomeomorph (p,t)).val = (D.toHomeomorph (p,α t)).val) →
    ∀ F : Y → Y, (∀ y ∈ B.neighborhood,
      ManifoldSmoothAt T.smoothStructure.val T.smoothStructure.val F y) →
    (∀ q t, F (B.toHomeomorph (q,t)).val = (B.toHomeomorph (q,α t)).val) →
    ∀ N : NormalBundle S T Subtype.val,
    letI := normalTopology N
    ∃ P : ∀ x, NormalFiber N x ≃ₗ[ℝ] NormalFiber N (r x),
      Induces D r F N P ∧
      ManifoldSmooth (normalBundle N).totalManifold.smoothStructure.val
        (normalBundle N).totalManifold.smoothStructure.val
        (fun z : NormalTotal N => ⟨r z.proj, P z.proj z.snd⟩)

end IndexGeometry.GEO12.Support.CollarTransport

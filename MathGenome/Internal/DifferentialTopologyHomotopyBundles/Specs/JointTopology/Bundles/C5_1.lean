import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BConnectionCharts

namespace JointTopology.Bundles.Connections
open SmoothManifolds SmoothManifolds.ModelData Specs.Geo0702.Core.Principal
open ConnectionCharts FormData
universe u v

/-- Horizontal equivariant forms, identified by restriction with the
adjoint transition-law presentation on every section cover. -/
def resultType : Prop :=
  connectionType.{u,v} ∧
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P),
  Nonempty (PrincipalConnection B) ∧
  (∃ V : Submodule ℝ (PrincipalForm B 1),
    (∀ α, α ∈ V ↔ Laws B 0 α) ∧
    (∀ {I : Type v} (C : Cover B I),
      (∀ α : V, Compatible C 0 (restrict C α.val)) ∧
      ∀ A, Compatible C 0 A → ∃! α : V, restrict C α.val = A) ∧
    (∀ ω : PrincipalConnection B, ∀ α : V,
      ∃! η : PrincipalConnection B, η.form = ω.form + α.val) ∧
    ∀ ω η : PrincipalConnection B, ∃! α : V, η.form = ω.form + α.val) ∧
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N] (T : Manifold m .euclidean N)
    (f : C(N,M)), IsSmooth T S f →
    Nonempty (SmoothPrincipalPullback B T f f.continuous) ∧
    ∀ (D : SmoothPrincipalPullback B T f f.continuous) (ω : PrincipalConnection B),
      ∃ η : PrincipalConnection D.bundle,
        η.form = vectorPullback (fun q => q.val.2) D.smooth_totalMap ω.form
end JointTopology.Bundles.Connections

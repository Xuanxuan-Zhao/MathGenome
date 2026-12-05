import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentBundleStructure
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDifferential

/-! The tangent functor of GEO-06 C02.03 on the canonical germ tangent bundles. -/
namespace Specs.Geo06.TangentFunctor

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
open Specs.Geo06.TangentBundleStructure
  (TotalSpaceValue TangentBundleStructureValue projectionValue)
open Specs.Geo06.TangentDifferential (differentialValue)
open Set Filter
open scoped Topology

universe u

def mapType :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (f : M → N), IsSmoothMap S T f → TotalSpaceValue S → TotalSpaceValue T

/-- The total-space map induced by the intrinsic germ differential. -/
def mapValue : mapType.{u} := fun S T f hf z =>
  ⟨f z.1, differentialValue S T f hf z.1 z.2⟩

def map_coversType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (f : M → N) (hf : IsSmoothMap S T f),
    projectionValue T ∘ mapValue S T f hf = f ∘ projectionValue S

def map_idType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M),
    ∃ hf : IsSmoothMap S S id, mapValue S S id hf = id

def map_compType : Prop :=
  ∀ {n m k : ℕ} {a b c : ModelKind} {M N Q : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (R : SmoothManifold k c Q) (f : M → N) (g : N → Q)
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap T R g),
    ∃ hgf : IsSmoothMap S R (g ∘ f),
      mapValue S R (g ∘ f) hgf = mapValue T R g hg ∘ mapValue S T f hf

def map_smoothType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (B : TangentBundleStructureValue S) (D : TangentBundleStructureValue T)
    (f : M → N) (hf : IsSmoothMap S T f),
    @IsSmoothMap (n+n) (m+m) a b (TotalSpaceValue S) (TotalSpaceValue T)
      B.topology D.topology B.manifold D.manifold (mapValue S T f hf)

/-- Any local ambient representative H of f in base charts gives the local
ambient tangent representative (u,v) ↦ (H u, DH(u)v) in the induced charts.
The two linear equivalences undo and redo the product coordinate rearrangement.
The extension domain is open in the full ambient vector space, also at a face. -/
def map_chart_formulaType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (B : TangentBundleStructureValue S) (D : TangentBundleStructureValue T)
    (f : M → N) (hf : IsSmoothMap S T f)
    (e : ModelChart n a M) (d : ModelChart m b N)
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (z : TotalSpaceValue S), z.1 ∈ e.source → f z.1 ∈ d.source →
    ∀ (U : Set (Euclidean n)) (H : Euclidean n → Euclidean m),
      IsOpen U → (e z.1).val ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) H U →
      (fun p => H (e p).val) =ᶠ[𝓝 z.1] (fun p => (d (f p)).val) →
      let W := B.productCoordinates.linearEquiv.symm ⁻¹' (U ×ˢ univ)
      let G := fun x : Euclidean (n+n) =>
        let uv := B.productCoordinates.linearEquiv.symm x
        D.productCoordinates.linearEquiv (H uv.1, fderiv ℝ H uv.1 uv.2)
      IsOpen W ∧ ((B.chart e he) z).val ∈ W ∧
        ContDiffOn ℝ (⊤ : ℕ∞) G W ∧
        (fun y => G ((B.chart e he) y).val) =ᶠ[@nhds _ B.topology z]
          (fun y => ((D.chart d hd) (mapValue S T f hf y)).val)

end Specs.Geo06.TangentFunctor

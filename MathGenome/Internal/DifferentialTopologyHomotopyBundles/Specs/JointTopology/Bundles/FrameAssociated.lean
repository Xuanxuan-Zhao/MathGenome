import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothPrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_2

noncomputable section
namespace JointTopology.Bundles.FrameAssociated
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence
open Specs.Geo0702.Core.Principal

def statement : Prop :=
  ∀ {n d r : ℕ} {X P G K : Type} [TopologicalSpace X] [TopologicalSpace P]
    [TopologicalSpace G] [Group G] [RCLike K] {S : Manifold n .euclidean X}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    (B : SmoothPrincipalBundle S L H P) (ρ : G →* GeneralLinear K r),
    (∀ {t : ℕ} {Z : Type} [TopologicalSpace Z] (T : Manifold t .euclidean Z)
      (f : Z → G), IsSmooth T L f ↔ ∀ v, SmoothOnBase T (fun z => ρ (f z) v) Set.univ) →
    ∀ {V : VBundle K X} {m : Option V.Metric} (J : Link ρ B.toPrincipalBundle V m),
    letI : ∀ x, Module ℝ (V.E x) := fun x => Module.compHom _ (algebraMap ℝ K)
    ∃ (s : ℕ) (e : Std K r ≃ₗ[ℝ] Euclidean s)
      (top : TopologicalSpace (Bundle.TotalSpace (Euclidean s) V.E)),
      letI := top
      ∃ (D : BundleDefs.VectorBundle S s B.charts V.E)
        (h : Bundle.TotalSpace (Euclidean s) V.E ≃ₜ V.Total),
        (∀ x v, h ⟨x,v⟩ = ⟨x,v⟩) ∧
        (∀ i, D.baseSet i = i.val.baseSet) ∧
        (∀ (i : B.charts) (x : i.val.baseSet) v,
          J.ev (i.val.section x) v = ⟨x.val,(D.trivialization i).symm x.val (e v)⟩) ∧
        ∀ {t : ℕ} {Z : Type} [TopologicalSpace Z] (T : Manifold t .euclidean Z)
          (p : Z → P), (IsSmooth T B.totalManifold p ↔
            ∀ v, IsSmooth T D.totalManifold (fun z => h.symm (J.ev (p z) v))) ∧
          (IsSmooth T B.totalManifold p → ∀ v : Z → Std K r, SmoothOnBase T v Set.univ →
            IsSmooth T D.totalManifold (fun z => h.symm (J.ev (p z) (v z))))

end JointTopology.Bundles.FrameAssociated

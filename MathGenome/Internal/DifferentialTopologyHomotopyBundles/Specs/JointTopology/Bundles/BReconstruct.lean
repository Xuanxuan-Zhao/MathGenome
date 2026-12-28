import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCover
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.UniversalCover
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.PrincipalGluing

noncomputable section
namespace JointTopology.Bundles.Reconstruction
open SmoothManifolds FormData FlatLocal Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.PrincipalGluing P202Specs.Topology
open Geo0701.Specs.UniversalDeck (Total projection distinguished)
open JointTopology.Homotopy.HCover.Spec (prepend)
universe u
variable {M G : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]

structure Sheets (b : M) where
  e : Total b → OpenPartialHomeomorph (Total b) M
  mem : ∀ q, q ∈ (e q).source
  eqn : ∀ q, projection b = e q
  onto : Function.Surjective (projection b)

def Sheets.cover {b : M} (s : Sheets b) : Cover (Total b) M where
  U i := (s.e i).target
  isOpen_U i := (s.e i).open_target
  covers x := by
    obtain ⟨q,rfl⟩ := s.onto x
    exact ⟨q, by rw [s.eqn q]; exact (s.e q).map_source (s.mem q)⟩

/-- The quotient is presented by its topological quotient map and exact fibers.
The inverse chart on each lifted sheet is the product parametrization, with
horizontal unit section. -/
def resultType : Prop :=
  ∀ {n d : ℕ} {M G : Type u} [TopologicalSpace M] [ConnectedSpace M]
    [TopologicalSpace G] [Group G] (S : Manifold n .euclidean M)
    {L : Manifold d .euclidean G} (H : LieStructure L) (b : M) (ρ : Pi1 M b →* G),
  ∃ (T : Manifold n .euclidean (Total b)) (s : Sheets b)
    (P : Type u) (t : TopologicalSpace P), letI := t
    ∃ (B : SmoothPrincipalBundle S L H P) (A : Charts s.cover B.toPrincipalBundle)
      (Q : Total b × G → P) (p₀ : P) (ω : Connection B)
      (C : ConnectionCharts.Cover B (Total b)),
      CoveringData.IsSmoothCovering T S (projection b) ∧
      Topology.IsQuotientMap Q ∧
      (∀ q g r h, Q (q,g) = Q (r,h) ↔ ∃ γ : Pi1 M b, prepend γ q = r ∧ ρ γ * g = h) ∧
      (∀ q g, B.proj (Q (q,g)) = projection b q) ∧
      (∀ q g h, B.action.act (Q (q,g)) h = Q (q,g*h)) ∧
      (∀ i (x : s.cover.U i) g, Q ((s.e i).symm x.val,g) = A.point i x g) ∧
      (∀ i, C.U i = s.cover.U i) ∧
      (∀ i (x : C.U i), (C.s i).toFun x = Q ((s.e i).symm x.val,1)) ∧
      (∀ i j, ConstantTransition (C.s i) (C.s j)) ∧
      GaugeData.IsFlat B ω ∧ ZeroForms ω C ∧
      p₀ = Q ((distinguished b).val,1) ∧ B.proj p₀ = b ∧
      ∀ γ : Pi1 M b, Q (prepend γ (distinguished b).val,1) = B.action.act p₀ (ρ γ)⁻¹

end JointTopology.Bundles.Reconstruction

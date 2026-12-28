import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHolonomy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BReconstruct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_8

namespace JointTopology.Bundles.Classification
open SmoothManifolds FormData GaugeData Holonomy Specs.Geo0702.Core.Principal P202Specs.Topology
open Geo0701.Specs.UniversalDeck
open JointTopology.Homotopy.HCover.Spec (prepend)
universe u

def Conjugate {M G : Type u} [TopologicalSpace M] [Group G] {b : M}
    (ρ τ : Pi1 M b →* G) : Prop := ∃ a : G, ∀ γ, τ γ = a⁻¹ * ρ γ * a

/-- A bijection presented by totality, realization and exact equivalence relations.
The image tests work with any flat representative of the reconstructed class. -/
def resultType : Prop :=
  ∀ {n d : ℕ} {M G : Type u} [TopologicalSpace M] [ConnectedSpace M]
    [TopologicalSpace G] [Group G] (S : Manifold n .euclidean M)
    {L : Manifold d .euclidean G} (H : LieStructure L) (b : M),
  (∀ ρ : Pi1 M b →* G, ∃ (P : Type u) (t : TopologicalSpace P), letI := t
    ∃ (B : SmoothPrincipalBundle S L H P) (ω : Connection B) (p : Mark B b)
      (F : Total b × G → P), IsFlat B ω ∧ Represents ω p ρ ∧
      Topology.IsQuotientMap F ∧ p.val = F ((distinguished b).val,1) ∧
      (∀ q g, B.proj (F (q,g)) = projection b q) ∧
      (∀ q g h, B.action.act (F (q,g)) h = F (q,g*h)) ∧
      (∀ q g r h, F (q,g) = F (r,h) ↔ ∃ γ : Pi1 M b, prepend γ q = r ∧ ρ γ * g = h)) ∧
  ∀ {P : Type u} [TopologicalSpace P] (B : SmoothPrincipalBundle S L H P) (p : Mark B b),
  (∀ ω : Connection B, IsFlat B ω → ∃! ρ, Represents ω p ρ) ∧
  (∀ (ω η : Connection B) ρ τ, IsFlat B ω → IsFlat B η →
    Represents ω p ρ → Represents η p τ →
    ((∃ f : basedGauge B p, vectorPullback f.val.val f.val.property.1 η.form = ω.form) ↔ ρ = τ) ∧
    ((∃ f : gaugeGroup B, vectorPullback f.val f.property.1 η.form = ω.form) ↔ Conjugate ρ τ)) ∧
  ∀ {Q : Type u} [TopologicalSpace Q] (C : SmoothPrincipalBundle S L H Q)
    (q : Mark C b) (η : Connection C) τ, IsFlat C η → Represents η q τ →
  (∀ (ω : Connection B) ρ, IsFlat B ω → Represents ω p ρ →
    ((∃ f, IsMarkedFlatIso B C ω η p q f) ↔ ρ = τ) ∧
    ((∃ f, IsFlatIso B C ω η f) ↔ Conjugate ρ τ)) ∧
  ((∃ ω : Connection B, IsFlat B ω ∧ Represents ω p τ) ↔
    ∃ f : SmoothPrincipalIso B C, f.toHomeomorph p.val = q.val) ∧
  ((∃ (ω : Connection B) (ρ : Pi1 M b →* G), IsFlat B ω ∧ Represents ω p ρ ∧ Conjugate ρ τ) ↔
    Nonempty (SmoothPrincipalIso B C))

end JointTopology.Bundles.Classification

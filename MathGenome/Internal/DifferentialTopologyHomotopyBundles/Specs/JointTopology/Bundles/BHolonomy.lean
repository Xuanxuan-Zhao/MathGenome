import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCover

namespace JointTopology.Bundles.Holonomy
open SmoothManifolds FormData GaugeData Specs.Geo0702.Core.Principal P202Specs.Topology
universe u
variable {n d : ℕ} {M G P Q : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] [TopologicalSpace Q] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    {B : SmoothPrincipalBundle S L H P} {C : SmoothPrincipalBundle S L H Q}

/-- Intrinsic chart description of the transport in 5.10. -/
structure Transport (ω : Connection B) where
  move : ∀ {x y : M}, PathClass x y → Mark B x → Mark B y
  refl : ∀ x, move (.refl x) = id
  trans : ∀ {x y z : M} (a : PathClass x y) (b : PathClass y z) p,
    move (a.trans b) p = move b (move a p)
  equiv : ∀ {x y : M} (a : PathClass x y) (p : Mark B x) (g : G),
    (move a ⟨B.action.act p.val g, (B.proj_act _ _).trans p.property⟩).val =
      B.action.act (move a p).val g
  chart : ∀ {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu), localForm B ω s = 0 →
    ∀ {x y : M} (a : Path x y) (h : ∀ t, a t ∈ U) (p : Mark B x) (g : G),
      p.val = B.action.act (s.toFun ⟨a 0,h 0⟩) g →
      (move (.mk a) p).val = B.action.act (s.toFun ⟨a 1,h 1⟩) g

def Represents (ω : Connection B) {x : M} (p : Mark B x) (ρ : Pi1 M x →* G) : Prop :=
  ∃ T : Transport ω, ∀ γ, (T.move (pathClass γ) p).val = B.action.act p.val (ρ γ)⁻¹

variable (ω : Connection B) (η : Connection C)
    {x : M} (p : Mark B x) (q : Mark C x)
def existenceType : Prop :=
  IsFlat B ω → ∃! ρ, Represents ω p ρ

def invariantType : Prop :=
  ∀ (f : SmoothPrincipalIso B C), IsMarkedFlatIso B C ω η p q f →
    ∀ ρ σ, Represents ω p ρ → Represents η q σ → ρ = σ

def changeType : Prop :=
  IsFlat B ω → ∀ (a : G) (r : Mark B x), r.val = B.action.act p.val a →
    ∀ ρ σ, Represents ω p ρ → Represents ω r σ →
      ∀ γ, σ γ = a⁻¹ * ρ γ * a

def existenceTypeFull : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    {B : SmoothPrincipalBundle S L H P}
    (ω : Connection B) {x : M} (p : Mark B x),
    existenceType ω p

def invariantTypeFull : Prop :=
  ∀ {n d : ℕ} {M G P Q : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] [TopologicalSpace Q] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    {B : SmoothPrincipalBundle S L H P} {C : SmoothPrincipalBundle S L H Q}
    (ω : Connection B) (η : Connection C) {x : M} (p : Mark B x) (q : Mark C x),
    invariantType ω η p q

def changeTypeFull : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M}
    {L : Manifold d .euclidean G} {H : LieStructure L}
    {B : SmoothPrincipalBundle S L H P}
    (ω : Connection B) {x : M} (p : Mark B x),
    changeType ω p

end JointTopology.Bundles.Holonomy

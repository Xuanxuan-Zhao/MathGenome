import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHorizontal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_1
import Mathlib.Topology.LocallyConstant.Basic

namespace JointTopology.Bundles.FlatLocal
open SmoothManifolds FormData ConnectionCharts Specs.Geo0702.Core.Principal
universe u v
variable {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} {B : SmoothPrincipalBundle S L H P}

/-- The right transition on the full intersection. It is unique by freeness. -/
def ConstantTransition {U V : Set M} {hu : IsOpen U} {hv : IsOpen V}
    (s : LocalSection B U hu) (t : LocalSection B V hv) : Prop :=
  ∃ g : ↥(U ∩ V) → G, IsLocallyConstant g ∧
    ∀ x, t.toFun ⟨x.val,x.property.2⟩ = B.action.act (s.toFun ⟨x.val,x.property.1⟩) (g x)

def Through (ω : Connection B) : Prop :=
  ∀ p : P, ∃ (U : Set M) (hU : IsOpen U) (hp : B.proj p ∈ U) (s : LocalSection B U hU),
    s.toFun ⟨B.proj p, hp⟩ = p ∧ localForm B ω s = 0

def ZeroForms (ω : Connection B) {I : Type v} (C : Cover B I) : Prop :=
  ∀ i, localForm B ω (C.s i) = 0

def resultType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P),
  (∀ ω : Connection B,
    (GaugeData.IsFlat B ω ↔ Through ω) ∧
    (Through ω ↔ ∃ (I : Type u) (C : Cover B I), ZeroForms ω C) ∧
    (∀ {I : Type v} (C : Cover B I), ZeroForms ω C → GaugeData.IsFlat B ω) ∧
    ∀ {U V : Set M} {hu : IsOpen U} {hv : IsOpen V}
      (s : LocalSection B U hu) (t : LocalSection B V hv),
      localForm B ω s = 0 → localForm B ω t = 0 → ConstantTransition s t) ∧
  ∀ {I : Type v} (C : Cover B I), (∀ i j, ConstantTransition (C.s i) (C.s j)) →
    ∃! ω : Connection B, GaugeData.IsFlat B ω ∧ ZeroForms ω C

end JointTopology.Bundles.FlatLocal

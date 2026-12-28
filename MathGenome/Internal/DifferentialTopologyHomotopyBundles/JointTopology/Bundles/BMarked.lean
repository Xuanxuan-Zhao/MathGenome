import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BMarked

noncomputable section
namespace JointTopology.Bundles.Marked
open Specs.Geo0702.Core.Principal

namespace API
abbrev Lift : Expected.LiftType := @JointTopology.Bundles.Marked.Lift
abbrev LiftIso : Expected.LiftIsoType := @JointTopology.Bundles.Marked.LiftIso
abbrev LiftClasses : Expected.LiftClassesType := @JointTopology.Bundles.Marked.LiftClasses
abbrev TwistPairs : Expected.TwistPairsType := @JointTopology.Bundles.Marked.TwistPairs
abbrev TwistRel : Expected.TwistRelType := @JointTopology.Bundles.Marked.TwistRel
abbrev TwistTotal : Expected.TwistTotalType := @JointTopology.Bundles.Marked.TwistTotal
abbrev twistMk : Expected.twistMkType := @JointTopology.Bundles.Marked.twistMk
abbrev TwistIso : Expected.TwistIsoType := @JointTopology.Bundles.Marked.TwistIso
abbrev IsTorsor : Expected.IsTorsorType := @JointTopology.Bundles.Marked.IsTorsor
abbrev IsAddTorsor : Expected.IsAddTorsorType := @JointTopology.Bundles.Marked.IsAddTorsor
end API

universe u
variable {H G X P E : Type u} [Group H] [Group G]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace P] [TopologicalSpace E]
  {φ : H →* G} {B : PrincipalBundle G X P}

theorem twistMk_balance (Q : Lift φ B) (L : PrincipalBundle φ.ker X E)
    (q : Q.source.total) (l : E) (h : Q.source.bundle.proj q = L.proj l) (a : φ.ker) :
    twistMk Q L ⟨(Q.source.bundle.action.act q a.val, l),
      (Q.source.bundle.proj_act q a.val).trans h⟩ =
    twistMk Q L ⟨(q, L.action.act l a), h.trans (L.proj_act l a).symm⟩ :=
  Quot.sound (r := TwistRel Q L) ⟨a, rfl, rfl⟩

end JointTopology.Bundles.Marked

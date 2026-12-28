import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSimTests
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_23
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPi

open CategoryTheory Opposite
universe u

namespace JointTopology.Homotopy.Equivariant.Simplicial

/-- Weak homotopy equivalence of the realized map. -/
abbrev realizationWeak := @Spec.realizationWeak.{u}

/-- Weak equivalence at each orbit of the diagram. -/
abbrev objectwiseWeak := @Spec.objectwiseWeak.{u}

/-- Weak equivalence on the fixed simplicial sets for all subgroups. -/
abbrev fixedPointWeak := @Spec.fixedPointWeak.{u}

theorem fixedPointWeak_iff {G : Type u} [Group G] {X Y : GSSet G} (f : X ⟶ Y) :
    fixedPointWeak f ↔ ∀ H : Subgroup G,
      realizationWeak (((Phi G).map f).app (op (⟨H⟩ : Orbit G))) := by
  constructor
  · exact fun h H => h (op ⟨H⟩)
  · exact fun h A => h A.unop.subgroup

end JointTopology.Homotopy.Equivariant.Simplicial

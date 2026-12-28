import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_23
import Mathlib.AlgebraicTopology.SingularSet

open CategoryTheory
universe u

namespace JointTopology.Homotopy.Equivariant.Simplicial.Spec

abbrev realizationWeakType := ∀ {X Y : SSet.{u}}, (X ⟶ Y) → Prop

/-- Test the continuous map induced by geometric realization (TOP04 §5). -/
def realizationWeak {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  HPi.Spec.weakEquivalence (SSet.toTop.map f).hom

abbrev objectwiseWeakType := ∀ {G : Type u} [Group G] {F D : Diagram G}, (F ⟶ D) → Prop

/-- The objects of the opposite orbit category range over all subgroups. -/
def objectwiseWeak {G : Type u} [Group G] {F D : Diagram G} (η : F ⟶ D) : Prop :=
  ∀ A : (Orbit G)ᵒᵖ, realizationWeak (η.app A)

abbrev fixedPointWeakType := ∀ {G : Type u} [Group G] {X Y : GSSet G}, (X ⟶ Y) → Prop

/-- Apply 5.23 before realization, as in the fixed-point test of 5.26–5.27. -/
def fixedPointWeak {G : Type u} [Group G] {X Y : GSSet G} (f : X ⟶ Y) : Prop :=
  objectwiseWeak ((Phi G).map f)

end JointTopology.Homotopy.Equivariant.Simplicial.Spec

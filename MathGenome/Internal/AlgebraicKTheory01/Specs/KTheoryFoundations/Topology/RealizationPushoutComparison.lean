import Mathlib.Topology.Category.TopCat.Limits.Basic
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.Whitehead

/-! Homotopy invariance of topological pushouts along closed cofibrations. -/

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval

universe u

namespace KTheoryFoundations.RealizationPushoutSpec

/-- Ordinary homotopy extension, with the homotopy prescribed along the given map. -/
def HasHomotopyExtension {A B : TopCat.{u}} (i : A ⟶ B) : Prop :=
  ∀ (Z : TopCat.{u}) (f : C(B, Z)) (g : C(A, Z))
    (h : ContinuousMap.Homotopy (f.comp i.hom) g),
    ∃ F : C(B, Z), ∃ H : ContinuousMap.Homotopy f F,
      ∀ (t : I) (a : A), H (t, i a) = h (t, a)

/-- The attaching inclusion is a closed embedding with homotopy extension. -/
def ClosedCofibration {A B : TopCat.{u}} (i : A ⟶ B) : Prop :=
  Topology.IsClosedEmbedding i ∧ HasHomotopyExtension i

/-- The comparison of the actual pushouts is a homotopy equivalence and restricts
to the specified comparison on each summand. -/
def realizationPushoutComparison : Prop :=
  ∀ {A B D A' B' D' : TopCat.{u}}
    (f : A ⟶ D) (i : A ⟶ B) (f' : A' ⟶ D') (i' : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D')
    (hd : f ≫ d = a ≫ f') (hb : i ≫ b = a ≫ i'),
    ClosedCofibration i → ClosedCofibration i' →
    P202Specs.Topology.HasHomotopyInverse a.hom →
    P202Specs.Topology.HasHomotopyInverse b.hom →
    P202Specs.Topology.HasHomotopyInverse d.hom →
    let p := pushout.map f i f' i' d b a hd hb
    pushout.inl f i ≫ p = d ≫ pushout.inl f' i' ∧
    pushout.inr f i ≫ p = b ≫ pushout.inr f' i' ∧
    P202Specs.Topology.HasHomotopyInverse p.hom

end KTheoryFoundations.RealizationPushoutSpec

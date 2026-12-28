import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HInfiniteSerre

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open JointTopology.LocalSystems JointTopology.LocalHomology
universe u v w
namespace JointTopology.Homotopy.HInfiniteSerre
open HSerreH HReplacements.Spec HFiberSystem.Spec HFiberWeak.Spec HFilteredNatural
open HCG.Spec C4_2.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def generalMapType : Prop :=
  ∀ (M : Type v) [AddCommGroup M] (r : Rules.{u,v})
    (D : ∀ X : Fibration.{u}, Sequence M X r),
    (∀ X Y (g : Square X Y),
      (∀ i : ℕ, Set.MapsTo g.b (skeletonLT X.B (i+1)) (skeletonLT Y.B (i+1))) →
      ∃ f, Natural (D X) (D Y) g f ∧ Comparison (D X) (D Y) g f) →
    (∀ X, Stable (D X).pages) →
    (∀ X (p : ℕ) (n : ℤ), (D X).abut.F p n =
      (homologyMap ((K M).map (TopCat.ofHom
        (⟨Subtype.val,continuous_subtype_val⟩ :
          C(↥(X.s ⁻¹' skeletonLT X.B (p+1)),X.E)))) n).hom.toAddMonoidHom.range) →
    ∀ X Y (g : Square X Y), Approximation g → ∃ f, Natural (D X) (D Y) g f

end JointTopology.Homotopy.HInfiniteSerre

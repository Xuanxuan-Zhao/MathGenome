import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HInfiniteSerre

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
universe u v
namespace JointTopology.Homotopy.HInfiniteSerre

def layerImageType : Prop :=
  ∀ (M : Type v) [AddCommGroup M] (r : HSerreH.Rules.{u,v})
    (D : ∀ X : Fibration.{u}, Sequence M X r),
    (∀ {X Y : Fibration.{u}} (g : Square X Y),
      (∀ i : ℕ, Set.MapsTo g.b (skeletonLT X.B (i+1)) (skeletonLT Y.B (i+1))) →
      ∃ f : PageMap (D X).pages (D Y).pages,
        Natural (D X) (D Y) g f ∧ Comparison (D X) (D Y) g f) →
    ∀ (X : Fibration.{u}) (p : ℕ) (n : ℤ)
      (j : (HLayer.layer X.s p).space ⟶ X.E),
      (∀ z, j z = HReplacements.Spec.pathSource X.s z.val) →
      let i : TopCat.of (X.s ⁻¹' skeletonLT X.B (p+1)) ⟶ X.E :=
        TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      (homologyMap ((HSerreH.K M).map i) n).hom.toAddMonoidHom.range =
        (homologyMap ((HSerreH.K M).map j) n).hom.toAddMonoidHom.range

end JointTopology.Homotopy.HInfiniteSerre

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_27
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitQuillen

open CategoryTheory HomotopicalAlgebra Opposite DerivedFormalization DerivedFormalization.Model
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial
open OrbitWFS

private theorem derivedEquivalence {C B : Type (u+1)} [Category.{u} C] [Category.{u} B]
    [FunctorialModelCategory C] [FunctorialModelCategory B]
    {L : C ⥤ B} {R : B ⥤ C} {adj : L ⊣ R} (h : IsQuillen adj)
    (test : ∀ (X : C) (Y : B) [IsCofibrant X] [IsFibrant Y] (p : L.obj X ⟶ Y),
      weakEquivalences B p ↔ weakEquivalences C (adj.homEquiv X Y p)) :
    ∃ (c : Replacement C) (d : Replacement B) (a : DerivedAdjunctionData adj c d),
      a.left.IsEquivalence ∧ a.right.IsEquivalence := by
  obtain ⟨c⟩ := replacementExists C
  obtain ⟨d⟩ := replacementExists B
  let a := h.derivedAdjunction c d
  have hl : a.left.IsEquivalence := (DerivedAdjunctionData.isEquivalence_iff h a).2 test
  exact ⟨c, d, a, hl, a.adjunction.isEquivalence_right_of_isEquivalence_left⟩

theorem orbitQuillenEquivalence : Spec.orbitQuillenEquivalenceType.{u} := by
  intro M h G _ _
  obtain ⟨models, comparison⟩ := OrbitQuillen.orbitQuillen.{u}
  obtain ⟨dm, em, dl, dc, el, ec, _⟩ := models M h G
  obtain ⟨D, wd, fd, cd, d₁, d₂⟩ := dm
  obtain ⟨E, we, fe, ce, e₁, e₂⟩ := em
  let D' := FunctorialModelCategory.ofInstances (Diagram G)
  let E' := FunctorialModelCategory.ofInstances (GSSet G)
  obtain ⟨adj, formula, hq, _, _, test⟩ := comparison M h G wd fd cd we fe
  refine ⟨D', E', wd, fd, cd, we, fe, ce, adj, formula, hq, test, derivedEquivalence hq ?_⟩
  intro F X hf hx p
  rw [we, wd]
  have t := test F X hf hx p
  exact ⟨fun hp A => t.mp (fun B => hp B.unop) (op A),
    fun hp A => t.mpr (fun B => hp B.unop) (op A)⟩

end JointTopology.Homotopy.Equivariant.Simplicial

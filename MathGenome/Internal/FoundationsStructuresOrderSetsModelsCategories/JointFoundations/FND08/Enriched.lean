import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Monoidal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Enriched

open CategoryTheory MonoidalCategory BraidedCategory
noncomputable section
namespace JointFoundations.FND08
universe v u w t

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

abbrev VCategory (A : Type w) := Specs.JointFoundations.FND08.VCategory V A

abbrev VFunctor (A : Type w) [VCategory V A] (B : Type t) [VCategory V B] :=
  Specs.JointFoundations.FND08.VFunctor V A B

abbrev ofEnriched (A : Type w) := Specs.JointFoundations.FND08.ofEnriched V A
abbrev toEnriched (A : Type w) := Specs.JointFoundations.FND08.toEnriched V A

theorem enrichedRoundTrips : Specs.JointFoundations.FND08.enrichedRoundTrips := by
  intro V _ _ _ A
  constructor <;> intro E <;> cases E <;>
    unfold Specs.JointFoundations.FND08.toEnriched Specs.JointFoundations.FND08.ofEnriched <;>
    (try dsimp only) <;> congr 1 <;> funext a b c <;> exact SymmetricCategory.symmetry_assoc _ _ _

variable (A : Type w) [P : VCategory V A] (B : Type t) [Q : VCategory V B]

/-- Change the convention on composition, leaving both parts of a functor intact. -/
def enrichedFunctorEquiv :
    letI := toEnriched V A P
    letI := toEnriched V B Q
    VFunctor V A B ≃ EnrichedFunctor V A B := by
  letI := toEnriched V A P
  letI := toEnriched V B Q
  refine {
    toFun := fun F => {
      obj := F.obj
      map := F.map
      map_id := F.map_id
      map_comp := ?_ }
    invFun := fun G => {
      obj := G.obj
      map := G.map
      map_id := G.map_id
      map_comp := ?_ }
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  · intro a b c
    change ((β_ _ _).hom ≫ P.comp a b c) ≫ F.map a c =
      (F.map a b ⊗ₘ F.map b c) ≫ (β_ _ _).hom ≫ Q.comp _ _ _
    rw [Category.assoc, F.map_comp, braiding_naturality_assoc]
  · intro a b c
    have h := G.map_comp a b c
    change ((β_ _ _).hom ≫ P.comp a b c) ≫ G.map a c =
      (G.map a b ⊗ₘ G.map b c) ≫ (β_ _ _).hom ≫ Q.comp _ _ _ at h
    rw [Category.assoc, braiding_naturality_assoc] at h
    exact (cancel_epi _).mp h

theorem enrichedFunctorBridge : Specs.JointFoundations.FND08.enrichedFunctorBridge := by
  intro V _ _ _ A P B Q
  exact ⟨enrichedFunctorEquiv V A B, fun _ => ⟨rfl, HEq.rfl⟩⟩

end JointFoundations.FND08

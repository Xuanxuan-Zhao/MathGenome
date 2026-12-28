import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Additive
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C04_01

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Preadditive
open scoped Classical

namespace JointFoundations.FND08

universe u v u' v' w w' w''

theorem biconeCriterion :
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C} (b : Bicone A),
    (∑ j, b.π j ≫ b.ι j) = 𝟙 b.pt ↔ Nonempty b.IsBilimit := by
  intro C _ _ J _ A b
  exact ⟨fun h => ⟨isBilimitOfTotal b h⟩, fun ⟨h⟩ => IsBilimit.total h⟩

theorem productInjections :
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C} (t : Cone (Discrete.functor A)),
    IsLimit t → ∃! i : ∀ j, A j ⟶ t.pt,
      (∀ j k, i j ≫ t.π.app ⟨k⟩ = if h : j = k then eqToHom (congrArg A h) else 0) ∧
      (∑ j, t.π.app ⟨j⟩ ≫ i j) = 𝟙 t.pt := by
  intro C _ _ J _ A t ht
  let b := Bicone.ofLimitCone ht
  refine ⟨b.ι, ⟨b.ι_π, IsBilimit.total (biconeIsBilimitOfLimitConeOfIsLimit ht)⟩, ?_⟩
  intro i hi
  funext j
  apply ht.hom_ext
  rintro ⟨k⟩
  exact (hi.1 j k).trans (b.ι_π j k).symm

theorem coproductProjections :
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C} (t : Cocone (Discrete.functor A)),
    IsColimit t → ∃! p : ∀ j, t.pt ⟶ A j,
      (∀ j k, t.ι.app ⟨j⟩ ≫ p k = if h : j = k then eqToHom (congrArg A h) else 0) ∧
      (∑ j, p j ≫ t.ι.app ⟨j⟩) = 𝟙 t.pt := by
  intro C _ _ J _ A t ht
  let b := Bicone.ofColimitCocone ht
  refine ⟨b.π, ⟨b.ι_π, IsBilimit.total (biconeIsBilimitOfColimitCoconeOfIsColimit ht)⟩, ?_⟩
  intro p hp
  funext k
  apply ht.hom_ext
  rintro ⟨j⟩
  exact (hp.1 j k).trans (b.ι_π j k).symm

theorem emptyBiproductZero :
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C} [IsEmpty J] (b : Bicone A),
    Nonempty b.IsBilimit ↔ IsZero b.pt := by
  intro C _ _ J _ A _ b
  rw [← biconeCriterion, IsZero.iff_id_eq_zero]
  simp [eq_comm]

theorem additiveMapsBiproduct :
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C}
    {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (b : Bicone A), b.IsBilimit → Nonempty (F.mapBicone b).IsBilimit := by
  intro C _ _ J _ A D _ _ F _ b hb
  apply (biconeCriterion _).mp
  have e := congrArg (fun f : b.pt ⟶ b.pt => F.map f) (IsBilimit.total hb)
  simp only [F.map_sum, F.map_comp, F.map_id] at e
  exact e

theorem biproductComposition :
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C}
    {K : Type w'} [Fintype K] {B : K → C} {L : Type w''} [Fintype L] {Z : L → C}
    (a : Bicone A) (b : Bicone B) (c : Bicone Z), b.IsBilimit →
    ∀ (g : a.pt ⟶ b.pt) (h : b.pt ⟶ c.pt) (j : J) (l : L),
      a.ι j ≫ (g ≫ h) ≫ c.π l =
        ∑ k, (a.ι j ≫ g ≫ b.π k) ≫ (b.ι k ≫ h ≫ c.π l) := by
  intro C _ _ J _ A K _ B L _ Z a b c hb g h j l
  calc
    _ = a.ι j ≫ g ≫ (∑ k, b.π k ≫ b.ι k) ≫ h ≫ c.π l := by
      rw [IsBilimit.total hb]
      simp
    _ = _ := by simp only [sum_comp, comp_sum, Category.assoc]

theorem biproductReconstruction :
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C}
    {K : Type w'} [Fintype K] {B : K → C} (a : Bicone A) (b : Bicone B),
    a.IsBilimit → b.IsBilimit → ∀ (g : a.pt ⟶ b.pt),
      (∑ k, ∑ j, a.π j ≫ (a.ι j ≫ g ≫ b.π k) ≫ b.ι k) = g := by
  intro C _ _ J _ A K _ B a b ha hb g
  calc
    _ = (∑ j, a.π j ≫ a.ι j) ≫ g ≫ (∑ k, b.π k ≫ b.ι k) := by
      rw [comp_sum, comp_sum]
      simp only [sum_comp, Category.assoc]
    _ = g := by rw [IsBilimit.total ha, IsBilimit.total hb, Category.id_comp, Category.comp_id]

theorem biproductEntries :
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C}
    {K : Type w'} [Fintype K] {B : K → C} (a : Bicone A) (b : Bicone B)
    (f : ∀ k j, A j ⟶ B k) (i : J) (l : K),
    a.ι i ≫ (∑ k, ∑ j, a.π j ≫ f k j ≫ b.ι k) ≫ b.π l = f l i := by
  intro C _ _ J _ A K _ B a b f i l
  simp only [sum_comp, comp_sum, Category.assoc]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [bicone_ι_π_ne_assoc a (Ne.symm hj), zero_comp]
    · simp
  · intro k _ hk
    simp [bicone_ι_π_ne b hk]
  · simp

end JointFoundations.FND08

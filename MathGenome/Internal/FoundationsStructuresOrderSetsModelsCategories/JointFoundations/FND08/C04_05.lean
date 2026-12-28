import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Complexes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C04_01
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.GroupTheory.QuotientGroup.Basic

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08

universe v u v' u'

theorem complexAdditivity :
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    HasFiniteBiproducts (Cochains A) ∧ HasFiniteBiproducts (CochainHomotopyCategory A) ∧
    ∀ {X Y : Cochains A} (f g : X ⟶ Y) (n : ℤ), (f + g).f n = f.f n + g.f n := by
  intro A _ _ _
  let : HasFiniteProducts (Cochains A) := ⟨fun _ => inferInstance⟩
  let : HasFiniteBiproducts (Cochains A) := HasFiniteBiproducts.of_hasFiniteProducts
  refine ⟨inferInstance, ⟨fun n => ⟨fun D => ?_⟩⟩, fun _ _ _ => rfl⟩
  let Q := cochainQuotient A
  let E : Fin n → Cochains A := fun i => (D i).as
  obtain ⟨h⟩ := additiveMapsBiproduct Q (biproduct.bicone E) (biproduct.isBilimit E)
  exact HasBiproduct.mk ⟨Q.mapBicone (biproduct.bicone E), h⟩

theorem cochainHomotopyFormula :
  ∀ {A : Type u} [Category.{v} A] [Preadditive A] {X Y : Cochains A} (f g : X ⟶ Y),
    Nonempty (CochainHomotopy f g) ↔
      ∃ h : ∀ i j : ℤ, X.X i ⟶ Y.X j,
        (∀ i j, j + 1 ≠ i → h i j = 0) ∧
        ∀ n, f.f n - g.f n =
          X.d n (n + 1) ≫ h (n + 1) n + h n (n - 1) ≫ Y.d (n - 1) n := by
  intro A _ _ X Y f g
  have formula (h : ∀ i j : ℤ, X.X i ⟶ Y.X j) (n : ℤ) :
      dNext n h + prevD n h =
        X.d n (n + 1) ≫ h (n + 1) n + h n (n - 1) ≫ Y.d (n - 1) n := by
    rw [dNext_eq h (ComplexShape.up_mk n (n + 1) rfl),
      prevD_eq h (ComplexShape.up_mk (n - 1) n (sub_add_cancel n 1))]
  constructor
  · rintro ⟨h⟩
    exact ⟨h.hom, h.zero, fun n => (sub_eq_iff_eq_add.mpr (h.comm n)).trans (formula _ n)⟩
  · rintro ⟨h, hz, he⟩
    exact ⟨⟨h, hz, fun n => sub_eq_iff_eq_add.mp ((he n).trans (formula h n).symm)⟩⟩

theorem cochainHomQuotient :
  ∀ (A : Type u) [Category.{v} A] [Preadditive A],
    let Q := cochainQuotient A
    Q.Additive ∧ Function.Surjective Q.obj ∧
    (∀ X Y : Cochains A,
      let p : (X ⟶ Y) →+ (Q.obj X ⟶ Q.obj Y) := Q.mapAddHom
      (∀ f, f ∈ p.ker ↔ Nonempty (CochainHomotopy f 0)) ∧
      (∃ e : ((X ⟶ Y) ⧸ p.ker) ≃+ (Q.obj X ⟶ Q.obj Y),
        ∀ f : X ⟶ Y, e (QuotientAddGroup.mk f) = Q.map f)) ∧
    (∀ {X Y Z : Cochains A} (f : X ⟶ Y) (g : Y ⟶ Z),
      Q.map (f ≫ g) = Q.map f ≫ Q.map g) := by
  intro A _ _
  let Q := cochainQuotient A
  refine ⟨inferInstance, HomotopyCategory.quotient_obj_surjective, ?_,
    fun f g => Q.map_comp f g⟩
  intro X Y
  let p : (X ⟶ Y) →+ (Q.obj X ⟶ Q.obj Y) := Q.mapAddHom
  have hp : Function.Surjective p := fun g => ⟨Q.preimage g, Q.map_preimage g⟩
  exact ⟨fun f => HomotopyCategory.quotient_map_eq_zero_iff f,
    QuotientAddGroup.quotientKerEquivOfSurjective p hp, fun _ => rfl⟩

theorem degreewiseAdditiveAction :
  ∀ {A : Type u} [Category.{v} A] [Preadditive A]
    {B : Type u'} [Category.{v'} B] [Preadditive B] (F : A ⥤ B) [F.Additive],
    let T := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let K := F.mapHomotopyCategory (ComplexShape.up ℤ)
    T.Additive ∧ K.Additive ∧
    (∀ (X : Cochains A) (i : ℤ), (T.obj X).X i = F.obj (X.X i)) ∧
    (∀ (X : Cochains A) (i j : ℤ), (T.obj X).d i j = F.map (X.d i j)) ∧
    (∀ {X Y : Cochains A} (f : X ⟶ Y) (i : ℤ), (T.map f).f i = F.map (f.f i)) ∧
    (∀ {X Y : Cochains A} {f g : X ⟶ Y} (h : CochainHomotopy f g) (i j : ℤ),
      (F.mapHomotopy h).hom i j = F.map (h.hom i j)) ∧
    Nonempty (cochainQuotient A ⋙ K ≅ T ⋙ cochainQuotient B) := by
  intro A _ _ B _ _ F _
  exact ⟨inferInstance, inferInstance, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, ⟨F.mapHomotopyCategoryFactors _⟩⟩

theorem cohomologyDescent :
  ∀ (A : Type u) [Category.{v} A] [Abelian A] (n : ℤ),
    Nonempty (cochainQuotient A ⋙ homotopyCohomology A n ≅ cohomology A n) := by
  intro A _ _ n
  exact ⟨HomotopyCategory.homologyFunctorFactors A _ n⟩

end JointFoundations.FND08

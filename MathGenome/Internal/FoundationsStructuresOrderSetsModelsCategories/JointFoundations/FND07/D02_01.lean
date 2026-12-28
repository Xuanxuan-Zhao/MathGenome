import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Frames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C03_02

open CategoryTheory TopologicalSpace
universe u v w

namespace JointFoundations.FND07.Frames

theorem frameLaw {L : Type u} [Order.Frame L] (a : L) (S : Set L) :
    a ⊓ sSup S = sSup ((fun c => a ⊓ c) '' S) := by
  rw [sSup_image, inf_sSup_eq]

theorem meetAdjunction {L : Type u} [Order.Frame L] (a : L) :
    GaloisConnection (fun c => a ⊓ c) (implication a) :=
  (upperAdjointCriterion (fun c => a ⊓ c)).2 (frameLaw a)

theorem frameMapLaws {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M]
    (f : FrameHom L M) :
    (∀ S : Set L, f (sSup S) = sSup (f '' S)) ∧
    (∀ {ι : Type w} (s : Finset ι) (g : ι → L), f (s.inf g) = s.inf (f ∘ g)) ∧
    f ⊥ = ⊥ ∧ f ⊤ = ⊤ :=
  ⟨map_sSup f, fun s g => map_finset_inf f s g, map_bot f, map_top f⟩

theorem opensBounds {X : Type u} [TopologicalSpace X] (S : Set (Opens X)) :
    ((sSup S : Opens X) : Set X) = ⋃ U ∈ S, (U : Set X) ∧
    ((sInf S : Opens X) : Set X) = interior (⋂ U ∈ S, (U : Set X)) := by
  refine ⟨Opens.coe_sSup, ?_⟩
  change interior (sInf ((fun U : Opens X => (U : Set X)) '' S)) = _
  rw [sInf_image]
  rfl

theorem inverseImage {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (U : Opens Y) : (Opens.comap f U : Set X) = f ⁻¹' (U : Set Y) :=
  Opens.coe_comap f U

theorem omegaAction :
    (∀ X : TopCat.{u}, omega.obj X = Locale.of (Opens X)) ∧
    (∀ {X Y : TopCat.{u}} (f : X ⟶ Y), (omega.map f).unop.hom = Opens.comap f.hom) ∧
    (∀ X : TopCat.{u}, omega.map (𝟙 X) = 𝟙 (omega.obj X)) ∧
    (∀ {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
      omega.map (f ≫ g) = omega.map f ≫ omega.map g ∧
      Opens.comap (f ≫ g).hom = (Opens.comap f.hom).comp (Opens.comap g.hom)) :=
  ⟨fun _ => rfl, fun _ => rfl, omega.map_id,
    fun f g => ⟨omega.map_comp f g, Opens.comap_comp g.hom f.hom⟩⟩

end JointFoundations.FND07.Frames

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping
import Mathlib.AlgebraicTopology.SimplicialSet.Op

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Yoneda
open Diagram

/- The end computing maps from h_b × K. At Y the source is a coproduct
of copies of K indexed by Y → b. Thus the product in the end has one
factor [K,P(Y)] for each such arrow. -/
variable {D : Type u} [SmallCategory D]
def freeMaps (b : D) (K : SSet.{u}) (P : Dᵒᵖ ⥤ SSet.{u}) : SSet.{u} where
  obj n := { x : ∀ Y : D, (Y ⟶ b) → (Mapping K (P.obj (op Y))).obj n //
    ∀ (Y Z : D) (f : Y ⟶ b) (g : Z ⟶ Y),
      x Z (g ≫ f) = ((ihom K).map (P.map g.op)).app n (x Y f) }
  map {n m} a := ↾fun x => ⟨fun Y f => (Mapping K (P.obj (op Y))).map a (x.val Y f),
    by
      intro Y Z f g
      dsimp only
      rw [x.property Y Z f g, NatTrans.naturality_apply]⟩
  map_id := by intros; ext x Y f; simp
  map_comp := by intros; ext x Y f; simp

def atIdentity (b : D) (K : SSet.{u}) (P : Dᵒᵖ ⥤ SSet.{u}) :
    freeMaps b K P ⟶ Mapping K (P.obj (op b)) where
  app _ := ↾fun x => x.val b (𝟙 b)
  naturality _ _ _ := rfl

variable {A C : SSet.{v}}
def preserves (F : Vertex (Mapping A C)) : Prop :=
  let p := (ρ_ A).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) F)
  ∀ (J : SSet.{v}), Small.{u} J.N → ∀ (f : J ⟶ A) (c : Vertex (cocones f)),
    IsColimit f c → ∃ d, imageCocone p f c d ∧ IsColimit (f ≫ p) d

def colimitFunctors (A C : SSet.{v}) : (Mapping A C).Subcomplex where
  obj n := { x | ∀ a : n ⟶ op ⦋0⦌, preserves.{u,v} ((Mapping A C).map a x) }
  map := by
    intro n m f x hx a
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hx _

def free (j : A ⟶ C) : Prop :=
  ∀ (E : SSet.{v}) [E.Quasicategory], HasSmallColimits.{v,u} E →
    CategoricalEquivalence ((colimitFunctors.{u,v} C E).ι ≫ (MonoidalClosed.pre j).app E)

def dense (j : A ⟶ C) : Prop :=
  ∀ X : Vertex C, ∃ (J : SSet.{v}), Small.{u} J.N ∧ J.Quasicategory ∧
    ∃ t : J ⟶ paths j (SSet.const X), CategoricalEquivalence t ∧
      ∃ c : Vertex (cocones (t ≫ first _ _ ≫ j)),
        c.val.1 = X ∧ legs _ c = t ≫ second _ _ ∧ IsColimit _ c

def fullyFaithful (j : A ⟶ C) : Prop :=
  ∀ x y : Vertex A, ∃ e : mappingSpace x y ⟶ mappingSpace (j.app _ x) (j.app _ y),
    e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ (ihom Δ[1]).map j ∧ WeakEquivalence e

abbrev presheaves (B : SSet.{u+1}) := Mapping B.op Spaces.{u}

variable {B : SSet.{u+1}}

def leftHalf (n : ℕ) : ⦋n⦌ ⟶ ⦋n+n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val, by have hi : i.val < n+1 := i.isLt; change _ < n+n+1+1; omega⟩, fun _ _ h => h⟩

def rightHalf (n : ℕ) : ⦋n⦌ ⟶ ⦋n+n+1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨n+1+i.val, by have hi : i.val < n+1 := i.isLt; change _ < n+n+1+1; omega⟩,
    fun _ _ h => Nat.add_le_add_left h _⟩

/-- A section of (a,b) ↦ j(b)(a) over Tw(B), written on simplices
[ n ]ᵒᵖ ⋆ [ n ]. Its values at identities are the universal elements. -/
def represents (j : B ⟶ presheaves B) : Prop :=
  ∃ (pt : Vertex Spaces.{u}), objectSpace pt = 𝟙_ SSet ∧
  ∃ s : ∀ n : ℕ, B _⦋n+n+1⦌ → (Mapping Δ[1] Spaces.{u}) _⦋n⦌,
    (∀ (n m : ℕ) (a : ⦋n⦌ ⟶ ⦋m⦌) (d : ⦋n+n+1⦌ ⟶ ⦋m+m+1⦌),
      leftHalf n ≫ d = SimplexCategory.rev.map a ≫ leftHalf m →
      rightHalf n ≫ d = a ≫ rightHalf m →
      ∀ z, s n (B.map d.op z) = (Mapping Δ[1] Spaces.{u}).map a.op (s m z)) ∧
    (∀ n z, (evalAt _ 1 0).app _ (s n z) = (SSet.const (X := B) pt).app _ (B.map (rightHalf n).op z)) ∧
    (∀ n z, (evalAt _ 1 1).app _ (s n z) =
      (uncurry (𝟙 (presheaves B))).app _
        (SSet.opObjEquiv.symm (B.map (leftHalf n).op z), j.app _ (B.map (rightHalf n).op z))) ∧
    ∀ (b : Vertex B) (F : Vertex (presheaves B)),
      let ev := evaluate Spaces.{u} (SSet.opObjEquiv.symm b)
      let M := mappingSpace (j.app _ b) F
      ∃ (e : M ⟶ mappingSpace pt (ev.app _ F))
        (h : M ⟶ Mapping Δ[2] Spaces.{u})
        (r : mappingSpace pt (ev.app _ F) ⟶ SSet.uliftFunctor.{u+1,u}.obj (objectSpace (ev.app _ F))),
        WeakEquivalence e ∧ WeakEquivalence r ∧ WeakEquivalence (e ≫ r) ∧
        h ≫ edgeRestriction _ 2 = SSet.const (s 0 (B.σ 0 b)) ∧
        h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map ev ∧
        h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _

namespace Expected

def enriched : Prop :=
  ∀ (D : Type u) [SmallCategory D] (b : D) (P : Dᵒᵖ ⥤ SSet.{u}),
    (∀ Y, (P.obj Y).KanComplex) → ∀ m : ℕ, IsIso (atIdentity b Δ[m] P)

def yoneda : Prop :=
  ∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
    ∃ j : B ⟶ presheaves B, represents j ∧ fullyFaithful j ∧ dense.{u,u+1} j ∧
      free.{u,max (u+1) v} (SSet.uliftFunctor.{v,u+1}.map j)

end Expected
end GeoVolumeTwo.Mot.Yoneda

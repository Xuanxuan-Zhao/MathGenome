import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping
import Mathlib.AlgebraicTopology.SimplicialSet.Op

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.ReductionCompletion
open Diagram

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

def restriction : Prop :=
  ∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
    ∀ j : B ⟶ presheaves B, represents j → fullyFaithful j → dense.{u,u+1} j →
      free.{u,max (u+1) v} (SSet.uliftFunctor.{v,u+1}.map j)

end Expected
end GeoVolumeTwo.Mot.ReductionCompletion

namespace GeoVolumeTwo.MotYonedaFree
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion SSet
variable {A B C : SSet.{u}}

def fullPart (A : SSet.{u}) (P : Vertex A → Prop) : A.Subcomplex where
  obj n := {z | ∀ a : n ⟶ op ⦋0⦌, P (A.map a z)}
  map := by
    intro m n f z hz a
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hz _

def fullImage (j : A ⟶ C) := fullPart C (Set.range (j.app (op ⦋0⦌)))

abbrev raise := SSet.uliftFunctor.{v,u}


section
variable {B : SSet.{u+1}}

abbrev inclusion (j : B ⟶ presheaves B) := raise.{u+1,v}.map (fullImage j).ι

end

namespace Transport
def unname (e : Vertex (Mapping A B)) : A ⟶ B :=
  (ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) e)

abbrev elements (j : A ⟶ B) (x : Vertex B) := paths j (SSet.const x)
abbrev objects (j : A ⟶ B) (x : Vertex B) : elements j x ⟶ A := first _ _
abbrev arrows (j : A ⟶ B) (x : Vertex B) : elements j x ⟶ Mapping Δ[1] B := second _ _

/-- Pointwise left Kan extension in the path model of comma categories. -/
def PointwiseExtension (j : A ⟶ B) (p : B ⟶ C) : Prop :=
  ∀ x : Vertex B, ∃ c : Vertex (Mot.cocones ((objects j x ≫ j) ≫ p)),
    c.val.1 = p.app _ x ∧ Mot.legs _ c = arrows j x ≫ (ihom Δ[1]).map p ∧ IsColimit _ c

end Transport
open Transport

/-- The relative left Kan extension problem for a simplex of parameters. -/
def KanFamilies (i : A ⟶ C) (E : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ Mapping C E) (b : Δ[n] ⟶ Mapping A E),
    (∀ t : Vertex (∂Δ[n] : SSet), PointwiseExtension i (unname (a.app _ t))) →
    a ≫ (MonoidalClosed.pre i).app E = ∂Δ[n].ι ≫ b →
    ∃ d : Δ[n] ⟶ Mapping C E, ∂Δ[n].ι ≫ d = a ∧ d ≫ (MonoidalClosed.pre i).app E = b ∧
      ∀ t : Vertex Δ[n], PointwiseExtension i (unname (d.app _ t))

namespace Expected

def restrictionOfPointwise : Prop :=
    (∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
      ∀ j : B ⟶ presheaves B, represents j → fullyFaithful j → dense.{u,u+1} j →
      ∀ E : SSet.{max (u+1) v}, E.Quasicategory → HasSmallColimits.{max (u+1) v,u} E →
      KanFamilies (inclusion.{u,v} j) E) →
    (∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
      ∀ j : B ⟶ presheaves B, represents j → fullyFaithful j → dense.{u,u+1} j →
      ∀ E : SSet.{max (u+1) v}, E.Quasicategory → HasSmallColimits.{max (u+1) v,u} E →
      ∀ p : raise.{u+1,v}.obj (presheaves B) ⟶ E, PointwiseExtension (inclusion.{u,v} j) p →
        preserves.{u,max (u+1) v} (Named p)) →
    ReductionCompletion.Expected.restriction.{u,v}

end Expected
end GeoVolumeTwo.MotYonedaFree

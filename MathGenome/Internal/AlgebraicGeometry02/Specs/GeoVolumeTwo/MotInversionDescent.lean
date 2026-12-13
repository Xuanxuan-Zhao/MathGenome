import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDay
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtension

open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversionDescent
open Mot Mot.Extension MotYonedaFree.Transport

def Reflection {P X : SSet.{u+1}} (S : Set (Relations.Arrow P)) (L : P ⟶ X) : Prop :=
  Presentable.{u+1,u} X ∧ Relations.Preserves.{u+1,u} L ∧ Relations.Inverts S L ∧
    Relations.Universal.{u+1,u} S L ∧
    ∃ r : X ⟶ P, Relations.LocalImage S r ∧ Relations.UnitProperty S L r

def Restriction {H D : SM.{u}} (S : Set (Relations.Arrow (base H)))
    (l : Vertex (strong H D)) (E : SM.{u}) : Prop :=
  let A := Day.leftMaps.{u,u+1} D E
  let B := selected H E (fun f => Relations.Preserves.{u+1,u} f ∧ Relations.Inverts S f)
  ∃ (p : A.toSSet ⟶ B.toSSet) (h : A.toSSet ⟶ Mapping Δ[2] diagrams),
    WeakEquivalence p ∧
    h ≫ edgeRestriction _ 2 = SSet.const l.val.2 ∧
    h ≫ edgeRestriction _ 0 = A.ι ≫ forgetEndpoints _ _ ∧
    h ≫ edgeRestriction _ 1 = p ≫ B.ι ≫ forgetEndpoints _ _

def Expected.descent : Prop :=
  ∀ (H : SM.{u}), Presentable.{u+1,u} (base H) →
  ∀ t, Day.Tensor H t → Day.Separately.{u,u+1} t →
  ∀ (S : Set (Relations.Arrow (base H))) (X : SSet.{u+1}) (L : base H ⟶ X),
    Reflection S L →
  ∀ m : X ⊗ X ⟶ X, Day.Separately.{u,u+1} m →
    NaturallyEquivalent ((L ⊗ₘ L) ≫ m) (t ≫ L) →
  ∃ (D : SM.{u}) (l : Vertex (strong H D)) (L' : base H ⟶ base D),
    Day.Compatible.{u,u+1} D ∧ Underlying l L' ∧ Reflection S L' ∧
    ∀ E : SM.{u}, Presentable.{u+1,u} (base E) → Day.Compatible.{u,u+1} E →
      Restriction S l E

end GeoVolumeTwo.MotInversionDescent

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayOperations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day

/-- A triangle of strong maps with two prescribed sides and cocontinuous third side. -/
def Family {F G E : SymmetricMonoidal.{v}} {T : SSet.{v+1}}
    (j : Vertex (strong F G)) (b : T ⟶ strong F E)
    (h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) : Prop :=
  h ≫ edgeRestriction _ 2 = SSet.const ((forgetEndpoints _ _).app _ j) ∧
  h ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _ ∧
  ∀ t : Vertex T, ∃ (c : Vertex (strong G E)) (g : value G.val 1 ⟶ value E.val 1),
    (forgetEndpoints _ _).app _ c = (h ≫ edgeRestriction _ 0).app _ t ∧
    component (F := G) (G := E) c g ∧ Relations.Preserves.{v,u} g

namespace Expected

def extensionSection : Prop :=
  ∀ (X : SSet.{u+1}) [X.Quasicategory], Small.{u} X.N →
  ∀ (F : SymmetricMonoidal.{max (u+1) v})
    (e : SSet.uliftFunctor.{v,u+1}.obj X ⟶ value F.val 1), CategoricalEquivalence e →
  ∀ (y : X ⟶ Yoneda.presheaves X), Yoneda.represents y → Yoneda.fullyFaithful y →
    Yoneda.dense.{u,u+1} y →
  ∀ (G : SymmetricMonoidal.{max (u+1) v})
    (q : SSet.uliftFunctor.{v,u+1}.obj (Yoneda.presheaves X) ⟶ value G.val 1)
    (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1),
    CategoricalEquivalence q → component (F := F) (G := G) j f →
    NaturallyEquivalent (e ≫ f) (SSet.uliftFunctor.{v,u+1}.map y ≫ q) →
    HasSmallColimits.{max (u+1) v,u} (value G.val 1) → Compatible.{u,_} G →
    Yoneda.free.{u,_} f →
    (∀ (D : SSet.{max (u+1) v}) [D.Quasicategory], HasSmallColimits.{_,u} D →
      ∀ n, CategoricalEquivalence (Operations.restriction.{u,_} f D n)) →
    ∀ E : SymmetricMonoidal.{max (u+1) v}, Presentable.{_,u} (value E.val 1) →
      Compatible.{u,_} E → ∀ (n : ℕ) (b : Δ[n] ⟶ strong F E),
        ∃ h, Family.{u,_} j b h

end Expected
end GeoVolumeTwo.MotDay.Restriction

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayExtensionSection

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day

namespace Expected

def extensionRelative : Prop :=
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
      Compatible.{u,_} E → ∀ (n : ℕ), 0 < n →
        ∀ (b : Δ[n] ⟶ strong F E) (h : Δ[n] ⟶ Mapping Δ[2] Monoidal.Ambient),
          Family.{u,_} j b h →
        ∀ a, Family.{u,_} j (∂Δ[n].ι ≫ b) a →
          ∃ h', Family.{u,_} j b h' ∧ ∂Δ[n].ι ≫ h' = a

end Expected
end GeoVolumeTwo.MotDay.Restriction

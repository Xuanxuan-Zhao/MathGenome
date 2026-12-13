import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayExtensionSection

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day

namespace Relative.Expected
open SSet

def basedComparison : Prop :=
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
      Compatible.{u,_} E → ∀ (n : ℕ),
  ∀ (b₀ : Vertex (strong F E)) (y : Vertex (Mapping Δ[2] Monoidal.Ambient.{max (u+1) v}))
    (d : Δ[n] ⟶ Mapping Δ[2] Monoidal.Ambient.{max (u+1) v}),
    Family.{u,_} j (SSet.const (X := Δ[n]) b₀) (SSet.const y) →
    Family.{u,_} j (SSet.const b₀) d → ∂Δ[n].ι ≫ d = SSet.const y →
    ∃ H : Δ[n] ⊗ Δ[1] ⟶ Mapping Δ[2] Monoidal.Ambient.{max (u+1) v},
      ι₀ ≫ H = SSet.const y ∧ ι₁ ≫ H = d ∧
      (∂Δ[n].ι ▷ _) ≫ H = SSet.const y ∧
      H ≫ edgeRestriction _ 2 = SSet.const ((forgetEndpoints _ _).app _ j) ∧
      H ≫ edgeRestriction _ 1 = SSet.const b₀ ≫ forgetEndpoints _ _

end Relative.Expected
end GeoVolumeTwo.MotDay.Restriction

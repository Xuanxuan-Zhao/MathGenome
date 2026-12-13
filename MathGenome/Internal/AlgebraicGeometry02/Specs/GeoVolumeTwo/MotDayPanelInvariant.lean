import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayExtensionModels
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day SSet Transitions

def Expected.panelInvariant : Prop :=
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
      Compatible.{u,_} E → ∀ x : Vertex (strong F E),
        ∀ p : value G.val 1 ⟶ value E.val 1, Unary.Models.{u,_} j f x p →
        ∀ k : (Λ[2,0] : SSet) ⊗ base ⟶ Categories.{max (u+1) v},
          (horn.ι 0 2 (by decide) ▷ base) ≫ k =
            (β_ _ _).hom ≫ prism (F := F) (G := G) j →
          (horn.ι 0 1 (by decide) ▷ base) ≫ k =
            (β_ _ _).hom ≫ prism (F := F) (G := E) x →
          let B := base.{max (u+1) v}
          ∃ (Z : SSet.{(max (u+1) v)+1}) (π : Z ⟶ B)
            (h : Δ[2] ⊗ Z ⟶ Categories.{max (u+1) v}),
            (Λ[2,0].ι ▷ Z) ≫ h = ((Λ[2,0] : SSet) ◁ π) ≫ k ∧
            (∀ z : Vertex Z, π.app _ z = nerveEquiv.symm ⟨1⟩ →
              Monoidal.Realizes (SSet.yonedaEquiv
                (lift (stdSimplex.δ 0) (SSet.const (X := Δ[1]) z) ≫ h))
                (Unary.extensionModel (G := G) E p (some : Fin 1 → Option (Fin 1)))) ∧
            ∀ (n : ℕ) (c : B.nonDegenerate n) (a : (∂Δ[n] : SSet) ⟶ Z),
              a ≫ π = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm c.val →
              ∃ t : Δ[n] ⟶ Z, ∂Δ[n].ι ≫ t = a ∧ t ≫ π = SSet.yonedaEquiv.symm c.val

end GeoVolumeTwo.MotDay.Restriction

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayExtensionModels
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day SSet Transitions
namespace PanelStages
abbrev layer (d : ℕ) := base.{v}.skeleton (d+1)
def step (d : ℕ) : (layer.{v} d).toSSet ⟶ (layer.{v} (d+1)).toSSet :=
  Subcomplex.homOfLE (base.skeleton.monotone (Nat.le_succ _))
def unary : Δ[1] ⟶ Δ[2] ⊗ (layer.{v} 0).toSSet :=
  let t : Vertex base.{v} := nerveEquiv.symm ⟨1⟩
  lift (stdSimplex.δ 0) (SSet.const (X := Δ[1])
    (show Vertex (layer.{v} 0).toSSet from ⟨t, base.mem_skeleton t (by decide)⟩))
end PanelStages
open PanelStages

def Expected.panelStages : Prop :=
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
          ∃ s : ∀ d, Δ[2] ⊗ (layer d).toSSet ⟶ Categories.{max (u+1) v},
            (∀ d, (Λ[2,0].ι ▷ (layer d).toSSet) ≫ s d =
              ((Λ[2,0] : SSet) ◁ (layer d).ι) ≫ k) ∧
            (∀ d, (Δ[2] ◁ step d) ≫ s (d+1) = s d) ∧
            Monoidal.Realizes (SSet.yonedaEquiv (unary ≫ s 0))
              (Unary.extensionModel (G := G) E p (some : Fin 1 → Option (Fin 1)))
end GeoVolumeTwo.MotDay.Restriction

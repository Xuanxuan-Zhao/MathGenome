import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayExtensionModels
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction
open Mot Mot.Day SSet Transitions

namespace PanelChoices

def attach {B : SSet.{v}} {n : ℕ} (c : B.nonDegenerate n) :
    Δ[n] ⟶ (B.skeleton (n+1)).toSSet :=
  Subcomplex.lift (SSet.yonedaEquiv.symm c.val) (by
    rw [Subcomplex.range_eq_ofSimplex]
    exact B.ofSimplex_le_skeleton _ (Nat.lt_succ_self _))

def boundaryMap {B : SSet.{v}} {n : ℕ} (c : B.nonDegenerate n) :
    (∂Δ[n] : SSet) ⟶ (B.skeleton n).toSSet :=
  Subcomplex.lift (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm c.val) (by
    rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff,
      Subcomplex.le_iff_contains_nonDegenerate]
    rintro m ⟨y,hy⟩ h
    have hm : m < n := dim_lt_of_nonDegenerate (X := ∂Δ[n])
      ⟨⟨y,h⟩, by simpa [Subcomplex.mem_nonDegenerate_iff]⟩ n
    exact B.mem_skeleton _ hm)

end PanelChoices
open PanelChoices

def Expected.panelChoices : Prop :=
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
          let L := fun d : ℕ => B.skeleton (d+1)
          ∃ I : ∀ d, (Δ[2] ⊗ (L d).toSSet ⟶ Categories.{max (u+1) v}) → Prop,
            (∃ s, I 0 s) ∧
            (∀ d s, I d s → (Λ[2,0].ι ▷ (L d).toSSet) ≫ s =
              ((Λ[2,0] : SSet) ◁ (L d).ι) ≫ k) ∧
            (∀ s, I 0 s →
              let a : Vertex B := nerveEquiv.symm ⟨1⟩
              let edge : Δ[1] ⟶ Δ[2] ⊗ (L 0).toSSet :=
                lift (stdSimplex.δ 0) (SSet.const (X := Δ[1])
                  (show Vertex (L 0).toSSet from ⟨a, B.mem_skeleton a (by decide)⟩))
              Monoidal.Realizes (SSet.yonedaEquiv (edge ≫ s))
                (Unary.extensionModel (G := G) E p (some : Fin 1 → Option (Fin 1)))) ∧
            ∀ d s, I d s →
              ∃ t : B.nonDegenerate (d+1) → (Δ[2] ⊗ Δ[d+1] ⟶ Categories.{max (u+1) v}),
                (∀ c, (Δ[2] ◁ ∂Δ[d+1].ι) ≫ t c = (Δ[2] ◁ boundaryMap c) ≫ s) ∧
                (∀ c, (Λ[2,0].ι ▷ Δ[d+1]) ≫ t c =
                  ((Λ[2,0] : SSet) ◁ SSet.yonedaEquiv.symm c.val) ≫ k) ∧
                ∀ z, (Δ[2] ◁ Subcomplex.homOfLE
                    (B.skeleton.monotone (Nat.le_succ (d+1)))) ≫ z = s →
                  (∀ c, (Δ[2] ◁ attach c) ≫ z = t c) → I (d+1) z

end GeoVolumeTwo.MotDay.Restriction

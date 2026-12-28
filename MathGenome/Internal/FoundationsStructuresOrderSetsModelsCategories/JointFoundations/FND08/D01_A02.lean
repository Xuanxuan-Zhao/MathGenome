import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_A02
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Adhesive.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open scoped Simplicial
namespace JointFoundations.FND08
universe u
noncomputable section
set_option backward.defeqAttrib.useBackward true

def exponentialIso (A Y : SSet.{u}) : (ihom A).obj Y ≅ SimplicialExponential A Y :=
  NatIso.ofComponents (fun n =>
    ((SSet.yonedaEquiv (X := (ihom A).obj Y) (n := n.unop)).symm.trans
      ((ihom.adjunction A).homEquiv (stdSimplex.obj n.unop) Y).symm).toIso) (by
    intro m n f
    apply ConcreteCategory.hom_ext; intro x
    change uncurry (SSet.yonedaEquiv.symm (((ihom A).obj Y).map f x)) =
      A ◁ stdSimplex.map f.unop ≫ uncurry (SSet.yonedaEquiv.symm x)
    exact (congrArg (fun g => uncurry (A := A) (X := Y) g)
      (SSet.yonedaEquiv_symm_naturality_left (X := (ihom A).obj Y) f.unop x).symm).trans
      (uncurry_natural_left _ _))

theorem exponentialComparison : Specs.JointFoundations.FND08.exponentialComparisonType.{u} :=
  fun A Y => ⟨exponentialIso A Y⟩

theorem prescribedInner : Specs.JointFoundations.FND08.prescribedInnerType.{u} := by
  intro A B E S i hi p hp q
  exact SSet.innerFibration_pullbackObjObjπ q

theorem prescribedBoundary : Specs.JointFoundations.FND08.prescribedBoundaryType.{u} := by
  intro A B E S i hi p hp q n
  let r := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i (BoundaryInclusion n)
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff r q]
  have : Mono r.ι := by
    change Mono (Arrow.mk i □ Arrow.mk (BoundaryInclusion n)).hom
    have : Mono (Arrow.mk i).hom := hi
    have : Mono (Arrow.mk (BoundaryInclusion n)).hom := inferInstanceAs (Mono ∂Δ[n].ι)
    have : Adhesive SSet.{u} := inferInstance
    infer_instance
  exact liftsAllMonos p hp r.ι

theorem prescribedPushout : Specs.JointFoundations.FND08.prescribedPushoutType.{u} := by
  intro A B E S i hi p hp n k h0 hn r
  let q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  exact (internalHomAdjunction₂.hasLiftingProperty_iff r q).mpr
    ((prescribedInner i p hp q).mem _ (horn_ι_mem_innerHornInclusions h0 hn))

private def endpoint (P : SSet.{u}) (k : Fin 2) : P ⟶ P ⊗ (∂Δ[1] : SSet) where
  app n := ↾fun x => (x, ⟨(SSet.const (X := P) (stdSimplex.obj₀Equiv.symm k)).app n x, by
    intro h
    obtain ⟨a,ha⟩ := h (if k = 0 then 1 else 0)
    change k = if k = 0 then 1 else 0 at ha
    split at ha <;> omega⟩)
  naturality := by intro n m f; ext x; rfl

theorem prescribedEnds : Specs.JointFoundations.FND08.prescribedEndsType.{u} := by
  intro P i
  constructor
  · refine ⟨endpoint P 0, endpoint P 1, rfl, rfl, ?_⟩
    intro Z f g h0 h1
    ext ⟨⟨n⟩⟩ ⟨x,⟨y,hy⟩⟩
    change ¬ Function.Surjective (stdSimplex.asOrderHom y) at hy
    unfold Function.Surjective at hy
    push Not at hy
    obtain ⟨k,hk⟩ := hy
    have he : ∀ a, y a = if k = 0 then 1 else 0 := by
      intro a
      have hn : y a ≠ k := hk a
      generalize y a = v at hn ⊢
      fin_cases k <;> fin_cases v <;> simp at hn ⊢
    fin_cases k
    · have e : (⟨y,hy⟩ : (∂Δ[1] : SSet) _⦋n⦌) = ((endpoint P 1).app _ x).2 := by
        apply Subtype.ext
        ext a
        exact congrArg Fin.val (he a)
      rw [e]
      exact congr($(h1).app _ x)
    · have e : (⟨y,hy⟩ : (∂Δ[1] : SSet) _⦋n⦌) = ((endpoint P 0).app _ x).2 := by
        apply Subtype.ext
        ext a
        exact congrArg Fin.val (he a)
      rw [e]
      exact congr($(h0).app _ x)
  · have : Mono i := (tensorLeft P).map_mono (BoundaryInclusion 1)
    intro E S p q
    exact ⟨fun h => prescribedInner i p h q, fun h => prescribedBoundary i p h q⟩

end
end JointFoundations.FND08

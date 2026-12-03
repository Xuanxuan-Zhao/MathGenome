import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! The simplexwise criterion for a strict simplicial fiber to model a path fiber. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.SimplicialFiberCriterionSpec

open TopologyModelSpec

/-- The induced map on the inverse images of two simplices related by a simplex operator. -/
def simplexFiberMap {P S : SSet.{u}} (p : P ⟶ S) {m n : ℕ}
    (a : (Δ[n] : SSet.{u}) ⟶ S) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    pullback p (SSet.stdSimplex.map θ ≫ a) ⟶ pullback p a :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.stdSimplex.map θ)
    (by simpa only [Category.assoc] using (pullback.condition (f := p) (g := SSet.stdSimplex.map θ ≫ a)))

/-- The constant path gives the map from the realized strict vertex fiber to the path fiber. -/
def vertexFiberComparison {P S : SSet.{u}} (p : P ⟶ S) (s : S _⦋0⦌) :
    C(realization.obj (pullback p (SSet.yonedaEquiv.symm s)),
      HomotopyFiber (realization.map p).hom (vertex s)) := by
  let a := (realization.map (pullback.fst p (SSet.yonedaEquiv.symm s))).hom
  have h (x : realization.obj (pullback p (SSet.yonedaEquiv.symm s))) :
      realization.map p (a x) = vertex s := by
    have hcomm := congrArg (fun f => realization.map f)
      (pullback.condition (f := p) (g := SSet.yonedaEquiv.symm s))
    rw [Functor.map_comp, Functor.map_comp] at hcomm
    refine (CategoryTheory.congr_fun hcomm x).trans ?_
    change realization.map (SSet.yonedaEquiv.symm s) _ =
      realization.map (SSet.yonedaEquiv.symm s) default
    congr 1
    exact Subsingleton.elim _ _
  exact ⟨fun x => ⟨(a x, ContinuousMap.const I (vertex s)), (h x).symm, rfl⟩,
    (a.continuous.prodMk continuous_const).subtype_mk _⟩

/-- If every simplex operator over the base induces a realized weak homotopy
equivalence on inverse images, each strict vertex fiber models the homotopy fiber. -/
def simplicialFiberCriterion : Prop :=
  ∀ {P S : SSet.{u}} (p : P ⟶ S),
    (∀ (m n : ℕ) (a : (Δ[n] : SSet.{u}) ⟶ S) (θ : ⦋m⦌ ⟶ ⦋n⦌),
      IsWeakEquivalence (realization.map (simplexFiberMap p a θ)).hom) →
    ∀ s : S _⦋0⦌, IsWeakEquivalence (vertexFiberComparison p s)

end KTheoryFoundations.SimplicialFiberCriterionSpec

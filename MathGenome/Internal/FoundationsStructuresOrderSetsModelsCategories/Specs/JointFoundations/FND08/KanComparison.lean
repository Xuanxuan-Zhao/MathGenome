import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RealizedSphere
noncomputable section
open CategoryTheory
open scoped Simplicial
namespace Specs.JointFoundations.FND08
open P202Specs.Topology (UnitCube CubeBoundary rawHigherMap)
universe u
variable {K L : SSet.{u}}

def realizedVertex (v : K _⦋0⦌) : |K| :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app K).app _ v)

lemma realizedVertex_map (f : K ⟶ L) (v : K _⦋0⦌) :
    Realization.map f (realizedVertex v) = realizedVertex (f.app _ v) :=
  congrArg TopCat.toSSetObj₀Equiv
    (ConcreteCategory.congr_hom (NatTrans.congr_app (sSetTopAdj.unit.naturality f).symm _) v)

def kanComponents : Prop :=
  ∃ e : ∀ K : SSet.{u}, IsKanComplex K → VertexComponents K ≃ ZerothHomotopy |K|,
    (∀ K h v, e K h (.mk v) = .mk (realizedVertex v)) ∧
    ∀ {K L} (f : K ⟶ L) h k a,
      e L k (SSet.mapπ₀ f a) = P202Specs.Topology.componentMap (Realization.map f).hom (e K h a)

def kanHigher : Prop :=
  ∀ n : ℕ, ∃ c : |(Δ[n+1] : SSet.{u})| ≃ₜ UnitCube (n+1),
    Set.range (c ∘ Realization.map (BoundaryInclusion (n+1))) = CubeBoundary (n+1) ∧
    ∃ e : ∀ (K : SSet.{u}), IsKanComplex K → ∀ v : K _⦋0⦌,
        BasedClasses v (n+1) ≃ HomotopyGroup (Fin (n+1)) |K| (realizedVertex v),
      (∀ K h v (a : BasedRepresentative v n), ∃ b : GenLoop (Fin (n+1)) |K| (realizedVertex v),
        (∀ z, b (c z) = Realization.map a.val z) ∧ e K h v (basedClass v a) = ⟦b⟧) ∧
      (∀ K h v, e K h v (basedPoint v _) = ⟦GenLoop.const⟧) ∧
      ∀ {K L : SSet.{u}} (f : K ⟶ L) h k v a,
        e L k (f.app _ v) (basedMap v f rfl (n+1) a) =
          rawHigherMap n ⟨(Realization.map f).hom, realizedVertex_map f v⟩ (e K h v a)

def kanWeakCriterion : Prop :=
  ∀ {K L : SSet.{u}} (f : K ⟶ L), IsKanComplex K → IsKanComplex L →
    (WeakHomotopyEquivalence f ↔ Function.Bijective (SSet.mapπ₀ f) ∧
      ∀ (n : ℕ) (v : K _⦋0⦌), Function.Bijective (basedMap v f rfl (n+1)))
end Specs.JointFoundations.FND08

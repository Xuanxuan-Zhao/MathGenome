import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.BasedTests
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RealizationHomotopy
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

noncomputable section
open CategoryTheory
open scoped Simplicial
namespace Specs.JointFoundations.FND08
open P202Specs.Topology (UnitCube CubeBoundary rawHigherMap)
universe u

/-- Cubical model of S^d with the whole boundary identified. -/
abbrev CubeSphere (d : ℕ) :=
  Quot (fun x y : UnitCube d => x ∈ CubeBoundary d ∧ y ∈ CubeBoundary d)

def singularComponents : Prop :=
  ∃ e : ∀ T : TopCat.{u}, VertexComponents (Singular.obj T) ≃ ZerothHomotopy T,
    (∀ (T : TopCat.{u}) (t : T), e T (.mk (TopCat.toSSetObj₀Equiv.symm t)) = .mk t) ∧
    ∀ {T U : TopCat.{u}} (f : T ⟶ U) (t : T), e U (SSet.mapπ₀ (Singular.map f) (.mk (TopCat.toSSetObj₀Equiv.symm t))) = .mk (f t)

def realizedSphere : Prop :=
  ∀ n : ℕ, ∃ c : |(Δ[n+1] : SSet.{u})| ≃ₜ UnitCube (n+1),
    Set.range (c ∘ Realization.map (BoundaryInclusion (n+1))) = CubeBoundary (n+1) ∧
    (∃ e : |SimplexSphere.{u} n| ≃ₜ CubeSphere (n+1),
      (∀ z, e (Realization.map (sphereProjection n) z) = Quot.mk _ (c z)) ∧
      ∀ z, e (Realization.map (spherePoint n) z) = Quot.mk _ 0) ∧
    ∃ E : ∀ (T : TopCat.{u}) (t : T),
        BasedClasses (TopCat.toSSetObj₀Equiv.symm t) (n+1) ≃ HomotopyGroup (Fin (n+1)) T t,
      (∀ (T : TopCat.{u}) (t : T) (a : BasedRepresentative (TopCat.toSSetObj₀Equiv.symm t) n),
        ∃ b : GenLoop (Fin (n+1)) T t,
          (∀ z, b (c z) = (sSetTopAdj.homEquiv _ T).symm a.val z) ∧
          E T t (basedClass _ a) = ⟦b⟧) ∧
      (∀ T t, E T t (basedPoint _ _) = ⟦GenLoop.const⟧) ∧
      ∀ {T U : TopCat.{u}} (f : T ⟶ U) (t : T) (a : BasedClasses (TopCat.toSSetObj₀Equiv.symm t) (n+1)),
        E U (f t) (basedMap (TopCat.toSSetObj₀Equiv.symm t) (Singular.map f) rfl _ a) =
          rawHigherMap n ⟨f.hom, rfl⟩ (E T t a)

end Specs.JointFoundations.FND08

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeExcision_SuspensionPairs
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeHurewicz

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval Topology.Homotopy
open JointGeometry.Spectra.Specs
open JointGeometry.RelativeExcision.Specs (ConnectedThrough)
open KTheoryFoundations.RelativeHurewiczSpec (cubePair)
open P202Specs.GoodPairQuotient (quotientSpace quotientProjection)

universe u

namespace JointGeometry.StableHurewicz.Absolute.Specs

/-- The unit cube with its whole boundary collapsed, based at the collapsed boundary. -/
def cubeSphere (d : ℕ) : BasedSpace.{u} :=
  ⟨quotientSpace (cubePair d), quotientProjection (cubePair d) (ULift.up fun _ ↦ 0)⟩

/-- The based map on the quotient induced by a cubical representative. -/
def representative {d : ℕ} {X : BasedSpace.{u}} (hd : 0 < d) (g : CubicalLoop d X) :
    BasedMap (cubeSphere d) X where
  hom :=
    { toFun := Quotient.lift (fun z : (cubePair d).space ↦ g z.down) (by
        intro a b h
        change a = b ∨ (a.down ∈ Cube.boundary (Fin d) ∧ b.down ∈ Cube.boundary (Fin d)) at h
        rcases h with rfl | ⟨ha, hb⟩
        · rfl
        · exact (GenLoop.boundary g _ ha).trans (GenLoop.boundary g _ hb).symm)
      continuous_toFun := continuous_quot_lift _ (g.val.continuous.comp Homeomorph.ulift.continuous) }
  point_eq := GenLoop.boundary g _ ⟨⟨0, hd⟩, Or.inl rfl⟩

abbrev reducedIntegralHomology (j : ℤ) :=
  JointGeometry.Homology.Specs.reducedHomologyFunctor.{0, u} ℤ j

/-- A choice of generator of the top reduced integral homology of the cubical sphere. -/
abbrev Orientation (d : ℕ) :=
  ℤ ≃ₗ[ℤ] (reducedIntegralHomology (d : ℤ)).obj (cubeSphere.{u} d).space

/-- The first-degree absolute Hurewicz theorem, including its value on cubical representatives. -/
def absoluteHurewicz : Prop :=
  ∀ n : ℕ, ∃ o : Orientation.{u} (n + 2),
    ∀ (X : BasedCW.{u}), ConnectedThrough X.toBasedSpace (n + 1) →
      (∀ j : ℤ, j < ((n + 2 : ℕ) : ℤ) →
        IsZero ((reducedIntegralHomology j).obj X.space)) ∧
      ∃ e : HomotopyGroup.Pi (n + 2) X.toBasedSpace X.point ≃*
          Multiplicative ((reducedIntegralHomology ((n + 2 : ℕ) : ℤ)).obj X.space),
        ∀ g : CubicalLoop (n + 2) X.toBasedSpace,
          e (Quotient.mk _ g) = Multiplicative.ofAdd
            ((reducedIntegralHomology ((n + 2 : ℕ) : ℤ)).map
              (TopCat.ofHom (representative (by omega) g).hom) (o 1))

end JointGeometry.StableHurewicz.Absolute.Specs

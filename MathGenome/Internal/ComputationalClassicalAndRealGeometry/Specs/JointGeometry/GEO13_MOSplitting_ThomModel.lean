import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra

noncomputable section

open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.EM.Specs (ShiftModel ShiftedClass shiftedClassEquiv operationAction)
open JointGeometry.MOCoalgebra.Specs (StableModel Grade Total incl)
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open _root_.Specs.JointGeometry.GEO13 (hilbertProduct)

namespace JointGeometry.MOSplitting.ThomModel.Specs.Expected

/-- The orbit and degree series on the normalized model used for the block coproduct.
The orbit uses the degree-zero specialization of the compatible action formula. -/
def thomModel : Prop :=
  ∀ (O : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
    (R : RelativeFamily.{0}) (U : ReducedFamily.{0}),
    Coherent O → IsAlexanderWhitney (O 0) → Laws O A R U →
    ∀ (W : StableModel) (C : Coalgebra F₂ (Total W)),
      C.counit (incl W 0 W.u) = 1 →
      ∀ S : ShiftModel.{0},
        (∀ p : ℕ, Function.Injective
          (fun a : OperationCoproduct.Specs.Grade S W.D p =>
            incl W (p + 0)
              ((shiftedClassEquiv S W.D W.E (p + 0 : ℕ)).symm
                (cast (congrArg (ShiftedClass S W.D W.E) (Nat.cast_add p 0).symm)
                  (operationAction S W.D a (shiftedClassEquiv S W.D W.E 0 W.u)))))) ∧
        (∀ d : ℕ, FiniteDimensional F₂ (incl W d).range) ∧
        PowerSeries.mk (fun d => (Module.finrank F₂ (incl W d).range : ℤ)) =
          hilbertProduct Set.univ

end JointGeometry.MOSplitting.ThomModel.Specs.Expected

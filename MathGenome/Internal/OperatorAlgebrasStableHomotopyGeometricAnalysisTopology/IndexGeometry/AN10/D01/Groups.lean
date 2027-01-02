import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Groups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.StableOperations

noncomputable section
namespace IndexGeometry.AN10.D01.Groups
open StableData.Spec Star.Spec StableOperations Algebra
universe u

abbrev V : Spec.VType.{u} := Spec.V
abbrev relativeU : Spec.relativeUType.{u} := Spec.relativeU
abbrev K1 : Spec.K1Type.{u} := Spec.K1
abbrev vMonoidWith : Spec.vMonoidWithType.{u} := Spec.vMonoidWith
abbrev k1GroupWith : Spec.k1GroupWithType.{u} := Spec.k1GroupWith
abbrev GVWith : Spec.GVWithType.{u} := Spec.GVWith
abbrev epsilonStarWith : Spec.epsilonStarWithType.{u} := Spec.epsilonStarWith
abbrev K0With : Spec.K0WithType.{u} := Spec.K0With

instance vMonoid (C : Type u) [CStarAlgebra C] : AddCommMonoid (V C) :=
  vMonoidWith projectionMonoid C

abbrev GV (C : Type u) [CStarAlgebra C] := GVWith projectionMonoid C

variable (A : Type u) [NonUnitalCStarAlgebra A]

instance k1Group : AddCommGroup (K1 A) := k1GroupWith unitaryGroup A

abbrev epsilonStar : GV (ForcedUnitization A) →+ ℤ :=
  epsilonStarWith projectionMonoid scalarRank A

abbrev K0 := K0With projectionMonoid scalarRank A
example : AddCommGroup (K0 A) := inferInstance
example : AddCommGroup (K1 A) := inferInstance

theorem epsilonStar_of (x : Projections (ForcedUnitization A)) :
    epsilonStar A (GrothendieckAddGroup.of
      (Quot.mk (StableEquivalent (ForcedUnitization A)) x)) =
    ((CStarMatrix.ofMatrix.symm (scalarPart A x.2.val)).rank : ℤ) := by
  let L := Classical.choice (projectionMonoid (ForcedUnitization A))
  let r := Classical.choose (scalarRank A L)
  let f := (Nat.castAddMonoidHom ℤ).comp r
  have h := DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply f)
    (Quot.mk (StableEquivalent (ForcedUnitization A)) x)
  exact h.trans (congrArg (fun n : ℕ => (n : ℤ)) (Classical.choose_spec (scalarRank A L) x))

theorem rankDifference : Spec.rankDifference.{u} := by
  refine ⟨projectionMonoid, scalarRank, unitaryGroup, ?_⟩
  intro B _ x y
  rw [map_sub]
  exact congrArg₂ (· - ·) (epsilonStar_of B x) (epsilonStar_of B y)

end IndexGeometry.AN10.D01.Groups

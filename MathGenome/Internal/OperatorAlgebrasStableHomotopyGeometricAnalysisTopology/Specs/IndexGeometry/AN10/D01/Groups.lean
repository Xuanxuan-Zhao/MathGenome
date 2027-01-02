import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StableOperations
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

noncomputable section
namespace IndexGeometry.AN10.D01.Groups.Spec
open StableData.Spec Star.Spec StableOperations.Spec Algebra
universe u

def VType := ∀ (C : Type u) [CStarAlgebra C], Type u
abbrev V : VType.{u} := fun C _ => Quot (StableEquivalent C)

def relativeUType := ∀ (A : Type u) [NonUnitalCStarAlgebra A], ℕ → Type u
abbrev relativeU : relativeUType.{u} :=
  fun A _ n => {x : AugMat A n // RelativeUnitary A x}

def K1Type := ∀ (A : Type u) [NonUnitalCStarAlgebra A], Type u
abbrev K1 : K1Type.{u} := fun A _ => Quot (StableUnitaryPath A)

-- Proof arguments allow the independent interface to use the upstream
-- existence theorems. The implementation supplies all three globally.
def vMonoidWithType := projectionMonoid.{u} → ∀ (C : Type u) [CStarAlgebra C],
  AddCommMonoid (V C)
abbrev vMonoidWith : vMonoidWithType.{u} :=
  fun p C _ => (Classical.choice (p C)).monoid

def k1GroupWithType := unitaryGroup.{u} → ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  AddCommGroup (K1 A)
abbrev k1GroupWith : k1GroupWithType.{u} :=
  fun g A _ => (Classical.choice (g A)).group

def GVWithType := projectionMonoid.{u} → ∀ (C : Type u) [CStarAlgebra C], Type u
abbrev GVWith : GVWithType.{u} := fun p C _ =>
  letI := vMonoidWith p C
  GrothendieckAddGroup (V C)

def epsilonStarWithType := ∀ (p : projectionMonoid.{u}), scalarRank.{u} →
    ∀ (A : Type u) [NonUnitalCStarAlgebra A],
    letI := vMonoidWith p (ForcedUnitization A)
    GVWith p (ForcedUnitization A) →+ ℤ
abbrev epsilonStarWith : epsilonStarWithType.{u} := fun p r A _ =>
  letI := vMonoidWith p (ForcedUnitization A)
  GrothendieckAddGroup.lift ((Nat.castAddMonoidHom ℤ).comp
    (Classical.choose (r A (Classical.choice (p (ForcedUnitization A))))))

def K0WithType := projectionMonoid.{u} → scalarRank.{u} →
  ∀ (A : Type u) [NonUnitalCStarAlgebra A], Type u
abbrev K0With : K0WithType.{u} := fun p r A _ =>
  letI := vMonoidWith p (ForcedUnitization A)
  ↥(epsilonStarWith p r A).ker

def rankDifference : Prop :=
  ∃ (p : projectionMonoid.{u}) (r : scalarRank.{u}), unitaryGroup.{u} ∧
    ∀ (A : Type u) [NonUnitalCStarAlgebra A],
    letI := vMonoidWith p (ForcedUnitization A)
    ∀ x y : Projections (ForcedUnitization A),
      epsilonStarWith p r A
        (GrothendieckAddGroup.of (Quot.mk (StableEquivalent (ForcedUnitization A)) x) -
         GrothendieckAddGroup.of (Quot.mk (StableEquivalent (ForcedUnitization A)) y)) =
        ((CStarMatrix.ofMatrix.symm (scalarPart A x.2.val)).rank : ℤ) -
        ((CStarMatrix.ofMatrix.symm (scalarPart A y.2.val)).rank : ℤ)

end IndexGeometry.AN10.D01.Groups.Spec

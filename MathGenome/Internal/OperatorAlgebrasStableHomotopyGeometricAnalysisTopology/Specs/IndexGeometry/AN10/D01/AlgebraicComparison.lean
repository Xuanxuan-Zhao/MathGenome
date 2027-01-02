import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.AbsoluteKOne

noncomputable section
namespace IndexGeometry.AN10.D01.AlgebraicComparison.Spec
open KTheoryFoundations StableData.Spec StableOperations.Spec Groups.Spec
universe u

def comparison : Prop :=
  ∃ g : unitaryGroup.{u},
  letI : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K1 A) := k1GroupWith g
  ∃ (q : ∀ (A : Type u) [CStarAlgebra A], KOne A →* Multiplicative (K1 A))
    (F : ∀ {A B : Type u} [CStarAlgebra A] [CStarAlgebra B],
      (A →⋆ₐ[ℂ] B) → K1 A →+ K1 B),
    (∀ (A : Type u) [CStarAlgebra A], Function.Surjective (q A)) ∧
    (∀ {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B)
      {n} {x : AugMat A n} (hx : RelativeUnitary A x),
      ∃ h : RelativeUnitary B (amplify (Unitization.starMap f.toNonUnitalStarAlgHom) x),
      F f (Quot.mk (StableUnitaryPath A) ⟨n,x,hx⟩) =
        Quot.mk (StableUnitaryPath B) ⟨n,_,h⟩) ∧
    ∀ {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B) (x : KOne A),
      (q B (KOne.map f.toRingHom x)).toAdd = F f (q A x).toAdd

def scalarKernel : Prop :=
  ∃ g : unitaryGroup.{0},
  letI := k1GroupWith g ℂ
  ∀ q : KOne ℂ →* Multiplicative (K1 ℂ), ∃ x : KOne ℂ, x ≠ 1 ∧ q x = 1

end IndexGeometry.AN10.D01.AlgebraicComparison.Spec

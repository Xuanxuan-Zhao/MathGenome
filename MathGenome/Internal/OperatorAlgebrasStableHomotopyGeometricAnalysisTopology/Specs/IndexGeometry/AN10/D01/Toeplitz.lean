import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ToeplitzExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CircleGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Compacts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.DefectIndex

noncomputable section
namespace IndexGeometry.AN10.D01.Toeplitz.Spec
open StableData.Spec Star.Spec StableOperations.Spec Groups.Spec Basics.Spec Suspension.Spec
open ToeplitzExtension.Spec CircleGroups.Spec
open IndexGeometry.AN10.Compacts.Spec (K e11)
set_option maxHeartbeats 3000000

def toeplitz : Prop :=
  ∃ (i : K →⋆ₙₐ[ℂ] T) (π : T →⋆ₐ[ℂ] B),
    (∀ k, (i k).val = k.val) ∧ IsExtension (J:=K) (A:=↥T) (B:=B) i π.toNonUnitalStarAlgHom ∧ π generator = ToeplitzExtension.Spec.z ∧
    (¬ ∃ s : B →⋆ₙₐ[ℂ] T, Function.RightInverse s π) ∧
    Subsingleton (K1 T) ∧
    ∃ (p : projectionMonoid.{0}) (r : scalarRank.{0}) (g : unitaryGroup.{0}),
    letI : ∀ (C : Type) [CStarAlgebra C], AddCommMonoid (V C) := vMonoidWith p
    letI := k1GroupWith g B
    ∃ (t : ℤ ≃+ K0With p r T) (b : ℤ ≃+ K1 B) (k : ℤ ≃+ K0With p r K)
      (d : K1 B →+ K0With p r K),
      (∃ h : Projection (ForcedUnitization T) (amplify (inclusion T) (1 : Mat T 1)),
        (t 1).val = gen p h) ∧
      (∃ (y : AugMat B 1) (hy : RelativeUnitary B y),
        b 1 = Quot.mk (StableUnitaryPath B) ⟨1,y,hy⟩ ∧
        ∀ w : Circle, (y 0 0).snd w + (y 0 0).fst = (w : ℂ)) ∧
      Compacts.Spec.represents p r (k 1) e11 ∧
      (∀ {n} {x : AugMat B n} (hx : RelativeUnitary B x),
        (∃ w : AugMat T (n+n), RelativeUnitary T w ∧
          amplify (Unitization.starMap π.toNonUnitalStarAlgHom) w = blockSum x (star x)) ∧
        ∀ w : AugMat T (n+n), RelativeUnitary T w →
          amplify (Unitization.starMap π.toNonUnitalStarAlgHom) w = blockSum x (star x) →
          ∃ (y : AugMat K (n+n)) (hy : Projection (ForcedUnitization K) y)
            (hq : Projection (ForcedUnitization K) (Q (ForcedUnitization K) n)),
            amplify (Unitization.starMap i) y = w * Q (ForcedUnitization T) n * star w ∧
            (d (Quot.mk (StableUnitaryPath B) ⟨n,x,hx⟩)).val = gen p hy - gen p hq) ∧
      ∀ m : ℤ, d (b m) = k (-m)

end IndexGeometry.AN10.D01.Toeplitz.Spec

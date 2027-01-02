import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result5_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ToeplitzModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.WindingCoordinate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Toeplitz

noncomputable section
namespace IndexGeometry.TOP05.ToeplitzIndex.Spec
open IndexGeometry.AN10 IndexGeometry.AN10.D01
open BundleKSpec FamilyIndex ExpandedFA.Toeplitz.MatrixLoops
open StableData.Spec Star.Spec StableOperations.Spec Groups.Spec Basics.Spec Suspension.Spec
open ToeplitzExtension.Spec CircleGroups.Spec
open IndexGeometry.AN10.Compacts.Spec (K e11)
set_option maxHeartbeats 3000000

open InvertiblePicture.Spec WindingCoordinate.Spec ToeplitzModel
open ExpandedFA.Toeplitz.Definitions.Spec ExpandedFA.Fredholm

def scalarSymbols : Prop :=
  ∀ a : Loop, ∃ f : Symbol 1, (∀ w, (f w).val 0 0 = (a w : ℂ)) ∧ detLoop f = a

def comparison : Prop :=
  ∃ (i : K →⋆ₙₐ[ℂ] T) (π : T →⋆ₐ[ℂ] B),
    (∀ k, (i k).val = k.val) ∧ IsExtension (J:=K) (A:=↥T) (B:=B) i π.toNonUnitalStarAlgHom ∧ π generator = ToeplitzExtension.Spec.z ∧
    ∃ (p : projectionMonoid.{0}) (r : scalarRank.{0}) (g : unitaryGroup.{0}),
    letI : ∀ (C : Type) [CStarAlgebra C], AddCommMonoid (V C) := vMonoidWith p
    letI := k1GroupWith g B
    ∃ (k : ℤ ≃+ K0With p r K) (d : K1 B →+ K0With p r K)
      (G : Picture B B (Classical.choice (g B)) (fun x => IsUnit x)),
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
      (∀ {n} {x : AugMat B n} (hx : RelativeUnitary B x)
          (v : AugMat T n), PartialIsometry (ForcedUnitization T) v →
          amplify (Unitization.starMap π.toNonUnitalStarAlgHom) v = x →
          ∃ (a c : AugMat K n) (ha : Projection (ForcedUnitization K) a)
            (hc : Projection (ForcedUnitization K) c),
            scalarPart K a = 0 ∧ scalarPart K c = 0 ∧
            amplify (Unitization.starMap i) a = 1 - star v * v ∧
            amplify (Unitization.starMap i) c = 1 - v * star v ∧
            (d (Quot.mk (StableUnitaryPath B) ⟨n,x,hx⟩)).val = gen p ha - gen p hc) ∧
      (∀ {n} {x : AugMat B n} (u : RelativeUnitary B x),
        let y := amplify (fun a : ForcedUnitization B => a.snd + a.fst • (1 : B)) x
        ∃ b : IsUnit y, G.cls y b = Quot.mk (StableUnitaryPath B) ⟨n,x,u⟩) ∧
      ∀ n : ℕ, ∃ U : VectorH2 n ≃ₗᵢ[ℂ] VectorBoundaryH2 n,
        (∀ (v : VectorH2 n) (j : Fin n), (U v j).val = boundary (v j)) ∧
        ∀ f : Symbol n, ∃ (x : Mat B n) (b : IsUnit x),
          (∀ w, eval x w = (f w).val) ∧
          (∀ (v : VectorBoundaryH2 n) (j : Fin n),
            (compression f U v j).val = positiveProjection
              (matrixMultiplication (symbol f) (WithLp.toLp 2 (fun l => (v l).val)) j)) ∧
          ∃ h : IsFredholm (compression f U),
            fredholmIndex (compression f U) h = k.symm (d (G.cls x b)) ∧
            k.symm (d (G.cls x b)) = -winding (detLoop f) ∧
            (detLoop f = unitEmbedding → k.symm (d (G.cls x b)) = -1) ∧
            ∃! l, Represents (fun _ : Unit => compression f U) l ∧
              rankAt ℂ () l = fredholmIndex (compression f U) h

end IndexGeometry.TOP05.ToeplitzIndex.Spec

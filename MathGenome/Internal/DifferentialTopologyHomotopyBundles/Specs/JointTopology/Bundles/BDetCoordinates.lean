import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_14

noncomputable section
open Bundle
namespace JointTopology.Characteristic.DetCoordinates
universe w

def coordinatesType : Prop :=
  ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (D : VBundle ℝ X) (A S : LineCore D), DetAndOrientation D A S →
    ∀ (p : C(Y,X)) (L : Fin (D.pullback p).rank → VBundle ℝ Y),
    LineSplitting (D.pullback p) L →
    ∀ (b : ∀ j, (L j).F ≃L[ℝ] ℝ) (U : Y → Set Y),
    (∀ i, IsOpen (U i)) → (∀ i, i ∈ U i) →
    (∀ i x, x ∈ U i → p x ∈ (A.indexAt (p i)).val.baseSet) →
    (∀ j i x, x ∈ U i → x ∈ (trivializationAt (L j).F (L j).E i).baseSet) →
    let M := (lineOfCore D A).pullback p
    let t := fun j i => trivializationAt (L j).F (L j).E i
    let a := fun j i k x => b j ((t j i).coordChangeL ℝ (t j k) x ((b j).symm 1))
    ∃ c : ∀ i x, x ∈ U i → M.E x ≃ₗ[ℝ] ℝ,
      (∀ i k x (hi : x ∈ U i) (hk : x ∈ U k) (v : M.E x),
        (∏ j, a j i k x) * c i x hi v = c k x hk v) ∧
      ∀ i, Continuous (fun z : {z : M.Total // z.1 ∈ U i} =>
        c i z.val.1 z.property z.val.2)

end JointTopology.Characteristic.DetCoordinates

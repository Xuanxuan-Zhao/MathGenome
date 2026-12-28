import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_7

noncomputable section
namespace JointTopology.ThomNormalGerm
open SmoothManifolds ModelData TangentData TangentBundleData BundleOperationsData
  AbstractTubularData MapData P202Specs.ThomClass
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def normalGermType : Prop :=
  ∀ {n k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (T : JointTopology.Manifold n .euclidean Y) {s : Set Y}
    (B : JointTopology.Manifold k .euclidean s),
    k ≤ n → IsSmoothEmbedding B T Subtype.val →
    ∀ (N : NormalBundle B T Subtype.val) (K : TubularNeighborhood N),
    NormalCompatible N K → ∀ (G : Y → NormalTotal N),
    ManifoldSmoothOn T.smoothStructure.val (normalBundle N).totalManifold.smoothStructure.val
      G K.target →
    (∀ y (hy : y ∈ K.target), G y = (K.homeomorph.symm ⟨y,hy⟩).val) →
    ∀ (A : JointTopology.Manifold (n-k) .euclidean X) (f : C(X,Y)),
    CountData.HasFiniteTransversePreimageValue A T B f →
    ∀ (x : ↥(f ⁻¹' s)) (c : ModelChart (n-k) .euclidean X)
      (hc : c ∈ A.smoothStructure.val) (hx : x.val ∈ c.source) (E : FiberCoordinates A),
    let p : s := ⟨f x.val,x.property⟩
    let C := E.equiv c hc x.val hx
    let m := fun z : Euclidean (n-k) => c.symm ⟨z + (c x.val).val, Set.mem_univ _⟩
    ContinuousAt (f ∘ m) 0 ∧ (f ∘ m) 0 = p.val ∧
    ∃ (Df : TangentSpace A x.val →ₗ[ℝ] TangentSpace T p.val),
      DifferentialData.IsDifferential A T f x.val Df ∧
      ∃ (Q : TangentSpace A x.val ≃ₗ[ℝ] NormalFiber N p),
        Q.toLinearMap = (Submodule.mkQ (R := ℝ) (M := TangentSpace T p.val)
          (LinearMap.range (N.differential p))).comp Df ∧
        ∃ (a : s) (ha : p ∈ (normalBundle N).baseSet a),
        ∀ (b : s) (hb : p ∈ (normalBundle N).baseSet b),
          let La := fiberLinearCoordinates N a p ha
          let Lb := fiberLinearCoordinates N b p hb
          ChartSignSpec.Germ
            (fun z => Lb (La.symm (((normalBundle N).trivialization a (G (f (m z)))).2)))
            (((C.symm.trans Q).trans Lb).toContinuousLinearEquiv)
end JointTopology.ThomNormalGerm

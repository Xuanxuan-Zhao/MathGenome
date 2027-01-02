import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixRealize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SingleCrossing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SLevelIsotopy

noncomputable section
namespace IndexGeometry.TOP08.IsolatedReattachmentSpec
open JointTopology HandleData SurgeryData LayerData Incidence ReorderData.Lower
open JointTopology.Surgery.SDeckAction.Spec Set Filter Topology

variable {d n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}

def surface (s : HandleData.Sphere 3) : Surface 2 :=
  ⟨⟨s.val,mem_closedBall_zero_iff.mpr s.property.le⟩,s.property⟩

def core (T : TwoLayer C 2) (φ : LevelPath T.middle)
    (a : {m // m ∈ blocks T.upper}) (t : Surface 2) :=
  φ.act 1 (a.val.1.a (⟨t.val.val,t.property⟩,⟨0,by simp⟩))

def Isolated (T : TwoLayer C 2) (φ : LevelPath T.middle)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks})
    (hi : Fin n ≃ {m // m ∈ blocks T.upper}) : Prop :=
  let f := fun i t => T.lower.outgoing.map (core T φ (hi i) t)
  (∀ i j, j ≠ i → ∀ t, f i t ∉ (lo j).val.2 '' belt 2 (d+1-2)) ∧
  ∀ i, ∃ c : Crossing.Coordinates 2, Crossing.Chart c ∧
    (∀ t, f i t ∈ (lo i).val.2 '' belt 2 (d+1-2) ↔ t = surface (c.symm 0)) ∧
    ∃ X : V 2 → V 2,
      (∀ᶠ u in 𝓝 (0 : V 2), ∃ z, (lo i).val.2 z = f i (surface (c.symm u)) ∧
        X u = z.1.val) ∧ Function.Surjective (fderiv ℝ X 0)

def statement : Prop :=
  ∀ {d n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N},
    5 ≤ d → ∀ (T : TwoLayer C 2) {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
      (p : E → C.W.X), regularCover p → 0 < n →
    MatrixRealizeSpec.incidence T p (1 : Matrix (Fin n) (Fin n) (BandSpec.RingOf (deckGroup p))) →
    ∀ (φ : LevelPath T.middle) (lo : Fin n ≃ {m // m ∈ T.lower.marks})
      (hi : Fin n ≃ {m // m ∈ blocks T.upper}), Isolated T φ lo hi →
    ∃ S : TwoLayer C 2, Nonempty (ReorderData.Matching S.lower S.upper) ∧
      MatrixRealizeSpec.incidence S p (1 : Matrix (Fin n) (Fin n) (BandSpec.RingOf (deckGroup p)))

end IndexGeometry.TOP08.IsolatedReattachmentSpec

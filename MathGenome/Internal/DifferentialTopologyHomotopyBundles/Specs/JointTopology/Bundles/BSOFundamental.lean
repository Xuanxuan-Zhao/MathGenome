import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BQuaternion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BNumeration
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSphereConn
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace JointTopology.Bundles.Rotations
open Specs.GeoEleven.MatrixModels Specs.Geo0702.Core.Principal
open P202Specs.Topology JointTopology.Homotopy

abbrev Rot (n : ℕ) := ↥(SOValue n)
abbrev Base (n : ℕ) := ↥(P202.Cellular.Sphere (n+1))

open scoped Matrix.Norms.Operator

instance rotFirstCountable (m : ℕ) : FirstCountableTopology (Rot m) := by
  have : FirstCountableTopology (Matrix (Fin m) (Fin m) ℝ) := inferInstanceAs (FirstCountableTopology (Fin m → Fin m → ℝ))
  exact (Units.isOpenEmbedding_val.isEmbedding.comp (Topology.IsEmbedding.subtypeVal (p := fun g : GLValue m ℝ => g ∈ SOValue m))).firstCountableTopology

def lastVectorType : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ x : Base n, Subsingleton (HigherPi 1 (Base n) x) ∧
      Subsingleton (HigherPi 2 (Base n) x)) ∧
    ∃ P : PrincipalBundle (Rot n) (Base n) (Rot (n+1)),
      (∀ g i, (P.proj g).val i = g.val.val i (Fin.last n)) ∧
      NumerablePrincipal P ∧
      let p : C(Rot (n+1), Base n) := ⟨P.proj,P.continuous_proj⟩
      C1_5.Spec.IsSerreFibration p ∧
      Function.Bijective (higherInduced 0 (C1_4.Spec.incl (C1_8.Spec.pt p 1)))

def fundamentalType : Prop :=
  ∀ r : ℕ, 3 ≤ r → PathConnectedSpace (Rot r) ∧
    Nonempty (Pi1 (Rot r) 1 ≃* Multiplicative (ZMod 2))

end JointTopology.Bundles.Rotations

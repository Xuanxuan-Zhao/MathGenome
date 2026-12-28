import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_10

namespace JointTopology.ProjectiveDualExistence
open Bundles.Frames ProjectiveFormula
universe w

def Sections {K : Type} [RCLike K] {X : Type w} [TopologicalSpace X] (V : VBundle K X) : Prop :=
  ∀ p : Projective V, ∃ (s : Set (Projective V)) (v : ∀ q : Projective V, q.line.val),
    IsOpen s ∧ p ∈ s ∧ (∀ q, v q ≠ 0) ∧
    ContinuousOn (fun q => (⟨q,v q⟩ : Tautological V)) s

def realType : Prop := ∀ (X : Type w) [TopologicalSpace X] (V : VBundle ℝ X),
  Sections V → Nonempty (DualData V (ZMod 2) (d := 1) (fun z => z 0))

def complexType : Prop := ∀ (X : Type w) [TopologicalSpace X] (V : VBundle ℂ X),
  Sections V → Nonempty (DualData V ℤ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1))

end JointTopology.ProjectiveDualExistence

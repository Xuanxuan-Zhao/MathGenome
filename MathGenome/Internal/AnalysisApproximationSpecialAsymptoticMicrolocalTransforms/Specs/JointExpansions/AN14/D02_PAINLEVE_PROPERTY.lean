import Mathlib.Analysis.Complex.Exponential
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.MeromorphicMonodromy
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_EQUATIONS

open Set P202Specs.Topology
namespace JointExpansions.AN14.Painleve.Spec

def painlevePlane : Prop :=
  ∀ (q : Equation), (q = .I ∨ q = .II ∨ q = .IV) →
    ∀ (p : Parameters) (a : ℂ) (f : ℂ → ℂ), RegularAt q p a f →
      ∃! u, MeromorphicContinuation id a f u

def painleveExp : Prop :=
  (SimplyConnectedSpace ℂ ∧
    IsCoveringMap (fun z : ℂ => (⟨z.exp, z.exp_ne_zero⟩ : {x : ℂ // x ≠ 0})) ∧
    Function.Surjective (fun z : ℂ => (⟨z.exp, z.exp_ne_zero⟩ : {x : ℂ // x ≠ 0}))) ∧
  ∀ (q : Equation), (q = .III ∨ q = .V) →
    ∀ (p : Parameters) (b : ℂ) (f : ℂ → ℂ), RegularAt q p b.exp f →
      ∃! u, MeromorphicContinuation Complex.exp b f u

def painleveVI : Prop :=
  ∀ b : base .VI,
    (IsCoveringMap (SubgroupCover.endpoint (B := ↥(base .VI)) (b := b) ⊥) ∧
     Function.Surjective (SubgroupCover.endpoint (B := ↥(base .VI)) (b := b) ⊥)) ∧
    SimplyConnectedSpace (SubgroupCover b ⊥) ∧
    ∀ (a : SubgroupCover b ⊥) (p : Parameters) (f : ℂ → ℂ),
      RegularAt .VI p (SubgroupCover.endpoint (B := ↥(base .VI)) (b := b) ⊥ a) f →
      ∃! u, MeromorphicContinuation
        (fun x : SubgroupCover b ⊥ => (SubgroupCover.endpoint (B := ↥(base .VI)) (b := b) ⊥ x : ℂ)) a f u

end JointExpansions.AN14.Painleve.Spec

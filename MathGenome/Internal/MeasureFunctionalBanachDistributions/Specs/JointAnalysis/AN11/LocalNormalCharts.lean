import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Collars

open Set TopologicalSpace P102.U4
namespace JointAnalysis.AN11
open Collar

def Expected.localNormalCharts : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ Ω : Opens (Space (n+1)),
    IsBoundedSmoothOpen (n := n) Ω → ∃ ν : Space (n+1) → Space (n+1), Continuous (fun x : ↥(frontier (Ω : Set (Space (n+1)))) => ν x.val) ∧
  (∀ x : ↥(frontier (Ω : Set (Space (n+1)))), ‖ν x.val‖ = 1) ∧
  ∀ x : ↥(frontier (Ω : Set (Space (n+1)))), ∃ V : Set (↥(frontier (Ω : Set (Space (n+1))))), IsOpen V ∧ x ∈ V ∧
    ∃ a > 0, ∀ y ∈ V, HasChart Ω ν a y.val ∧
      ∀ t ∈ Ioo (-a) a, (segment ν (y.val,t) ∈ Ω ↔ 0 < t) ∧
        (segment ν (y.val,t) ∉ closure (Ω : Set (Space (n+1))) ↔ t < 0)

end JointAnalysis.AN11

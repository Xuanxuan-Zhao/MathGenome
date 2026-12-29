import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch21.NodeExample

open Metric D12Complex D12Complex.NodeExample

namespace NotesR057.D12.U239

/-- R057-D12-239. The two graphs over the entire open unit disk. -/
def unitDiskBranchesType : Prop :=
  ∃ s : ℂ → ℂ,
    HolomorphicOn (ball 0 1) s ∧ s 0 = 1 ∧
    (∀ z ∈ ball 0 1, (s z)^2 = 1 + z ∧ s z ≠ 0) ∧
    HolomorphicOn (ball 0 1) (fun z => z * s z) ∧
    HolomorphicOn (ball 0 1) (fun z => -(z * s z)) ∧
    (∀ x ∈ ball 0 1, ∀ y : ℂ,
      (x, y) ∈ nodeSet ↔ y = x * s x ∨ y = -(x * s x)) ∧
    (∀ x ∈ ball 0 1, x * s x = -(x * s x) ↔ x = 0) ∧
    graph 1 s 1 ∩ graph 1 s (-1) = {(0, 0)} ∧
    (∀ ε : ℂ,
      (∃ e : (ball (0 : ℂ) 1) ≃ₜ graph 1 s ε,
        ∀ z, (e z).val = branch s ε z) ∧
      (∀ z ∈ ball 0 1, DifferentiableAt ℂ (branch s ε) z) ∧
      (∀ z : ℂ, deriv (fun t => (branch s ε t).1) z = 1))

end NotesR057.D12.U239

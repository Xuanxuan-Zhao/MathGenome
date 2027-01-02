import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PrefixMachine

namespace PC2D1.FND05.PrefixMachine
open BinaryTrees
noncomputable section

namespace Impl
abbrev WordMap := PrefixMachine.WordMap
abbrev PartialComputable := PrefixMachine.PartialComputable
abbrev PrefixFree := PrefixMachine.PrefixFree
abbrev IsPrefixMachine := PrefixMachine.IsPrefixMachine
abbrev Machine := PrefixMachine.Machine
abbrev complexity := PrefixMachine.complexity
abbrev Simulates := PrefixMachine.Simulates
abbrev Universal := PrefixMachine.Universal
abbrev requestOutput := PrefixMachine.requestOutput
abbrev ComputableRequests := PrefixMachine.ComputableRequests
abbrev KraftBound := PrefixMachine.KraftBound
abbrev row := PrefixMachine.row
abbrev UniformlyCEOpen := PrefixMachine.UniformlyCEOpen
abbrev MartinLofTest := PrefixMachine.MartinLofTest
abbrev Captures := PrefixMachine.Captures
abbrev Random := PrefixMachine.Random
end Impl

theorem complexity_lt_iff (M : Machine) (u : BitWord) (n : ℕ) :
    complexity M u < n ↔ ∃ p, u ∈ M.val p ∧ p.length < n := by
  simp [complexity, iInf_lt_iff]

theorem complexity_eq_top_iff (M : Machine) (u : BitWord) :
    complexity M u = ⊤ ↔ ∀ p, u ∉ M.val p := by
  simp [complexity, iInf_eq_top]

end
end PC2D1.FND05.PrefixMachine

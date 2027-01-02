import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Acceptable

namespace PC2D1.FND05.Impl

/-- Expose the shared acceptability predicate without changing its reduction rules. -/
abbrev Acceptable : (ℕ → ℕ → Part ℕ) → Prop := PC2D1.FND05.Acceptable

end PC2D1.FND05.Impl

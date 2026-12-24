import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

/-!
# Limits and varying times

For the paper's default limits use `freeFilter U` for the fixed free ultrafilter
`U`. Ordinary sequence limits use `Filter.atTop`. Mathlib's `=O[l]` and `=o[l]`
use the specified filter `l`.
-/

open Filter

namespace YeChenExp

/-- A free ultrafilter on the natural numbers, given with its refinement of `atTop`. -/
abbrev FreeUltrafilter := Specs.YeChenExp.Limits.FreeUltrafilter

/-- The underlying filter for eventual statements and limits. -/
abbrev freeFilter := Specs.YeChenExp.Limits.freeFilter

/-- Varying times modulo eventual equality, with the germ order. -/
abbrev Time := Specs.YeChenExp.Limits.Time

/-- The germ of a complex map at a marked point. -/
noncomputable def localGerm := Specs.YeChenExp.Limits.localGerm

/-- A one-sided comparison with a constant independent of the varying index. -/
abbrev EventuallyBoundedBy := @Specs.YeChenExp.Limits.EventuallyBoundedBy

/-- Two-sided comparison with respect to a single filter. -/
abbrev Asymp := @Specs.YeChenExp.Limits.Asymp

/-- The iterated filter with the first index outermost. -/
abbrev jointFilter := @Specs.YeChenExp.Limits.jointFilter

/-- The corresponding product of ultrafilters. -/
abbrev jointUltrafilter := @Specs.YeChenExp.Limits.jointUltrafilter

/-- Uniform convergence and eventual domain inclusion on each compact subset. -/
abbrev CompactConvergesOn := @Specs.YeChenExp.Limits.CompactConvergesOn

/-- Compact convergence on varying domains, with holomorphy. -/
abbrev HolomorphicConvergesOn := @Specs.YeChenExp.Limits.HolomorphicConvergesOn

theorem mem_jointFilter {H N : Type*} (V : Filter H) (U : Filter N) (A : Set (H × N)) :
    A ∈ jointFilter V U ↔ {h | {n | (h, n) ∈ A} ∈ U} ∈ V :=
  Filter.mem_curry_iff

theorem jointUltrafilter_toFilter {H N : Type*} (V : Ultrafilter H) (U : Ultrafilter N) :
    (jointUltrafilter V U).toFilter = jointFilter V.toFilter U.toFilter :=
  rfl

end YeChenExp

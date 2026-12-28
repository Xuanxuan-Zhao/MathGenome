import Mathlib.Analysis.Normed.Module.Basic

open scoped ENNReal

namespace Specs.FourVolumeAnalysis.AN17

universe u v

def CompactMapType :=
  ∀ {D : Type u} {X : Type v} [TopologicalSpace D] [TopologicalSpace X],
    (D → X) → Prop

/-- D is the entire domain under consideration, possibly a subtype. -/
def CompactMap : CompactMapType.{u,v} :=
  fun {_ _} [_] [_] T => Continuous T ∧ IsCompact (closure (Set.range T))

def CompactHomotopyType :=
  ∀ {X : Type u} [NormedAddCommGroup X] (U : Set X),
    (Set.Icc (0 : ℝ) 1 × ↥(closure U) → X) → Prop

def CompactHomotopy : CompactHomotopyType.{u} :=
  fun {_} [_] _ T => CompactMap T

def boundaryGapType :=
  ∀ {X : Type u} [NormedAddCommGroup X] (U : Set X),
    (Set.Icc (0 : ℝ) 1 × ↥(closure U) → X) → ℝ≥0∞

noncomputable def boundaryGap : boundaryGapType.{u} :=
  fun {_} [_] U T =>
    ⨅ (t : Set.Icc (0 : ℝ) 1) (x : ↥(frontier U)),
      ‖x.val - T (t, ⟨x.val, frontier_subset_closure x.property⟩)‖ₑ

end Specs.FourVolumeAnalysis.AN17

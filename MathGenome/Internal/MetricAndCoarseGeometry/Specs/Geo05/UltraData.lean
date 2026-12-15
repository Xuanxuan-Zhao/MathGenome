import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.MetricSpace.Defs

namespace Geo05.UltraDataSpec

universe u

def AdmissibleSequenceType :=
  ∀ (X : ℕ → Type u) [∀ i, MetricSpace (X i)], (∀ i, X i) → Type u

/-- Sequences at a uniformly bounded distance from the origins at every index.
Index `i : ℕ` represents the positive integer `i + 1` in the source. -/
def AdmissibleSequence (X : ℕ → Type u) [∀ i, MetricSpace (X i)] (o : ∀ i, X i) :
    Type u :=
  {x : ∀ i, X i // ∃ B : ℝ, ∀ i, dist (x i) (o i) ≤ B}

def ultraDistType :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i},
    Ultrafilter ℕ → AdmissibleSequence X o → AdmissibleSequence X o → ℝ

/-- The distance formula is defined for every ultrafilter, hence applies to each
free ultrafilter used in the construction. -/
noncomputable def ultraDist {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o) : ℝ :=
  Filter.limUnder ω.toFilter (fun i => dist (x.val i) (y.val i))

def admissibleOriginType :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] (o : ∀ i, X i), AdmissibleSequence X o

/-- The sequence of chosen origins, with uniform bound zero. -/
def admissibleOrigin {X : ℕ → Type u} [∀ i, MetricSpace (X i)] (o : ∀ i, X i) :
    AdmissibleSequence X o :=
  ⟨o, ⟨0, fun i => le_of_eq (dist_self (o i))⟩⟩

end Geo05.UltraDataSpec

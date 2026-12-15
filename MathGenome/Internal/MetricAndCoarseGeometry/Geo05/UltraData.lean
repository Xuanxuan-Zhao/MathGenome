import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraData

namespace Geo05

universe u

/-- Sequences with a real bound on their distance from the origins at every index. -/
abbrev AdmissibleSequence (X : ℕ → Type u) [∀ i, MetricSpace (X i)] (o : ∀ i, X i) :
    Type u :=
  UltraDataSpec.AdmissibleSequence X o

/-- The ultralimit of the coordinate distances between admissible sequences. -/
noncomputable def ultraDist {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o) : ℝ :=
  Filter.limUnder ω.toFilter (fun i => dist (x.val i) (y.val i))

/-- The origin in the space of admissible sequences. -/
def admissibleOrigin {X : ℕ → Type u} [∀ i, MetricSpace (X i)] (o : ∀ i, X i) :
    AdmissibleSequence X o :=
  ⟨o, ⟨0, by simp⟩⟩

end Geo05

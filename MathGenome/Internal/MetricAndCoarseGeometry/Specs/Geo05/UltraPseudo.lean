import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraData
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraFilter

open Filter
open scoped Topology

namespace Geo05.UltraPseudoSpec

open UltraDataSpec

universe u

def boundedCoordinateDistances : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (x y : AdmissibleSequence X o),
    BoundedRealSequence (fun i => dist (x.val i) (y.val i))

/-- These statements hold for every ultrafilter, in particular for each free
ultrafilter on the positively indexed family of the source. -/
def tendstoUltraDist : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o),
    Tendsto (fun i => dist (x.val i) (y.val i)) ω.toFilter (𝓝 (ultraDist ω x y))

def ultraDistNonneg : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o), 0 ≤ ultraDist ω x y

def ultraDistSelf : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x : AdmissibleSequence X o), ultraDist ω x x = 0

def ultraDistComm : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x y : AdmissibleSequence X o),
    ultraDist ω x y = ultraDist ω y x

def ultraDistTriangle : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ) (x y z : AdmissibleSequence X o),
    ultraDist ω x z ≤ ultraDist ω x y + ultraDist ω y z

def existsUltraPseudoMetricSpace : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    (ω : Ultrafilter ℕ),
    ∃ m : PseudoMetricSpace (AdmissibleSequence X o),
      ∀ x y, @dist _ m.toDist x y = ultraDist ω x y

end Geo05.UltraPseudoSpec
